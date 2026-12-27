import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1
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
private def s39971 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3293523) (lf 9224317869750525509644) (lf 57349)) (node (lf 97318121808009) (lf 7527091316375616405520) (lf 1098993771355979850) (lf 97318121808009)) (node (lf 119310502125705) (lf 9371864816135868874792) (lf 119310502125705) (lf 119310502125705)) (node (lf 991345) (lf 115459728089170) (lf 991345) (lf 991345))) (node (node (lf 24740957888523) (lf 1116982327450206224) (lf 1099009160492466190) (lf 24740957888523)) (node (lf 3288719405) (lf 7895981166252251250712) (lf 3288719405) (lf 3288719405)) (node (lf 5436465229) (lf 9150512897748741242926) (lf 5436465229) (lf 5436465229)) (node (lf 1135043461982617780) (lf 141304022384690) (lf 1135043461982617780) (lf 1135043461982617780))) (node (node (lf 7674638256168252833928) (lf 783720904101576748) (lf 909820594223661098) (lf 7674638256168252833928)) (node (lf 8120639543) (lf 7526983236581629083676) (lf 8120639543) (lf 8120639543)) (node (lf 7986667591) (lf 9371864826031473524794) (lf 7986667591) (lf 7986667591)) (node (lf 115457138711704186634747998) (lf 639585917232857096) (lf 115457138711704186634747998) (lf 115457138711704186634747998))) (node (node (lf 7969822190145161560200) (lf 1135019267223158860) (lf 16509747238) (lf 7969822190145161560200)) (node (lf 12819325103) (lf 7600869293167915466782) (lf 12819325103) (lf 12819325103)) (node (lf 6241820701) (lf 666609719321985036) (lf 6241820701) (lf 6241820701)) (node (lf 3391773) (lf 6272532573176966791180) (lf 3391773) (lf 3391773)))) (node (node (node (lf 2617319431) (lf 3375473) (lf 909817294212382734) (lf 2617319431)) (node (lf 102816082665643) (lf 9150512881256066826256) (lf 1108019662845558866) (lf 102816082665643)) (node (lf 128656686547147) (lf 7600842279266732589100) (lf 128656686547147) (lf 128656686547147)) (node (lf 1126030764498567338) (lf 141300532297766) (lf 1126030764498567338) (lf 1126030764498567338))) (node (node (lf 112161729937549) (lf 1080953530968047640) (lf 1125990076729212948) (lf 112161729937549)) (node (lf 16174686381) (lf 7600869289869380583448) (lf 16174686381) (lf 16174686381)) (node (lf 14027432081) (lf 9371783757939645825076) (lf 14027432081) (lf 14027432081)) (node (lf 9372063017957968232630) (lf 17248632906) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 46730922074117) (lf 918829992434565166) (lf 945864784405479494) (lf 46730922074117)) (node (lf 16711622809) (lf 7527046286976412385308) (lf 16711622809) (lf 16711622809)) (node (lf 5973401673) (lf 8855419050058031251528) (lf 5973401673) (lf 5973401673)) (node (lf 1056895) (lf 90169080594440) (lf 1056895) (lf 1056895))) (node (node (lf 1286173) (lf 1144046257687216240) (lf 111062083518506) (lf 1286173)) (node (lf 1564849) (lf 9372026940224896368670) (lf 1564849) (lf 1564849)) (node (lf 6376087631) (lf 725160913396727822) (lf 6376087631) (lf 6376087631)) (node (lf 3260715) (lf 1098959682334261260) (lf 3260715) (lf 3260715)))) (node (node (node (lf 22541666164741) (lf 3244411) (lf 7748398200965493506062) (lf 22541666164741)) (node (lf 103915460010125) (lf 6420178589958019465240) (lf 103915460010125) (lf 103915460010125)) (node (lf 52232104534087) (lf 9371864818334892130348) (lf 52232104534087) (lf 52232104534087)) (node (lf 140203773255855) (lf 93467145814058) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 81605370651179753903570950) (lf 1134996726765027356) (lf 1107966880112853012) (lf 81605370651179753903570950)) (node (lf 101716973625493) (lf 7379535382582227583000) (lf 101716973625493) (lf 101716973625493)) (node (lf 981902380739747986) (lf 7822320307239519846454) (lf 981902380739747986) (lf 981902380739747986)) (node (lf 69827377979483) (lf 1157562557281550418) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 810733705035423890) (lf 1080962877555081268) (lf 1126015366570393682) (lf 810733705035423890)) (node (lf 4094124085) (lf 7600896313666168111132) (lf 4094124085) (lf 4094124085)) (node (lf 16711885001) (lf 9371927890719907987540) (lf 16711885001) (lf 16711885001)) (node (lf 3350935) (lf 134149545705480) (lf 3350935) (lf 3350935))) (node (node (lf 12819095695) (lf 5829873768000938803216) (lf 1107994367903711282) (lf 12819095695)) (node (lf 1671368) (lf 6715425583125804515368) (lf 1671368) (lf 1671368)) (node (lf 17114587343) (lf 134151224279054) (lf 17114587343) (lf 17114587343)) (node (lf 3424565) (lf 9395552268) (lf 3424565) (lf 3424565)))) (node (node (node (lf 110512261243017) (lf 3539327) (lf 8781541969884674048014) (lf 110512261243017)) (node (lf 91277957943850287122169870) (lf 6715371531134182948888) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 131405532717255) (lf 7600896323561772761134) (lf 131405532717255) (lf 131405532717255)) (node (lf 16443662547) (lf 1157562554597195818) (lf 16443662547) (lf 16443662547))) (node (node (lf 26939175854089) (lf 1144003926154002462) (lf 135249863294996) (lf 26939175854089)) (node (lf 3691405351) (lf 9150512885654113337368) (lf 3691405351) (lf 3691405351)) (node (lf 16443449557) (lf 9371909859828724056118) (lf 16443449557) (lf 16443449557)) (node (lf 9298289549712696230074) (lf 738667313829609480) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 10256632915856673882118) (lf 927843788759089210) (lf 409638) (lf 10256632915856673882118)) (node (lf 16980091061) (lf 6641584558137745408030) (lf 16980091061) (lf 16980091061)) (node (lf 14967070931) (lf 725157614459142152) (lf 14967070931) (lf 14967070931)) (node (lf 3408145) (lf 1107960283043086344) (lf 3408145) (lf 3408145))) (node (node (lf 99517413531813) (lf 8043492064049366286352) (lf 135256305745970) (lf 99517413531813)) (node (lf 127008023109831) (lf 9371765736944066543656) (lf 127008023109831) (lf 127008023109831)) (node (lf 2105561) (lf 10805739540) (lf 2105561) (lf 2105561)) (node (lf 3293511) (lf 1071933684510507020) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 155659) (lf 3359067) (lf 137448349712396) (lf 155659)) (node (lf 96768365985928) (lf 7527109330774125920272) (lf 16376217674) (lf 96768365985928)) (node (lf 1663051) (lf 8855364989270316662824) (lf 1663051) (lf 1663051)) (node (lf 991273) (lf 130852890878062) (lf 991273) (lf 991273))) (node (node (lf 24740957921293) (lf 756694357796782104) (lf 1126034056791670798) (lf 24740957921293)) (node (lf 3288703017) (lf 6862972505321892069400) (lf 3288703017) (lf 3288703017)) (node (lf 5436448841) (lf 8855401021365870575662) (lf 5436448841) (lf 5436448841)) (node (lf 66528440148023) (lf 1157540566243360838) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 5570207763) (lf 918828892922937388) (lf 134151828439082) (lf 5570207763)) (node (lf 3825541145) (lf 6346436651858344083484) (lf 3825541145) (lf 3825541145)) (node (lf 122609976631495) (lf 8043735281518988918842) (lf 122609976631495) (lf 122609976631495)) (node (lf 140204578889967) (lf 8781289765007005958152) (lf 140204578889967) (lf 140204578889967))) (node (node (lf 12550643859) (lf 1117005968225271886) (lf 135256305745958) (lf 12550643859)) (node (lf 12819292319) (lf 8043600158137004769310) (lf 12819292319) (lf 12819292319)) (node (lf 14832853205) (lf 88520081588236) (lf 14832853205) (lf 14832853205)) (node (lf 3522845) (lf 7748272099076415275020) (lf 3522845) (lf 3522845)))) (node (node (node (lf 4764852231) (lf 3506545) (lf 134151425605646) (lf 4764852231)) (node (lf 1053944578930204834) (lf 6420169582758764707864) (lf 16510779510) (lf 1053944578930204834)) (node (lf 1495245659191222284) (lf 8043591158634331406380) (lf 1495245659191222284) (lf 1495245659191222284)) (node (lf 62129856700463) (lf 141301337702438) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 17043571204107) (lf 734173611149213724) (lf 1071938082556919828) (lf 17043571204107)) (node (lf 8855234388183685070992) (lf 9371756720948718764056) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 8855378520966094717072) (lf 8043699249423435006004) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 2039929) (lf 1107996569813041226) (lf 2039929) (lf 2039929))) (node (node (lf 46732801122309) (lf 981880387217866798) (lf 1107994370991112262) (lf 46732801122309)) (node (lf 67623924949035) (lf 9371720694350722990108) (lf 67623924949035) (lf 67623924949035)) (node (lf 8120901717) (lf 8043735291414593568844) (lf 8120901717) (lf 8120901717)) (node (lf 2105599) (lf 909817293809729544) (lf 2105599) (lf 2105599))) (node (node (lf 10478164998020239958028) (lf 5829855753602429288464) (lf 115460130095146) (lf 10478164998020239958028)) (node (lf 1548465) (lf 7600833269868454576168) (lf 1548465) (lf 1548465)) (node (lf 8523604055) (lf 141296773939214) (lf 8523604055) (lf 8523604055)) (node (lf 3440941) (lf 765702106002046988) (lf 3440941) (lf 3440941)))) (node (node (node (lf 40134926016521) (lf 3391869) (lf 9224137726864941989902) (lf 40134926016521)) (node (lf 846773498580123788) (lf 7379409281792660979736) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 61029271330887) (lf 9371873825534146887724) (lf 61029271330887) (lf 61029271330887)) (node (lf 9372026984762365821102) (lf 909820594022334506) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 113810124972175) (lf 810737553727979550) (lf 1098987170662236180) (lf 113810124972175)) (node (lf 134702859460773) (lf 9297996766251510611992) (lf 134702859460773) (lf 134702859460773)) (node (lf 1744981) (lf 9150485880549023481910) (lf 1744981) (lf 1744981)) (node (lf 1702428837122097210) (lf 2105588) (lf 1702428837122097210) (lf 1702428837122097210))) (node (node (lf 954862087519273109) (lf 900819991971561526) (lf 16778559610) (lf 954862087519273109)) (node (lf 4094074925) (lf 7896107269240841109532) (lf 4094074925) (lf 4094074925)) (node (lf 1794139) (lf 9372026971011221946454) (lf 1794139) (lf 1794139)) (node (lf 3514795) (lf 7305676339897124077576) (lf 3514795) (lf 3514795))) (node (node (lf 999903581619609742) (lf 7379400270195359711248) (lf 134153975185458) (lf 999903581619609742)) (node (lf 47834058006599) (lf 7896017203845363302440) (lf 47834058006599) (lf 47834058006599)) (node (lf 1056861) (lf 90170759217172) (lf 1056861) (lf 1056861)) (node (lf 3506491) (lf 765688905822715916) (lf 3506491) (lf 3506491)))) (node (node (node (lf 900812294652502150) (lf 756694357259911184) (lf 8781559984283183562766) (lf 900812294652502150)) (node (lf 131403519221903) (lf 7600815246673852039192) (lf 131403519221903) (lf 131403519221903)) (node (lf 131405532717199) (lf 9297996778346138517550) (lf 131405532717199) (lf 131405532717199)) (node (lf 1126035163149394130) (lf 141300800766002) (lf 1126035163149394130) (lf 1126035163149394130))) (node (node (lf 82209907429036952849072136) (lf 819747502097350696) (lf 93469494558758) (lf 82209907429036952849072136)) (node (lf 7986405415) (lf 8855401009271242670104) (lf 7986405415) (lf 7986405415)) (node (lf 14832803989) (lf 9371927874227233570870) (lf 14832803989) (lf 14832803989)) (node (lf 14020102025499227422780) (lf 7305541231908302716936) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 1253401) (lf 1116994973108994106) (lf 945864778902454310) (lf 1253401)) (node (lf 1564735) (lf 7600815249972386922526) (lf 1564735) (lf 1564735)) (node (lf 138003407855819) (lf 765700456466169864) (lf 138003407855819) (lf 138003407855819)) (node (lf 3178773) (lf 9224263824355973709832) (lf 3178773) (lf 3178773))) (node (node (lf 98967590576290) (lf 6420241635954756255760) (lf 115462009143366) (lf 98967590576290)) (node (lf 1035945575865450695) (lf 7822257249148155150376) (lf 1035945575865450695) (lf 1035945575865450695)) (node (lf 9445732885817342951584) (lf 1107974028952256532) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 3260747) (lf 7748524300655548481548) (lf 3260747) (lf 3260747))))) (node (node (node (node (lf 1335443) (lf 3408225) (lf 6272559595874242691086) (lf 1335443)) (node (lf 1400875) (lf 7600959357463881646096) (lf 9224480033421971603530) (lf 1400875)) (node (lf 1486230763086635018) (lf 8043744278822639026216) (lf 1486230763086635018) (lf 1486230763086635018)) (node (lf 7583899689) (lf 135250937036833) (lf 7583899689) (lf 7583899689))) (node (node (lf 42334217805837) (lf 819744752580083736) (lf 90169885999124) (lf 42334217805837)) (node (lf 7583703081) (lf 7822203197156533583896) (lf 7583703081) (lf 7583703081)) (node (lf 5436416017) (lf 9371927869829187059758) (lf 5436416017) (lf 5436416017)) (node (lf 136905775538391) (lf 1157555959406379078) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 1220755) (lf 1080958479508570156) (lf 111061680865330) (lf 1220755)) (node (lf 12416639145) (lf 7379454319987958022172) (lf 12416639145) (lf 12416639145)) (node (lf 9076798002144061571270) (lf 8855419042361449857082) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 140204578824383) (lf 6272559592575707807752) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 14698143891) (lf 981902377450422358) (lf 11408916522) (lf 14698143891)) (node (lf 17114325151) (lf 7600959365160463040542) (lf 17114325151) (lf 17114325151)) (node (lf 14832804045) (lf 909815644810723340) (lf 14832804045) (lf 14832804045)) (node (lf 3490079) (lf 9224011624975863758860) (lf 3490079) (lf 3490079)))) (node (node (node (lf 9597689991) (lf 3309943) (lf 78068681326606) (lf 9597689991)) (node (lf 11068316686594672508940) (lf 7379400274593406222360) (lf 11068316686594672508940) (lf 11068316686594672508940)) (node (lf 13758980237) (lf 7896026213243641315372) (lf 13758980237) (lf 13758980237)) (node (lf 132507192090831) (lf 130852689133606) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 43432789811215) (lf 819744752848519196) (lf 7453250299084138692628) (lf 43432789811215)) (node (lf 1378131176279400466) (lf 7600878297068635340824) (lf 1378131176279400466) (lf 1378131176279400466)) (node (lf 12470404365078758055954) (lf 9371927873127721943092) (lf 12470404365078758055954) (lf 12470404365078758055954)) (node (lf 136905775325369) (lf 14094180434) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 83418980840616371454885892) (lf 1144009973803499566) (lf 1071967772995338314) (lf 83418980840616371454885892)) (node (lf 12685107371) (lf 9371729701549977747484) (lf 12685107371) (lf 12685107371)) (node (lf 8120901657) (lf 8855401038958056620110) (lf 8120901657) (lf 8120901657)) (node (lf 3162371) (lf 134151425556488) (lf 3162371) (lf 3162371))) (node (node (lf 14832345237) (lf 6715299469142098378768) (lf 137450362978346) (lf 14832345237)) (node (lf 1515681) (lf 6715398561528040243240) (lf 1515681) (lf 1515681)) (node (lf 8523603999) (lf 891801246435426318) (lf 8523603999) (lf 8523603999)) (node (lf 3522863) (lf 945846091097194508) (lf 3522863) (lf 3522863)))) (node (node (node (lf 92918464454791) (lf 3506557) (lf 9529868302) (lf 92918464454791)) (node (lf 26941189349415) (lf 8043492068447412797464) (lf 26941189349415) (lf 26941189349415)) (node (lf 100949364644900102929432590) (lf 7600869301964008489006) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 13577380161132323012656) (lf 11408850977) (lf 13577380161132323012656) (lf 13577380161132323012656))) (node (node (lf 113811198828687) (lf 918823944785068062) (lf 9224281845351552991252) (lf 113811198828687)) (node (lf 1098981675520925844) (lf 7896107267041817853976) (lf 1098981675520925844) (lf 1098981675520925844)) (node (lf 14564368595) (lf 8855364996966898057270) (lf 14564368595) (lf 14564368595)) (node (lf 139105067032763) (lf 1108016361022341230) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 5838675975) (lf 963870386754863158) (lf 135256306122870) (lf 5838675975)) (node (lf 8389107757) (lf 8043699236229295472668) (lf 8389107757) (lf 8389107757)) (node (lf 12765696389844770185290) (lf 9372063014101892137072) (lf 12765696389844770185290) (lf 12765696389844770185290)) (node (lf 3211529) (lf 8781415865796572561416) (lf 3211529) (lf 3211529))) (node (node (lf 270361) (lf 6198817656675055681552) (lf 1108000964973576242) (lf 270361)) (node (lf 1468220762355195910) (lf 6863008542915004121128) (lf 1468220762355195910) (lf 1468220762355195910)) (node (lf 1827025) (lf 765700457271476244) (lf 1827025) (lf 1827025)) (node (lf 3440961) (lf 93467883945996) (lf 3440961) (lf 3440961)))) (node (node (node (lf 5033271307) (lf 819744752043212816) (lf 8781596013080202592270) (lf 5033271307)) (node (lf 131404458745999) (lf 8855193843688383250456) (lf 131404458745999) (lf 131404458745999)) (node (lf 131406606491791) (lf 7896107279136445759534) (lf 131406606491791) (lf 131406606491791)) (node (lf 139104933028053) (lf 2105394) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 114908697059469) (lf 927833893154439208) (lf 115459727441958) (lf 114908697059469)) (node (lf 135252682408119) (lf 9371927857734559154200) (lf 135252682408119) (lf 135252682408119)) (node (lf 48934106587207) (lf 9298276005921082507318) (lf 48934106587207) (lf 48934106587207)) (node (lf 139105067245757) (lf 8781280757807751200776) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 84628054252200188107194376) (lf 1080973872671359048) (lf 13556596774) (lf 84628054252200188107194376)) (node (lf 8523341883) (lf 9150341752166807830558) (lf 8523341883) (lf 8523341883)) (node (lf 9224371956933029675210) (lf 945844441561317384) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3162391) (lf 130851011411976) (lf 3162391) (lf 3162391))) (node (node (lf 1324083581899038726) (lf 9371720687753653223440) (lf 130855172161606) (lf 1324083581899038726)) (node (lf 1035945575865442438) (lf 7600959370658021179432) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 1990891) (lf 11007172646) (lf 1990891) (lf 1990891)) (node (lf 3457357) (lf 9224263826554996965388) (lf 3457357) (lf 3457357))))) (node (node (node (node (lf 1409392645) (lf 3539297) (lf 90169483247630) (lf 1409392645)) (node (lf 1342104577880981547) (lf 8043699229632225706000) (lf 137453047332946) (lf 1342104577880981547)) (node (lf 129207314784459) (lf 9372026945722454507560) (lf 129207314784459) (lf 129207314784459)) (node (lf 16040943787) (lf 3355754529) (lf 16040943787) (lf 16040943787))) (node (node (lf 112711552868493) (lf 927831143637172248) (lf 11007066132) (lf 112711552868493)) (node (lf 11879702673) (lf 9297942723055982067736) (lf 11879702673) (lf 11879702673)) (node (lf 16174948559) (lf 9371765743541136310324) (lf 16174948559) (lf 16174948559)) (node (lf 140204310192311) (lf 1157562556476244038) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 15944596496389) (lf 810743601377476654) (lf 16375906354) (lf 15944596496389)) (node (lf 12416622745) (lf 9150341751067296202780) (lf 12416622745) (lf 12416622745)) (node (lf 1108007568621101254) (lf 9150512912042392404040) (lf 1108007568621101254) (lf 1108007568621101254)) (node (lf 9445881521099733975230) (lf 8781316786604770230280) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 119857371906194) (lf 1144031964036055126) (lf 1125993373518676010) (lf 119857371906194)) (node (lf 499761) (lf 8855364983772758523934) (lf 499761) (lf 499761)) (node (lf 14832738461) (lf 17248124940) (lf 14832738461) (lf 14832738461)) (node (lf 3309863) (lf 666609714020384780) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1122313) (lf 3449251) (lf 1071934784022036494) (lf 1122313)) (node (lf 103915460059301) (lf 8043483061248158040088) (lf 103915460059301) (lf 103915460059301)) (node (lf 990906280989769868) (lf 7896044227642150830124) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 140203773485263) (lf 141303753916454) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 43433863536651) (lf 954852741669879836) (lf 945837291111596052) (lf 43433863536651)) (node (lf 33538661834773) (lf 8855256894083166552088) (lf 33538661834773) (lf 33538661834773)) (node (lf 120410953392339) (lf 8855274924974350483510) (lf 120410953392339) (lf 120410953392339)) (node (lf 9445854497302812229816) (lf 134154512769106) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 99516339658901) (lf 918833290969448500) (lf 14094205010) (lf 99516339658901)) (node (lf 16845889723) (lf 8043600157037493141532) (lf 16845889723) (lf 16845889723)) (node (lf 14564384921) (lf 8855419053356566134862) (lf 14564384921) (lf 14564384921)) (node (lf 3260675) (lf 74770146443272) (lf 3260675) (lf 3260675))) (node (node (lf 1302559) (lf 7895891089861657165840) (lf 945864778902454322) (lf 1302559)) (node (lf 2105505) (lf 8043564134837543878696) (lf 2105505) (lf 2105505)) (node (lf 14967070879) (lf 10805690382) (lf 14967070879) (lf 14967070879)) (node (lf 3277107) (lf 1107975677682827276) (lf 3277107) (lf 3277107)))) (node (node (node (lf 110512261111943) (lf 3408255) (lf 1125977980355887118) (lf 110512261111943)) (node (lf 61026049810471) (lf 9371657641756916432920) (lf 61026049810471) (lf 61026049810471)) (node (lf 131405666967751) (lf 7600878309163263246382) (lf 131405666967751) (lf 131405666967751)) (node (lf 1153054011731607728) (lf 1157555957527330858) (lf 1153054011731607728) (lf 1153054011731607728))) (node (node (lf 927837191354318991) (lf 981874339568369694) (lf 9076743921558627172372) (lf 927837191354318991)) (node (lf 3825655859) (lf 9371846792941266337816) (lf 3825655859) (lf 3825655859)) (node (lf 121510330785941) (lf 8043744286519220420662) (lf 121510330785941) (lf 121510330785941)) (node (lf 9372081034555501134042) (lf 141304023384186) (lf 9372081034555501134042) (lf 9372081034555501134042))) (node (node (lf 5838921747) (lf 1135007172595253302) (lf 11408850982) (lf 5838921747)) (node (lf 12685107357) (lf 8043735265026314502172) (lf 12685107357) (lf 12685107357)) (node (lf 138003542139083) (lf 10805583910) (lf 138003542139083) (lf 138003542139083)) (node (lf 3211535) (lf 909801896485994504) (lf 3211535) (lf 3211535))) (node (node (lf 1319065) (lf 7379409277394614468624) (lf 16778215474) (lf 1319065)) (node (lf 113812943986823) (lf 7896026211044618059816) (lf 113812943986823) (lf 113812943986823)) (node (lf 1810641) (lf 1157533965818052628) (lf 1810641) (lf 1810641)) (node (lf 3547567) (lf 891789696731332620) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1155085) (lf 927831143100301328) (lf 130851414065166) (lf 1155085)) (node (lf 8781505959783715651726) (lf 6420241640352802766872) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 8781650092566125297806) (lf 7822347324439237607470) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 1135043461982863572) (lf 135250735710258) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 114910844559497) (lf 1080956280485314600) (lf 135250937036838) (lf 114910844559497)) (node (lf 1515577) (lf 6346391615862070296604) (lf 1515577) (lf 1515577)) (node (lf 5839151175) (lf 7896107285733515526202) (lf 5839151175) (lf 5839151175)) (node (lf 1153060609204125884) (lf 5460875831733246869512) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 828750302635262088) (lf 963882481382768716) (lf 134154512121894) (lf 828750302635262088)) (node (lf 4228243487) (lf 7379481342685233922078) (lf 4228243487) (lf 4228243487)) (node (lf 8389369947) (lf 134151224229896) (lf 8389369947) (lf 8389369947)) (node (lf 3326231) (lf 9076870015751124008968) (lf 3326231) (lf 3326231))) (node (node (lf 26940786663433) (lf 7895990169053459496976) (lf 1099009164250562630) (lf 26940786663433)) (node (lf 14027399367) (lf 9298059825442386935848) (lf 14027399367) (lf 14027399367)) (node (lf 16577847527) (lf 108862658322502) (lf 16577847527) (lf 16577847527)) (node (lf 3457359) (lf 9224281840953506480140) (lf 3457359) (lf 3457359)))))) (node (node (node (node (node (lf 90117) (lf 3342675) (lf 130851279847436) (lf 90117)) (node (lf 101716168319113) (lf 7896026197850478526480) (lf 9076743951245441122378) (lf 101716168319113)) (node (lf 14027399305) (lf 7822347321140702724136) (lf 14027399305) (lf 14027399305)) (node (lf 925769) (lf 1343521) (lf 925769) (lf 925769))) (node (node (lf 42333143932939) (lf 1134996725959720976) (lf 9076870019049658892302) (lf 42333143932939)) (node (lf 3288719401) (lf 8043555118842196099096) (lf 3288719401) (lf 3288719401)) (node (lf 5436465225) (lf 9298086850338686091310) (lf 5436465225) (lf 5436465225)) (node (lf 2023543) (lf 909835987185123398) (lf 2023543) (lf 2023543))) (node (node (lf 1204243) (lf 810742501865848876) (lf 945849391242690602) (lf 1204243)) (node (lf 3825639465) (lf 7600770212876601507868) (lf 3825639465) (lf 3825639465)) (node (lf 119311441748167) (lf 7822347331036307374138) (lf 119311441748167) (lf 119311441748167)) (node (lf 115457138711704186634616894) (lf 7305550239107557474312) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 10671595667) (lf 1144026466477916236) (lf 16778215462) (lf 10671595667)) (node (lf 12819325087) (lf 7379517371482252951582) (lf 12819325087) (lf 12819325087)) (node (lf 8389369933) (lf 1157506477490077708) (lf 8389369933) (lf 8389369933)) (node (lf 3440925) (lf 639588116256112652) (lf 3440925) (lf 3440925)))) (node (node (node (lf 4764803079) (lf 3408241) (lf 945846091231412238) (lf 4764803079)) (node (lf 129205167038635) (lf 5829873772398985314328) (lf 9224480037820018114642) (lf 129205167038635)) (node (lf 128657491853515) (lf 6862999537914772619308) (lf 128657491853515) (lf 128657491853515)) (node (lf 1957999) (lf 111061479538726) (lf 1957999) (lf 1957999))) (node (node (lf 112161730035853) (lf 1116982327987077144) (lf 81367216209940) (lf 112161730035853)) (node (lf 11879653521) (lf 7896017195049270280216) (lf 11879653521) (lf 11879653521)) (node (lf 16174948553) (lf 7822320306140008218676) (lf 16174948553) (lf 16174948553)) (node (lf 9150697582724241866934) (lf 1071967772794011722) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 46732801155093) (lf 927837191689322542) (lf 13288898630) (lf 46732801155093)) (node (lf 9150418326558640242840) (lf 7895981168451274506268) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 8120901719) (lf 9150566955237920948296) (lf 8120901719) (lf 8120901719)) (node (lf 1056893) (lf 765702105733611528) (lf 1056893) (lf 1056893))) (node (node (lf 10478020867438799912972) (lf 1135043456478969976) (lf 8781559999676346351658) (lf 10478020867438799912972)) (node (lf 1564833) (lf 6862963506918730334248) (lf 1564833) (lf 1564833)) (node (lf 8523604059) (lf 90170759168014) (lf 8523604059) (lf 8523604059)) (node (lf 3309867) (lf 9076464693983683182604) (lf 3309867) (lf 3309867)))) (node (node (node (lf 40133852209157) (lf 3277179) (lf 93468018163726) (lf 40133852209157)) (node (lf 6936768500368374268044) (lf 6641539518842936737816) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 61028197556295) (lf 7822347323339725979692) (lf 61028197556295) (lf 61028197556295)) (node (lf 9372026984762366017742) (lf 141298653085738) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 81605370723237347941498886) (lf 1144003926019784732) (lf 1125981278890770452) (lf 81605370723237347941498886)) (node (lf 134702591025317) (lf 7600896311467144855576) (lf 134702591025317) (lf 134702591025317)) (node (lf 1089988771796639890) (lf 7896107283534492270646) (lf 1089988771796639890) (lf 1089988771796639890)) (node (lf 69827377979451) (lf 15973228654) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 954848893111279762) (lf 1116991674574110772) (lf 15973253230) (lf 954848893111279762)) (node (lf 4094124077) (lf 8043618171436002656284) (lf 4094124077) (lf 4094124077)) (node (lf 14564270233) (lf 9298140915524447191126) (lf 14564270233) (lf 14564270233)) (node (lf 3416479) (lf 1107960283042988040) (lf 3416479) (lf 3416479))) (node (node (lf 14966579343) (lf 6420169578360718196752) (lf 945866977925742642) (lf 14966579343)) (node (lf 1736904) (lf 7379508369780556333096) (lf 1736904) (lf 1736904)) (node (lf 14966972575) (lf 1107974028549603342) (lf 14966972575) (lf 14966972575)) (node (lf 3424567) (lf 1071933684510408716) (lf 3424567) (lf 3424567)))) (node (node (node (lf 756688309946753158) (lf 734170311808974864) (lf 1098987170259582990) (lf 756688309946753158)) (node (lf 91277957943850287122137102) (lf 6862945483724127797272) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 113813078204559) (lf 8043618181331607306286) (lf 113813078204559) (lf 113813078204559)) (node (lf 16846348531) (lf 108862456250418) (lf 16846348531) (lf 16846348531))) (node (node (lf 44531361898505) (lf 774711505823563816) (lf 137448886583316) (lf 44531361898505)) (node (lf 65424633258023) (lf 9371873814539030609944) (lf 65424633258023) (lf 65424633258023)) (node (lf 14564368533) (lf 8855419040162426601526) (lf 14564368533) (lf 14564368533)) (node (lf 9372076526007534436538) (lf 630578717172793352) (lf 9372076526007534436538) (lf 9372076526007534436538))) (node (node (lf 10256777031044749737990) (lf 954865386523361338) (lf 130849266090022) (lf 10256777031044749737990)) (node (lf 12684992669) (lf 6715371534432717832222) (lf 12684992669) (lf 12684992669)) (node (lf 138003676356811) (lf 725160912994074632) (lf 138003676356811) (lf 138003676356811)) (node (lf 3440913) (lf 1125974681821003784) (lf 3440913) (lf 3440913))) (node (node (lf 810742502202319010) (lf 6715371526736136437776) (lf 1126035154961088562) (lf 810742502202319010)) (node (lf 118211393151111) (lf 7379535391378320605224) (lf 118211393151111) (lf 118211393151111)) (node (lf 1777825) (lf 17248190484) (lf 1777825) (lf 1777825)) (node (lf 3342663) (lf 1107962482066341900) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 1161938600137375748) (lf 3391835) (lf 9076870017950147264524) (lf 1161938600137375748)) (node (lf 101166412497032) (lf 7600896307069098344464) (lf 135253487173706) (lf 101166412497032)) (node (lf 50033081294923) (lf 9150512894450206359592) (lf 50033081294923) (lf 50033081294923)) (node (lf 598057) (lf 16375906337) (lf 598057) (lf 598057))) (node (node (lf 42333143965709) (lf 774708756306296856) (lf 9224480000436622770190) (lf 42333143965709)) (node (lf 3288702993) (lf 7379481339386699038744) (lf 3288702993) (lf 3288702993)) (node (lf 7583965261) (lf 9150548926545760272430) (lf 7583965261) (lf 7583965261)) (node (lf 69826975031351) (lf 13288874054) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 417811) (lf 927836092177694764) (lf 1107978977828323370) (lf 417811)) (node (lf 8120639529) (lf 6420223628153316507676) (lf 8120639529) (lf 8120639529)) (node (lf 135804653068499) (lf 8043744288718243676218) (lf 135804653068499) (lf 135804653068499)) (node (lf 140204578889951) (lf 9076437670186895654920) (lf 140204578889951) (lf 140204578889951))) (node (node (lf 14698127507) (lf 1135020366734786638) (lf 1126035154961088550) (lf 14698127507)) (node (lf 17114325175) (lf 8855256897381701435422) (lf 17114325175) (lf 17114325175)) (node (lf 14832853197) (lf 765700456734605324) (lf 14832853197) (lf 14832853197)) (node (lf 3359007) (lf 78074720927756) (lf 3359007) (lf 3359007)))) (node (node (node (lf 319495) (lf 3211639) (lf 1107975677817045006) (lf 319495)) (node (lf 1053944579064422562) (lf 6641530511643681980440) (lf 16779214970) (lf 1053944579064422562)) (node (lf 14027432139) (lf 9371756731943835041836) (lf 14027432139) (lf 14027432139)) (node (lf 69826438094895) (lf 1318950) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 25839664226315) (lf 756694358065217564) (lf 134150351011860) (lf 25839664226315)) (node (lf 32439284441139) (lf 6863008534118911098904) (lf 32439284441139) (lf 32439284441139)) (node (lf 1728595) (lf 9371864822732938641460) (lf 1728595) (lf 1728595)) (node (lf 13872528070710259286072) (lf 1157560357721391178) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 83417800140907063963435012) (lf 1080959579020197934) (lf 1126008769500627014) (lf 83417800140907063963435012)) (node (lf 94905178124558541550665770) (lf 7379481341585722294300) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 5973385241) (lf 9371900864724097204300) (lf 5973385241) (lf 5973385241)) (node (lf 2105597) (lf 945846090828759048) (lf 2105597) (lf 2105597))) (node (node (lf 85837127663781805736230924) (lf 6198790635077291409424) (lf 130853293113386) (lf 85837127663781805736230924)) (node (lf 1548449) (lf 8043555127638289121320) (lf 1548449) (lf 1548449)) (node (lf 6376054815) (lf 765700456868823054) (lf 6376054815) (lf 6376054815)) (node (lf 3457325) (lf 90169349128204) (lf 3457325) (lf 3457325)))) (node (node (node (lf 40134926082057) (lf 3416479) (lf 891790796242960398) (lf 40134926082057)) (node (lf 846771849111306380) (lf 7600770210677578252312) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 52232104501263) (lf 9371900847131911159852) (lf 52232104501263) (lf 52232104501263)) (node (lf 9372026984762097385646) (lf 1157536166317735978) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 113811198713999) (lf 819744752982736926) (lf 9076689878363098628116) (lf 113811198713999)) (node (lf 134702322458773) (lf 9371783742546483036184) (lf 134702322458773) (lf 134702322458773)) (node (lf 48933972369429) (lf 9371846809433940754486) (lf 48933972369429) (lf 48933972369429)) (node (lf 1702429936633724986) (lf 17248993398) (lf 1702429936633724986) (lf 1702429936633724986))) (node (node (lf 2080579603) (lf 918834390481076278) (lf 134156391841902) (lf 2080579603)) (node (lf 4094074909) (lf 9150485866255372320796) (lf 4094074909) (lf 4094074909)) (node (lf 52232909905995) (lf 9150666044325327929434) (lf 52232909905995) (lf 52232909905995)) (node (lf 3547567) (lf 7453250292487068925960) (lf 3547567) (lf 3547567))) (node (node (lf 1318945) (lf 7600761199080276983824) (lf 1107996566926999602) (lf 1318945)) (node (lf 1468220762757857351) (lf 8043591156435308150824) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 106390194915959185433296928) (lf 141298251235348) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3350935) (lf 7305676342096147333132) (lf 3350935) (lf 3350935)))) (node (node (node (lf 900812294652559497) (lf 774708755769425936) (lf 1098989369282871310) (lf 900812294652559497)) (node (lf 105015105904783) (lf 7822176175558769311768) (lf 105015105904783) (lf 105015105904783)) (node (lf 131406606491847) (lf 9371783754641110941742) (lf 131406606491847) (lf 131406606491847)) (node (lf 139104933028083) (lf 115459526115378) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 82209907429036952849055752) (lf 837761900606865448) (lf 11006263334) (lf 82209907429036952849055752)) (node (lf 93696104730989123407855654) (lf 9150548914451132366872) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 16443416725) (lf 9150666024534118629430) (lf 16443416725) (lf 16443416725)) (node (lf 14020102025499227422780) (lf 7453115184498247565320) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 1677893641) (lf 1144016570873266234) (lf 13288128550) (lf 1677893641)) (node (lf 4228341815) (lf 7822176178857304195102) (lf 4228341815) (lf 4228341815)) (node (lf 14698569931) (lf 88519813251080) (lf 14698569931) (lf 14698569931)) (node (lf 3195157) (lf 111059801817096) (lf 3195157) (lf 3195157))) (node (node (lf 30239724216359) (lf 6862963493724590800912) (lf 8781596043866528170054) (lf 30239724216359)) (node (lf 963883583378350214) (lf 7896044225443127574568) (lf 963883583378350214) (lf 963883583378350214)) (node (lf 1925351) (lf 1125981278890631188) (lf 1925351) (lf 1925351)) (node (lf 3293515) (lf 108861046964236) (lf 3293515) (lf 3293515))))) (node (node (node (node (lf 10872832134) (lf 3473761) (lf 666610813532012558) (lf 10872832134)) (node (lf 32438747504683) (lf 7896107262643771342864) (lf 130855977467986) (lf 32438747504683)) (node (lf 1486237360156401674) (lf 8855401018067335692328) (lf 1486237360156401674) (lf 1486237360156401674)) (node (lf 8120770601) (lf 135250937127030) (lf 8120770601) (lf 8120770601))) (node (node (lf 81000834017446539126980612) (lf 837759151089598488) (lf 891802896105521172) (lf 81000834017446539126980612)) (node (lf 7583703057) (lf 7895990173451506008088) (lf 7583703057) (lf 7583703057)) (node (lf 7583965201) (lf 9150666020136072118318) (lf 7583965201) (lf 7583965201)) (node (lf 140204444672215) (lf 141303620354118) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 14161191059) (lf 1116987276527599660) (lf 115459727441970) (lf 14161191059)) (node (lf 12416639129) (lf 7600815248872875294748) (lf 12416639129) (lf 12416639129)) (node (lf 999917878962176198) (lf 9150566947541339553850) (lf 999917878962176198) (lf 999917878962176198)) (node (lf 140204578693311) (lf 666607514997129224) (lf 140204578693311) (lf 140204578693311))) (node (node (lf 14698373279) (lf 1080981569252753494) (lf 1071950177184923690) (lf 14698373279)) (node (lf 9371806279240076607646) (lf 7896107270340352737310) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 16980353237) (lf 945844441829752844) (lf 16980353237) (lf 16980353237)) (node (lf 3211559) (lf 738671712144621580) (lf 3211559) (lf 3211559)))) (node (node (node (lf 13355786375) (lf 3342711) (lf 891790796242862094) (lf 13355786375)) (node (lf 11068316686594672508940) (lf 7526974227183351070744) (lf 11068316686594672508940) (lf 11068316686594672508940)) (node (lf 121509793849485) (lf 9371765739143089799212) (lf 121509793849485) (lf 121509793849485)) (node (lf 140203907735759) (lf 141303216980006) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 43433863553039) (lf 900809546141335580) (lf 93468420816916) (lf 43433863553039)) (node (lf 1378133375302656018) (lf 7822239225953552613400) (lf 1378133375302656018) (lf 1378133375302656018)) (node (lf 1522263958689046546) (lf 7379535399074901999670) (lf 1522263958689046546) (lf 1522263958689046546)) (node (lf 136905641107641) (lf 17248698450) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 117108257235091) (lf 819754099167117364) (lf 134153975922762) (lf 117108257235091)) (node (lf 16845873339) (lf 8043591149838238384156) (lf 16845873339) (lf 16845873339)) (node (lf 14564384981) (lf 9150548944137946316878) (lf 14564384981) (lf 14564384981)) (node (lf 3195139) (lf 1107975677414391816) (lf 3195139) (lf 3195139))) (node (node (lf 12684861581) (lf 6862873421732043227152) (lf 9076870034442821681194) (lf 12684861581)) (node (lf 2105529) (lf 7379481348182792060968) (lf 2105529) (lf 2105529)) (node (lf 14967070935) (lf 1157533965415399438) (lf 14967070935) (lf 14967070935)) (node (lf 3162419) (lf 11007000588) (lf 3162419) (lf 3162419)))) (node (node (node (lf 110510650499207) (lf 3539325) (lf 1071934784022134798) (lf 110510650499207)) (node (lf 26941189349391) (lf 8855148807692109463576) (lf 26941189349391) (lf 26941189349391)) (node (lf 114912858300615) (lf 8043591159733843034158) (lf 114912858300615) (lf 114912858300615)) (node (lf 132507191877809) (lf 11409825834) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 783713206245908614) (lf 927831144039825438) (lf 115458653700116) (lf 783713206245908614)) (node (lf 1098979476296204436) (lf 8043681219631762702360) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 119311307530389) (lf 9150512902146787754038) (lf 119311307530389) (lf 119311307530389)) (node (lf 140204578660539) (lf 1157560360137310318) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 5838921753) (lf 981884785264377910) (lf 137455329378426) (lf 5838921753)) (node (lf 8389107741) (lf 9371864809538799108124) (lf 8389107741) (lf 8389107741)) (node (lf 121510733439179) (lf 9372081032898448162936) (lf 121510733439179) (lf 121510733439179)) (node (lf 3293449) (lf 1098971776693911560) (lf 3293449) (lf 3293449))) (node (node (lf 270353) (lf 6346391609265000529936) (lf 15972810802) (lf 270353)) (node (lf 1468220762757849094) (lf 7379517376979811090472) (lf 1468220762757849094) (lf 1468220762757849094)) (node (lf 2105567) (lf 1157518572655034388) (lf 2105567) (lf 2105567)) (node (lf 3473729) (lf 1098971776962347020) (lf 3473729) (lf 3473729)))) (node (node (node (lf 2885804043) (lf 837759150552727568) (lf 1098993767329447950) (lf 2885804043)) (node (lf 855780697969082510) (lf 9150341748868272947224) (lf 855780697969082510) (lf 855780697969082510)) (node (lf 8781650092566125297862) (lf 8855337970971087274030) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 139104933028021) (lf 130852689133618) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 97316511015049) (lf 954855490918711336) (lf 1343526) (lf 97316511015049)) (node (lf 16510288055) (lf 9372026936926361485336) (lf 16510288055) (lf 16510288055)) (node (lf 5973401683) (lf 9372062982216054931510) (lf 5973401683) (lf 5973401683)) (node (lf 1153060609606975676) (lf 1098955284019249160) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 101715094446217) (lf 1117002669690388552) (lf 134153975185446) (lf 101715094446217)) (node (lf 4228309039) (lf 7527046288075924013086) (lf 4228309039) (lf 4228309039)) (node (lf 1810525) (lf 10805641224) (lf 1810525) (lf 1810525)) (node (lf 3211543) (lf 16375676936) (lf 3211543) (lf 3211543))) (node (node (lf 1324087979945549830) (lf 6715398548333900709904) (lf 16376184902) (lf 1324087979945549830)) (node (lf 1646665) (lf 7822320299542938452008) (lf 1646665) (lf 1646665)) (node (lf 1925283) (lf 11006263329) (lf 1925283) (lf 1925283)) (node (lf 3490125) (lf 7748542315054057996300) (lf 3490125) (lf 3490125))))) (node (node (node (node (lf 1105927) (lf 3244399) (lf 765702106136264718) (lf 1105927)) (node (lf 1342097980676988938) (lf 9371864802941729341456) (lf 1099009165055869010) (lf 1342097980676988938)) (node (lf 129207314800843) (lf 9372062974519473537064) (lf 129207314800843) (lf 129207314800843)) (node (lf 16846250187) (lf 10804936742) (lf 16846250187) (lf 16846250187))) (node (node (lf 112711552966797) (lf 954852741401444376) (lf 1071946881200668692) (lf 112711552966797)) (node (lf 16174686383) (lf 9371729699350954491928) (lf 16174686383) (lf 16174686383)) (node (lf 14027448465) (lf 7527109350565335220276) (lf 14027448465) (lf 14027448465)) (node (lf 135805189939383) (lf 945866983227408458) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 29139004497941) (lf 819750800632234030) (lf 135250937036850) (lf 29139004497941)) (node (lf 16711622837) (lf 6715389547731715719196) (lf 16711622837) (lf 16711622837)) (node (lf 1108007568553951430) (lf 9150539933640156676168) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 9445881521099197104318) (lf 1098959682065825800) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 119859250970780) (lf 1144034163059310682) (lf 7453376411968333201450) (lf 119859250970780)) (node (lf 96718788214909369626001440) (lf 9150512888952648220702) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 16980353181) (lf 1071945231396356108) (lf 16980353181) (lf 16980353181)) (node (lf 3326247) (lf 7453151215494289850380) (lf 3326247) (lf 3326247)))) (node (node (node (lf 13745036271621) (lf 3473785) (lf 1107963581577871374) (lf 13745036271621)) (node (lf 95119232770189) (lf 9371648634557661675544) (lf 95119232770189) (lf 95119232770189)) (node (lf 1695823) (lf 8043618180232095678508) (lf 1695823) (lf 1695823)) (node (lf 131407411798191) (lf 137449758998566) (lf 131407411798191) (lf 131407411798191))) (node (node (lf 25840603750407) (lf 963859940924637212) (lf 9932521492) (lf 25840603750407)) (node (lf 11363464596172608782356) (lf 9150404799263056248856) (lf 11363464596172608782356) (lf 11363464596172608782356)) (node (lf 118211795902611) (lf 9150422830154240180278) (lf 118211795902611) (lf 118211795902611)) (node (lf 1153058410315055288) (lf 1108000967859552338) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 117108525703317) (lf 927840490224205876) (lf 1071972171041849426) (lf 117108525703317)) (node (lf 16845856939) (lf 9371765730346996776988) (lf 16845856939) (lf 16845856939)) (node (lf 14564368585) (lf 9371927887421373104206) (lf 14564368585) (lf 14564368585)) (node (lf 3293443) (lf 945830694041731080) (lf 3293443) (lf 3293443))) (node (node (lf 4228112399) (lf 8043465042451602014224) (lf 13288128562) (lf 4228112399)) (node (lf 9445588753034933305504) (lf 8855220874082240544808) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 14967038159) (lf 17248141326) (lf 14967038159) (lf 14967038159)) (node (lf 3309875) (lf 1125990076192342028) (lf 3309875) (lf 3309875)))) (node (node (node (lf 92919001391241) (lf 3441023) (lf 7453376396575170412558) (lf 92919001391241)) (node (lf 34637770743823) (lf 6346436649659320827928) (lf 34637770743823) (lf 34637770743823)) (node (lf 114912858267791) (lf 7896026214343152943150) (lf 114912858267791) (lf 114912858267791)) (node (lf 140753663295664) (lf 141303620124714) (lf 140753663295664) (lf 140753663295664))) (node (node (lf 927837191354310790) (lf 1080953531370700830) (lf 9224317874148572020756) (lf 927837191354310790)) (node (lf 3825655847) (lf 7822347312344609701912) (lf 3825655847) (lf 3825655847)) (node (lf 16443416787) (lf 8855401025763917086774) (lf 16443416787) (lf 16443416787)) (node (lf 9372081034555501134010) (lf 1157562559697469558) (lf 9372081034555501134010) (lf 9372081034555501134010))) (node (node (lf 5838725127) (lf 1144014371850010678) (lf 1107978974740693030) (lf 5838725127)) (node (lf 16980091067) (lf 9371927859933582409756) (lf 16980091067) (lf 16980091067)) (node (lf 14832853195) (lf 141300532297761) (lf 14832853195) (lf 14832853195)) (node (lf 3244303) (lf 945830694041829384) (lf 3244303) (lf 3244303))) (node (node (lf 1319057) (lf 7526983229984559317008) (lf 134156391399474) (lf 1319057)) (node (lf 127008023060679) (lf 8043600163634562908200) (lf 127008023060679) (lf 127008023060679)) (node (lf 2105565) (lf 909815645347594260) (lf 2105565) (lf 2105565)) (node (lf 3211591) (lf 909804095509250060) (lf 3211591) (lf 3211591)))) (node (node (node (lf 15944059559947) (lf 963859940119330832) (lf 16375726094) (lf 15944059559947)) (node (lf 1071961176731410574) (lf 7379472332187444281368) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 8781650092566125265038) (lf 7896134300734210031662) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 1135043461982863540) (lf 135248588226610) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 7674566190327676371080) (lf 1116985077504344104) (lf 137449960325158) (lf 7674566190327676371080)) (node (lf 3825655861) (lf 6420178592157042720796) (lf 3825655861) (lf 3825655861)) (node (lf 7986667603) (lf 8043681238323460374586) (lf 7986667603) (lf 7986667603)) (node (lf 2089087) (lf 738668413341253640) (lf 2089087) (lf 2089087))) (node (node (lf 972865490711117960) (lf 981896879892283468) (lf 1108000964973576230) (lf 972865490711117960)) (node (lf 8523341871) (lf 7600842271570151194654) (lf 8523341871) (lf 8523341871)) (node (lf 6241869853) (lf 1125988426656464904) (lf 6241869853) (lf 6241869853)) (node (lf 3408153) (lf 9224443968341068857352) (lf 3408153) (lf 3408153))) (node (node (lf 31338833174537) (lf 8855220860888101011472) (lf 9076870049835984470086) (lf 31338833174537)) (node (lf 14564270279) (lf 9371846801737359360040) (lf 14564270279) (lf 14564270279)) (node (lf 16040911047) (lf 111061680865313) (lf 16040911047) (lf 16040911047)) (node (lf 3195219) (lf 115458116829196) (lf 3195219) (lf 3195219)))))) (node (node (node (node (node (lf 155653) (lf 3391829) (lf 16375709708) (lf 155653)) (node (lf 828759099802157192) (lf 9150404794865009737744) (lf 9224317903835385970762) (lf 828759099802157192)) (node (lf 14564270217) (lf 7896134297435675148328) (lf 14564270217) (lf 14564270217)) (node (lf 925737) (lf 1343649) (lf 925737) (lf 925737))) (node (node (lf 15944059559941) (lf 734172511369134104) (lf 9224443971639603740686) (lf 15944059559941)) (node (lf 3288719377) (lf 6641611576436974796824) (lf 3288719377) (lf 3288719377)) (node (lf 7583965263) (lf 9371873826633658515502) (lf 7583965263) (lf 7583965263)) (node (lf 69827109511255) (lf 1157536168196784198) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 172051) (lf 819749701120606252) (lf 11409850410) (lf 172051)) (node (lf 3825639449) (lf 7895918118056491204636) (lf 3825639449) (lf 3825639449)) (node (lf 135804250415315) (lf 8855364999165921312826) (lf 135804250415315) (lf 135804250415315)) (node (lf 115457138711704186097745982) (lf 7453124191697502322696) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 12550660253) (lf 963883580894396494) (lf 134156391399462) (lf 12550660253)) (node (lf 17114325179) (lf 7600878300367170224158) (lf 17114325179) (lf 17114325179)) (node (lf 6241755165) (lf 90170759151628) (lf 6241755165) (lf 6241755165)) (node (lf 3473693) (lf 7305550241306580729868) (lf 3473693) (lf 3473693)))) (node (node (node (lf 122887) (lf 3457393) (lf 11007016974) (lf 122887)) (node (lf 837765199746654370) (lf 6198808653873847435288) (lf 16376512622) (lf 837765199746654370)) (node (lf 128657491869899) (lf 7527082324569524437036) (lf 128657491869899) (lf 128657491869899)) (node (lf 69826572574799) (lf 141300800765990) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 918828892453732493) (lf 1134996726496591896) (lf 945837291111497748) (lf 918828892453732493)) (node (lf 16174686377) (lf 8043591147639215128600) (lf 16174686377) (lf 16174686377)) (node (lf 14027399313) (lf 7896107282434980642868) (lf 14027399313) (lf 14027399313)) (node (lf 9372063017957162926262) (lf 1157555959674814538) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 29139004465157) (lf 954858789453594670) (lf 1071965573972082758) (lf 29139004465157)) (node (lf 1531963) (lf 8043555121041219354652) (lf 1531963) (lf 1531963)) (node (lf 5973401625) (lf 9372026963314640552008) (lf 5973401625) (lf 5973401625)) (node (lf 1056889) (lf 90169080692744) (lf 1056889) (lf 1056889))) (node (node (lf 10478164982626875768844) (lf 1144050655733727352) (lf 1098989371161919530) (lf 10478164982626875768844)) (node (lf 2105535) (lf 7379472340983537303592) (lf 2105535) (lf 2105535)) (node (lf 6376087583) (lf 90169483993102) (lf 6376087583) (lf 6376087583)) (node (lf 3326251) (lf 9224038646573628030988) (lf 3326251) (lf 3326251)))) (node (node (node (lf 22541666230281) (lf 3342715) (lf 8781415869095107444750) (lf 22541666230281)) (node (lf 846773498580123812) (lf 6715326495137909162008) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 43435743043599) (lf 7896134299634698403884) (lf 43435743043599) (lf 43435743043599)) (node (lf 9372026984762366017710) (lf 891806195512819754) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 81605370723245044522893318) (lf 756694358199435294) (lf 108861583835156) (lf 81605370723245044522893318)) (node (lf 134702591025301) (lf 7896044216647034552344) (lf 134702591025301) (lf 134702591025301)) (node (lf 1089990970819895442) (lf 8043681236124437119030) (lf 1089990970819895442) (lf 1089990970819895442)) (node (lf 68727731871803) (lf 17248927854) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 954862087250813074) (lf 1144013272338382900) (lf 1999012) (lf 954862087250813074)) (node (lf 4094124061) (lf 9297996768450533867548) (lf 4094124061) (lf 4094124061)) (node (lf 16711884953) (lf 9371927891819419615318) (lf 16711884953) (lf 16711884953)) (node (lf 3449251) (lf 1125974681820905480) (lf 3449251) (lf 3449251))) (node (node (lf 14966841503) (lf 6715317483540607893520) (lf 13556596786) (lf 14966841503)) (node (lf 1736908) (lf 7600869298665473605672) (lf 1736908) (lf 1736908)) (node (lf 17114587295) (lf 1157560353694859278) (lf 17114587295) (lf 17114587295)) (node (lf 3359035) (lf 134149814140940) (lf 3359035) (lf 3359035)))) (node (node (node (lf 900803498022609030) (lf 734172510832263184) (lf 9076689875064563744782) (lf 900803498022609030)) (node (lf 97318524510351) (lf 7379454317788934766616) (lf 97318524510351) (lf 97318524510351)) (node (lf 131406606491851) (lf 8855274920576303972398) (lf 131406606491851) (lf 131406606491851)) (node (lf 16577880275) (lf 141300532297778) (lf 16577880275) (lf 16577880275))) (node (node (lf 44531361882121) (lf 783718705078321192) (lf 1108019658684809236) (lf 44531361882121)) (node (lf 7986405427) (lf 7896161310237346398232) (lf 7986405427) (lf 7986405427)) (node (lf 134704738771093) (lf 9150566945342316298294) (lf 134704738771093) (lf 134704738771093)) (node (lf 2072701) (lf 6272523563778688778248) (lf 2072701) (lf 2072701))) (node (node (lf 10256777044238889271302) (lf 963872585778118714) (lf 16374972454) (lf 10256777044238889271302)) (node (lf 16980091053) (lf 6862945487022662680606) (lf 16980091053) (lf 16980091053)) (node (lf 14967070923) (lf 90170759118856) (lf 14967070923) (lf 14967070923)) (node (lf 3457297) (lf 108860778528776) (lf 3457297) (lf 3457297))) (node (node (lf 94569275629730) (lf 6862945479326081286160) (lf 111063962566726) (lf 94569275629730)) (node (lf 127007486173319) (lf 7527109343968265453608) (lf 127007486173319) (lf 127007486173319)) (node (lf 2105553) (lf 1071945231933227028) (lf 2105553) (lf 2105553)) (node (lf 3195211) (lf 1125976880844259340) (lf 3195211) (lf 3195211))))) (node (node (node (node (lf 1204359) (lf 3318163) (lf 1126034056657453068) (lf 1204359)) (node (lf 101166882300040) (lf 8043618164838932889616) (lf 9076870052035007725642) (lf 101166882300040)) (node (lf 50033081278475) (lf 9371873823335123632168) (lf 50033081278475) (lf 50033081278475)) (node (lf 8121098313) (lf 16375906465) (lf 8121098313) (lf 8121098313))) (node (node (lf 42334217707533) (lf 783715955561054232) (lf 90169885900820) (lf 42334217707533)) (node (lf 7583703085) (lf 7527055291976643887128) (lf 7583703085) (lf 7583703085)) (node (lf 5436448785) (lf 9371909855430677545006) (lf 5436448785) (lf 5436448785)) (node (lf 1684412239320891446) (lf 17248600134) (lf 1684412239320891446) (lf 1684412239320891446))) (node (node (lf 679955) (lf 954857689941966892) (lf 1125993376337838122) (lf 679955)) (node (lf 8120639513) (lf 6641584557038233780252) (lf 8120639513) (lf 8120639513)) (node (lf 135804116164807) (lf 9298122885732774887482) (lf 135804116164807) (lf 135804116164807)) (node (lf 140204578889919) (lf 738671711876186120) (lf 140204578889919) (lf 140204578889919))) (node (node (lf 14698373277) (lf 1144027565989544014) (lf 909820588183666730) (lf 14698373277)) (node (lf 12819226783) (lf 9150404802561591132190) (lf 12819226783) (lf 12819226783)) (node (lf 16980353243) (lf 88520081686540) (lf 16980353243) (lf 16980353243)) (node (lf 3408159) (lf 8781289767206029213708) (lf 3408159) (lf 3408159)))) (node (node (node (lf 581639) (lf 3252619) (lf 1125990076326559758) (lf 581639)) (node (lf 1417261) (lf 6715317487938654404632) (lf 1126035163148402806) (lf 1417261)) (node (lf 114912724082829) (lf 6863008545114027376684) (lf 114912724082829) (lf 114912724082829)) (node (lf 1648386740299874350) (lf 2105382) (lf 1648386740299874350) (lf 1648386740299874350))) (node (node (lf 25839664226311) (lf 774708756574732316) (lf 1107966880112754708) (lf 25839664226311)) (node (lf 11289668611578937106450) (lf 7379517368183718068248) (lf 11289668611578937106450) (lf 11289668611578937106450)) (node (lf 50033618231379) (lf 8043708256622689763380) (lf 50033618231379) (lf 50033618231379)) (node (lf 136905775554777) (lf 1126010968322555978) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 83418980732527781374738436) (lf 1116988376039227438) (lf 945866983428735050) (lf 83418980732527781374738436)) (node (lf 11585104751533025091634) (lf 7527055294175667142684) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 8120901705) (lf 8043735292514105196622) (lf 8120901705) (lf 8120901705)) (node (lf 2105593) (lf 11006967816) (lf 2105593) (lf 2105593))) (node (node (lf 10537312397) (lf 6346364587667236257808) (lf 16375955498) (lf 10537312397)) (node (lf 2105533) (lf 9371720700947792756776) (lf 2105533) (lf 2105533)) (node (lf 8523604047) (lf 1157518572252381198) (lf 8523604047) (lf 8523604047)) (node (lf 3506477) (lf 891802895568650252) (lf 3506477) (lf 3506477)))) (node (node (node (lf 79790579942186610048679940) (lf 3441021) (lf 909805195020877838) (lf 79790579942186610048679940)) (node (lf 846773498580074636) (lf 7822131139562495524888) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 61028197523471) (lf 9371909854331165917228) (lf 61028197523471) (lf 61028197523471)) (node (lf 9372022478413690945710) (lf 945849391041364010) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 96217938911367) (lf 837759151492251678) (lf 9224263830953043476500) (lf 96217938911367)) (node (lf 846777897163456660) (lf 7600959361861928157208) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 12544200349672429731860) (lf 9371864823832450269238) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 140204713140443) (lf 17249026170) (lf 140204713140443) (lf 140204713140443))) (node (node (lf 3691241497) (lf 927841589735833654) (lf 1108016361223667822) (lf 3691241497)) (node (lf 8389107765) (lf 9371846795140289593372) (lf 8389107765) (lf 8389107765)) (node (lf 67626072694859) (lf 9298239996915272777818) (lf 67626072694859) (lf 67626072694859)) (node (lf 3383707) (lf 7748398197666958622728) (lf 3383707) (lf 3383707))) (node (node (lf 270367) (lf 7895909104260166680592) (lf 14093533234) (lf 270367)) (node (lf 12027664488512367419398) (lf 9150395800859894513704) (lf 12027664488512367419398) (lf 12027664488512367419398)) (node (lf 1827037) (lf 88520618459156) (lf 1827037) (lf 1827037)) (node (lf 3375425) (lf 7453250294686092181516) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1006739467) (lf 783715955024183312) (lf 9076707889463073259534) (lf 1006739467)) (node (lf 131404458746027) (lf 7895963151853741735960) (lf 131404458746027) (lf 131404458746027)) (node (lf 122609439662223) (lf 7600959373956556062766) (lf 122609439662223) (lf 122609439662223)) (node (lf 136905641320629) (lf 141301337702450) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 79724190736521) (lf 900812295390167080) (lf 108862657576998) (lf 79724190736521)) (node (lf 12752191671) (lf 8855419023669752184856) (lf 12752191671) (lf 12752191671)) (node (lf 9003002018649834406036) (lf 9298239977124063477814) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 1711438235534327868) (lf 7748263089678137262088) (lf 1711438235534327868) (lf 1711438235534327868))) (node (node (lf 3825410069) (lf 927851485340483656) (lf 134153706717222) (lf 3825410069)) (node (lf 4228341807) (lf 7895963155152276619294) (lf 4228341807) (lf 4228341807)) (node (lf 16846119123) (lf 891801246032773128) (lf 16846119123) (lf 16846119123)) (node (lf 3277077) (lf 115457848393736) (lf 3277077) (lf 3277077))) (node (node (lf 10846928735012546469894) (lf 7600833256674315042832) (lf 9076743949046417866822) (lf 10846928735012546469894)) (node (lf 1035941177416278150) (lf 8043618178033072422952) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 1990887) (lf 1125988427461771284) (lf 1990887) (lf 1990887)) (node (lf 3342667) (lf 8781541968785162420236) (lf 3342667) (lf 3342667))))) (node (node (node (node (lf 872488965) (lf 3490145) (lf 81373390077966) (lf 872488965)) (node (lf 32438613270539) (lf 7600977371862391160848) (lf 16376283218) (lf 32438613270539)) (node (lf 1486237360290619402) (lf 9150548923247225389096) (lf 1486237360290619402) (lf 1486237360290619402)) (node (lf 16846282987) (lf 93469293232166) (lf 16846282987) (lf 16846282987))) (node (node (lf 95118293082253) (lf 900809545872900120) (lf 909817294615035924) (lf 95118293082253)) (node (lf 11879702701) (lf 8043564126041450856472) (lf 11879702701) (lf 11879702701)) (node (lf 14027448525) (lf 9372062977818008420398) (lf 14027448525) (lf 14027448525)) (node (lf 140204444672183) (lf 1107994370789785670) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 1728659) (lf 1135001675037114412) (lf 1343538) (lf 1728659)) (node (lf 16711622839) (lf 7895963154052764991516) (lf 16711622839) (lf 16711622839)) (node (lf 1108007568621101266) (lf 9372062984415078187066) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 140204310388959) (lf 7748299118475156291592) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 14698373267) (lf 1117010366271782998) (lf 134151827505194) (lf 14698373267)) (node (lf 1056831) (lf 7600977379558972555294) (lf 1056831) (lf 1056831)) (node (lf 14832803997) (lf 1157540562351046668) (lf 14832803997) (lf 14832803997)) (node (lf 3227943) (lf 666609713215078412) (lf 3227943) (lf 3227943)))) (node (node (node (lf 13355835527) (lf 3408249) (lf 909805195020779534) (lf 13355835527)) (node (lf 1351112876781576204) (lf 7600761203478323494936) (lf 1351112876781576204) (lf 1351112876781576204)) (node (lf 14027432077) (lf 7600896322462261133356) (lf 14027432077) (lf 14027432077)) (node (lf 140203907735727) (lf 17248976934) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 25840603750411) (lf 918823944650850332) (lf 1098971777499217940) (lf 25840603750411)) (node (lf 1378133375436873746) (lf 7896026202248525037592) (lf 1378133375436873746) (lf 1378133375436873746)) (node (lf 1522266157712302098) (lf 7896044233139708969014) (lf 1522266157712302098) (lf 1522266157712302098)) (node (lf 1153058410315284696) (lf 1071972170840522834) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 117108525670547) (lf 837768497676632116) (lf 1107996570014367818) (lf 117108525670547)) (node (lf 12819325099) (lf 7379517370382741323804) (lf 12819325099) (lf 12819325099)) (node (lf 14564384969) (lf 9298122896727891165262) (lf 14564384969) (lf 14564384969)) (node (lf 3219847) (lf 1125990075923906568) (lf 3219847) (lf 3219847))) (node (node (lf 14832345229) (lf 7526956208386795044880) (lf 1108019660161204266) (lf 14832345229)) (node (lf 1450145) (lf 7600842277067709333544) (lf 1450145) (lf 1450145)) (node (lf 14967070927) (lf 909815644944941070) (lf 14967070927) (lf 14967070927)) (node (lf 3195187) (lf 1071946880663797772) (lf 3195187) (lf 3195187)))) (node (node (node (lf 92919001325703) (lf 3359103) (lf 134149948456974) (lf 92919001325703)) (node (lf 61026184060967) (lf 9150296712871999160344) (lf 61026184060967) (lf 61026184060967)) (node (lf 131405666967755) (lf 9371756733043346669614) (lf 131405666967755) (lf 131405666967755)) (node (lf 140753663541456) (lf 17248370730) (lf 140753663541456) (lf 140753663541456))) (node (node (lf 927828394321764486) (lf 954852741804097566) (lf 8781596016378737475604) (lf 927828394321764486)) (node (lf 1098981675319459988) (lf 9150485864056349065240) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 14832804051) (lf 9371873831031705026614) (lf 14832804051) (lf 14832804051)) (node (lf 138005018534075) (lf 1157562559160598638) (lf 138005018534075) (lf 138005018534075))) (node (node (lf 3691241491) (lf 1080963977066709046) (lf 1126035157779693686) (lf 3691241491)) (node (lf 12685107381) (lf 8043708243428550230044) (lf 12685107381) (lf 12685107381)) (node (lf 138003542139091) (lf 88520082333708) (lf 138003542139091) (lf 138003542139091)) (node (lf 3326217) (lf 9076563770976462258184) (lf 3326217) (lf 3326217))) (node (node (lf 1319071) (lf 6420178585559972954128) (lf 1998898) (lf 1319071)) (node (lf 118211393167559) (lf 7600878305864728363048) (lf 118211393167559) (lf 118211393167559)) (node (lf 1826977) (lf 88520618557460) (lf 1826977) (lf 1826977)) (node (lf 3506497) (lf 9076563773175485513740) (lf 3506497) (lf 3506497)))) (node (node (node (lf 5033287691) (lf 900809545336029200) (lf 9076743918260092289038) (lf 5033287691)) (node (lf 1071961176731410602) (lf 9297915701458217795608) (lf 1071961176731410602) (lf 1071961176731410602)) (node (lf 8191291231262545068174) (lf 9150485876150976970798) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 136905641074869) (lf 141303216980018) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 114908697059465) (lf 963862690173468712) (lf 130852890460198) (lf 114908697059465)) (node (lf 135252682408119) (lf 9372062965723380514840) (lf 135252682408119) (lf 135252682408119)) (node (lf 6376054867) (lf 9372080996614564446262) (lf 6376054867) (lf 6376054867)) (node (lf 9445872513900345000124) (lf 9076428662987640897544) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 119307280490633) (lf 1135017068199903304) (lf 14093533222) (lf 119307280490633)) (node (lf 4228309023) (lf 7600833264370896437278) (lf 4228309023) (lf 4228309023)) (node (lf 6241869909) (lf 17248092168) (lf 6241869909) (lf 6241869909)) (node (lf 3277079) (lf 135249057988616) (lf 3277079) (lf 3277079))) (node (node (lf 1324087980348203014) (lf 7527055287578597376016) (lf 135253218738246) (lf 1324087980348203014)) (node (lf 4899528713) (lf 7896107275837910876200) (lf 4899528713) (lf 4899528713)) (node (lf 1990819) (lf 11007172658) (lf 1990819) (lf 1990819)) (node (lf 3359055) (lf 111060070252556) (lf 3359055) (lf 3359055))))) (node (node (node (node (lf 1006706695) (lf 3285391) (lf 90169483345934) (lf 1006706695)) (node (lf 1342104577746755594) (lf 8043708236831480463376) (lf 9076870056433054236754) (lf 1342104577746755594)) (node (lf 1053962173398221003) (lf 6862972516317008347180) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 16846250155) (lf 17247387686) (lf 16846250155) (lf 16846250155))) (node (node (lf 94568470151309) (lf 963859940656201752) (lf 134151425654804) (lf 94568470151309)) (node (lf 11879686313) (lf 6715425574329711493144) (lf 11879686313) (lf 11879686313)) (node (lf 14027432137) (lf 7600896326860307644468) (lf 14027432137) (lf 14027432137)) (node (lf 9372063017957968363734) (lf 945866981079924810) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 46731190542357) (lf 837765199141748782) (lf 137449960325170) (lf 46731190542357)) (node (lf 12416524441) (lf 6862963500321660567580) (lf 12416524441) (lf 12416524441)) (node (lf 1777753) (lf 8855401035659521736776) (lf 1777753) (lf 1777753)) (node (lf 9445881518900173848766) (lf 9076464691784659927048) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 119859250954386) (lf 1117024659922944112) (lf 108863060230186) (lf 119859250954386)) (node (lf 1564861) (lf 8043744273325080887326) (lf 1564861) (lf 1564861)) (node (lf 1826911) (lf 1107974028415385612) (lf 1826911) (lf 1826911)) (node (lf 3195179) (lf 81373255860236) (lf 3195179) (lf 3195179)))) (node (node (node (lf 22541129293829) (lf 3187075) (lf 765690005334343694) (lf 22541129293829)) (node (lf 103915460059277) (lf 6198817661073102192664) (lf 103915460059277) (lf 103915460059277)) (node (lf 61028331806791) (lf 7822320301741961707564) (lf 61028331806791) (lf 61028331806791)) (node (lf 140203773452495) (lf 141304022384678) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 43432789794823) (lf 1080953531236483100) (lf 1071938082557018132) (lf 43432789794823)) (node (lf 11363464596172608782356) (lf 9297978751853001097240) (lf 11363464596172608782356) (lf 11363464596172608782356)) (node (lf 120410819158163) (lf 9297996782744185028662) (lf 120410819158163) (lf 120410819158163)) (node (lf 1153058410180837560) (lf 1157560358258262098) (lf 1153058410180837560) (lf 1153058410180837560))) (node (node (lf 117110136316053) (lf 954862087988478004) (lf 134154512793682) (lf 117110136316053)) (node (lf 1126004373065261226) (lf 7379535384781250838556) (lf 1126004373065261226) (lf 1126004373065261226)) (node (lf 16711885013) (lf 9150666037728258162766) (lf 16711885013) (lf 16711885013)) (node (lf 3318163) (lf 9127116808) (lf 3318163) (lf 3318163))) (node (node (lf 6375596047) (lf 8855121781696298680336) (lf 1071965570347876402) (lf 6375596047)) (node (lf 14295867593) (lf 9150368779262130241576) (lf 14295867593) (lf 14295867593)) (node (lf 17114587351) (lf 1071934784021995534) (lf 17114587351) (lf 17114587351)) (node (lf 3326259) (lf 76969169698828) (lf 3326259) (lf 3326259)))) (node (node (node (lf 110511187435657) (lf 3473791) (lf 7748524301755060109326) (lf 110511187435657)) (node (lf 61026049810447) (lf 6420223625954293252120) (lf 61026049810447) (lf 61026049810447)) (node (lf 131405666967695) (lf 9150404811357684154414) (lf 131405666967695) (lf 131405666967695)) (node (lf 16577896691) (lf 1107978977626996778) (lf 16577896691) (lf 16577896691))) (node (node (lf 1187857) (lf 1116982328389730334) (lf 130851816718356) (lf 1187857)) (node (lf 34638307680295) (lf 7896134288639582126104) (lf 34638307680295) (lf 34638307680295)) (node (lf 14295916693) (lf 9150548930943806783542) (lf 14295916693) (lf 14295916693)) (node (lf 9372081034555501002938) (lf 5239505895649074839560) (lf 9372081034555501002938) (lf 9372081034555501002938))) (node (node (lf 5838921759) (lf 900822190994817082) (lf 111055640870950) (lf 5838921759)) (node (lf 12685058221) (lf 6346436652957855711262) (lf 12685058221) (lf 12685058221)) (node (lf 122610245066955) (lf 725156514947497992) (lf 122610245066955) (lf 122610245066955)) (node (lf 3293455) (lf 9127215112) (lf 3293455) (lf 3293455))) (node (node (lf 1351843) (lf 7600770206279531741200) (lf 1108016358136594482) (lf 1351843)) (node (lf 118210990497927) (lf 8855256902879259574312) (lf 118210990497927) (lf 118210990497927)) (node (lf 1810593) (lf 1157536164841340948) (lf 1810593) (lf 1810593)) (node (lf 3227975) (lf 945832893065084940) (lf 3227975) (lf 3227975)))) (node (node (node (lf 24740152582155) (lf 981874338628845584) (lf 135249460641806) (lf 24740152582155)) (node (lf 1071961176664260750) (lf 7527046284777389129752) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 8781650092016033906830) (lf 8043708253324154880046) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1117027414004367540) (lf 141303753916466) (lf 1117027414004367540) (lf 1117027414004367540))) (node (node (lf 7674638256168252850316) (lf 1134999476013858856) (lf 93469494624298) (lf 7674638256168252850316)) (node (lf 3825655849) (lf 6715326497336932417564) (lf 3825655849) (lf 3825655849)) (node (lf 6376054855) (lf 9150485882748046737466) (lf 6376054855) (lf 6376054855)) (node (lf 69827243729007) (lf 639585916427550728) (lf 69827243729007) (lf 69827243729007))) (node (node (lf 972878685320454292) (lf 1080976071694614604) (lf 15972810790) (lf 972878685320454292)) (node (lf 8523341855) (lf 7895990176750040891422) (lf 8523341855) (lf 8523341855)) (node (lf 6241820749) (lf 725157614727577612) (lf 6241820749) (lf 6241820749)) (node (lf 3424537) (lf 5460875833932270125068) (lf 3424537) (lf 3424537))) (node (node (lf 2751782921) (lf 8043591143241168617488) (lf 1108019662040252486) (lf 2751782921)) (node (lf 13490512009) (lf 8043699242826365239336) (lf 13490512009) (lf 13490512009)) (node (lf 16577781959) (lf 111061681578058) (lf 16577781959) (lf 16577781959)) (node (lf 3227987) (lf 8781596011980690964492) (lf 3227987) (lf 3227987)))))) (node (node (node (node (node (lf 90119) (lf 3424597) (lf 135249326424076) (lf 90119)) (node (lf 101166882300068) (lf 9371765723749927010320) (lf 130855440597066) (lf 101166882300068)) (node (lf 972891882211819656) (lf 8043708250025619996712) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 991305) (lf 2105508) (lf 991305) (lf 991305))) (node (node (lf 42332338626565) (lf 734173610880778264) (lf 1108019658282156046) (lf 42332338626565)) (node (lf 7583703087) (lf 6715398552731947221016) (lf 7583703087) (lf 7583703087)) (node (lf 5436465169) (lf 9371900848231422787630) (lf 5436465169) (lf 5436465169)) (node (lf 69827109511223) (lf 945864784204152902) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 3422724115) (lf 900814494413422636) (lf 1071950180809293866) (lf 3422724115)) (node (lf 8120639541) (lf 8043492070646436053020) (lf 8120639541) (lf 8120639541)) (node (lf 135804250415303) (lf 9371873833230728282170) (lf 135804250415303) (lf 135804250415303)) (node (lf 115457138711701987074490430) (lf 78074452492296) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 14698143901) (lf 1080977171206242382) (lf 1108016358136594470) (lf 14698143901)) (node (lf 12819292335) (lf 7896026205547059920926) (lf 12819292335) (lf 12819292335)) (node (lf 8389369885) (lf 141298251169804) (lf 8389369885) (lf 8389369885)) (node (lf 3490077) (lf 7453124193896525578252) (lf 3490077) (lf 3490077)))) (node (node (node (lf 2617368583) (lf 3482023) (lf 1071946880798015502) (lf 2617368583)) (node (lf 1053937981860438178) (lf 6346382606463792283672) (lf 135255903092846) (lf 1053937981860438178)) (node (lf 1679437) (lf 7600869300864496861228) (lf 1679437) (lf 1679437)) (node (lf 69826572574767) (lf 115459526115366) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 1171471) (lf 1144003925751349272) (lf 9932423188) (lf 1171471)) (node (lf 16174686353) (lf 9150395792063801491480) (lf 16174686353) (lf 16174686353)) (node (lf 16174948497) (lf 8043681235024925491252) (lf 16174948497) (lf 16174948497)) (node (lf 9372058511608756486326) (lf 134153975898186) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 46732801187861) (lf 963865988708352046) (lf 134153707487302) (lf 46732801187861)) (node (lf 34638576115755) (lf 9297933718055750565916) (lf 34638576115755) (lf 34638576115755)) (node (lf 5973385289) (lf 9372062992111659581512) (lf 5973385289) (lf 5973385289)) (node (lf 1056881) (lf 891802895300214792) (lf 1056881) (lf 1056881))) (node (node (lf 10478164998020239958036) (lf 5756068777307456864272) (lf 9076707904856236048426) (lf 10478164998020239958036)) (node (lf 1548473) (lf 7527046293573482151976) (lf 1548473) (lf 1548473)) (node (lf 6376054863) (lf 88520215805966) (lf 6376054863) (lf 6376054863)) (node (lf 3391789) (lf 90169349029900) (lf 3391789) (lf 3391789)))) (node (node (node (lf 40133852274697) (lf 3375485) (lf 9076563774274997141518) (lf 40133852274697)) (node (lf 792728653582860428) (lf 6862900447727854010392) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 61028197556239) (lf 8043708252224643252268) (lf 61028197556239) (lf 61028197556239)) (node (lf 8855513644349823500462) (lf 1157533967294447658) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 96217938927759) (lf 783715955963707422) (lf 8781541973183208931348) (lf 96217938927759)) (node (lf 103915996881045) (lf 9150422813661565763608) (lf 103915996881045) (lf 103915996881045)) (node (lf 1089990970954113170) (lf 8855337975369133785142) (lf 1089990970954113170) (lf 1089990970954113170)) (node (lf 69827243499579) (lf 1999009) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 954862087519248530) (lf 837769597188259894) (lf 16510124150) (lf 954862087519248530)) (node (lf 8389107771) (lf 7527172387765978988572) (lf 8389107771) (lf 8389107771)) (node (lf 9150562459341049888920) (lf 9150666042126304673878) (lf 9150562459341049888920) (lf 9150562459341049888920)) (node (lf 3482023) (lf 765686706799460360) (lf 3482023) (lf 3482023))) (node (node (lf 122608365592719) (lf 6862891436130552741904) (lf 1071967769371164722) (lf 122608365592719)) (node (lf 1630279) (lf 7822230227550390878248) (lf 1630279) (lf 1630279)) (node (lf 9371950412022486253726) (lf 1125988427059118094) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 3391803) (lf 1107962482066243596) (lf 3391803) (lf 3391803)))) (node (node (node (lf 900812294115631238) (lf 734173610343907344) (lf 111060204470286) (lf 900812294115631238)) (node (lf 131403519221931) (lf 7527028270378879615000) (lf 131403519221931) (lf 131403519221931)) (node (lf 122609439694991) (lf 9150422825756193669166) (lf 122609439694991) (lf 122609439694991)) (node (lf 16846315731) (lf 111061479538738) (lf 16846315731) (lf 16846315731))) (node (node (lf 82209907429036952849072140) (lf 810740302842593320) (lf 1126034057194323988) (lf 82209907429036952849072140)) (node (lf 7986470967) (lf 8043744270026546003992) (lf 7986470967) (lf 7986470967)) (node (lf 16443482325) (lf 9298140897932261146678) (lf 16443482325) (lf 16443482325)) (node (lf 1711438235534573628) (lf 630578717978099720) (lf 1711438235534573628) (lf 1711438235534573628))) (node (node (lf 10256777044239291924486) (lf 1080966176089964602) (lf 135247849472038) (lf 10256777044239291924486)) (node (lf 16980091037) (lf 7379454321087469649950) (lf 16980091037) (lf 16980091037)) (node (lf 16846151899) (lf 88519813152776) (lf 16846151899) (lf 16846151899)) (node (lf 3490065) (lf 9076689871766028861448) (lf 3490065) (lf 3490065))) (node (node (lf 98967322140834) (lf 8043537100045640073232) (lf 9076707920249398837318) (lf 98967322140834)) (node (lf 127008023044231) (lf 7600896320263237877800) (lf 127008023044231) (lf 127008023044231)) (node (lf 1712289) (lf 141303619944468) (lf 1712289) (lf 1712289)) (node (lf 3244363) (lf 7453376395475658784780) (lf 3244363) (lf 3244363))))) (node (node (node (node (lf 1335431) (lf 3375457) (lf 738671712278839310) (lf 1335431)) (node (lf 828759099802157192) (lf 7527172381168909221904) (lf 1108019662308687946) (lf 828759099802157192)) (node (lf 1486237360290627659) (lf 7896161319033439420456) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 8121098281) (lf 16375906433) (lf 8121098281) (lf 8121098281))) (node (node (lf 42333143932933) (lf 810737553325326360) (lf 765702106538917908) (lf 42333143932933)) (node (lf 3288670225) (lf 7600842268271616311320) (lf 3288670225) (lf 3288670225)) (node (lf 7583965257) (lf 9298140893534214635566) (lf 7583965257) (lf 7583965257)) (node (lf 1684415537855774774) (lf 1071965573770756166) (lf 1684415537855774774) (lf 1684415537855774774))) (node (node (lf 5570453523) (lf 963864889196724268) (lf 108862657577010) (lf 5570453523)) (node (lf 12416639157) (lf 6715371533333206204444) (lf 12416639157) (lf 12416639157)) (node (lf 135804653068487) (lf 9371909862027747311674) (lf 135804653068487) (lf 135804653068487)) (node (lf 140204578824415) (lf 666607514191822856) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 12550660243) (lf 963886879429279828) (lf 945849385739501610) (lf 12550660243)) (node (lf 17114325167) (lf 9371765731446508404766) (lf 17114325167) (lf 17114325167)) (node (lf 14832853149) (lf 891801246301208588) (lf 14832853149) (lf 14832853149)) (node (lf 3473695) (lf 9076437672385918910476) (lf 3473695) (lf 3473695)))) (node (node (node (lf 4765048839) (lf 3277175) (lf 765690004797440014) (lf 4765048839)) (node (lf 33538124898317) (lf 6862891440528599253016) (lf 33538124898317) (lf 33538124898317)) (node (lf 14832738507) (lf 7600878308063751618604) (lf 14832738507) (lf 14832738507)) (node (lf 140203907735787) (lf 130849265991713) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 25840603766799) (lf 810737553593761820) (lf 1125981278890672148) (lf 25840603766799)) (node (lf 1378133375436881971) (lf 7527091320773662916632) (lf 1378133375436881971) (lf 1378133375436881971)) (node (lf 1522266157846528083) (lf 9371873829932193398836) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 136905775554745) (lf 1157562556744679498) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 83418980840614172431630340) (lf 1135002774548742190) (lf 13557334090) (lf 83418980840614172431630340)) (node (lf 11585104751533025091626) (lf 7600842270470639566876) (lf 11585104751533025091626) (lf 11585104751533025091626)) (node (lf 5973286937) (lf 9371900865823608832078) (lf 5973286937) (lf 5973286937)) (node (lf 2105585) (lf 1071946880395362312) (lf 2105585) (lf 2105585))) (node (node (lf 12684861589) (lf 6420151563962208682000) (lf 135251339690026) (lf 12684861589)) (node (lf 1515697) (lf 6641611585233067819048) (lf 1515697) (lf 1515697)) (node (lf 6375989279) (lf 88520215904270) (lf 6375989279) (lf 6375989279)) (node (lf 3506479) (lf 909817294078165004) (lf 3506479) (lf 3506479)))) (node (node (node (lf 79791760605869319544422404) (lf 3473789) (lf 945833992576712718) (lf 79791760605869319544422404)) (node (lf 1433647) (lf 7895918115857467949080) (lf 1433647) (lf 1433647)) (node (lf 100949364644900102929465358) (lf 9371927868729675431980) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1974385) (lf 1157540564364312618) (lf 1974385) (lf 1974385))) (node (node (lf 113810124955783) (lf 900809546275553310) (lf 111060607123476) (lf 113810124955783)) (node (lf 1098981675520925860) (lf 7822320290746845429784) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 1531274456747122708) (lf 7896134305132256542774) (lf 1531274456747122708) (lf 1531274456747122708)) (node (lf 140204713140411) (lf 141303620681838) (lf 140204713140411) (lf 140204713140411))) (node (node (lf 5838725145) (lf 954863187500105782) (lf 1126030759733182574) (lf 5838725145)) (node (lf 4094009373) (lf 7822338307344378200092) (lf 4094009373) (lf 4094009373)) (node (lf 12765696389844770185298) (lf 9298276037806919712880) (lf 12765696389844770185298) (lf 12765696389844770185298)) (node (lf 3178761) (lf 93467615510536) (lf 3178761) (lf 3178761))) (node (node (lf 270365) (lf 9371648630159615164432) (lf 1071972167417741362) (lf 270365)) (node (lf 1468216364308684806) (lf 9371756729744811786280) (lf 1468216364308684806) (lf 1468216364308684806)) (node (lf 1827033) (lf 141297176592404) (lf 1827033) (lf 1827033)) (node (lf 3408193) (lf 7748398199865981878284) (lf 3408193) (lf 3408193)))) (node (node (node (lf 2885787659) (lf 810737552788455440) (lf 115458251046926) (lf 2885787659)) (node (lf 131403384971407) (lf 8043537104443686584344) (lf 131403384971407) (lf 131403384971407)) (node (lf 131405532684431) (lf 7822320302841473335342) (lf 131405532684431) (lf 131405532684431)) (node (lf 134706483601589) (lf 1318962) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 97316511015053) (lf 918826693899681832) (lf 111061680865318) (lf 97316511015053)) (node (lf 135252682408119) (lf 9150566928849641881624) (lf 135252682408119) (lf 135252682408119)) (node (lf 1761367) (lf 9372026953419035902006) (lf 1761367) (lf 1761367)) (node (lf 139105067245789) (lf 76974940848136) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 5972893717) (lf 963880282359513160) (lf 1107994367903711270) (lf 5972893717)) (node (lf 4228341791) (lf 8043537107742221467678) (lf 4228341791) (lf 4228341791)) (node (lf 16846119115) (lf 909815644542287880) (lf 16846119115) (lf 16846119115)) (node (lf 3293461) (lf 9076743914961557405704) (lf 3293461) (lf 3293461))) (node (node (lf 1324087980348211239) (lf 7895981161854204739600) (lf 9224317901636362715206) (lf 1324087980348211239)) (node (lf 1035945575462789254) (lf 9371783751342576058408) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 1892515) (lf 1125981279361122324) (lf 1892515) (lf 1892515)) (node (lf 3391821) (lf 9076689873965052117004) (lf 3391821) (lf 3391821))))) (node (node (node (node (lf 1409359877) (lf 3514795) (lf 9224038647673139658766) (lf 1409359877)) (node (lf 10994520702001000833034) (lf 7896125277042280857616) (lf 135254024044626) (lf 10994520702001000833034)) (node (lf 120410416455883) (lf 9371927866530652176424) (lf 120410416455883) (lf 120410416455883)) (node (lf 16040943819) (lf 141298653020198) (lf 16040943819) (lf 16040943819))) (node (node (lf 112710479126669) (lf 918823944382414872) (lf 945846091634065428) (lf 112710479126669)) (node (lf 11879702697) (lf 9150368770466037219352) (lf 11879702697) (lf 11879702697)) (node (lf 14027448521) (lf 7896026217641687826484) (lf 14027448521) (lf 14027448521)) (node (lf 136905775308983) (lf 1157560357452955718) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 1220629) (lf 1144008874291871788) (lf 130852890460210) (lf 1220629)) (node (lf 12416622761) (lf 8043537106642709839900) (lf 12416622761) (lf 12416622761)) (node (lf 1108004270019068102) (lf 8855365006862502707272) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 9445881521099734106334) (lf 81372987424776) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 102265185861778) (lf 1135024764781297750) (lf 1107978974740758570) (lf 102265185861778)) (node (lf 499769) (lf 7896134291938117009438) (lf 499769) (lf 499769)) (node (lf 16980353229) (lf 10805673996) (lf 16980353229) (lf 16980353229)) (node (lf 3260711) (lf 6272559594774731063308) (lf 3260711) (lf 3260711)))) (node (node (node (lf 108861181722759) (lf 3424633) (lf 9529769998) (lf 108861181722759)) (node (lf 97318390292645) (lf 7895909108658213191704) (lf 97318390292645) (lf 97318390292645)) (node (lf 14832738445) (lf 7822257251347178405932) (lf 14832738445) (lf 14832738445)) (node (lf 132507191861423) (lf 135250735710246) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 43432789794827) (lf 927831143905607708) (lf 909808493555761172) (lf 43432789794827)) (node (lf 1482805) (lf 8043600154838469885976) (lf 1482805) (lf 1482805)) (node (lf 1522266157846519826) (lf 8043618185729653817398) (lf 1522266157846519826) (lf 1522266157846519826)) (node (lf 1153058410315284664) (lf 1157555960211685458) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 117110136283283) (lf 900818892459933748) (lf 1126010968523882570) (lf 117110136283283)) (node (lf 138001528610987) (lf 7896026204447548293148) (lf 138001528610987) (lf 138001528610987)) (node (lf 16711885015) (lf 9371909873022863589454) (lf 16711885015) (lf 16711885015)) (node (lf 3227907) (lf 765686706262556680) (lf 3227907) (lf 3227907))) (node (node (lf 8117414157133615890572) (lf 7600743184681767469072) (lf 909835981346619442) (lf 8117414157133615890572)) (node (lf 2105521) (lf 7895990182247599030312) (lf 2105521) (lf 2105521)) (node (lf 17114587355) (lf 945844441963970574) (lf 17114587355) (lf 17114587355)) (node (lf 3227955) (lf 134151425589260) (lf 3227955) (lf 3227955)))) (node (node (node (lf 110511187370119) (lf 3383707) (lf 1107963581577969678) (lf 110511187370119)) (node (lf 25841409253391) (lf 9297870665461944008728) (lf 25841409253391) (lf 25841409253391)) (node (lf 114912858300559) (lf 6863008546213539004462) (lf 114912858300559) (lf 114912858300559)) (node (lf 1153054011731607728) (lf 1071950180607967274) (lf 1153054011731607728) (lf 1153054011731607728))) (node (node (lf 927837190414786694) (lf 963859941058854942) (lf 1098993767732101140) (lf 927837190414786694)) (node (lf 1499191) (lf 9298059816646293913624) (lf 1499191) (lf 1499191)) (node (lf 134705007206611) (lf 7896161326730020814902) (lf 134705007206611) (lf 134705007206611)) (node (lf 138004481663163) (lf 141303754948726) (lf 138004481663163) (lf 138004481663163))) (node (node (lf 5838725139) (lf 1116992774085738550) (lf 891806189405683750) (lf 5838725139)) (node (lf 12685107373) (lf 9371873816738053865500) (lf 12685107373) (lf 12685107373)) (node (lf 14832853203) (lf 88520216551438) (lf 14832853203) (lf 14832853203)) (node (lf 3244301) (lf 9224137723566407106568) (lf 3244301) (lf 3244301))) (node (node (lf 1319069) (lf 6715326490739862650896) (lf 16509747250) (lf 1319069)) (node (lf 127007486189767) (lf 7822239234749645635624) (lf 127007486189767) (lf 127007486189767)) (node (lf 1810649) (lf 891801246838079508) (lf 1810649) (lf 1810649)) (node (lf 3522881) (lf 9224137725765430362124) (lf 3522881) (lf 3522881)))) (node (node (node (lf 5033517067) (lf 918823943845543952) (lf 9224317870850037137422) (lf 5033517067)) (node (lf 1071953480082866318) (lf 9371702677753190219800) (lf 1071953480082866318) (lf 1071953480082866318)) (node (lf 8781587041621250719886) (lf 9371864819434403758126) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 139104664330421) (lf 17248976946) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 114910844559503) (lf 981877088682983464) (lf 16375906342) (lf 114910844559503)) (node (lf 16510337207) (lf 6198817663272125448220) (lf 16510337207) (lf 16510337207)) (node (lf 65426781003847) (lf 7822320309438543102010) (lf 65426781003847) (lf 65426781003847)) (node (lf 1153060609606779068) (lf 9224002615577585745928) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 119309428007061) (lf 927853684363739212) (lf 1071972167417741350) (lf 119309428007061)) (node (lf 8523341879) (lf 6715398556030482104350) (lf 8523341879) (lf 8523341879)) (node (lf 6241869901) (lf 1071945231127920648) (lf 6241869901) (lf 6241869901)) (node (lf 3293463) (lf 137448081276936) (lf 3293463) (lf 3293463))) (node (node (lf 1384489) (lf 7600842263873569800208) (lf 137452242026566) (lf 1384489)) (node (lf 5436416009) (lf 9150485872852442087464) (lf 5436416009) (lf 5436416009)) (node (lf 133056612319394) (lf 11006910514) (lf 133056612319394) (lf 133056612319394)) (node (lf 3408207) (lf 9076707888363561631756) (lf 3408207) (lf 3408207))))) (node (node (node (node (lf 73735) (lf 3309935) (lf 891802895702867982) (lf 73735)) (node (lf 1342104577880973322) (lf 8855364976076177129488) (lf 9224444009022999085138) (lf 1342104577880973322)) (node (lf 119860593524939) (lf 7527055302971760164908) (lf 119860593524939) (lf 119860593524939)) (node (lf 15772246187) (lf 108862456250406) (lf 15772246187) (lf 15772246187))) (node (node (lf 112160656195725) (lf 981874339165716504) (lf 1107975678219698196) (lf 112160656195725)) (node (lf 11879686289) (lf 7379508360984463310872) (lf 11879686289) (lf 11879686289)) (node (lf 16174948557) (lf 8043618184630142189620) (lf 16174948557) (lf 16174948557)) (node (lf 9372063017957968363702) (lf 13557309514) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 29138736029701) (lf 900815593925050414) (lf 909835987386449990) (lf 29138736029701)) (node (lf 16711622825) (lf 7379472334386467536924) (lf 16711622825) (lf 16711622825)) (node (lf 5973401685) (lf 9150548940839411433544) (lf 5973401685) (lf 5973401685)) (node (lf 2105473) (lf 9224038644374604775432) (lf 2105473) (lf 2105473))) (node (node (lf 119859250970770) (lf 1135039058432458864) (lf 7748542331546732412970) (lf 119859250970770)) (node (lf 1564857) (lf 8855401012569777553438) (lf 1564857) (lf 1564857)) (node (lf 6376087639) (lf 1125988426924900364) (lf 6376087639) (lf 6376087639)) (node (lf 3244331) (lf 8781316788803793485836) (lf 3244331) (lf 3244331)))) (node (node (node (lf 40133315338245) (lf 3219847) (lf 7453250295785603809294) (lf 40133315338245)) (node (lf 97318390243469) (lf 6346391613663047041048) (lf 97318390243469) (lf 97318390243469)) (node (lf 44535523106831) (lf 7600977387255553949740) (lf 44535523106831) (lf 44535523106831)) (node (lf 131407143362735) (lf 93469293297706) (lf 131407143362735) (lf 131407143362735))) (node (node (lf 43433863667727) (lf 1116982328255512604) (lf 134150351110164) (lf 43433863667727)) (node (lf 1387141674337476628) (lf 9371765728147973521432) (lf 1387141674337476628) (lf 1387141674337476628)) (node (lf 1089990970954121427) (lf 9371783759039157452854) (lf 1089990970954121427) (lf 1089990970954121427)) (node (lf 2056315) (lf 1126015366369067090) (lf 2056315) (lf 2056315))) (node (node (lf 117110136348821) (lf 963869287243235380) (lf 1108000968060878930) (lf 117110136348821)) (node (lf 1548349) (lf 7527109337371195686940) (lf 1548349) (lf 1548349)) (node (lf 14564368537) (lf 9372062995410194464846) (lf 14564368537) (lf 14564368537)) (node (lf 3326211) (lf 1071931485487153160) (lf 3326211) (lf 3326211))) (node (node (lf 10551960982613844549646) (lf 9371630615761105649680) (lf 134153706717234) (lf 10551960982613844549646)) (node (lf 14228750536) (lf 9371729708147047514152) (lf 14228750536) (lf 14228750536)) (node (lf 14967038111) (lf 1071945231530573838) (lf 14967038111) (lf 14967038111)) (node (lf 3391797) (lf 909804095509151756) (lf 3391797) (lf 3391797)))) (node (node (node (lf 110512261177481) (lf 3506559) (lf 108861181181966) (lf 110512261177481)) (node (lf 61026049777679) (lf 6641584554839210524696) (lf 61026049777679) (lf 61026049777679)) (node (lf 122609439695047) (lf 9371765740242601426990) (lf 122609439695047) (lf 122609439695047)) (node (lf 16846332147) (lf 1157560355573907498) (lf 16846332147) (lf 16846332147))) (node (node (lf 9346855575561) (lf 1134996726899245086) (lf 16375775252) (lf 9346855575561)) (node (lf 4228309043) (lf 8043708241229526974488) (lf 4228309043) (lf 4228309043)) (node (lf 134704470319253) (lf 9298122883533751631926) (lf 134704470319253) (lf 134704470319253)) (node (lf 9372081034554964132026) (lf 5460866824533992112136) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 5838921735) (lf 918836589504331834) (lf 115454224252966) (lf 5838921735)) (node (lf 12685058205) (lf 6420223629252828135454) (lf 12685058205) (lf 12685058205)) (node (lf 138003676356819) (lf 630578723279699976) (lf 138003676356819) (lf 138003676356819)) (node (lf 3375377) (lf 1071931485487251464) (lf 3375377) (lf 3375377))) (node (node (lf 1400995) (lf 7895918111459421437968) (lf 1126030756914511922) (lf 1400995)) (node (lf 127007083520135) (lf 9150404808059149271080) (lf 127007083520135) (lf 127007083520135)) (node (lf 1777873) (lf 945844442366623764) (lf 1777873) (lf 1777873)) (node (lf 3260743) (lf 9395650572) (lf 3260743) (lf 3260743)))) (node (node (node (lf 42332338626571) (lf 1080953530431176720) (lf 137448483930126) (lf 42332338626571)) (node (lf 1450033) (lf 7600833261072361553944) (lf 1450033) (lf 1450033)) (node (lf 1712209) (lf 8855364992568851546158) (lf 1712209) (lf 1712209)) (node (lf 1135041812513849524) (lf 137449758998578) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 7674638256168252850312) (lf 1144006675268616232) (lf 891806195714146346) (lf 7674638256168252850312)) (node (lf 3825655833) (lf 7379409283991684235292) (lf 3825655833) (lf 3825655833)) (node (lf 7986733143) (lf 7822338323837052616762) (lf 7986733143) (lf 7986733143)) (node (lf 69826975227999) (lf 6272532570977943535624) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 972878685320454280) (lf 1117004868713644108) (lf 1998886) (lf 972878685320454280)) (node (lf 12819325111) (lf 8855220868584682405918) (lf 12819325111) (lf 12819325111)) (node (lf 8389369941) (lf 725160913262510092) (lf 8389369941) (lf 8389369941)) (node (lf 3375389) (lf 738668413609689100) (lf 3375389) (lf 3375389))) (node (node (lf 3288670217) (lf 7379517363785671557136) (lf 115462277578826) (lf 3288670217)) (node (lf 114912455614601) (lf 8855355982071061905448) (lf 114912455614601) (lf 114912455614601)) (node (lf 135255904018630) (lf 111061681315914) (lf 135255904018630) (lf 135255904018630)) (node (lf 3277139) (lf 9076743917160580661260) (lf 3277139) (lf 3277139)))))))
set_option maxRecDepth 524288 in
private def p39971 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x29dc5378a6d0696068c390857b0efe1e04595874d0e8629ac404881125ae153c35f86c70d82298c53a835b169719c437a4b15814e07540e485c50b8616fc2dc85d30ba2173c0e980dd161606740068b1515b20bb458cc721161d2c5620392cf0d752c3e5568a9f267e2b02586c29d04192c2e0ea818f16120a741ab83ba9613050404e931103ba3e4a1cbc1d5037200fc01e80e101c6074c0538017002a00e41cb82f9073e0ebc18c831d06260c840e4859d0b9e16e42df85c30b8a05ec0888b0b1612061409d8b0d161e4cfc5ed8bd916562f5a587cbeb17da2cac5f44b0d97962f1c5958bc8961300f45858b0903392c2e390872518352c26192803b007a038407181d3014e005c00a8b0b16122d2c0d18b15161a2c3c58c852305cd2d2e00b800500021e043c187430e8a1f3c3e0839b16960aec16f8161056a1dce93a877296972f3c1bb8bc096132d2c58683490f7e2c2241bc745106d2d2e1a58bcb179a2f242bd8523167b069459ac5cb0f02212c4084b0b83a62cd4585834b03461e043c187430e8a1f3c3e0839b05760b7c5f0837b17612c2e58980b316152cd65d780b317890e5e0ea817925d214742e7853f0a86151429c81c902220da41c18389071a0e441cb818702722cd459e8b4b0e421c946934b4b969615d42668ca52636330a5a5cca72636331259ecd1b19463304392931a966b33f43928cf719f233ec595c57509990e5e1b4839717c62fdc5e98b11068a1c941808b1fa5f6068a1cbc14707420da41cb8b2b166a2d345a58b3d0e420c0410781e1163e0d0c109839b04621f3c42587a6872f0e841cb81a30f061e143a28747100e1eac10781e1187a31be2c084ce987b30f467b8c6f042608c21cbc397068a33dc67c8cfd0b0213fa266c59f09994d061de80a0a67f0dac98d533d910e0ebc1cf80a70a7604d400987bf267a29023dfc22104e50b9e39282bf0f7e1d0c3e7883507360b9c35544cd8a3e12b42e584cd102b2044402c84b10091d263a488150b954cf60598a4b2677125c1ec8406a67344a427c913ea66f0d443d6533587b200da3d4c72b0e5a295c52a857f06a214a42678235100e20e43d447f39b0e026c1e247ad8b0608d421487ad102e1fca999c39b259a4cc63e6932f90ae2152996c83f0ee54cae1a6830726394ca654580b315994c9e343868b15d54c6e1a082fb05560e6c98d82baa64b212c3df4ae3953602cc5715323950e02cc5585321950a02cc550531f945202cc51a531d857e0e6c98dc7bf10961f3a27fc725099e20143a18811106a172c27f86aaa633150435d5317860e4b2a98ac4a30cb54c4e00881e8a62305040f48f929b0f0a741ae81e11b0e36141dd530586964c12987c1d925d217841dd530d83560afc3c188390f814c2e33185f6a61318742fb530786ba0b3a982c2ab06d617262e482baa6070d74980c29d07754bfe0ec8178a5fb2b0c0598a8896cb2d9418e8a46a5f71e1c1cd87490fa9373e6e68dcf07754be62cb86f897f329d49758bf8a5ef07540ec8a3c9c87390c71f83baa5eb385470b83baa5df0504977814696f32de49758a40a51f4a3c3b952f3903a1e82978c42708254bbe29f92e89ba737446e983baa5db000c926c411249a0872975c1d90a8605fa974c1d902fd1d663ac883f0fc94b9e9478792a5cb1f9c3fe52e3a46e1f92970d291096d4b7e30f85f6a5bb186496a52db905a1d6a96cc61f08494b5e27a84f30b954b562fc85f68e6b1f6c39a87e508214b4e38485f90d4d4b4642b87c4a59f17f41f847078e4216b438352cd8e421c1a965c7230b0e0e6c0d587cf2593212c3c052c789ba1312962c7fd108320b442052c3847602723fac8570fe94b069269252a57f495c3ce52bd859607a295dc5f90d4517263df87c10e861d143e78783073617240d541ed800a00040f6816125731e5c3bac81d0ee94ade2f283b9076e026407e52718cca49c295ad299079d4ace40687e0a5631054926821e8e831e6c25b874110054abe0398257043d4ab601880d4a557004c018820c9a8f1cbc3968d46a5531f8c10f87a58e821e92953c7a30e7b002c39dc73d0e75490e92183cea54b1d043cd52a38f360f4c950c7410fc54a7e41f8758a4db49b40fa529d879e4a6e0f892998fc220343cc529787e60f02675c72f0e5a18443098ceaa52b12dc949d29107a5351e30886131a8d4a463ed928f907e1fea3f3c82d0fcd4a3617182b4a51710c41e24769907a1da2668c62b0c4e3342944c2e105694a1e17184f724f54a16159927909694a0e4068800a50320743ff527f805e07ca93ec259043549ee25b82b524f3200440687baa4ef009c12f81f4a4eb20fc3da52739da6110c74b52718e5a1ca41d983a505da1a7a937c1f324db1e4c935c7350f6a0ad2156c2e1055a1ed4934c83f00561e4c0f9526783be004a932c2ad03ea498e91b87b4a4c3009c0178db2a4bf20743dc525d80161f9c92dc82d0e6d014e02980fea4b303b401880d6a4af48dc0f852558d163252929c077082549463448d3ea49f1fac20a524d8f461fae40687eaa49700d400952498886491e20a924587a6490e69d87e4a4831cb4394850d0d3948fe116821aa47b1e8c10f4d3b907e1f6a3cfc82d0f3d34e669d86271a7148ee0fa92398f3a48de41f8792a46b110c1e95233805e07d2918ceb704b238a2917c1df04e5) (ReplayFast.packedGroup 6 0x125c6524ca383c20d745e44a47954a20240c1803f0076037401c81110286291c6518197052e00541aa8d971b320eea660c72f2629328e5bc8ae30222328c0a14b0b96160b941748fbc994f174c2ea83ba9947125c29d8111033216242da8ca3076a0edc2f44ca3892e14ec3e28b0995ea101a523c3bd013d28d65238be9016228d424b8b08946b28d45508ac314562ac2523ca23148a291c5158a4297db0a743df465b8e5e196a584c5b517d92aa620b8aa8954b037458488091782005400b8ca3154932962da8be917db2fb45544ca380722c3261ec427045a005c192835717924b0c6e992ed187a0eec2188ddc987b10c46ed4b79816602c45bc4bed975e14ec2f44b099012005c00a803916112fae14b820c97d316242c583c4961303745868b089793372c6e483ba978f105c23a4bc18222050258cc38f07020e1c58c4b4b8c321912571ca4b015e2a3a565c7cf07351eae1c78381070e2f2c58c41ed85c207b40588ab084630a5c1a781a30f0a1d1c3d58231042209ca554c497178217a2543ca45015e2a1a404c0390b9119b620b84388b934ba41cbc54305b314fc1e14183807e00ec01e80e101c6074c0538017002a00e40ea839705b20be41cf81c90b3a16e42df85c30b8a17240c281830cda299453b8a6f14da298c39083710d8e202418a830f14e6297c3428341154f1c0c53ad3310735202653b872114da2cac53586c706e22984345933f0e06297c42a831b0e9a29cc4078523077a172c2bb8a668cdb17441d983af073e074c053831706220c7c58c8aa70cda48bc009803704f609cc1ef86190cb6190a336c1d326424c8c99f92fc8b93029c0ea839f039217142df85b90b9a16741d983a703a617245128a7714de29b4390857b16560694535877f0f021d343a188091022172c96b85230a9e29cc35f86c1169629d22e4c0a703aa0e7c0e485c50b8616fc2dc82f903a6037418b8311063e2a9c2e48311063e1a845538317075e0e7c3368111031e2a945548acb264e2ad43428aba9597427c7d1823b04e52aa65548acb267e2afa336c317075e0e7c0ce87bf161117260e98ae3263e4c84991834b06ee2f242e442d9872e00fc01d803d014e00e4336838d05b22f1c532888914ba02cc5348183179b4cd400947c583ba081216cc66d07220e341c48383074a0da41cb81d5007e00ec01e80e103a6005c00a8bc714ca289453b8a6314c2297439083450166068c534877f0f02170c24b874d0e861f143e7839b06020b64539832d0a821b1c36185e914de163453a4bcb94622b645608aad0e420d140d1877f0f021d343a187c50f9e0e6c18082d915aa0cb435f86c70d862b4c56b86730b1a1bd25e3c66d158f0e845634b1996322b625e0c3fb08e92ebe20b83c495eb0f640094ac780720832515c2fb260919b61cb81d5007e00ec01e80e101c6074c06e80a7002e005401c81c90b9a173c2e885d30b7216fc2e185c51456060c0c28ac706be0eec3368a6514ee29bc5368a690e422cac0598a6b14ba04fc14a86a5a68206da336c35f07760a5c99482ed052e2b8c1af93230cda4c9c57a81ad16161a8635085ed0d492c2e7f182e11f8d2bd616681dd080e004c1ef86a51593430417090ac958f074c5638a5f14ee298c390933f05da2982563cac90e422a9c5638ad89593074c106829726424bf499f8bae958f1af420386bb0cba2b1a515c0a703aa07242e285bf0b72174c2e6859d072e00ec01e80e303a6005c00a8a2b1592289453b8a6f14da1c842bd8b2b034a29ac3bf87810e9a1d0c40488110b964b5c291854f14e61afc36386c10cea298c53a83550de92b2651580a703aa07242e285bf0ba617442e78397007e00ec01c8af50e422a9c5648ad895eb2f1c01c8015002e038401d803f072e28ac5e080a703aa07242e985c50b8616fc2dc85d10b9e17342ce82ed2606074c5e5829715c64c7c57a9323069e068c3bf87810f0a1d343a1874710aa1f3c3d58b0b04612f2e98183bb067e037404e80a7033a044408a8f931f320b2427683c5179209cc96c84389793074c571931f2646068c1bb82d925f52f1e01c8015002e038401d803f072e28ac5e080a703aa07242e985c50b7e16e42e885cf0b3a074c1768bc70cdb1af420386bb0cda17f43534bc795a228c45698ad915822ab4345857b06e21b1c0d28703265e1dfa5e0c0a703aa07242e285c30b7e174c2e885cf0b3a074c1aa83bb053a0a5c9948ae3263e2b2457a834f03461dfc3c087850e9a1d0c3a388550f9e1eac1188b0b175f0bb49914b158cc61a72585c377264e4b341cd825d06022a5a57aca79016629fa564c6bd080e1aec3368ac78bfa2af617686a69457029c0ea81c90b8a16fc2dc859d072e00fc01d803d01c2038c0e98017002a00e458a8aa71456297c5128a7314de29b41a58bc0945700ec1cb80a703aa07242e28039002a005c07180e1007a00fc58a8aa70b7e16e42e9859d03a603745858baf02220bb45154aa78e421c9457a4a2f86520ad2515caa526020cfc5158365145e4cfc55f8abb145a2af41b89316945f28bc5638aab15962b24183837725952a9604e93131f2528ae5528a2b15462a9c5e0c57b0346148c59a474b8e9620625d7c015002e03741cb80a703aa07242e98b0b169b16e40ce4b15814e07540e485c50b7e16e42e985cd0b3a074c58a8a5f144a)) (q (ReplayFast.packedGroup 6 0x1c7c395872d17f24cac539423594ca196411a87ad0a6a29b40ae81ed14c11eb65358497055a1a945378b2b14d908d6532853b04691a9624b81d70b76215232cc4970e421c9c53b8a710c820a6c32c423594be299424b81d70b2a17a42e085bb14ee29b4390815d14c20e1c3d683bb052a296c1a486a514e60c1c11a46a58b2a075c35284eb0d791eb6532833f06c60d9c52d8bf90f5a0ef453347a9a5d24bac29c8b6717ea02bc0ae8bb303da2f4a0bcc1a303ae060c01f803b01c2038c0e980a7002e00e40bc87a91492225405781bb037a02c45458acd052e1f3c1af8a9707762a441c78381070e147456c8ac1155a057456885330a6e2b3c56a8687148e2b4c0c5801307c70f8c01b4a978e3e1cac3968ad715aa378c09f8a89159d2a461af829703ae0eec1c38aad02ba2b442dd83c303ae16542f48a57892a0f023e7c29703ae2a7c58c87cf07761c7c395872d15ae4cac56a47cf86b20d9c56b872303da2c3a3d4c039002a005c07180e1007600fc0c181a302f21f3c3d48a570a6a150429d8beb015e074c0538b79111a2a4c54b8a910e4a2cac3f98a9494af2fac52b4a898a522a22546cab302ba2b92542c15d15662cac55b4a57837a02bc0e980dd16f22c245498a571522147c542871f0e562a64544c57f102b172c40a84ce950b125c1568a9516561c8c3928a99152e19cc35e47a997d61ea2523c7210aea1b1c2e58703265e203a3d4c88703a603740538b790f5214d42a0853b149e29545268725165629443f9c18b17991ea624b8b09149e291c52a872514ae29345958a51055a0e943d487f3147d295e1af81d70b2a04fc0db82cd03c24d02523c4970e5a1af433a82ad0ce629345288a570e462caa156c1d7055921561e285990bd11f3e01c8015002e038c070803b007e060c0d18179148e2fac3e742ad8b1e0ab23e7c0af03ae074c0538b79150a1f3c28e85cf0bae178429a85410a762a4c54b8a910e4a0c1c59584ff152a15f45548a8c8f9f125c05781bd0376074c42a8a970e4a0c1c5848a9302ba2a1c54487cf0e562a641a6931c8f9f075c3e785e89513163c2ca8a9516562a423e7c3070e4a16d42e08a9515361a1451a8a8914620a7453c8349046b0e6c3e787430f4e08d251ac3070e4a28d2584c49707aa101a42ac0af037a06ec0eb81d3014e1cb435e8a2b0d762a4c341815d194a2a1c54a869515361c845958a910ce2215454c4a47807200ec0c181a302f2291a57bca750e0d21561a685790d821c0c374885510ae211a523c887148d2a9e24b81891611291e106829d03d2082a51ac3410d8e2a9a518c1d706b20dfc1dd4a2b892e075c2dd85e90b2a16641e2478389d60dce088814482f3075c0bc92eb046304ec1e141ed870e0bb20d1c183007e00ec01e80e103a6005c00a81ed05f2068c1188a6516ce2c4418c832103762f0c5158bf684630be418b831d063e2a7c5248a31148e2b520d1c1ed075e0e7c17c8183007600f407081d3014e005c00a80390462068c51e8a25015e06ec0588a5d14d20aec58f8345069e298c3df8a5a8577125c1d983af0e421c9c53b8a710c8219620d1c3b307620be40e980a70a860c64189832102f6068c0dd80b105760444652819885bf0ebc1cf922e85772f146058a2b1625068e57b8b6116e22d8c1a5872503461e043c187430e8a1f3c3e0839b05be0aea118c1ed07660ec41d7839f05f2060c01d80e103a6029c00b8015062e0c4418e831f04620dcc59e8f9303ba07a451a8272967b0c74188831707660ec40e980dd014e027453d8a35844228d40cd4a7b875e0e7c139437383a62a1c53d80af06e6288c5218a2b14a929ee5208a29150a2a5c523c1bb14570d2c3928b1e8e9b02cc0588a40846307b418e8317178107b60c1803f007600f407181d3002e005401c81ed046229945b38b1125d206f428e853f0a8a2fcc5fb85810e4a2cf2118c1ed030600ec01e80e103a603740538017002a00e49758a3d111202bc0dd81bd0162297453482310e9a360c7c98d7f03ce0794652835d052a066c1c083ba8e9b00e49758a3d14d2125c444809f0e9a297c51583a3074a0e041c3819b14c216d42c5815d0bd214d45364a2b813a0d7414a809f002e30f45e48ca70336065c961858b082e045413c82d10ae218fc31d88098cbe17da3a6ca25002e00541a581a30efe1d3442a880907020e1c5318a2b14c1202604e8295013e29a45128017002a30f40cd8a63032e16d42c584171456045423c8a610ae218dc32082f10d7e29c453b86830e4e1c0a118d2eb04611eae14a8248846304444448bcc83db060c01f803b01c2074c06e80a7002e005440481ed149228c405781bb15162f2c5238d831f2635fc118839d0f5508c614b8231077629ec11c8272948f005c04e8bed148e2c625f6ca31002e00546518bed05da2a7c5608a2b15592f2e5188111178233dc67c839d074a0e3c1c08387179533e61188d8714f533de14b809d032e2b1e1c087be954b1f6c1e84a47873a02740f082cc855b16d42f441ed958e00e401d803f030620241568b79049e2a945238015002e0374651809d007a3e6417681ed1f29331629d84ec96f32de45714ca3853a328a156ca47154a0adc0c1803d01ba029c00b8015000a33141da83b7053a02746528f9503360c941568f98998b328c04e8d831afe0eec1aa819b194b) (q (ReplayFast.packedGroup 6 0x6a209bc1370025295673b8e3507660e941768a5494ef1cbc3948a770c1a29ea53bc72f0e5229dc69247658222050a3a3c7470ec92a8642b878a953f004c0188406953b13241e24a9b8d1e2a663da882b907e20aa54bc10f0e5a1cac394865d0d3a1a7c33d84ef05ae0adc3e0c4b324f20ac215ec7c105792a4639687290bfa1a7a546c3b3074a0bb2545c02f03e6043c544c79724be0ac2543c11100252a167468eb309ee3b2a540c54d0f9d29fe2f88678904b39c476583b3074a209253dc6131831079e0ee81e694ef183c5fd4a73827e19e2538c72f0e5a1ca46a88c190c263492534c33d032d299e27583c494bf0ecc1d282f094ab0b841194a2b839e4c32503c2ed04650afe15f93250ef521562f283b9076e017c080484986761b6a412ce2d0fdf0bbc3d3c2e304651e063c0884b0ef51d0e3a388248e3f0edc1d992aa84671cbc396872919de33cc119860d199508ce394872f19de1cb467982330c1e2f82119c23300720edc1d9820c846735d4394872f19de1cb4679860f17c21cac67a8a5500c2016402f8abf140e07442498233199a160c38f807901d61d843a187ef08511c7e394895b1b32022c3d342338e521cbc677872d19e6183c5f0805f140e018455f805914aa256c11983bd1b321c7c61980890f4f2cec51580128e3f1ca43978cef0e5a33cc3078be10e560edc1d6824d10aa078434042338e521cbc677849303a21cac67a895b0e3e01e407587610e861e043d3884914be2cec04d8c33002606241a882331ce232fc19486e694bf1cac3948cf50b0e0d4c0d44a5585220a4c5f0805f140d20d641a8a4d90962122523c5e507720edc04c81009487198426d86788f831f0441c884c90ab1ca43968cf30e5e33bc3068ccb0c1e2f8402c8854946b1cb439583b7076619ec0f082068c973b6472d83291ced192632585eb0c912156394895b00261ca45158855167528ae2ed83b9075a04440db48558e5217841dc83b3075a0444168817d1bce326408d8abe907b199c15647ff80ea10423f9ce551d8a096471647d19d32110c76a47cf86521efe087927a8f5b0cf40cf47a9896e1d3e00587ff103a1ce2352c5f90c851966397872b0e52185432185ed0db515ce27d8eca89ff17ec1f843e3865239c2173c83d0e9d0aee34f8eca855b1cac394856d0db108d63cd92a107a106f6170926c8377045400941a38a9a12d20c1c7290b8217a20bcc179068e0d0c5934179963a0d445a24135906e1f42071cb350355038601f803b007a038407181d3014e005c01c81830346075c0bc82f9076608d409a8a3d14ca02bc0dd81bd0162297453482bb055a29ac3d6851d0b9e175c29a854114da29cc5958a6f09fe15f45548a66855b125c44483b303ae165429d85e9055a17042dd8a6f14ee29b40ae8a61062a0c3c5398a5f0d0a28d45319335102904d611a81d301ba029c18b8311063e196416f87a9037606f40588135155a2b3456a815d0e4a2b4458783e3102904d618f8311062e0ecc17c81350ae61efc3528a8d156a2a8c575852905ce0d245408a7b0682088456247bf863e0c4418b83af073e0be45508ab115c22b6c3928529267e0b9c56183490f7e29fa2b9c1d709de05745468ab1157614a427f87250ae615f45428aaf0b6a2aa209ac2df063e0c4418b83af074e14ec515813516122ad45518aeb0e4a4cfc42a8ac4826b0b7c18f8311062e0ebc1d38aa115622b8456e8725267e2b0c3e781350fe6004a515c53b0b2a0b7c18f8311062e0ecc1d783a703ae05745588a9d1576125c15685e9156e170455f8685146a2aac42ac7cf026a2f323d4c0a7063e0c4418b83af073e0be40e98a491486291452a8725267e2d943d48a4d0a520b9c1a487bf147d20560c480128f530c7c52a80a705be0ebc1d380dd0f9e04d43d485230026293c3f9c3dd006d1f3e2ca81d7036e2b1c9a047a9863e29541888a45062e290c17c81d3267a28fc1a482e68cb30c4411a874d150e2b8c32c80af02ba2a2c54986a58a6a2c2232cc2350e9a2b8c1888a87063e0c5c1d981d31492290c52a8725267e2d9432c8a4d0d4a14d45278b2b031a2942352c49714560ab45278b2b14a119663a68ae3110e14ec553423587660ebc1d382f903ae074c0538319063a0c4c190823505be1ea40de80b10d4a2f0c5e98bf702ba1c945fa933f0a722f8c0bd813b17e614a417383490cb22e92352c32106260c7418c83b305f2075c2a1817b02761f3c24b82ad0fe61a9460a8c0f18221c94294857510291fce0ae8bdb17ae2f7c2ba852909fd1f3e16f83af074e0be46058bc517aa300c3928529267e0b9c5f383490cb22ea23d4c2df06420c4c18e8319075e0e9c17c81d716ce2d845b18b710a861c940bd933f02762d945b5852905ce0d245ae8659844206b40f38242846b08d45b380af176508d611a81d703a6150c0bd813b0cb202bc5d8815d0d4a2eda32cc497055a2dc45b58b6f0d4a1c945958b6c846b08d405780b1176908d65af80b316d105e60d18183007e00ec01e80e101c6074c06e80a7002e005401c81790f5228f453280af037606f40588a5d14d208d432c871f0e561cb45fc8a730f9e2a2453547cf827e378a32cc8890cb21f3c53587ad0a6a29b459587f314dd1f3e1af849703ae165429d813f0bd206dc2dd8a6d02ba29841c383bb052a4d0211aca5f046a) (ReplayFast.packedGroup 6 0xeb41d2833d076e09d47668bf70e5a1cac39485e10ba61a845fd83e318d631a43608bf918c52fee3a087f297f315ac2894bf78e8217fa5d8c56b17612ede6458bb70c1e32225f9ca150e5e1ca468286271a0d2fb62f785eb17bb118c01a842501b606440094bd187a62f1e00587db107e1cca5bfc3a507660bbc5bf49cf8e5e1cb43948c6118d6319c6328c570d0e189476947418bf217ec4e7864b0e822f1a552c83f15492dc6397872d17ba33ac663860f19911d062f58469084a17ec2fc83ad074a0cf42b587411c7a38e47108e1d05ca2fb23a0c5f90bf60e941d982ef16e22f443a08e99065239923a0c5f90a921cbc3948649049e1d045f6c5f90bf617842e98511074a0ecc177872b04662f4419486c31cfa39b427b8cde8e8300bc76d8e811d820b8c27b810f0e8207d25e8c5ef0e5e1cb41db83b3197232ec307860d17a232cc38f820d00b2064402f80d4978f17e41d983a505ea17ec2fc8bc71b512f7e3018bf697bb1cbc3968bdd17be18345e94bc79b6649846e2872f0e5a17842e9851905d2140466e8cdb0c1e183411a464b8c9639845e38bec97e30ef433c4bed9cb2392c2f285d3076e0ecc1d683a525ea09d45f685fd1c8e11cc221872f076e0ecc1d683a51c862a34170823319a231625f6ce590fdf397c37e8e5f076e0e941d983ad25ea1fbc72149cf9cbe0edc1d283b3075a273c97a4beb99b62f6e5ec860f19b92f1e2fc8e5f076e0e941d983ad25ea17ec4e7ce61067a390c17782e30466391c72f872b0bc2174c28c8501196a1b0c66f464b939e192c75283b7074a09d471282591d5e0eb41d2833d1cd22a3419482e118ad2e862f085d307660e9428c82f51655273e32585e50ba6273c2fe84731b762e841db83a50c9609d42f285d30bfa11cc39687290bc20eb419e8a8d0d42144c08a8a9f178e2f6c5e284431c423994015810b065206f25d0cba11b752f866048c0b0c1a2fc25ebc72d0e5229dc60d4ba197ae0e942fe85ef0e5e1cb439485e10ba60eb419e8a8d0d42144c08a871f153e2f6c12c8a151c3a2e8419486271a092f6e397872d1c6639d419482e11972180465d4bd79daa096471e4bcd8dfa18b25e5c5ef00252f1e3e88bc496571cb43948b2a978b1cbc3968c8118fe18346364ba18e5a1ca453b8d3e969734dc3138d30939f273c6dd4b2b96562d2c343868518b52d2e394872d165608cc3448c8c939f3b344e78ba1076e0e9432582750bde1cb439485db0ba60ecc1d6833d05de2f1437e84bb192a2d2c3078571177e045438f4bc59c6639d4171832918ad2e8632583b7074a09d476689cf07660eb41d2833d05de39f41948b7f96f2315a4e7c64b16fe0e9476685ef0bb6174c1d983ad067a0bbc4e7871f022a15c4918854d178a38741948ba0978b096473a82e909f61f3a4e7cbc51c66387437e8329139d2f16397872d04b239d41718329197232ec3078bd096ff3b4c12c8e3896d74a8c0fa464b8bf617e47668b6b0c960ecc1d683a5067a2dfa5e1c2e31cd92ec62f685e10ba6045428c84c68c971cac39485e10ba60ca4563864b1cca39f4736851109ee2e966a186c31a89192e3be864a953f17bc2f285e1153d2e861d983a516ff0bbc5b78b799c5a2dc676582e31ce12dbe3958233196e1b0465e4ac78d8e1b145634b6b8bb6174c5b4c57116cb1df47644b618c0a352a5afcec508863a325aec07724992d2e3948ac719221b1463549fb8c4a27ec0588b7e968b4b0410e4a158c5618a425d49f593ea285405f89da967b17942e98b3d0bf611d23adc0c50016496c3ad4b3d8e5e1ca41db83a504e6192259dc047051602243b14b35853e03f2595cc5d24aa322a0bfd2390431015602a817e90af129c15380fe8f170d9c37b477f892a2f1a1ccc1bf0f16215c3af877f01ce0e640d44b27893a162c2f44b19894a03f20dbc1d7036d1eae11087aa96270d4c3754b1186262baa587c5cd0ba210e2584c5350b76125c2f441ab839e0d3c04481aa95e7198408984df09892bae29c817c95cb00c4079820100cd2b8602d80d2846b08d40f94adb8bfa19949204ad98862027a56bc3b90ba60e940e44ad590521d9e40b876680a70ee42f283b700a52b3e149849301cd2b3632e869c958f1cb439587291aa6180425d4ac58a262b0e54686a095830ff41e04abf8cba2a5c2648678956707745434aab90a21e1e40b8786954719742fb4835951a20d44124a9187fa01a2538c3fd00cd273e25d872d0e5234543078bee906b19745484807900e273c04889f0900f022c0468b288f0300cc00941a7839e05c43c081a68e8b1d1440384ce8dd30d4c2c386e9106a1aaa52ac0310025290e0e781a68efb1cb43958a4289771df4394872f15462bcc4d083b3075a004c0888a5505a21cbc396872b0e5217842e983b3074a29c417686790466054c6a484bb0a262a4428a4a558e5a1cac52a867b14e31cbc39485e10ba60ecc1d2865d0cc20bd428a8aaa940f1cbc39485fb169504d609a839a8efb1ca43978aa315e629c4394872f0ba60ee41d983a503922e840a68a068ec707440b880eb0efa20e43b14a71806a00c42f285e1076e0ecc106840714e12aae6a4815304652aa60d68142954f09747194aa3876e0ecc1d683a5261e1cbc39489a10e5a3544551801300aa015c53b4aa387720ecc2f0811102f929ee0e785a5166a)))) (q (q (ReplayFast.packedGroup 6 0x98405380bd074a0edc2fd827b0c0a17f451a89f904be2eca4fcc3b3074a27e471c4a35817a0e942fd86050bfa0ecc76989f994ee1a2c1778b708c0b098405380bd0bfa17842e9860515ae145413085fb154e029c1d283b704f627e413080a7074a0edc2fd827b154e1cb4645872f19120f5c3068c708c0b098405380bd074a0edc2fd827b0bfa17bc2f583b90bca17842e983b3044e08ac3028a35040e083411d803301fa499c0c7851508762faa51ac0bd0bfa17842e985150c0a098405380bd074a0edc2fd827b0e5e1ca451a8a15191218946464a35817a0e942fd85fd07663b4c71982ef1cea0b8c5de46058bd6098405380bd074a0edc2fd827b0bde089c2fe85ed0bc2174c3028a35180a14545a58ece980b098405383b7077217942f783a50bf609ec2f582270766081c11d80fd041a00cc1eb8bfb80ca0ee42f083b317f5181605e85fd0bc2174c1f085150e5e1cb46028d310c1e34ca1f0c3d707c218125fdcab302f92f5e5eb8d3697f31cb43948d371a66333c3438eca97d727e405980bf13bd2f86396872b0e5234dc6998d3516963b4c73a8eb71daa1a1c5fd40bd953e02f25d9c72d176527462e985e504c2029c2fc847b0bd62dc40f586590c9602cc05f8421084a4adc0c989d08cb31cbc3968be0817b17fc1d283b305de17842e9851104c2029c2f685eb0e561ca41db80bd04e62cf45dd86db0cb221245238bcb04ae2cac5bf83291cf92f2e61e8e5e8cb302f413080a7076e0e9413983b305de17842e985110cb22fac10683a507660bbc053872f0e5a0ee42e98b790392336c66e8bcb0c1a017c6614beb874a0ecc1778b79177b1cbc3968bea977717b42f5872b0e520eb41d2833d176f15bc36c48499d32212476d4a4798ae38e232cc2610e5e1ca459586491d2e38e421d802918d902f652383a507660bbc2f085d30a22098405383b916f20724542823304c21cac62d8cdf170e18fc66780bd176e196465a86c31d992ede1928e711c5a3acc087926c948f2a1413080a70ba60ee41d281c916f217ac2f7824f044e0ecc17785e10a221cbc39685e5076e2f2c66d8cdd01fa08ec1038a4693f3029c397872d077217941db8c7b1912322c5be80b113f22edc30680ff00be31c2325cc190c963a425d9cbbb17f22ef43068bb298db1cbc3968c8919160f4c307929a954f2a9c12b825f1cb12a9e5538e1698cf095c039923e98af388427b8e28987b393c27b8e46983734ec3ce4c19888e11347424bcb940602bc5c34a478c1e2f62424c4f71d81192e2228ea484c3192c2f685eb0e561ca4424826090ab1bf47198e751d6e3a941718c1a84c3098442a8bcb1b752156130864b001a36ec60c8191187a118c06a81150bd630f421085fd076600342f783b90bc2174c543819502fa08a428a8099148e0fac42a8a90987b176c2e981150ae1306660c811518792dbe5b78ac718ad30f62fd85fd187a0e941d982ef02062de41198c671c7a1bf471c4c67874a0ecc1778b791d9a08cc39786fd1cfa3af4755802b0a9a315c67183250c4e49b262bc72b04662dbc3618ce6987b0e941d982ef1daa38cc7698e751d4a0b8c60d81151d6d306e119872d0e5615346738ce50d861a143df4c1988c64b6260ac72f0e5612ec6a686c31a212b0e21383c08c0b1cb43028ac2982700bc95a92328e3f1cac394871f158e343c3608d0c8f5f1ebc1e9481b905a206a5d2c72f0e523b4c7558ebd088615345d24c11a4ba10525efc2330c4a336a302c6010c0a2f7a5d2cd3918f91c7e3958729174a342a130cdbb04c21c7c54f4ac58c02344a54fc72d0e5217842e98ac48e3f17bc08a871f153e2a345b88c111c592eee397872d177530461708e70981f38cc1708e74981707d439dc00b0e761e62604c2e11d01098613085fe96d700bc5b54c03874a0ecc177872b1daa38cc7698e751d6e0b8c27b823319be1b0c5fdc6c10f7d1e9e1d283b305de3a4474c8e971c421e9c73247af8fba1d0637e882d103618b2130c3a507660bbc6dd864b042217bc2f5872f0bc2174c311826f04561d040ca818f022a14645bc8233150a316c66d8b8719b20dec14381cd0b4a06fc1308791102e1eba3a0c3a507660bbc2f7874097db1cbc5f64b4b8e5e1ca45a58c7a97db49b4668823297bb33743008cda8d37093c936464b8d3617f439485ed0bd61cac32586d90e5a17842e9856d15892f5e66786871a652b0e3978bd68fdf13e40168bd08d371ca42f685eb0e56192c36c86db1b761fbc34d8ac2979700d45e5469b806a0edc1d282750bde0ecc1778193032a036c38f83d70d352b0e2f587290bda1cac36d86d90a921fbc56183b7074a09d439785e50ba60ecc177856f08e62de41198cd1174231649398eaa95870c947198ed3107a3adc73a82e309f61efa3f7c5fb0e5217b42f5872b0db21b6c2f783b3074a0bbc0ca8741953e1c7c34dcb7916e1192e1db83a50c961d045ee8dad0d3609d45f6469b8fde1cb43948ac30d3617842e981150a251a6e34d83b7075a0ecc1d28e4325ea17bc54f871f05c22dc23f7ce590fde39825ebcc131a8e347253bc72d0e5212ec53b8bd70c22349a5dbc72f0e5a2eda5fcc60f0c2231d25ddcc931776184c6394801901a200425b4bf78bda15ac2634bdd8e82192c2f785eb076e0e945fb827517ba36ea3d3c6fd0f4d2fde546864b0e82) (q (ReplayFast.packedGroup 6 0x8ac127827b014e2de40158a85046607d465a8cdf0f320dc43618347101a0cbc3bb87c710961e343f08e911d2e356c7448e650dfe06fc08781668fc300ac5bc81f50f3220343f083a507660bbc2f085d30a221cb45428cdd0e5e336c30683d0855b17842e9851100aa1cbc1d983a505de0cec3d38c031086093c5bc8a8517be0ab2421c055067617842e985110f4e300c01783a507660bbc192884310aa28545958ebd1cfa043c5bc8bec90ab1e9c2f085d30a22300c4218a8517c1210e1d283b305de17842e985110e5e10ec5bc8a85055a08cc3138cda8fb7176c2e9857118060e941d982ef174a21545958233142a1e6c5f0479381be030a3aecd3b0f69015602a80510c32077c2fb87378cba3b2202ac0510e521cbc30c864504de01546d48e210052190c21d8e1d0e6e077c02885f70cc238d239bce210e561ca47148a47021e0f4c3ed883f0f6a1fec25b84b30a921cdc1598325158e1b7c71e473789921cb439582b70d0238d202ac6190bca1ca4028872f0c86174c322826f08ea210c1d283b305de498412780551d2e3a6473282e303ea1e4c41f87b50e6e15ac5b7832524da041c6ec8af31d251cde17182330e5e1cb43958e89021e4a343618ced0c0233c202ac5e50e52014439786190c86174c322826f08ea210c3ae856b03be17dc33083a507660bbc930824f08761cdc7408edb05c6304c67580548e6f1cdc76b83a507660bbc396872b16f208cc3428ce50d8233c2421c72b0e520cec2b786de8f3713dc5e1475d950a1cde02887290e5e1864322824f0c8610ec5bc8b6a855b2de45428b6a84c3014439687290d3e1a7416b84ef16d502f6406875c80ab07c43cc880d0fc23a4c029c50107a501461db83b30bde02f40298051041a00cc0dd4051817a098405385eb0bca174c1db83ad074a015413982ad067a0144546847b154e2ec4395872918c232146418c590d86302471e4055817a098405385eb0bca174c028847b176201521dcc79b082a1f2c3f640558bd617bc13080a7074a0edc028827b044e174c2f2847b00a602f41dc83b3040e08344e8823b01fa04540098059178a1cbc39688430e6d014602980bd04c217bc2f5872d0bc2174c1db83b3074a17e410682ef139e274402a81151742004c5bc851900a208cc5028a110d0a29dc74b4a11970e02c450149d184c2029c56b405580a60ecc1d282ef0bde0ee42f085d31422004c5bc851900aa2742508c3a507660bbc05e83b90bc2174c0898b790a3205f44e8cb851562053c66749cf8bf202f413080a70bca17842e98a3508e9210e42180af1422183450f4843973218345c84737973602bc510464b8e5a1ca432592510465192e342868b19a50ab605e85ed0bd60ab2029c3b7074a014c13080a704e602f42f583b3075a1cdc4218aa71766192c1eb85fd1cbe0bbc73e883d067a273c76d464b876e0e940298261014e09cc39b8843154e02f42f585e50ba6192a421c3b7074a098405382730bf22cf472f8e391cfa2eec5fd82571db60ca45bf4737876e0e940298261014e09cc1d9868305de1cdc2fd8aa717d51cde4e8868300a6098405380bd0bc2174c2ff88431679196639b800a87bf10c4210405380a62fdc05e405384c2029c1d283b707be09ec2fd85f90c7e093c05e85eb00a63a5c32c80bd0bd63a5c13083f316f2297c6094a77888a3aaa32cc65914bf111452f43e187c22daa029c261014e0e941db83df04f617e41d982ef017a17ac2fd863f00a619645b882e31cca11145d08e6880a7098405383a5076e0f7c13d85f907660bbc2fd863f0bde1cb41dc85e10ba62744009851916f207240298bbd04661a146698a05971a02c450249d1822a02f232cc72f0cb22744309860f1a2d2746397872d1a7a184468c43df817a09842f583df13a217ec2fe8e391da6097c5d983d714ee111c52fcba11d5527464e885eb017a098405385e50ba6045452f864b88f62e843258a7693a302f44e88bf78efa38d24e8c5eb0bde08ac1138bf7151a098412f8e751d2217fc01383250e5a1ca44e886a107e613bc1e88c0f0fb6042c9354bf7817a045452fc261014e1cbc39485e50bc2174c2fc864917ee11d24fcc1fd03e50f7e1ef89f917d61a0c52f4beb96560f6c5d94bb18c962e862b5842493f30f7c3418ba087c31a1466943df8d0617ac2f7822b04c22ec42fd83df1c660f8419d8bea87c30f5c4fc83e087bf1a0c1d283b305de17ec05e82610bde097c73a811505c62dc41ef801297631a0c13080a70e5e1ca42f285d30bfe19245d8847497ef14645fb4bfb817a17b42f5872b0e5215a436c4bf797ee02f25d8c683176202f251ac115108714645fb482f903a20ba302c81d108502f613080a7076e0e9405e85fb0bfa09ec30284ef146a2a9c5fd8b2b1d952fee05e85fd14bd273e19489ce94ef1cbc3968bb51902183c63f4a358c0a13bc05e83b7076628d453b820d00660ff41f54a778bd6098405380bd074a0edc2fd827b0bde08ac19d80bd0bfa0e941d982ef14ee28d42f58261014e0edc2fd827b0bde08ac192860509de2fac5958e391d7a39f4013810f16f249b25f5c72d0e52285412f8e391c7a1bf425d8d3f0c1e303253bc0bd0bf618142fe8ed309f63ada51ac5eb04c2029c05e83a5076e17ec13d85ef044e0ee42f283b307ae0f9451a8207041a08ec07e8bfa946b) (ReplayFast.packedGroup 6 0xb8c15841ef821e0b8c0f787950f2e1e7c92f821b15ae0ac2685ccc1054a0f04683c49f0cb534161fe820c8f73079c0f282b7045a0ac43dc821a99fb14fc0be4cfb856e079a67cc82f0f2d33de0dc8166959f00a45674c81821a13ec1748c8099eb13dc6074cf382122ec60108bb094eb29d43824cf1862e0832677c4fb05d22f0a660ccc1054a0a840f24ced8c8e0a9c06b4ceb8586079a54fc4a1153d338e27d8ce299cf043c08490a299cb0fcc27783ee98fb31f43f64ce385ca2f0a649c0231925337e92f83e099a7116436f4bc3820a2f0a668c6e30db20d6c37c4ccf86c21be265dccbb013d2b3e2228ace99970874664c7b90565331e21383c4997b045426242f7897e13bc1e183f3181d0bce17b839f05e52b3e56783ce99770d8c1224b4b89b60f0a2afc105169515562aa855f0bd132e637086f9073a1c7265bc4db078932d633384c6996703bc04e4ca3858a19f259acb35096d325600f801707c1324e00e901e9923110c39a9234991b110c0294c8b8c2a2022644c19903ae06d42f44c85817a1e8a641c74f09653206015816698ff0ba401581f498fb1e9410d4c7b87fa0f0a63ac30d0e951b7e1fc83ec8dbb1b7c2f886dc98e7097410d4c7188860f2a636c4271789316e41788268f931e443e44c5797660f0a61ec257004e07d260cd23b0435303e01783d098131fe44074c0587860f0429985910bd1300e29b86b897f71f1c5654bf989662fde1f984c907852fb6346861303e52fae2a4841297c3095c10d44af878a13242574bdf87ea0f425ebc1f703c92f2e0148445248a10425e2c3c1078a0fcc26483d1252208ca5e1c16b002e007c5dec1650eea0f825ddc73d0f760ac25d9c4c904652ec600b873e97330ccc5cc4ba58cbe185437186e10e221bc41dd4b9b8562048c1194b9986720eea5c8c54502892dfe16381e896e3166c1b381b696df10dc1e24b4b802e1cf2049c0df01252cf6152865a967713bc21d83f0966b4b949294b2b86ca1be258fc53307852c6632f86ef0dc12c4e00e80df002a19643ab8092962318542fd8a2a95d70d5c1244ae3843a0acc56bc22d056e07a2567c411158f0fcc5614aa5805a0f4253dcaa50e6520b6014882c9457077440449fb822206b40ce484b800204a4090877385621dcc0b2483f87fa20e60198064905b11141e948278d1e12dc37d85490dc50e660e7839881c7073c071481d839e2c7a40cc4911675205e31589fa8dd31c8c3744813869628aa408c57b14f5014e01680528e9b1d34571480d80aa2f2a3ecc72316251f2e18882ec8353073c0d441a5839e0692381c7210e051c1639087048e031c8438046ab8e4a1aaa373c7230dcd03ae0e980ea81cf074c073417183a205c2376c7230dd91bae39186ea8ca31c9c32847b18fb21ec23c4c7d90f111e4640b87908e7f1f2c39f47bd8f961ef23bcc7cb0ef11d563e587548eef20343bb476f901a1dba3a9c80d0ea51fe641387f88fe3209c3f847c390721f0a405c84b10151f1e42587c68edb20743b64757905a1d5a3a8c83f0ea1172e40c85ca901f204c2e547d59022172a3e9c80f0b950e6e3ea839a8e631f4c1cd400b8e62002a39fc73f00151cce399800a958b1cbc02887290c8506fe0e681be81d3074c074477f8b6a1dfa553c72d26311e2e395878a953f076c59a4a8d83b62c6253bc1d915d51eae1ab87aa94bf074c5674a478e564be2080c1db020103ee0ed80fa81ff076c07f40fd83b603f20e4c1d5039108960ef82248caf1cbc32b46558e5e19520c0c1d9030105ee0ec817a82fb07640be46f98e561be235ec72d0d791c76394871c8d771cb435d46b98e5a1ae235bc72d0d6d1ad639686b483cb07740f241e383ba078a0f4c1dd03d108a60ef82288457077c115422783be089a38dc7290e351c6639487188e2f1ca438b46f78e561bda37ac72b0de91bce39586f290af076c42b4a3583b22c42503ca0700a91f5e15a87b904391d2e1cd85cb0e961f5a3e6c39b065a4b443e64a218f9a0e6a50fc39b0fb21f5a50ac2b5043e1ee697987b8942318243464a058bf611bc4e8c03507e1273e07680a090ab12d4424c4271539210e01581f2907b1054412d2e5096d11f6087928688ef097c12e915684fb11f42e8847684ef09dc1d0827c8fc3077c52a47db8862093211ac02f046908ce08784b280ab3a34028805524e208ca3c6c6650bed192e0c980da84672a7c02ac78d046638f402a861f0466077c02885f70cbe38d202ac2330f1a179402a85d308e6077c02885e107660e947198e391c4a38f4221861d05de192c28887d18cce17da325c64b0e5a1ca45eb47a78052491a3cdcac518291ce63018d3c87c31ce40054233846601449388a9e84670154397872d0bca174c1d983a50466187430f87a708e60bbc3c68eaf1daa3a0476d87d1104a0b8c66883e08f1b0154762871f904a0ab637e8eca84670ab402881df0bee198441e8ed9055a01440ef85f70cc21c7c76b83a507660bbc37e823305c639da38fc0550cc23b3a156c0550bca17842ed85d30a220ab430e861f0ae211cc3d38c030f1a1f6c38f88491d5e1f445a5471f874a0ecc177871f174a1e6c5b747db874a0ecc17785e500aa174c30f84730c3a178428883250fb6212475787d117f11e3612787e0855b17842e9851100aa08440ef872b076e0ecc1d282ad05de))) (q (ReplayFast.packedGroup 6 0x15ac7128e6a9c5b076c0ea81d7044238b406a800d032d38b61108009000e076c0ea81d7087637d49618d8d00e2399c0cd856b08c615247358e631c4b13e494a4add847637d2527c1db03aa076456e89b90162293a703c49f0cad379e0b383d31ba71de43f14dcb8bd600cc1fe8ac107860fbc1f68437092a36ee2998d998b760b4a68cc5f90e121a7268ac56908453296170810b19131cec0f94c6b82020a641134c698c86032c3224c058c36108a5dbc5370d752e9629984b90a292e6618f86bc95970dac17d8aca96cb161c04881a915561baa183c3070d552c9e1468650834b022c0d24b0986ca1bda562c54506420602518c54502f91ce62a286bc8e6f185437b472f8cc64b52396c227070208a2395c38f0c851ca62c5859109891806051809f053e03fa26cc4d9028e050c18c92e880a3014468c45e980a22e922aac051180912ee0288c8887c701442aa43cb80a22e621ddc051164d0ede0288b08875b014465242d580a228c2169c0510bd10ab602883ba84c30b541d382d280ab13dc1e5405180a2389413080510c361cac3948bb680a33b34028805507c63952028c3b70be21cbc3948051055a19141278261158a11a421d8dcb00aa39547468dbb00e600a410f879d1a760f4c5b287391d910e9601483ce855b0eb41d28055067a0ab425d8ecd0e5a1ca472a8e710652180238fc54908761092156c3b70e6e3b141568ecc80ab3b3402a8d99076e3b1439b871e982b152496c43b784c201441db8a8583be4b7a1dbc26100a21cbc39483b70c2e374c32247f397ae08621dbc7f31d8a395476683b7075a0e94738833d065209d454246018c0234523f9cecd1caa0eb41d28e71067a0ca4762826100a21cac39483b7074a09d43f98c6b123a31a436085f7083630526ccc2610c2e372a690c1f703cd2da6231842495b70df43824abf992a1dd40b0474b8b620df43a546d78dae065a51bcb05029a28da54bcafd029e28b2503c6631a9d20d699787048f3704542b681988f0b062c0094609831a1b6a2f2c0b1015e31f22f0c5f30bea1b640c986da8bb703b403245d38c3a0cec11445738352297c15dc7470f0909865b482611d9a1cb43958e71021e3b2432f86790cf6132415b85730966200c3de82bb056115ce2b985e115b63acc73885d31d9109865b282608ba70144396872b157d0ece170802b24d909867508de704c217942ed86bf0ba615c43cd85e1076e0ecc72a8d211c0e341471445e58bb61afc2e985710f363a847198b691caa366403886091d8a17942ed84390bc2014476483c5106a132437e8e71152e3b2a304c0510e5e1ca450386191c5a093c13786431b7610ec01384150fca48dc30481f09c67379c750479b9d421e6c6f3c54d16d32d94759479b8d7e176c2e98b6907c6084435f872d075a0e9419e879a9b0f0f3c5638d829a97140417482349a3f2d8c5ec814f14c1347626e83c4990b18746ba4c61a50212d262ec07301852fce0d68111028d2de60dc824f01b50aee028872d0e520b5c17282ba96bf00c40dd4b358ad6108a566cc8501892a165f98c608ec7011c3b1480d848a02723bec3f30c0f111401492430ffd17867648ea100aa3a3472a877d0bc21ce4738802d0c0d1ce6028872d0e5213bc5668a848c0f1df4759810f0e5a1cac5e28427077a2cd433c854d0cbe3b322f0c77d1d660984397872d0bc2174c7388d870a222a1468e86011a3d0986028872f0e52181c62e8d4b0e7218543228643049e10ec750872d0bc2174c1d983a51d1a098433386630a222a141778b7919b9098602a80510e5a1cac39485e10ba60edc1d983ad074a1b646f392f50ada0984288880d132a17da39ccc5d0c0e17942e984731d422d7c397872d0e71352e6a58ecc98bb352c62e8ecc9c5308ec0f24d8780a23b246c383c298bb181c0288c5d1a9e389632f8ec898bb38b439683b707660e9471282750fe639c417682e118b93896028872f0e52185432180510e5e1ca41db83a508de185413986449c4306dc0cb4d4f83be4c226a5c6030e5e1cb43958d4b0c0e353a6a5c60309761afc360872f0e5a176c2e98b650c0e15c46a54e1d85c62daa538c03314e1379e39587291bcd385e3a3878e9bcf1b6436d8549064a378e03b92b09bbb10ec5b54dd9897215c2691c10f250931f603b8c7c99f707dc67d4c7d98fa1042690c72f0e5a348c3008d209ba701443978729076e0e9413a827308d2190a6e5c0510e5e1ca423086429b8b097c01381f09b6700cc1f74dad91f223fc31388e4991f24c4312892a982b1cac60a8627191e318a6d4c0350375365652687d4991f189c6474d8789922a5a5b0c4ef15011826397872d0c122d826c1c077082135d619d822a991f1b0c6474c65882e15c25c5cab9029e2e2a630cc610e5e1ca46328c6a8dd31b04374409380da024a6adc10f162701b45894c658c4a31926a9d32f25991d563aa87e29aa3190438e4d4d86c609226a4c29b0cad351e2708d4587f60f0a65ec6670ada32f25e3cbc7079d350e18982ee9a7f036c06a8d3d8532040269cc443082107be12c81ee9a1b043c6864d37a54e08722afc01f0abd34d61718b6b1a6713bc698c56d022a32d2693c1dd0bed3496172810b05692f5e1168bd69a3715b43714d1986ba0a541dd4d178bf60fb2689cd951b260eea688c54924a5343e0fb87b89a1b) (q (ReplayFast.packedGroup 6 0x75c9238461140236fc03680731b36395c9618e089403284c20b841b248e0ed41d1846104f612f41d881db03aa075c0ec854925f22e7c1158325168e4ab46be82ed05c21efc54b808300f62802956c009000e097c0de4bf583b6075c70f92471b4e01b404f8d889427076c0eb8ad917ea178c25e84ab256e4bb42ea8513076a1b2c1d8820d0bce101c9568d6707ea13e450952ada56e1b2c0ed81d501aa4bb45fa85e3097a12ac2ea8513076a0ec4106800d0bce101c0eb8549032e0c9427c929d14260fd46b54bf5a56e076c0ea80d5001a036412792ed03ae00240038e1f032e4ab47314b498e121a92509c1db03ae07645098ad116922fd403d9284a59f0c9494e52b79b72076c0eb8ad900da365a66dc1db03aa0ed41d1827501b12e7e95b8d8b00e635f2574c1d503b2336c5cf814d15d14ade037806d1b55283e0ed81d503ae076450752b59b1e01b46d852ad864a06f294ec4f905c21efa5b3c1db03aa02d405c80ab13b92d1e6c68a6580da36ba507ca3700f649ca365c1db03aa4ab225ed2b50d96178c2ea83b103aa179c1da81d925ae01b496792ed097a08342038a0f168e15ac7138d710a2607f45fa8a65029e2d9a5a3c56b2539283e2b58e8680ff076c0eb807f141e01ec5a3529d87ea35c225ec1db03aa4adc36592b525ae01b496792ed03b2001c01892f301a603540fb824f0876105c3f0806507e60f1425e8e87253a389a979c1db03b2018a976c1db03aa4b7e01a846301a94b3e2b58db6a56b4ad436552b78d964adc96752d787620eac1da83a30ad6344a967c6cb0ad639326cec1db03ae0272365c6cb1b3a3ab6756807700ea36aa756ce4900e636d26cec6cb03b6075c6ce8db500da36449618dfc9b3b1b2c03880751afa076c0eb878da586368a365c3b103b607540eb83ab076a0e8c00485491d5a4bcc967861904de08ac06980d9044e0c9401a843b013e1b2c0388d8f1b12344c56e82e1056a1ed43c68d3b00a63672365c1db03aa034c11583251d3635d436552cf9d5a4bcc2ea81db03aa075c2f38009000e4b3c23980d901aa093c00692d725be388a96bc1d503ae01c496b8196a59f3ab41d881db03aa075c1d583b507460024003803501a6093c976807125f236246898115032e0c9496752f983b6075c04f52f383b6075c04f92c09d5b07540eb83ab07463ab4979807725963932979c1d503ae0eac1d18e9b259704543cd8a68a5834b2c9604ead83b6075475680d50876034c12784270a924bb497992f903b6075c9618e00a5f3045493352f380e2001c6c4840f0fca363491b82e103e94bb612781d503ae00240038e9b1c46045496fc197064a06f47334ead884e3ab474fce9f00ee394a756c00d03ae07540cb8325006a17540ed85e70bba00242a4833b0ae21b2c03892d701b210ec239840f0c321fa4113925f15ba0ad475682e11c3d4b5e19281db03ae093c110809d25a93ab62ea85e7001210ec239840f0c321f943f48d3b24be0ad43c682e100a638da3c6c00f0bf21e32365c3a307620bb401a85d503b607542f38009000e388c7418ead1cce0b8493682b5049e1ed43db80d91a76210421d847307a6014c36584ef1d521bec2fc86650d4d4b5600480071b124b3e0de8d8ca59701dc0378d90a583362c0388e48a56f0ec41d583b5074601bc2b58d13256b076c0eb8ad8a563076c0ea81d701b2105c04f52ab8b620df40df52a18216375294dc10717754a1e66f82b4a50b076c0ec81f7008a01ac6ae4bd3887603524ffc1db03b22f4c556804513fd27260578d7c80ff076c0eb807f0106272293dc19724eb163c0db527393be05344dc424b85d2388a123c2470752092a938c029088a2f4228dc06900c614d425282d28a2f146c2e78516a4d70c3435552618b8a072292dc4310781495629d853307dd494611f8241055949361fd83eea48f118c21052459cfa195c2538066a483185c2348420a47f13e425951b7853e0792749ce93247e111c22691b6a47f471c22291bca477163437b52358dee19fa749d0532096110c826472d8476089c114872d1d253b3e2cb8ecea46316dc3698718a45f187c8abc38f070a08aa76dc5411db314f41e14ed78c3e0e1c1bf822a9dab0e3c6a84ed38dba1b8c32f86f89d2f187c74481e903ca08a41aa8e969d9f2c2437b835b04513b361c587189d97187c764ceb308413b16321864d0536196a760c5b305a63af629a8b1e9d6f0edc2dd83c30a660b4a759c3c508460f0429d85b50b12125c1694eaf8c3e108496c83ed07e239662d98e589d2708ec7148e811d2607a2755c24f044d3a4e1aa8e929d4b18641134ea18bf6191a74cc33b03393a5e30f8e33044e0e04749c29705593a462cc81b69d1b16540db4e8983d20c5c0f2420384060792742c20303cd3a0611d8e29062e07a273ec4a30cad39de0f2835d03cd39d62a684b69ce3125423c4e6d84724b0c1af81e89cd314dc35e4e658b821c6a6a8c5c11aa139860b5804e9cbf153441e4e5b8b6a16ec2634e598a6a0eea72ac4470829393e21783fb05a5392e1158e2d044d391e1c48e3d8b7e07223acc4150eb2031271cc383039138d62e185c50c9938ce30f82289c5b0a741ab82ac9c4b01cc39f4add9c4a36bc0368add1b193896004800703b607540eb8e2d01a603646fa800d006a10ec9618e631b1a01c473381990a92) (ReplayFast.packedGroup 6 0x63c06d54018222424a34dc227064a1a6a9ffd28310614e7e212939f08454ff61c382729d5f118c9768eaea7970b849e553fb85c249da9e5c1030f321eec9e581f4a7f3096493653f7a6e607d2325c00d08d2192a9fac6a3071639929f9c2e5264d4fc628383eea7df4c340cd53ed805a0fd40b581fd009d4fae0fe81f0a7d30c5435e47a7888a1e9a9f3c3370455273e21389cea7cb044485353e3822a44b29f0c329043d4eae7d991051e5a450c9d59024a487490c20853df8fda34e29eec75d05654f6e2178c60a5232a94948923e8f671da43d953d986c608a29ebc2a10cb54f56036873c95132a240f940c1a53e03029e9c53b0a7e176a9e8c50105ca379a9e7c56f08494f3601780231e754f2e9b982b4a7931e8c5f053c785c249fa325c64b08494f1612786fb0c594f0e95c8c80a7834ec40b380bf24654a4e94984b2a77f0b844214eab9d56030a970c4f925c22a929decd3b277713dc1e853b983ee018a325d30304de192a9dbc1fd21d52a6e1728a9a8323003420b819101a94eb601693aca76b03b400685db26c34d8403353b3a74e018a523ca470dc14ec627c802d07a54ebe32d8646a75b13e4949923ea75709bc92c53a9805a1d3c91f4aa589f22a929d3d2ff02fa150c03353a58b9a175c28953a3855a329c2f18512885b10b4169845308414e8615082a701414e7e22f842ca73b0d74122539b859e0d7c0a1539986361af29cbc3190a724ba29cac10d252b13e40169294a7270d5416753918632050a3a5c1cd0e954e3e93c84b2a71b0e3c34f443386fe0ab2216c42d0865366621292c51b314e2e04f836301414e262219066a70f0e340e4538583b2075c0a05383853203fa9c0c38f0e354dfe9478164a47f043491f537d8b121644211537b8a7a1ad29bcc455085a108238fc3d30e3e12da5fac5691a2a2fd421253778a1a130a9bac33b0dc54dce192824f0455305621d8c14886710cc16953719cb210929b7c29b04e54db63a784b4959f01d45674c7583a231d23a5c7210e951dee295877aa4e301d49384acd80e62b32652c02b1949379e0168de69097041c425534d86d64d329a3c1d3268d2b2e1a08aca9c9f0fe47274c95820a32525e5c075179517a69a085e8903314bc40c536b892a4d7256ac29315a92d1603b8b4481270054049472f8c2a1cba0d2c585034931ae9848c6a96cb0d445b253518ce64d42994c49326514c6629f9318841713ac1e1420984160ebc1044b498c2a2d22935c53124d52e962d98ba49a2b186c68a52d38cc64b4a68cc6631a314da601781f0952300cc54847d98b0e1f623e5c3870f954d9e30f8422a6930e149a4530d86c64c32956c391255949861c89260973315045cc473986421ce2518c321146148c61c292309613165c58453658c3e08aa3c5c59b0f154af60ee92bca6c7004c032811126c30c740be535f86ca164c37b535d892e0f029adc44d04be2daa9acc3a1075e0bb256ac49301ce2b5499453578a020f429aac25f24ee18b49a9c81b0f294d461b0831b0dea175c35e534f852a09ca9a6c34105f61cc29a5c5eb08560f0424b8420a6931b4c2db871aa68f0d0c1458a1e8ef70474267c171099e20143bd53458c1607ca9a1c4f71789354637086dd0cc635429a0c1d503ae066a99ec02518214cd62fc8aa2a663199428684c6a65711a45d753298526194263ac53118e94c9e37e868ea64b053c0a68a0285770aec0754825904a104a991c4f71c394c86223825d18f94c7e01a80d295b716c456d531d8d261aea98dc7470e614c66099817c98e310c41ef8423248e0eb41e0473588860f0c1e283f3084e1cd46385317876a0eac0eb81db1019093614a824c9633162c58c4be180e62f8298ac5ef14a94c4e1708160a6230c6409e853f03014c3e30f8420a61b026c7485309853e0402982c4e109ce0b4a981c61904de08aa980c10f0f514bf6017873e8eb3111c12f8758a5f70fbc24b83f0a5af0d741664acd959a087a962c423092a109295bc58b087136ce1fe8db2a56300742238c10a55b171438c52858b160f0c24e8ec09d6704545d0856b1c1317c42634e0584d609941564dbb8be219e418d867e9aeb10c420f4c618c3633425ffc41b082e3aca5fac4950cce1ca43338cb51b7613125d7c61708491f26084854d096a4b1436444bd806a03520dec36f065e1f240df407f8012001c2a481d9074617740eb81d50762175425e84ab00fe15c45d792c10c3a174c19d8add1aea065c127811105da2fd40388e23037a376a5fac1d503ae076400480071afe06f46c44baf83ae076c74f92c31c092a5e54b806d00ea364254bcdb500e235f2509d297079d01fe03f84bd0a92284c21d8a970992105c004800707820fcc1e78c610fbd2a5e5d78a1294030fcc94246039afe01b46d0407f9426105c20d84bd0762076c0ea81d70746076400480070a922fd45008e0900fe398c006811101a60bb46eb824f037b0b840fa87990f2e4a0c92f84b7096a0ac40938a968107076c0eb809f1b1d01fe25e8a130836105c5fa8a011cc6382423483b50bce195c2f183b103b607540eb83ab074607642a4856f032e0c9419e92ad1b1e06f406982ed00620b8410684071ada1efc54b807f03fa020c3018bfe837b0024003824f03794ab60ed81d7014a08849584e0983b6075c04f92b49403284c20b841b03b6))))) (q (q (q (ReplayFast.packedGroup 6 0x54ee9a0953987560e8c19e541582165052a9bc10d020a377aa9ac1d503ae0eac1d195330daa199c53446d58baa07540eb85dd0ae21b540cb55338bc617540ea85e7097554c606980d9006a11caa97d52f1d1e36c49908e44aa5f0ec40ea83ab076a0e8c0ec952d1cae4bd46d5844704be2f2c547814f16f554b6a958dbf1b4e09642218c7caa5711149908c7d04ae38c2a94c00300023062a93c4e309d20b4a0bbc1770289549618f8b0ca7333b6c5cc939903cd548e2e2871caa4314fc0bd551f8b2213b28dbcedb0d752e4629e8b90840308048db806aaa3b079c71681e8aa3714f426154e98a7e53a2a8cc2a3020140d681a9039088640caa8bc5330b260b4aa8ac3610de94cce2d687210526189499952bb8e364aec38c5513863204e40be55118d9e4ab2a87c13b14ed543620585772a171f54a84c80b0aa111461e48450aa0f5414009888b04262232a82c8930025540e0db8e910b2a0f12466c8cd0025540625f866505e1166625080970b3210e2a7fc1110fc153f611d8224a9f708dca7cc20103c94f5601393d4a9ef13ac0a24d4d853a3532a7ac4fb096553ce91f8bf7154953c61af81b689af135ca6c54ef86f206faa76c1fd07ea352a219c30f086553ae12c81f097db20ac91b8d3b005e13dc1718bed19e92a260f481e5056e07dc5445403a806004a2c4c5890b6e0b4aa74c13d02f909b630e86e284cf09b413354e789f613e489454cfa6fa533aa72c61f044d4f669ec8196a9c7145c28a853507d9538632d8648a9bf175c28c54dd86820c0c51047b18f622182a6dc661001a52dc26154d98cc21312a6bc5410d69535632f867f0cf2150418d86ba825f05ac00b812ea9a7198426d84c2a9a317b42f58423098a131c2c894cf8a663662a66c5890a6616cc16954cb8cf20d8416654b7a96e0f0aa64c38905dd531e96281830849531633d86790d460d7c187813f0599530e2a283210d7553060ee90e8a97f0cf41c18198a97b06b40cc54bb9cb210bc1db8424a97316f437154b7878a39642624b4d969a065aa5ac06d28cd4e7e14a939ea967095c12f91928f274b6c3c954b18b8611ea76aced525a152be2fe8aa2a95b0b2c0f354ab88c64b42a54c2b71a43348465254a7a0f201b480154a58f321eeca1ed43d03e91c7e3f188030e3d3b5630e8ed4a7db005c9f647a780ea1e9a9d4c10f27511dee2c0877a8eb301d43ac52dd83be4b72730c0171cc12fd630d8bf4a50b4a141e2540d806a50322edc0310bb54de630b9378a94703b40188066a943095c813549f864a067a9cfc19f071a09ea216c42d0aca4e7aa4ec1ad032d526e06294998a92525e19294968ab715240cf442da73e156c21654978372067aa47c165291e0ac2a4ac5650849524e12b83b295470774551426784ce0ab2a48c46109fd5086015873b05c24a1ca1081f4a91f0adc0b48144a82b00aca0a547783be51da9b8c463006a4dc24e8c46313a13abe01a8eaea91b0b8c61e548b8c3a508aa44c2c31d09520e21d9292a79f1f7c3f1925f254a3434a41928ca6eb186c9ba52d18c364f3a54cc67f0cf20adc35482b115321a323f9d28327950cbe27b87f309661fec40192370f7a520c68642bfa5a20cba0b8c2bf02e1521e17082b129060ad2a42c02f04b205fa9c7c1cf271d520e15b82ab03ce07dc93f538f83a204b23f9c4f7271e4a320bfc17f056e0acc3da87b7246e1e7c3f981f082ff079c0f481f7045a05fc0f854818a661a8aa3fc54d08864a52a3ec2a50cad305660a84b6a8f7185c99a464b8c3e192aa3cc65d150951de32e92dca83b197492f8605056650743644ed59daa32129ffc4fb05d24ffa34dc69b045151d61c8871ca8e7197c6a7547180d20194a37c2a3040d51b627d93fea8d71fec11947c185ca13ec3e054698022322aa33c73b24ed519691b9276a8c70b8c93b54618c3628aaa24c4fb04660b84a2453ff8a9a4c9c9ff84b6a8bf007c0b5816493f300844fc4f8780de3e1a943c02b05c24a1aa2ec31d25d1516e12e821ea7f300ac17093f8a8b301dc1949286a7f30ca49fc54578a9a0ca46f1545580ee1052953c027065201cc95354538a9a4ac603a92b0a8a304d4355544f8b7a1c6a3e8c6150fa1513617082e522f5506e08a941aa6e30fb49b883f0a79301cc9e453f5a7ea1a72a25c111215d51263fd8803246e1ef4421944799f63432a22c3291e69510e2ca8600a883186c2124b7f84722dfaa1fc4fb271e3492985c61b26154dc6976846326e2491aa1ec2b52843093c19293648e5b5084396543b84b2086c5eb81f0a87308ec0f454378222423aa1ac111213550ce0889090a8631874115542f8222377a9afc67d26be19eaa16c2ad1c0a0cd4112542b8ab6107aa14c2e903e5509e1c582ec8e5b18643965425870a1c72730c01f1cc1508e396942184763672a0fc67f0cf20c6c5db541d8dca0adc33f541b8222436a605c02b05c2302aa0cc5fd140d4f2601393c88c830e3c3208e64a54f4a9c9575417864a0ad2a0ac2e11775504e1aa82d0a8230ba48605347822a413a17ec2fd268d273e11689cea81f0e9c0be446d88da116c169540d8a1e11b41f85363a6c6019aa05c3a104894f2e01593caa6eb15bc2114ed59daa15bc9ba540980de3f6a9e4c73d27912b766c68add1b39501e14a839d04f55016076809ea8070034981826f08de) (q (ReplayFast.packedGroup 6 0x4b4c71b82e50fae0c949a081970a9200345e992948177092c05d802b0432391404187b90daa08b41d881d503ae0eac1da83a303b2398c1768d0502160b849d18e870dae4b4c74a87d709f60c9455a8b372682065c2a48111260204646eb40bb843207540eb8217001a27dc0cb83b903aa075c0cb83250a9208b41d583b501762d124fbc00d13ab07540eb8198842f020c10c81db03aa075c06980d5049e10ec10b81990a9207540eb8197064a378c1dccd05064a1524726929d1c7d085e04181db03aa034c36a80d50c7610ec31f824f049608643dc95490baa0ec41d585dd022a085c9a085490ae228ac08882d103ce07dc1dc9368842f092c1d883ab0106076c0ea80d30daa035431d863f022a10ec127802f04321ee4aa4822d064a1b5c0888a2b05a2079c0fb93690f321e54959879f07a6085c27c8e4c8f730ec40ed81d503ae0eac1da83a300fe01dca9d819925ea39143cd800d1c7e393406980d505c213e41278ddc8433020c12581db03aa075c7418e230432093c06c80d30876003401887b900fe06623dccd6f001a075c0ec87b91bb6050c26493ad09ba3a6a3dcc00d005e04145d880170fc62f449d884ef1d36534c753421984963a0c7118e4904321e7491b923305c2399a10cc22d043608b403f9341064a0862041c0831b6a1ee471182571d5a08b410d80831b6a1ee4711825704963a0c01483a3269e1e7469d9237187a4da40fb89d503fa35ba4eac1db03aa076403583f307a217960a9815d1481020e1d583b5010602ee21392f9049102b665b8dc0810755241258ead07464d3c2ea85e708ea1ee40418da71b6208b4056854908262d143f287e9064a48dc92f81d503ae065c08194871b5d02b66d88ead045a4d04192821d0f3a1e8c91b80ad03ee4f1c6d740ad83b607540eb81d90332003408880631b42157c6b04083845a076c0ea81d703b202b42228e1f17c2095c3d187eb010627544e189af0bca494c2a480bb2792066408c81111bad1796116842725f2363c047814b2791020e5f087a30fd6095c22281d503ae07643a680b115f6179420984270116020a2f2c54901764f2408c80851bae363c0889532817715240ea81d702060662056c22d03aa075c05d881713ee2d7463e8d830bca0c941a2836d04ae094c05687e50fce387c69d8a01010a19640818196940307540ec874d074a35640ed81d5039607641f980470922359c075806b0ece07841cd8305170127de40b81d903aa1d34116842725f2022c6c48d8f005e2f8412b879d1a7648dc1e78a0126d1205e0ea81d7165e02bc58140bb845a076c0ea81d703b227dc4ee89b71396095c05d8e1f102e109c97c8d89011e0f041f983a50fc6052c39f4817876207540eb83ab076a0e8c5ae8d83064a1f9c0cb81030222196408c8dce8f73092c2ea85e708ea0e8c9a783b103b607540eb83ab076a076472492f51c8a36ac222881713ba1ee44db481783aa0eac1da81d90e9a0924222802f03b6075c0ec809f084e181c5e587ff07e6011c3f28d69246e01ac0fb815303e51ee63dc809f084e053c5e546d58baa179c125847319b60ed41d18275045a076c0ea81d707560764124809f084e205c36a8d271d06388c7518db5089a097c547814b16f5349ea968db126423a3a40bc3b5074609d42ea85e708e654bc72446d58daa3a3c751952b1b7d1b562ea85e708e61b54990952d1b611b560ea81d91d06388c6da844d04be4f245478b7b029a54a2125c24b0baa0ec40ed81d50bce0e8c36a80a7269e205c72b8e311ce611e412b82ed05c227ce62c89f301622dda40bcd052a921b5c58886150bf60ec40ed83ab076a076469387b92a6a044441f82d1041a079a3dcc3ab076a092236acd050da91b5e2ea83ab0bba0e8c19e857126811b5612588170bf6552411685d503aa075c2ee84bd1d5a36ac6da87b9001a06642b886d50dad1ee625e8db71b5e043c6d385fb07620eac1da8ab325960fbc17087d70652371c58882d10f714b2e27782e11502371c5888dc0897b076c0ea846f0979205e0ed81d5076a0e8c13a931f1b7d092e116824b076a0e8c311827503b607540eb8817033201fc98f8dab1b4e36bc12c810b05c254a46054817876a0e8c311827503b607540068111102d34160ea81d707560e8c965481781a63ab46d58da71b42096410d879d246e1e8c0ed81d90056157ca7593b91ac11ee668281e68497553c2ea85e70c46029c23c824b0bfa198c1d886d707da5534756954903ba08b40ed81d707560ed40ec8249013e341441f8013084e205c08193211c46399c17087b89a4f349caa446d7aa9207742fb800d03aa075c1d583b504921b5ca99424b8bce188c1da86570495553e2ea81d503ae0eac2ee83a3067a0bd69a08571022a065a125c3a30baa188c38e954d0bce029c23c83b504ea0ec40ea81d905ea092c5478b7b029a3162aa6c3b107560ed41d1954e902f17542f38623014e11e41da83a304ea0ec41d58e491ad24bd4223825f2a99092e1d883a305ea076c0ea8447102e3aa41258c5eaaa3178c2f38406aa9f097412f92f4aa9b076c0ec8a8f13ee01145da554b83b6075421d844701aa3582aa4c3b507560912aa3c5d503aa075c2ee8199032e0cec2b847db87560ed43ed554587620ed410392f2aa87369c5898d88aa8313e4980553f83fa37c2a9ec21d1b55) (ReplayFast.packedGroup 6 0x12e66b88d231ad501ae2649290807f07742fc92dd0bee185c4e1403b80760f0c01f806b1ac613ac6bc406b93b20f0c1e081db03b220fc71b8065006201ac5e58dd71b9a36843bf89df0972276c21d8445089a376c5d78de493b7375c0028de705c237523bfcbcb1bae13bc28083c91bd2276c332877f098d27660ed81d503ae27640428afe93b7076c0ea81d7160602144ee406b83b2076c41f85e30baa144c4ef8b87008707640ed883f00d638dc5809384807f076c0ec8d7f1aba2f2c41f89da807707540ec8043007600fc52449db87460ec41d583b51a26178c2ea85131b1e13e4582414993d22bd49879546810f178c0ed81d503ae179c00c8015010e0ef404789db080e05245e58dd515fa37320a4c149170f375c27c8dde8293075c0ec8143029200349798b0183c200140008b0109f2389c6ee8e6a960300140008e1f1bba398a4edc1db03ae076441f87651ac5023e1d883a305d9021e0ed81d503ae023c4e080871601023e0ed81d5011e02144ed43d193be005400c81db03b20f4441f83dd1566358a1e8c3f3000a00042f185d50a262f2c6ea8dd71b9a0b841e88dd302cd2c161d881d5074636341768d8905c22e1a4efc1db03aa075c4ef8085160939be64a876d025538de0ed81d9001a0192718c02b003e359a715c1db03aa00c40694afd85c22bf404289d69bbb0b845444b7d81063672549cb7d029a2a4a6e7c9b51b82022c4d6c091135937060ed81d703b226d4513808d134d2be627c8bd094fb0adc5dd4a339b822be24dac1d703b228cc0ed81d914fa02244da4dc183b607540eb8dc1160202244ed4dc183b607540eb8091011a27026dfc01f004a35826a7c4f90f512dce0ed81d50e7e352c3f6824f082a10ec06c4af983b607540eb8b7315f2022c4e94cdf804a01bc0ed81d703b202fc0588d4b19be052c6a789ac9a4f009403781d703b2087c6a58acd0f3a052c94f8c5d1aee02346934d7783ae0764513808b14f9356630b84209a9f02444d34d4b8e7a48f2693c0891465337e0ed81d503b2276c0a589b499bb00ac0168e1e8d370ed41d192ed0d35336e21d8bd093eb077c4fa4cc39d722a8c7004c7d9cfe104c0ea81d70a9215340cc81151cd52fe60ea81d70a9215340cc81151c4d27160ed81d7011e021c4e242f58baa07540eb85dd05e91e4e3c9865893c704544f14bd597f24eea5e9c10313c654da5e5c11316f52e060ea81d7170206624f1c1d503ae278a55dc1d503ae065a556c0830139278e2b5819890732aec0a78cdc8d9704dc1da83a30bf609ec642469b88c209ea021c1db03aa07644ec8043135108660ed81d9043201ac34d8d650d3620e410c953f07620e8c17686cb1bea0ec41d182ed2a7e278c17294191c6d27fe2fe8d4e8d97076c0ec86ca93c7076c0ea82e1155a2d8c4f180b117a920e609b8da28d9727fc4f1804714c11a6e1e081db03ae4b0c2f385dd172610e21dcd5431acd08661d881db076a076441c820c826f076c0ec813700621b2c10c83b907ae01921dcc1db03aa04dc01880d3049e1b2c21d92f303ee0ee47588e2b1d164ec494c9368877304dc0ed803103aa0ec41da92f3040e1f840818b2d01a6093c2b49341064a08840f482b71cde38ac170802b24c908665e583b9140e38ac09b81db006207543f08103165a034c30e821904421a6a1dcc1370062076c0ec8a0717964bcc0fb806507e60ee470d4bcb826e076c0ec883e97270cec34dc56f26810866015824b0d3504de0ed81d5043200d406992ed172604dc6f881db03aa2e4c10c803525da034c06a81372a7e0ec41da820d1bea2ab61d881db03aa0e8c0ec82e105da29845b189e3029e011c5ec83d513fd04de2f383b5076208340ed81d70bba4b0c21c8e2b252e093c00f81fd03e21e643a98e6103b6075c96181df0bce17740f38de1087204dc1e24219972608641fa955107620e8c5e582ed15592f2e2f185d503aa075c3cd851297630b9471b42199762387c5c98e6305c2042c1d883a305da00ac1da807f17961e6410682190e792f2e70f8e6305c227e25c9c1d503ae1e6c5c94b2d8baa076c0ea85e701aa2cb40694b9397262ec619d93409727359c30e854900fe15bc6428d6b1ade551c137800d1aee552c92793ca965b09bc2394a178a921ea24f9c1db03aa27ca4fac01b002527be4e689ef0122285a40bc1db03aa075c40b89f51726307c0448b2c972702bc0598b94970701fc2a49253082a10ec40b40bb81764aba257c427095d2e062b789e896f7075c0ec84dd02852d7608793010e7a15243dd941726812b46221924294d315249a049ed99be0aca4f4c1d503ae0eac1d18a688c7717540ed81d50bce11d431d80d293870774397954e902f076c0ea881713da270c04889d3017e27a24e1c1db03aa075c4e180bf138127b60ea81d7011a02c40458af8902f27b4045881693db076c0eb89ed0122272a556c1d503b22d745568a4902ba2b425aecb5d1986053c5c14b5d82a605345c94afb89f2140475d4a019ade05ac6ed49f79ac22f0c6d047b9802e1b563a887328773398c6a58e7884970b841748e788433076c0ec821913c600ec530421983b60764020803d1361085e0a78bd082332f8405dd2391879020e125808304321ee436a822d0176553c70d810b07620e8c1768e1f1c2a076c0ea81d707560ed468293a31c4e))) (q (ReplayFast.packedGroup 6 0x20fc30f89e307620e8c34d82ed044e08b41dc82e1167212e455b44b184320bc44f181d703b62b641d883ab076a0e8c9d18d8f1492283c03f89de85e3076c0ec89f71c6108660ed81d905e212c409b82190f9300946df883f1b610866258877f03aa0bc40eb879b06764d0403f89c32a6e18740ef803b0762076c1d581d90e6629243a8883f0d9608644f4880907e60b4473081f703ce54fa258c2f10076076c0ea81d70f922764960879b096254dc41e873f0fda292401a80d50876293c98084151d35293e20a8e66949300ec74393011cc520f60ed81d503b2006c00f80d5087620f44fbc83f19b920f66b8883d1add270e0ed81d91bae293c41f801f1ac512c61d881d7075607645e081110286132427582cf1566006c01a84b11d0d1f2617881d703b23ab43e489f7138636c46eb8e87004a04440a184c90961270e756803b03b6076441f8dbf149236fc75681d703b204440a184c9096236dc6b88e9b022207640eb814309d62f0415b803b07620eac1678e6b02164ac45dd8eb505ca270c75d4a4f807629266ef93011ba927de01d8bcb1a6215b46eb8da10a1a4d046ea80251bd20c94085873d0f7634923e4cead05e200ec0ea81d70f9236c4731802526021e6c74347c9822e3ab401d81db03b220fc6df87c913ee36bc98082e51b6e370c4f0c50d1a611f260ec81db107e0414756803b0f9239246b48e3f17864ac417082e51cae53043978e5c8f9307640ed883f1b7e3ab404187c9064a367452447c9820a00ec39f87ed022e076c0ea8a6f022a15b43e48a4f082a352c05989e08f9328043e44a6f80760414399932d13d205ac0b18a4f1d364c047334a4f8e7e1fb420a80bf1a95292601d8ead020a07640ed883f1b7e1cfc3f6880301060ed41d193410ada12bc74d8d9304e62e0a257c03b2602399c257925293d300ec6b593011ae10bc617889e91d1528de9438e1e93d300fc5e5811513aa01fc4f4810505ea0c940ec81db107e36fc01d873d0f7628dc7338d251d523a9c28694d2946f2f2c08a89d500fe07640ed883f0f1a1f9c0ec81db107e00ec03f8105082a10ec51b8d6b250e359a51bc07f02d62f0c51b8daf1c36293c286824a946f0b844068da70a1a293a4f4c2f5064a00ec6ea810b250e37323e4c5e30baa076c0ea81d70bce076425d8a3913762a0c0448d908f7f02246be4399907e35ca178c03f022a2f2c0ed81d503b2275403f82f1073220fc01a8a0101aa10ec20a87e70f1b00ec71886590d230414950439995760c944ea807f00763a0c6eb810502d633745b98d6d0fc23912178c03f022a275403f8bcb00760bc46eb810519ba387c5de82e11cc50bc601f81d9006a0bc444e81ba85e3076c0ea803501aa04544ea850d174a0f541e1403f8bc617541d881db03aa075c1d585dd076a0e8c0ec857126820c944f485130f7e294451c89bb007e029c01a86d701aa034c25e877f07aa088438d8ad3013a2a0c5788491078602241be85b1073213246bf8d911b3e344c2c387c8807f1efc0ec81db0baa178c4f48513107e17742b882f103ae36fc01f8a031d5a1e3454b403f83b607644dd81d514a220fc2ea83b10bce0ed405880af15be2a541ea847915a618dc57686110c1a29bc577820f0d2200fa258c03b021a1d3c2584a03807636dc4edc10d0f511efe0ec81db0baa178c4f48513107e17742b89341064a07540eb83ab07460cf43bf89db02d612e46b88d6b160e05343df49db9baa276c1708dcc897305ac08d811d097127a62ea85dd0ae20ec40ea83a303b22b9c5ce814d13bf0bb466c49db9bbe1efc6ea42f18bc617541d881d50746076428a8ae7173a05341788cd893b304dc5be49c58cce12fa406c24b17611d963b2880c907354fc6b2480d83aa076468f47658eca05740a992f68ecb07540ec8a6d029a2db22f2c5e307621aec5ed85e307621aec1d185d50e3a07542f28b77171e2e3431386851da117962f183b10d7607640a788390c1e29821e8c1d503b20f445c58ae8810f07540ec808715250f460ea81d915d205740a98a52810f07540ec85e4810b15342094043805a007c6b6403b87620e8c1768087138a0f443b2800d03ae076c01d8ad9010a029c2ea85e703b220fc23a804303aa20340cc85491be237e46fa84450f4e0b840a78ab0901b021c4e281d703b600ec56c8085014e17542f381d907a220fc23a80431019271602181d703b600ec56c8dfc901b07546f88df91bea11141708b84810f00ec04381d703b62b643bf476580865512043c1d703b600ec1da804307562032042c0870eca02123bfcbcb0222551a3b2c0430076075c0ed8ad9262e12f41378b2d1c5600341e88bcb2a8d0f460218d6500860ec41d583b50746005c5e44087808600ec0eb81db15b202146ce9317026e021c11082f4810f17540ed81d50bce54c2042cda3008700ec0eb81db15b24b0c556403b8eca365c00c80430076021c1e840438efe365c3b2804301091dfe6cb8019179637823b2cd8503ae076400c8dc91c1a13ac3b24085803200546b181d903b620fc6eb85e30baa0ec41d18ddf0a2613e43bf82ed0109010e04781d903ae2f04088814309920adc5e580150bc617540ed81d513aa065c2a48325097220fc289877f138a0214021814f077a2aba042c1db03ae2cdc0428a028eff076c0ea81d703b2057451b808524e5) (q (ReplayFast.packedGroup 6 0x2401d81db03aa021c21d80d9049e02ac6c88b731b1502ae021807f064a020c0ed81d91466373c021802d001200ec39e8799140205349198b731c29021e021802d010600240ed81d9029228cc0438dce815326d40468d76810f00ec021802d0012085a040cd050baa01f42f3854900860f1c0ed81d501aa11cc21d802d0106002401d85e307620e8c0ec86d70a260bb49698d9715f628cc5e8814b02aa2ad203fc3c70bc617540ed81d503ae179c2ee819705ea004400681150222035406983c508e613b431f863b101101f60ed81d503ae0ed41d1924100fa065c006827501a501f69ba9538801307540eb83ab074601fc0cd800925f201f49608c05067901f60ea81d700fe066400492f9015200349b38b2d152d00262ea81d503ae01fc0cc81150bc602a4289800d0336076c00480d302ae10c43d5808f010e0564040807d00f62c8c0a98b1a810f00240ea81d700fe066400681db01a6055c218824f03360c9496a400980123ab42188b9e801300245328adc801302a40ea81d700fe0664008819b064a00242ea81db0bce021c04e8a97256a1a6c96c861f08f6089c0af863f05660ad42fb880d056e19740f48e0c810f17540ea81d700fe066408a85e30152144c0cd83250012076c0ec82230442056c218869b256a13e40af82b5141e49cc04380ab1af9057e27c8009000e1ef438f415b83aa075c03f819b044202a42ea83b10bce0e8c23a8a9704760bb40ea81d700fe06642ea81150bc602a42898da316ce021c4f9408182b217540ea81d700fe066408a85e30152144c0ed932503b607540eb89c10102274a0acc5d503aa075c03f8199022a178c054851303b607640ac89b9136205744d4415983ae076403e807b144d055e05481d503ae01fc0cc800d165a3a7a054c1d503ae01fc0cc800d0336076c2f385dd0152035406984631d3e023c110809d087205460ec81db107e04441d883ab076a08340f282cd096203961ea83c0815301fc05492f9152e4d9c5cf40a982ae0f1c02180e503b2076c41f81d507620ed40a88083152e08ec1078839147a26ac0548da282a305442188d9682af05440eb81db013a365a0a8c06d1b7103960ec81db107e07540eb8549033204449a080e502a205ac0ab8a010a9a01dc6f6833b1ba1055e0ed81d715b24bb4301415183b2076c41f81d702a235bc56c92ed1aba01b46b041518a924d042a680771af60cec6b440e5822a50bc0b58d7080870864021807f01ca07541d883a302a2053c1768b8882a301fc07283b1074607641768ab681cb07540ec815d02a62942021c219008603947454149807649740a840e583b2076c41f84ef076207541d180e5029e054c17689d707620e8c17683b5041a1d940228d7281cb056c0a480e501060ed41d1827303b2076c41f83b103ae0ed4106809d03ca20e451289ab14b6297497b8089139103960a4815b0baa07540eb83b50746278c0ab827901ca05640cb856f00220034088871b0772057c12543b989de278c20d841707320fbc0ec81db107e13bc1d885dd074617dc1e282ed198a19bc258439987ae0f020afc4ef03aa07641f8874d0bfa36dc27d8dc282af179c1da83a30bf6118430b8273275d039619289e303ae076c56c814902b6076441f803b03aa072c1da83a304f205642b7934902be28ec51189a714521c842d48157015e1cfc6b08db71b8e53bc6be8803108a039427986c9154212d42bf87d282bf4d241da83a304f20c940eb81db15b207541d585e703b2092432b824b02be294c51f8a4114b202243138d9a82bf055c0af424b8bce0ed432b81db03b226f44df89af0c4e3b0a0afc3ab03ae076c56c83b504920e8c13c803b03b2057c0448a790cb202bc3cf953c82bf075c0ed8ad9007635f46c580af1a9505660eb81db15b207541d583b503b226ec5288a39152a092405787bf150505260ad84ef07320524a4883b50746057c13d93648293187c5c981d703b62b640ef81d9107e13bc1d881d50bce0ed41d1800d0332065c176820d0eca20e40f2865b0f5608b41e881490bfa17ec1f285e5261e05641258427077105261d883a305da0f440ec81db107e0ed410687651072079411684b1001a278c0eb8ad9075612f41ec81491d42109c1de814317a60b441dc8aa30496179225ec3e90973105c1e0439983b2076c41f84ef07620eac1d1877f07320034aa382ed29a60b44258c3b1076a08343b281e710710e660ef83990d9618744048ec687330bd40afc1df076207541d181d905da004c0ca8a5102ba2ada0adc1d903b620fc27783b103aa0ed4976803501a6056c09b808f05ea0834110876503ca20e20adc1db03aa00d41da84bd01a60e8c13a4151882a3642021c21903b607540ec801f02b6057c0a88a450732009400d81db03aa010c6d892f30f96034a10cc4b10972086441e81d703b62b649768b9f03b220fc6df89e313b120f60eb81db15b24bb45cf81d9107e36fc4f1803b26022e044f48e4d1b6e364ca1780df02d626ec2b781951d7e0ca44d944b98432278c0eb81db0076076417884b1107e12e44f489d9021620f44ed816b138629f45e049db80762ef24ecc03b13b639aa41ec21913c612c417884b900764c041708e268d37278c0eb81db15b236dc0368d9289734bb40eb81db15b201fc4ea81110c064d9c2139341064a4b645a3800903b2) (ReplayFast.packedGroup 6 0x76c01f8ad9013a020c11d8e00807f00fc03fc6911796021a03ec009011d00fe2ee803f0bce10e4040802d001200ec39e87bb0f3200fc4f1807d064a4d042a4856f01ca01fc75f83291c9a38cc3ed94871c4d01f64f18009007601f471392871cd501f6040803b005a002439f87e309f2024c03e92d108764ec2049c4f913c600b4004803b00fe152466d92d881030bc401f85e70bba020421c408f98fa399a040c1d503ae010c2a48199022a3ac40ea81d7008615240cd8d97007e109c004803b03b6076439e873f0cb21eec401875725b60204a9d92d90c3e10ec047883f25be02a46b58daf0126037c1168eaa81530c9415a82b305ae0adc05484ef07aa315a054c1d903b620fc258408f83aa075c021854903360c94004803b146e398a040c1d503ae010c2a4819b064a0cec74592d103b6075496f84611ca636e4004803b1a960974761407d801200ec50b953a807f01f40ed81d503ae00fc0478081008615240cd89d50152003406a80d304420542040c03f05e204dc0408087001200ec2ea85dd078e02a42a4857101ca01fca108e26815327549b3800d165901fe27c800900764c04072403f8102002401d807f007e36bc6db80a903aa075c2a4819b26ce0cec6da854d1b8d00fe03f8081010e002401d81d503ae00fc05580430a92066c192833b0292153473f92871c7505260ea81d7008615240cd833b064a02040438009007639ac75f928717f102ae01d808700121cfc3f18445142500fe03f8009007600fc19d937526823a6c733854901535504021403f810e002401d81d503ae00fc021854903364d9c19280a8807f01fc043800900761cfc401803f0a924d9c74d8e67078a13e45d9403f878e01fc2ea85e7007e4c3c30f843b015611ea072c0091cd613e44ec40ab8076021c0048bd115f613e42fc8cc2807f3a6c27c803e8103278c5e58691010236e40558cb71d4d02ae08a89d50a92010c016800900762f2c348873f0fda02aa056c66525b902ae22284148103075408a81d7032e0c944f1800900760204054ce67250e388a040c009022a27542a480431796278c1e38b2d00621e343f3841513aa152402181d503b610ec22180d904de3b0a03ec07d010202a46be80ad1b6201fc004803b0bc617546db8513021a13e439f87ed0156055c2a48a02815736ac0eb80831b6a02ac0729253011a022c59140a9810201f401d80a91b1e056c0a48d93021a13e40ac92711b2105266c78d8b1aaa01fc004803b0baa076c0ea81d70bce07644f18bcb08ea36446bf8445020a052439e873f0a921e8c3f6819b1b060c946a5821d015e26dc4e5814b02de0d3c244881082b702040548d8f1b16355403e807f001200ec2ea81db03aa072c0eb85e703b2056c4f18bcb010611d46c88d7f088a04145ca8b7502922774581865905160d3c2bb92db03520314525878704b605b41cd415b810202a46c7807d0bc617540ea85e71b26144c27c815908ea36442228b9682b302046c784f9021a01f403f80090076285c0ab40a9810201f403f85e30baa0eac1da815913c6055c2898549049202a20a5c0090076052c0a7873f0fc60f32054c043001200ec51980e5016202a40a5821682b317542f383b50746020c23a8273102d0396519815f029e076c0eb89ee810301f403f80090076076c0ea81d703b20f1c41f80430a92066c192808102b204340ad80e51a9615240ab80831466002401d8d6901be057c0a7814d16ba38fa072c3c7008615240ab8083146600ec03f8009021a1cfc3f6873d0f46093c05780bf102e057c0a7814d16ba38fc0ea81d7078e010c2a4819b064a002410e8e670012076c0eb8411012203944e6415b801200ec086873d0f4607540eb83c7008615240cd83251b164abc6c4415981020f1c021854903aa075c0cd832500fa01fc004803b02b2364c6c58bcb1afe04146a582571b11056604083c7008615240ea81d703360c940ec81db107e01f403f8009007605645e5815b1ac635a40828d4b04ae359a0adcbcb078e010c2a48157010628cc04081d503ae066c192807d00fe002401d80df02be052c0b58dd102b6352a0afc1db03b226d44d68dc082b702041e380430a92055c041824f102e07540eb819b07560e8c19e80e51a6105661e380430a92055c0418a3303aa075c0cd83250076393466f8d2704ae389a040c3c7008615240ab81d903b620fc03e8d7d1ac202ac0408db682af4dd4a9d40ab80fe002401d810d0e7a1eec3d18d571b5607540eb854903360c940e58db50106152c5198d4b043a0a041bc94ef045e36bc5508a2105660bec15a408183b607644f18bcb010636840b58dce80ff076c0ec802d0f9101f6004803b03b607540eb81d900fe066c0cc83250206003408a80d3049e01f47268d4b005a007c743883f1ae101f60ea81d700fe0664081800900760204178873d0f76076c0ea81d700fe066400680d301aa00440cd83252a7601f404183b1076a0e8c176827502a21cbc7318d251d2902060ed81d5001a035421d8103001200ec3f7407f80fa002401d8549008600b403f83250102021c39f88030fda02ac27c84af260238fa055c043005a002401d8e9b16e63932043c10d021639aa040c07d0a92010c03f81950106076c0ec8b7b010204146bf8a330296373a040c07d0a92010c03f819516f602040188325005a)))) (q (q (ReplayFast.packedGroup 6 0x18c252808f0fb600e417c83a713623a441fe8517136a26e43bd88b102a622ea4dcc1dd111e22743bf909f09f6425a4d8c4bb001e01a403184a5011e0be403c8097136126de1a2834f0696308a4d8c7db001e01a401c83fd0a2e26c44dac94f1136054c4c749b1936222c445d8153110926c62c0877b111e1dfc409466f83ba19ba2d8c5ab0b6226624d6c1dd02720b32494c9ad0b76170c2da843b107a077c01582f3136226d44db892920ae47044d5846b064a09dc566892702ba246a4dbc25704b241942359082936b26c417985f5002226b42dd85b5098e170c41e89b505c224a44a8825709f241d24dac9b10bea00444d685bb0b6a131c2e1843b107a01dc82b89ab23a2095c19292a9276126c62fa8011135a16ec2da84c70b8610ec41e807708e226c44da89ab23a2477419293b104b24aa24dac9b1135a11c417985f5002216ec2da84c70b8620f4170892912a209644d9c4f9243926c64d684710b9e12ec11785c30b6a20f48e091fb04b224a24d6c2fd0386003c17e80db05e6093c4d680a70b3a20f403b801102160b844658a1506de0c9419481bf0f22217c381895b135f16dc0cf49ad83ba446a4d5c011033d24a641e80770022042c170949f142910b60cf84158022077c1c0842c85fb00442f981df0bde0bf42d985bf0b7a24a420a827692530bf42de883d0be617bc32689ab20ae420c12c8928935717bc2f982fd0b7a193441e82571246111c8ee892985e62116170891a85fb0bf42f7800f07e2077489442fd92520bf40ef8277002217cc2f785b30b7e16f420ac643053609cc1c0819e85fb077c49482770c4617d400889ab088a261417e84c709f24744179884485fb1114127802f0b3a20f403b85490b6e16e46f18415131a234c1b787e50fda1c8496682f3253e48dc3d28861129a030c9b482fd17c126ae0ee902a925320f42fa80110be617bc494825704b2415c841864d0e1e16f42db908b098e0ca483a89a98a9a4a72494c5f5002217cc2f78923088a110c841864d0e1e16f42db908b098e24a42a69074902f17d40088816934f0edc1e144d38bea004426984c2908b0b844a6483d83be0774885483992a20f244a448178a7614d426148118976003c2f783ef1a2e16ec406c459011d1f6e2fa8011098616cc26247d38bea004400785ef0a120fc42da84c68f931424047478d83ba00e4022878c8f7f12342c180e70dd629343b0478d8412239a3bfc127024622123bec5f503ba098418c94ca8ecb0774104475791f223ec30688ec8e9b0a743e24729801e01942fa81dd03be4e7412283a706ca081444189750cf623f40248f308c770d6c19e44bb8dae139c31d84bb0bea19fc36bc1dd22891b2e5558a428d3718cc732469181223f42337c31d040d18fe1b281dd03be0a84122463b8b2e0f12301c1dd03be0d5c28d809f053e09122eac01103be52fa2cdc4810816113a2a5c1df09e70a5413a44bb8976175400881dd0bea13cc2cd86790636152c2f9860316320d5416681430b160c9439482b721e600440cc81b902d2077488a9139021e0acc3da932d00564c4a301c54b0b16175400885e50339179e55587d88bcb00440ef8355297d178e4af89830d8617760ee91488bab17d427984bb0b3619e418d81dd06be06c4166459b83ba09840d881dd09760984008814306320b3c1aa8be9033916361cd8787148513ce25d801103ba0d842cd84f304c24e4416744f38b1a00442cd84f303320e0c0ce44f38022163437783610b3613ca2c4c0610f891556044808b1211152e25d83c48a3707740ef824689e7077c19e819c897b1684240950c897717642e681dd04320edc13044b183ba0ea41d782cc895f42ac17090be89130ea41d782d088db0c6497f443382261374004442d83320d6419e4417805607d495c816687c70cc49ec43d982121ed43fd8b9a855f0b8c0fa9263055d0f5e27b81030f6a1eec69d928317a90f5694583df0992520a1e8c5bb078212540a543cd8cc2136c00443cb821e01d42228e5e8013002426143bb878a0f0c213877c8773125c2518b4880130024a5b42678012099a1dbc0092a4d0ed6004951687630024a6743ad8012531a1d5c0091b310e8e00494da85eb0024a6842f180121622169c00929990ab6004843285030024a8e4279801252ea12dc0090859092e004942c845f0024236422180122fd210cc0092609085e0048c70841f002492841db8012146a0ecc0091c09075e0048bfe83ab002472c41cb80124a120cac0091c95060e0048e2c82df0024760416d8012372a0afc0091d6d056e0048e9682b3002476541578012393a0a8c0091d9101460048050829700242aa414980120f8a09bc0090795039600483ba815700241db40a980120eb2049c0090305023e00482d2810f0024156408387f210ac1e04081801200d41f594cd084901fe2a6882480fb043463f92e70965010e6408b7918fd00fe04c93088077070c69f40098bce075c0ea81db0baa178c01d8009007e027c213807f05e2010c08a84bb0a921cfc3f68413007e076c0eb8ad9013a020c11d8dfc80870bc40eb81db007e2b6404e808300fe027c213800900761cfc3f6804300fa0cec9a085490826399a021c1d703b600fc56c809d010608ec02182e11be1010e03f800900760bc439e87bb01022d7415a84f9064a29a4021408183ae) (q (ReplayFast.packedGroup 6 0x404008800f03ba077c1d3839f0d6a4edc1dc82ab067a21cc022950492bb247c1908315063e1ac44e185df020207741d3839f0d6a4edc15581df1362012c4ea895d094e2d2419e49b18022003c0ef88952a0a012419e8863094e2d2248fc321062a0c7c35889c303ba077c1d7839f04ea26c487a89f312da247c44688950c52012445084a710c5247e02589d5123e129c314897092db2264025896c93e7077ca6081dd21ea003c25280d713e62234022886c93e7097480c49ef816640d24e1c891138601142528870936326c40f5804b008a247c252886c8d4b04040ee81df062a0ebc1cf86a504ea3cbc0ee8f4103be27a41708f2304b2246a352c3150d4a04047a085df0bea077c2f783a7073e1ad44f486a70e120b8444bc33d0a4a251a352c1010bbe1a9434986b48d4b04040ee85df0be6077c18a83af073e1ad44f48f411e46225c7978a030d49225e0ef862304ea096442246b182021ac435a831f062a0c8429b88b88d6327cc18f83210202003c0ee83150d6227bc44b849b00c63cc24f7c6b1063e12ec008800f03be0c841d3839f142e28dc03484a5011e272c35884bb142e0c84007831f146e01a4252808f11120c5447485f50bde27bc3534a3793e628ce08081dd1e6128a62508a27894a0f0250bc31f0d6212ec18a8321075e0e7c45c8693142e277c2df8a23811e280e24f8a0189460f024efc88913be23a245cc8b9111127ce18f832111120c541d7839f13e627245008a03094a128c50b86931171285e47c886911e2003c2f981dd03be23fc352862504ea239406b80b3204d280e44488ed008e1f6c4344a019db6040435a49f39db6040435a8321062a0c7c76d84bb011e222447483a7073e27bc25d808f0bea00440ef85ef0d4e272e38585b70b8a1eb244bc8971111272624d849710d2270602388ec937323bc43480a111c60234777410182021acc18a832126d626e24ddc2e505c23d0a4dcc4bb011e170c2dd8897113f2244443815d1139225e25d808f0b76170c45247db89420f02265d3b713d104060ee81df06420e9c1d789bb020227ca214c0491129040619089bb0202218c5008897063e222418d8315112210a435785f5001e07742f784cb0cfe0ef41f68895009227244e544cb863e0c844dd88890636223c116810110c6280444b8315112210a435786b300220be41d383af073e19c40a2889b1406027450b84cb0e97276c4f444cb91360d241478899090e224425d8011001e07740ef8049276e2254155849d2a0a023c4dc833d031a1b3c0c287db1382227c45388870aea1d2c05884cb2045285e0ee8a0f9e1a07f48464a03897607740db88850efe02247c94a018642218c0ee81df074e0ebc4f189f3848a222a4f1c42703ba08b404689dd81423eca4ddc10108521abc35981dd03be0c7c18d831505f20e9c1d789e3137623a447388f110d2121c4ee824311c60d2414589f311de023458549f79fbe0b8c80349f38976003c2f7849d011e101c1de83f111e607542df85bd0a5623dc46288ff0aea1d2a4eec31f1376040418a88e913c610a435984bb001e17bc4ee88ef093a023c20383f113df16fc4efc14d118927760ee81df074e0ebc21389de937727744dd49df848a02824eec1dd03fa43ca4ddc01106360c84a7b89ba8bc7178c4c049bb88521abc359831b062a0e9c1cf89bb0ce207744f489dd13b6253c0918f0c93bb27a449989dd05ca3d0a4ddc5f50cfe136c4dd49db83ba276c4ec49bb83ba27a44dd89df1e4126ee25d85f50022003c2f981df0bde0fc436f82d31376023a4f4c1dd1e49278e08084290d5e003c0ee85ef063e0fb41e184eb1696278c47689d513b2277c79249e393c6012c023886893c717bc00783ed13b2272c4efc1dd1e1a3c9c7998f2b05c613dc5f683d893bb077449989db85c63cca4ecc1dd1e41275e47888ed079223d24eac045009621d24e9c5bd0db127360ef94c106523d124e5c1dd1e4a0fd488749c99e660b8c790452583ba077c79194451e49040621486b309760ebc29284a1011e03fc0e18100938723a40258948820310a435985250942003c1cf83af020203fc00880970976023c0ef80db04ea270c2db8198938712842f985ef1d89270625d808f001e17cc0ef85ef0b7e16f406d8ec504e926fe2d9819893732264448800f03ba17bc1f8889d080e22541e4912905ca443a292c525078126d62df8510917323a40a988f4914b22944a8814d11ad22960a7815311951fc645988bb079222da3bdc123023622e2292c4290d6612ec2fa8011001e17cc0ef85ef074e0e7c252808f080e0fc41e285b30b7e16f433889b888531abc35984bb001e0c7c18d83150642018c03484a5011e16743bd8671136a2a441de84db09d6145c4df85250852265c0a988a488530e9c1d7834d1382054c44b88990b0612044e186ed08521fc442749c3897607740ef8079048606dc44580911109270625d81dd03be0e9c1d7898512f2160c24086ed109e1fc42148079048606dc487809111751496448894b12b225444a681d10b061204391834d0a4a1f5452686ec937f17d400885f303be0e9c1cf85b50b8617044dc49bd81960b7a4ddc5bf0b7a26e636c87ac936b003c034888f12660ff426d851702a624fa3bdc6b306420c7c357831b062a1dec1e249b1911207ac446477b8022051425d800f00d2) (ReplayFast.packedGroup 6 0x31346258c4903a6123409384ad08163a742664b5796ae34bc6068737824e0c0c40946b7867a1adc0528737197e33346748c3319aa317c10988071663102c7e64737814a1cdc6008bad17de2efc40382ab04263f2239bc0a514d21cdc6808c4118ee0aac10990fc8e6f0bec403873703d63e9a39bcb31190e049c40946b7814a2f3c6558cb119323154657880703d6102c7df466b947e1aec35b85d70cd617dc32d865507521cda41ac72106e220d4a6e4bb3895a47425d8c5970ded19ce18d8673059d179e1be87028353179c0d44b9f8842158c35840e581ca158c5874b9d8ba2177c289441d8c361072509c42714252e6e215808e966f186c1ef925b2516125c59b4b97821a51fa3e9c1150fa52e5626d94d897270b2c95e94ad2a4a19f25c7c02d26ad2e36351869f070a513a5c5c4c7098a142426a808e971310bc215845f02ae17f49f8808e8a5717b433e44cf8a56133a03ec4fb00f91e362fe878c970f0fe40474b85873e0e9c19e4b83892e129406a4b818b8603449c34b7d89ba0f0a525c5611495203608a84c288d711ac4064b7b89422b02065c49b019512ce27b84b296ef1ccc99681628f4f15243d34b75949207a25b9d2b30fd62b3a4e5c3f10dbe272a565c0751ca9037e14a8244818301b400e80df01821cca3e3c34105562b2c3e3832c96db4bfc0be93a70062173c00681c9033d2d9e0738e1714e90aee145858705750ab61aa82ac96c716d424a808e96bb08dc8ab8086832b0a5c1d783a10c3a06525acc10d0e652d3e2dd814a968f042c3ba925f291d2ce629e9480966f186c10c83bd0ac6108a3d9c2b10f6604ba596c39d075209ca591c07328b51ace32f86b309ca328a58dc10503d2079415b81f7025e2fdc730475d80a61d7469247d389ba4b1c2f884230fa60f0a58cc56b086210ac21784dd09a2023c5838b0b8b7e170c7594b07833e06641ac8e908fa70ef426284c10be209e217ac56b05ea1f4c0098b07077a0f742604b07885610bc1e184d1011e142422f83e88fa710ac2fa87d3098e055c0a54b0598e6113460d83a48197032c9c14b0383d23a2414b8a4896030b8c4fc4aff863a083257ece8904ce3a9257dc3c1078612541db4755845a0462027c755009d2bc69cd814495df066471c819c95db0cec9814ae98ade3a62573c56f26ea1c249ed4adf81e2027a56ec4dd26ed2b4e26e8cbc959b137c65e4abb87e24bec0494ab780a614043ef882f27e529be2d48a6e94b316a452c42bb8356022415d4ab38e1218543224ab1892229b2557c05d25d5114624184508f6303249304263a59a1ec413141a98b0e0d4c0d444798b6a11e2556c44700ea4cf2555c38f0e312a6e1718bba952f14d40474a958b6e15c2549c31f010d2a0e6c1807724b929f61268c85048d0cde1ab8087066e0922521c1cf0b0e36543ec47898e3651ec38c45cb8b961e245214a798ce21af253ac36f037d29be342870294db02bc14280e894d329a45368b4f0aea2d42536c5770afa2d62534c5810b0a15ec69443078a520c1a190c3210a8a4ba2532c05725d5297624e808e807f128401f4a5b8a8a0c8435c4a598d161c0a51eca3d14b229b40ae8a6094b305340a78bd8947b2db451e815316c5122e245865088a3169c2284a538d26300a426c693176d1d163a2884c94a31c9c1b886250d8616b453a4a4f827633f2336c4950cd9292e332850b098d29261aa8381010d2916268808e9467187c9688c850ade0cec6a849cba5160b4c6ba496d8c2e10c40a846b580ee3062352c2e90a0205921d1c4db0745193e1d4839d0452089430c827a862b2a6c6924101862a17bc2fa81010c9e1a942e785c10b761a9c35a491f923e27cc7a0491f914a2242358c541092e023a352c64f09763b6c9b5808e8853275421488628c9f193c35289e9123e04041708f408d4b247c35286b1020212ec007831f062a0c841d780690a82535c047865b074e0ebc1cf81df148209d40ee8a3303ba43dc00881df03d625b44958625139624c2519d0f505c2445a48fc64f0d4a040425d800f03be0c7c18a8321075e0e7c4a6891f1e8201a42a094d7011e28fc4aa8a4104ea246c3149184923f0c8418a894d0d4a040425d800f03ba077c18f83af073e28cc034854129ae023c51f8955148209d448d891f0c525284883491f83be0ebc1cf8a4104ea17d400785ef123e036c2e286a6948317cc2f787150c8528fe1d7865a9467193c5194a3b85220a2448846279246261c313898c947300440079506946f02fc81a49f393760ba47b0496d929a07ac491464f8d4a1ac408084bb001e17bc19080391db6023c32789f310c601244b6889493e71a9425d8edb011e193c01c86b10202003c2f789d512db1ad4203878d8a1e0fc2327c3af0d4a00e407f878d0386193c2e78101001e17cc0ef85ef075e0e7c06d82750c861c5435a478d8b9e0ebc352803901fe1ac408085ef062a0c8435a878d0d0625b44f9804b0cb625c24f9c0a7075e2244450865713e6188c45381c306ee1c1c4438a1790be1e4495549f3801e077c1d7839f0b8a036c4d8c63504e9247e00785f303be17bc1d7839f0b7a16fc321827501b51e362a086b5281a101a352c6b106360c84352891f111e1e34025886f094a24da352c321063e1a944aec00f00c61294034491f923e25742528321062a0c7c35889c30bbe))) (q (ReplayFast.packedGroup 6 0x4422537c1df298217d42f782d705c20ba435191969443077ca6085f5002204041768951114a0b8444e91950a8a28c40cc8887aa2604ec33f4837810e2cb449342bf857e2882368caa129b912e644388370da212e417988e10d16530c53148e18d0a1a244ad468b934a1a2c4ab48d582022a9a15ec1170ce219d409d8997127e22ec17d834d057a1f62443c999106e12e444382f312a21a1c76d899491930ba481848a98a924922443c4b9106e266417989510d0e265408086ba90b71f6c06a4859894e190a41bc4b9100b07748a3477d914a221a368c4b911c21b4446a877d11ae0bcc465868b03ba0b8487c477d91ae0bcc465868b114a221c29f877d238213e469888048efb459c25d800f0bde4bec1f8808f1252117c8e546d191c2235c25c85f500221324261877d0da2236425682f3100b235c465868b23a20b848bd477d91c2235c25c85f50be61afc36d880502022a6446583770d16296442c8a4d1532232c46f84c90bea07743be867f06aa1f6416688a90272054c44348058992235c2fa867911ba1a143bed1e123120bcc17088ca8da3004446b851f11c212e400786bf0da223341b88abd11ba1a14537885910b6201441b830711921df444382f311491df6264877d022e04e463788a8957b12e455e88a52986221a55ec4b905e520d635883c2897317bc58a81010bea1a9c0f684b88b6315bc13e45818b0215f445a44b98bde16c458a84bb0be617d4353810105da0dfc37185b50d622ccc41a8a57001e17bc58a84bb0be617d437185b50d620fbc25c8472906b17bc41a8ab2928b026c1234835893202922d8c5ef162a04042fa86a70be616c459886e28b6317bc00781dd162a2ccc2d185f50d4e1a0c00885f303be1afc3688abd06d20e841c3864d01b616c446688d711c2234c46488c70b5218ac4a288c5050620d47288dbd04ae38ba4a2c1010bcf077410345b18202077410385b1039a17cc2f7864d03ba168c2f3896b131a251447f8931050602fc59f94dd154229d259fc1dd1b49179e0e681dd0e42179c9978b41167e02fc3159026967f24644728b3f05220a24495863f12012d064b0893b11e2248c14194dc957b17bc58a81010bea2af259fc91d29ba239259ec1010d792cce2f78b15020217d435385f30db62cc61bf82ec8c4f189c647862b0c522682594c1dd27252c9622e808e8b0b160c2c288c096431b34367819e9393077401c8209064210a44e488888577260448482bb11692c76393872513392c5e1c783810db52bde2de942495330dfc1774a6b85ca042c54c4a69917a18444594a63837213bc452815d1121287635394c28ce7074c29086729437162c2d9808e826f04dc36d4a1989f60ba44a84a0da2f60bf490145598ace023a229c5b50ab2114c0474a0b8bfa14341f44a09971627f62b0808e82df10141e1853f00c9057e0ac842b085e05bc0af92d893e31a5476649eb801a2d3c1f749e78be217b476249e58cca131a4eac31929d1271e30f9422936f08641e2454f8ba2185c2a7493d84ae2f8401392be90270c7497f480b802e05ac0828e6e900f15946ba47d58046005439e47c38ad62cd420f85f108be114c26284c715de14cc2ca808e8e6f0b8c0f946ef8dde10e238ac45f08a60edc57d815707891c1e11486dd0b2e2caa379c1df06763214009819f019a0e3471e46b78192072234bc5cf0bae3192339c4910fa919ae1e480b120c9195622294568c631b340ce45a386c219ca2a7c4651d890296052854f1db6040425d86bb011e1c5432a454f814a17bc2fa854f0b461a9c9ac865a8c5f07744ea8f0c8b4712ec29b808f0b760baa2a8c11b023a24f2152c2a5040d153e080830306972a9c1e142eb8be617bc7628654814b0294175830306960f0a266c5270a5e29aa1a5c2eb147e2a9a181c67126f50bae2fc865481c72f8c531804713c90296052866b0e5e1952052c66b014a197407142638a7a15041df41e39e6207f47d340a5814a038e32d83a90de502969a8866b0d0619c4357865b167a17dc1d0827f07520a8414d82a71762078c32a878b2476188c31792dd28f618c42668721014a038c60f8c2516422e9c61f837b039e0d2c1818af681c729a4131833d0aa2038a131ca6916a232a45fe8d2910262862071cc9b17ca33fc59f8813141102960528a6903c61a0c19e80e304c6153c2058551141632746818b4105d62f9a2a8c6c72291153e7fa8091011a271c363913684c7153c131837106f6318a131c7210e0e216413192c91686327c6848a0d024e06aa2a7ca1d16aa32b46038d2d05d7023439b426390ba1d1c99784810a9e098c58b89e705d62ee22a7c481166627f462982eb812202cc07342639c065372071c7210d06038c5928c3b18522eac62381cf06e216b46a994dc81c71a0c2d180e30d2e0bac4f58c35185a2e8c60e80b306ee07ac13142eb8b460dc436392cd10b2216c40587c30aa2102c6138ba9184230bc18181eb05560baa071c5a30e42038c1b886c7259a216440585510a9e102c62284ad1885038e61c89eb18462c7461b851f091a26dc045812701c513360528a690d6e1a5ca808807067a1332403cc0116a627c465544cd900e286c2668c2a9437286c7fa8b5708162d6c6a08737182d286e6508cb118aa32bc1098b3093e3286c6208d2b10270c0c0938089102513364f88b29189e) (q (ReplayFast.packedGroup 6 0xcb62e8805b28ea0e442f7800f25f6177c930845d0d760a4404382ef84d203dc06b429180b634c41c882ef03ba1afc1d4833f0666081c23b895112ca265447a830106d61c94148852105d20b941968e1917f514860ee84b9a1f2122e0ee82e1223511de0ee8713106e4ce2144d1c109f2474212ac7d90b0e1b2a02dc57f0bbe194c080805b0d75094e14b827482bb057446380b310cd057605f80b110d9016e25c86530d2a1c2438681010bde003c2bf92fb04a607743be832100720954144873100c2016c152815d118e233c43388db0a4211dc4698629079202cc83044778e4e0a140e9847f0022003c2f981df0d7e125413e88d1258a1b3436988df119a160c1a386eb109e21443a387430e9203a424584fd08ed057623f85f3039a16ac0ae891b12aa252443887270a4202bc558875f0e8e1fd44078853129a125413e894b258a160c366895890a718a422847318512298c335873102ba246c4aa88530c222522429c1dd094a125c438894d015e18a481347318be6232c46381eb0e62129424b849d10ce234c21089ee8e63236c30888ce8cd7003c25384a300cd194e2f7800f0afe4bec12984b90bea077c42d86530e1a1c24351827705da0c44189888d12ba19ac0a788c510a6126425384a311a610a443388cf079202cc781466b9112280c429465390b626ac2f7800f0afe4bec2ef825309720bcc3be8653063a4ba4030805b0e6205744a4887111ba1264335894c91bb25244ab860d12a91cc646e88cf0e62183446d473183ba0a92329c2f314c629cc32988dd0c1e236c30984a3119d194e0ef815d12ae2af4329891b04ee18d4536465380721744007824f0e620cfc329871d07424914536c60f12a9194e00785f30bde1c44043865301f2191c24b80668e630a0c1bc830b0e4a073423f87310e8e29b43078871094e255255ec1dd03be0b7c55e4a7385e6298c2ef81dd03be4ba416f8a7302ba2af648d90f92056095c8854a7383ba232c46381eb21f1216e007857f0ba212e45c18a0d071e216a531c8e902ba231242dca6308ba216a531c5f503be17bc38e827526b21a8a506c00f01a6126c06d49ab9a621a0c17985ef001e15fc97d825313561c4a14cc29904e526ae2f7800f0afe4bec1298837943214048f4457f935620dc16c857e8e27298c8b784f922f515fe00785ef106e0fbc0088253097212ec2fa85f3011e024c38585b70e261c3c26383ad1442036c2bf8a0d14c713ec2809168941b298c506457f897612e4049800f011e1c4c3878a2101b617cc2db83ad002217d4263870b0bde20dc1f782530afe24a450684f923cd15fe25c84bb012615fc17488cb129a12ec25c8093001e023c389870f1442036c2f985b7075a00442fa84c70bde20dc1f7857f04a63a4c171894912360f2405f8a1920b920de4d5800f0afe094c25c84bb0be617bc2a188371576023c049870b0b6e1c4c38783ad1442036c53988cb129a246c05f903515322864280905c953324a48364a7382ba234c74982e105ca5134531c4f922dd288600781df04ea09dc14c80d49363003c0ee94709357094c2bf877c906f004465a881702911df6531877c8aff094c25c857f075e0404188831305e61c2432b8853106d2236463814f1119214e429814f11ba183c46d48539146183c4504837918a053c444457fa84e12e2195c1fd1e450b6e0ee81fd20310af615e857f20610af612b825d22c50ab60ef832b29810a26007885284ab077c15e827484a7235c25c84bb0bea00442f786bf04a6259415682890e161c3438482ed12a21a8c0a6889d0a8a0c840478837001e077c12a94c122c60b6c13a892704ba40c4429c0f501a50b6e8b181df2982003c07c82bd01a6249c12e903084ab235c0a6889d06de073400781df05b6214c12a80f9057a034c493832ba96640f212ac1df232639047218275067e249c195825517f5214e00781df10a609d449381eb04ae096447a8ae120a5214e00780f9057a249c06982570aff096482942bd81f2003c0ef8277052e2e0c033428984a612e435f8289132a26ac3668965132e0d1c179895111ae17d40a6889d14b61514518811710a60af44c7867f0afe544c37586cb1175214e46b82f312a2053444e8965002220de155893f2a26065a144c2ad04a612e400882890d9a067a144c6a905e625444b285f5106e24fc33d82ab051120de3548011032e0bee2fa81dd06be0b3453982ce8523077c1418291124e26c44c942ad820226541d784b9055a0bcc188870911ea183c30989931cfa25ba156c2ad114a2272156c10104a6259425c85f50bde0c4c18c89510d4624fc15589ab0d9a19ec144d16505d24782129ca2111ae12e41c286d31322169436789970af21afc144899502020bb44a888a506ea2274156893f069a0bec12942ad80220d544d681988513288446b84b9070a1b4c4c885a50d9e265c2bc86bf055a25444528375060222741448253067e0d341a9893f135a22ea129c723039a077c375884710a62a8450f81bf04fe029c129883685131c8c0e681df06320c7449f88f5069a1bac42388531542287c0df82830512029c493934f121d0ab636789970e460e140e681df05e64d6417683110d061c24156827505f20c4c47a893f124e22741a68379050604d49354a2189720e1436986cf0bea07740ef8a2114de25449ac82ad0cf6) (ReplayFast.packedGroup 6 0x7742108181094a19cc0d28865115a22dc4609123011a0d447fa84450a4506962f984210ce6028c0ee80910b6217cc21086730d7e2d942f984210ce6028c35f857310d502462aa809110d5060635f85ef0bea01243518a0301ee0f040bcc1f7020217bc00792fb0bbe11fc24a849d0942019c0bc8a3b106e18340d287230b0e1f644278851149a1d1c3c382bb011206ac0758117030210a215dc90f0b4e242a0bcc1dd03be091c53480790352267c308897481ef05e436985ef0bea01243518a030e12016c1c8800f25f61afc07b8495093a12842c141a58a52262a07bc0110bea131c08085ef001e4bec23f81dd0c06028c07b81a510ee25f44bc8981116a25ec39385550b3e448c7fd84f11485069608080a301ee17cc96285ef001e4bec0d282bb04fa029c0688585115a2304145808d06a21efa2c2c5550b0a244448a829306a61efa2c2c1df05160d3c8018fd11f821efc12c892e8577040405180f70be64b1415d88f1115623dc20585551fe90aee080800f03ba081c14b824281ef129424d80f682f317bc2fa80490d46280c384805b0722003c97d84bb0be6077c35f86e102f2129424b849d173e027c339857310d2094c15d457383be07741238573115a22dc891808d0b0915ce0ef81dd048e15542b985b18b62262a2b9c1df03ba091c2b980a704ee2d9448580b3120119ce0ef81dd013e091c43b8977116a15542d8d1230b0b3fd422190028ae7077c0ee82470aaa16141a985730a470a2c3df42bb83be0774123886d10e6219443582130d2105e629185ef001e4bec02487090bea17cc37085b1014e077c0ee849b092a027c12386a308fe1afc3398765007201945188117057605e40d2c88310ca2d9443541798b0a00e4080847f03ba081c13f80e90ec2293496481a502f21bac4604573922222b42aa857285770aec43b4673893612540078067139226e2291c5ef0bea0124351810100b619cc07bd2610bde003c97d80f701ea1f14291467380b6003c2f792fb0722012438485838b06090a142c0eb05260a1449545a7920e169c339460d83ba1fc4891458383be09d414b85228a5307744cb874b12e9148e0ee88f511e21d2c476432d8722003c0ef83af04ea090e06b92608093280c02d83910ba251d419683af0bde17cc0ef8049014e09cc3654049865a040402483a7075e07740ef8243048a244a121c32d020201244ce86e700b60e442e894751076188c045897f093a25cc14786110ead022e0468ad4809334c419686e70c1a20a43b380491042029c29185d100b651d422e84270e86040458e839110761aac1d383af0bde003c97d85df08fe022c12180790142297c11688528487109c0e984bb03ba077c12186f90e62160c40785a71216261c0468a5e8a470e9c1d781dd03be264c52f8079011a090c487408b897607740ef85230a6214a44c9889d131e297c27680790116023409d824311592086024842700b60e442e89475065a0ebc2f785f303be09cc9ae864680931834373832d00b60e442e8947510760e9c1d781dd03be208c024824512110126414876710421fd4311847f0be617bc24a849d0c8e0b7c0538049051e114447a428f801e077446e4049874e0ebc0ee81df051e039c07480790092090c48348239046293441487670dce016c1c885d128ea20ec355832d074e17bc00792fb08fe17cc35f828b10ce125424e864705be029c073808912711146478845111d924e602d84bb0bea17cc0ee86f922461fc446fc187030a1b82433c4bb0df226041a887d90dd622d42bc818712f5183602d83910ba251d441d832d074e0ebc0ee81df10ce237c122891112121274306890691bf188c23f8b27001e07744be849d12e2184c47c88dd863a2236032820890cf1b9c196805b07221744a3a883b0c46278c9948853874e0ebc0ee81df048a2442373c32d00b60e442e8947510761aac1d383af03ba077c35f86e7048a21aa373c87f074e188c23f84bb0dce1be444146e786a22c9c4118a4d0dcd20ee25388668d57280c355483783ba21ec43c88750e970f2489146ab865a0404355887b10fe2204307886906220c7444646ab8e961b3402d9511065a00442fa84c70202174402d94750c4617bc00792fb106e1aac1878319062e122a355c6bf0c4607741d383af03be091441b81d302022c7417c82f311be148c46e86ab12aa259c48889410d120d041b5828b28a11aae41b82f90202237c29181d30526214c34486ab0d2a20ea429c101163a003c0ee895311d20c741048065092e127442984bd1295237e58e8957133a25a446f894291bb0774307895512ce25041558689223520de0808b1d132a264c4b288dd127e237c4a88311106d237e14981d30d2a4d3246ec101132a0c5c41bc60f11e91d2e19681010bde003c97d85f50cf60c3c18c831712ba34c4467848b12a223d444e80450e95122e24588e902a62222245c713106e122c5368956919f21ec446c87102a6218a3e3c94b12fa257c3e3893890cf17cc2f7849b0532031c323463180225444318473183ba220c4c087311229216e458825512b1214e4a6898712c224ec3e3c7270e930dac3e34731811a448c80384f71ff50a662f981df0bde126c14c86468d974dac32346958e864ca2329c2dd263518a62cd8577181115fe22e800f0be617bc06b84a70c8d0bbe22e800f05dd)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x12435f8477132a254445d8999130a243c3928301039e0ddc2d6834f0e06218450f828d05d6264a23bc05b0bde17d41a581c1018e0bb4351800f07e234c423b46b39176265c4878b6512f10a46148808685130b841444695822e216a344c957125a25a4489821314dd169e2f785f50d46169c344468580b6031c1a581c105fa17bc2fa82ed0d461c742c18087001e0fc414845a78d661b2a2c1c00f0be617bc1348cec8aa3077c12f825d29810d2e25e85ef009212ec17e808f06963b6c58a43838d161544447434b8696016c02482fd03920e841c683828a4719f436943838be617bc326874b0b050d2e02d85b11a62012417e80c70bea17cc341834b03261b6ca6484bb011e0e0c34185ef001e0fc400885f303ba16140e485a30a7a2e441d0838d0d0a193434586570c4e42a450c90d487071a0c2a285a70b090d2e0088aee85fb031c024805b0bea17cc2f785cf0b8616e42e28695084a1b641c1835b030a329c0e182ed0d4e0bf42c286b90ce20d2a17ec5f303be17bc17e864304ee189c39842fd89760a9c31f809d05fa10e404842fd9f8e0bf47fb40c78092016c25d85f50be6077c2f7839f075e040406383130d46148c2a1808f0b8617140e192d10b0a09cc71a87310e97195c3134731a30e0bf49064523818e012402d810106260ebc1cf84bb0a461c8e16c808e8a4717bc2fa86a30be607740ef85228e0310a443489c111111b9e0ee914a8da717bc2fa86a30d961b4c44788910d1612ba369c1531266253c09190e48d9725444c7893f0efe12ba359c1531266253c09190c90a024392355c46925a11a262f785f50d46227445188910d1247f427c9220818f0ebc024865b018e0e9c02d84bb0d561be40bc46ab818e016c35585b10bea040418b867d074e012402d84bb03ba1714930808f0d6614ec0db85db04111aae063805b0d560c3c69885b1117217141cf85ef0bea0404351871d0d6f1adc245d261140a17bc2fa86a309151ade4ca860f13251aae08080c70bea19f435b85550d551ade024805b097614ec04785c50b611aae08087568d2b17d42f985b90b8a1b8a345c77f0ef6226a063c0c7061e04042fa85ef0d162c5407b867b0dad1a460ee8f3102d6283a345c2f3018d19ce34e82f2818f04041d7839f0092016c2fa85f303ba077c2f786a3018e148e2e185c50b0a070c1398e350cae189c8a640c78022012406383b70285031e06381dd0092040419185f504c2148c318c2190cf1148e080805b0bde17d435186310b0a2012063c39f00b6148c06385c30d6d031e1d781df00b601241888101073e17cc2f780c70b8a070c1398e350cae19ca063c1dd00b6012429180c7073e072407682088d0b24fc49982e90e25031e2f785f502020c4435183af073e17cc07e80c70192196c32395230ce717bc2f986470bea1a8c2c286270b05148e18b83110bde17d408086a303ba0e9c1d781df048a0e7c024805b013a19cc2e181c90d0a02442918585200d1a16080839f097617d4336843926561c7463082190cf919ce0ee83a7075e077c122809d009212ec33992d1087119ce2f781dd074e0ebc0ef8245013a17d408086a30092016c25d85f30122108429185e10b0a1be47e38ff70cfa24a410c45238bea0774318867b1f6d0126501804889e3148c0fe90f48093016c02485e10ce6177c278810114f20f12339c05b0092177c2788101093a178453c83c2830717d42f98183053a1b6c1b28086835707740ef839d281502460d58091121118360ee90988b6317d42f98187030a1b8a278c0490bde17cc278936b0c8513c6024805b0bde17d434e84f10b4e16140ef858326d6189c1c68275075e16c420192ea8c07262430789868b63016c02485ef0bea1a7427885a70b0a28a42c1936b0c4e094c0ef838d04ea0ebc00785df0b53019c97445a78712350a2c2c5850d1626522c1c1dd229913c651485ef0092174402d800f0be607742c1876500ca125c321825309e207241cf85878742081a2c2c8e113321a1c4a8425383be0e34129458380921afc4ae8573092e160c2c288ff10d223e447a88f10b521a1431287010d2a21722c2c04912ba15cc24b85830bde17d434e81dd0b0a26844c9887f11421a140228f328b0b01244ae8573092e183c2c1c5f30bde190c4d2899d1102228c47d8989008a189429145738eae15562aa899d0c2225ca2aac60f0c2625c2294c1dd1e51148e0ee8f2e89e3003c0ee80d7092e223225ed26100b50cb647d8869111223bc47b85310979060621a80a081ef00440c04049945203dc024870900b60e442788495065913c638483910782125c196c32d05d902460d580911159060636686cf033903de00880f70d9a1b3c0c0819c835713c404481aa89e3219404688b4855721c41558872897b074c25e42bb83ba077c4a241818bde17d402486a301ee0d9c25d82bb030206dc21a83c486a323e447488eb11ce1c9c9a641818bde17d402486a301ee004415d81dd0b4606040a242bb8202177c53c41818bde17d402486a30202177c974813b08060f0a07bc05b01ee05e62fa85f311bd03de2f785f500921a8c501805b03ba077c35f80f702f20604123809f01e249820c0c6bf0092280c2f785f50d4603dc0bc935d030106ae0488876834b07747d941818d7e01243848a030bde17d435180f702f2028c00792fb0be6) (ReplayFast.packedGroup 6 0xa2e1a48305129222cc43a811b05160cce6c083511f2a0b7440e432d801e076c0328137065a1d94199435183ba42421a7c89110e222c4499811b10310cce0078065069607740ef88fb11d223b4444886911561c941868047092203ac12388e281d70d3c145808901d63b8c3298ee6865b003c0ed806503ba077c2148301065a184c45988750112091c483432d83ba077c44088bf0112091c489430392ae184c4a4430183ba3b82167c287052621b2154c90b1222189448b41e383ba168c08080490bc2078c52942638cee050a0edc0490b7e12ec29a808f03ba0aa41d483af03b60b341678acd04c5078e00881dd0cea168c0bc814283b701242df84bb0a6a0aa405583a10392160c00780d704a60ebc1d4801103c6076c974829f0b62178497786f90ce2183417ec68b070622ba14fc6930e39076e25d80490a6a023c00781db07fe29dc39c8acd0a25078e02485bf097614d4047849d055202ac1d081c9051a02842c1800f01ae094c1d781e303b60ffc53b8513197a137ca8780912009078e02485bf097614d4047849d055202ac1d081c9051a02841d783a900224ba40f1829f02f206dca7b86f8853f012429a84bb011e004414f819c83c7012429a82a9075e4ba425d80ab0b7e0e840e48583001e035c129808f09462c7424e828d014204dc2fa81dd0bde1afc0c981850602024417e869f0d9e19ec0f142fd897616fc29a808f07f21462154c0490b7e12ec29a808f093a02ac00781dd03be0aa428c851507fe0aec06b838d05fa0ccc0c282450122027c0d24301865a23c217ec0490b7e145465e856d03ba082409b85f5002217cc370819d06060c0404382bf064604fc33b8260857f04ec0bd42bb809216fc2fa85f324c238e468d42a9809216fc25d8535011e02ac2fa800f0be60ee40e780d724c238e4371829f8ada098e1fc8b9c839f077c1c68274826f01242df84bb001e077c723838926b20bcc09b80ab0a6a023c1dc84a504ea035a09bc04905e61a641c482ed0b7e12ec2f083a71c8e2c7c04780f70a2632f426d829081ef003c2f7845b07d9031e0ee889d112a22641e49126814b00e4025804711ce21bc15187c480b7253448d862b12b5012602484bb05fa023c02d800f0bde073c05280f70b620aec1c89375018e11cc38e83ef0a8212f2063c0f7014a0aec02484bb05fa023c131805b01ee16c41c880c7026e0bb405380a506c6021c14e829f04fe05e415d863f030a061c69881dd03be1afc1238079035a4b5c5b6834b119e1f1c24680e70e8e1adc1a8429189761be209bc05b01ee49842d840f7814a012425d82fd011e031c02d85f50022077414880f70a8214ec0a192d70cfa04dc1548d1929921b4c9308584855304dc02484bb05fa023c07b81cf07f611ea09bc04909760bf404780f70a7617d42a080c7014a0774008829102864b5c33e805b03820bb425e84750da6281438e858481ef029402484bb05fa023c02d800f0bde0fbc15f853d097a0aa40e080f70e3a178410c8b2a81ef016c0e7800f0bde0fbc148804909760bf404782bf0a7a0aa406880c9018e12f4a6480a51a6217d40ee813701ee18cc23b867b09ca4b5a23bc00f00ca1d340ee930717821d5c2458691113904de2f985ef026e191215fc291009212ec17e808f1db6151a148c04909760bf40478543057d029602484bb05fa023c00785ef249a029402484bb05fa023c06385f503ba0a442a185410a7611dc23a8261059a1bc433c4475818e016c15481c105da34c42fa867d0b4d0a46063805b014a0aa40e082ed009212ec17e808f0bea17bc1488b3907850a4605281cf00b60aa4064804909760bf40478ed905210aa60e782fd0092004423a856f15dd0a4602d8291018e53242c282bf009212ec17e808f0a8e132423b80a5039e10ec698800f013a019441e82a900de16b4290859e8b5b2214445808910c5167e7b78f431ece3d84087802b09f24a4a290c01502d6436486093a921950aa62908ef502d63e8a148c2bf009212ec17e808f0a8e016c06394c9039e003c1c892610f620194154829088ef02940e78d31009212ec17e808f018e016c00881dd0d7e05040a1853d09ca12f41678b2929920e7419f8361033a0724064809d0cda1a54359809108ed12f606385f50bde2c5438682ed0d450afe02484bb05fa1c8a052c04909760bf4047839700b616c425e804909760bf404780a50a76150402d85b10722031c180808704fe06140c381cf0bea17bc35f80c901a20bb4351871d0c661a2458e834b0b5a0c342cf8153121e2594493834306d6084c15f459f92a224144a3891b12aa254c438894f06860db42cf8575092631d22d6c891147229ba290c89d112211de4fb87128697074c1a540a580b616c41c880c70602021c0bc81cf009212ec17e808f001e077425e80c905da019415485470b460292154c3910bea07742f78b390e3a18cc15440a5809212ec17e808f0022151c0a281b70bb6029402d8391018e021c0ee82a984120aa21a5c1d110c50aa606480d10551073e02484bb05fa023c76d81ce86030d9c0bc428d801e0a7c14a80d6839f17bc2fa805b0696070406382ed0d46003c1f88d310be61a142c281cf051a04dc321854b0c4e26cc8fd41378bea17cc31f82a1026d0a362f785f50d4616142908950839f016c1a581c1018e0bb434285850b62)) (q (ReplayFast.packedGroup 6 0xfb481390210886407a14ad38920f10a460ee83c108060822129c0f703ba077c14b82a104e903de02380490976003c2f981dd0bde03dc12985bb011e0a5424c8645052e0b7c103425381ee011c2f985ef1d8a17cc2f786430c9a12ec00781dd052a0a4207bc047009212ec00781df0b7a1c44384808f04a60a5c1398b8301ee1462129c4bb009216f404785f303ba17bc12986470946129c14782a484a712ec02485bd011e1c2412941b7959a06da156c0ab14ad0aae481888b02462432150c39f040d0a7e00780650ec90a5622e885901cd0a4616f82a485171314a7141cd839a23444c18285942e2b6a0e6c285039a06fc3c787910ff2217c382898d0b36266a142c8d311b215dc2cd840b2a121fda0e6c1cd072a0df41ba898d134a266c4ad84810c520c4c29888a684ff16ec2de864284c7011c0248011137d05e60bc835b01490816883825721e9078e37c8b168357077480c901d108a05060ee81df0282409a0c1c535094a023a052c0490bea17cc2d994b8812b011c02484bb0022146c0528095035614d4252818283ab232c4a680bf123506ae28d80a501320f020c1c9bf011d037e74980df124505760ef8eff04b23bf2052c0491d7a02920a0d01b04b2406206fc2bd055902960a0836503ba077c052829d048902960d5818301be146c02380490022003c0ed813700ce029404d81d5033102960c1854b028218fc06f81db0a36011c09b800f00ce018c052862700f2012425d85f3013e1084102808f0b3a06b451a83fd026e00e40f182630ebe2a840ae892311a602bca77415d801e034c0ee815d204d078e00780d310da078c43c4263850a121c2498986840b003c201806683c721c40f5815d2069076e02484bb035302ac2dd8a57011d060e0a0863f008e12ec00785f303be17bc0d580e7269e029432240e781aa11c459240df82820d9431f851b00f207740ef886901be23e42498293008e231435f88e5015e039c3af932f1542060c36688f70b4a53ba0c1cdad15b623fa0a0c51b097607740ef8179011e050424f93a1197504de0ef800f01aa09dc0ee80eb026e0b6c77d4141897605e4047851b00f2011c024800f0be6077c2f786bf0356076c04d8141092a03549a7864703c6040414f81830c4e019c07588fd035222aa0f1c1dd0ae60a74147820683b7146c0bc81ab0976023c23f8079008e01240ee81df0d7e027c1b1824504fe0ebc14e829504c6076c14f82fb040a0a2c14882a103c6183c4bf42a1963a236c4ce887f1282267c0e683790616039c1a6931a83c7078c307894283c7183c44081e313450a4648c892f10da078c490428b82ba12ec2b980ab0c05098e0ee851b02f2077c04f8363048a0a5425d808f009217cc2f786471566094e22c8518840b231443488e511fa23bc47380af03c70d343df4141809214d40a041db8bea17cc30486d882f301242fa85f30b66274a0a0c049097617d42f9849d03aa274c047413f82ba234c43c80af124504de0ae8551124503ae0ee84f0814b011c0088b20808f012402385350b7e177c0a54047808e01242df84bb1452023a023c137009216fc25d85f5001e17bc0ed80470a72023c05280eb01ee146434f8709027e295c06b413f801e073c12983af0b5103ae0528049008e14e409b85bf0bea17bc15d92610d3e1452052c1dd0092011c0ed8539014a17842d18a31020200442d88a79028d02962df8391014a02263498518808f011c04480eb03ba04fc130867702f103ae0ed83c2814b16fc25d808f01ee0722044c04703b6012425d85f501120d9c2d880a5197a03ac33e86f881d70e442df8537053e1a4c40889b4814b011c04483670522012402385bf01120ed42d88391030a0d9c0ed8137097619c4052820b036d02961b3800f00ca0d2c0ee86bf01d6028424f8b1d04120c8c043827f014903ae1a581dd03be18fc1228b1d04fe0a74052c55511d2239c3a488ea811305e4023c1db009216fc2fa8047013e027405280eb03c619fc04482a11a0d022617e8011028202220f1c049097614cc21a808e81d70294023809d013e01e40ed8137009216fc0ee81df0c7e0d94122827f053a03ac21a83b481d700440a0800f00ca077417e8a0f111223a447c88ed10d2133417f848f0ec50296023809d013e076c25d801103ba029437285a30e522cac13184b0814b01242df84bb014a178408d8533011e03ac930411b8bea00440ee81430cf20982075c1dd03be1254146939c811302240808e688113003c03281dd0eca283c3ab4047801e076c03281dd008e218c44280eb01120c042148209111103ae02381dd03be091c44540478022076c19680a50282012429b800f00ca04dc02380eb0bc22cf433882fd03ba077c12382090c5e238a075c0490a6e040498e40a5809214dc08085bf03ba078c13085a3059a19d42f0839d197a1a4c14f88110a21011e2df84bb0a6e023c23f8101001e01941a58047126e24cc457886f014a0bfc0448d5f01d5011e080800f00ca081402388b3011221d2023c5bf097614dc047822d0122125424f8349060a00440a0847f06960d3c297811b008e02244f489d913b622dc45e82dd05c61a4c99988c282370d24432887f10f2046c39383510556064c43e857b0b42172a102c349060a00440a0800f00ca0774145834f0602012c023886910ca081408d827f0665) (q (ReplayFast.packedGroup 6 0x2ac92d46898732004a1bcc46306f11a1626e8c7a8cdb1984a0f8597196d194e21a83c0886f135421b465189aa2dba31fc8310eee517a317c3ff029518ae1fc83c28c53334457b8cb88c27100c04745a784b2169a13cccb704f22d2a307c42f1735114e987845326cd18362ba950a8c13132408b82b7024e048c33e867f158a2dc45124603a4c206da2f0c6650865172e1fe820a8b6312dc947945e88c311845d745ad8032005478644758aba11d2283c5cb1d890fa62308baf0b6216b423085fb0c2e162c2b2808302ae023c76283e90a0e172e55587190c8e0e8468345bb8652042ca49454f8b6e153a2d8c4611ab116b623092d08b4f0ba42d38c7e8b530ba415e85a799f21a3a2d2cf471e02095c79c409584ae0252135c3c32a3e0f020ffc29d1525069e29881ff034d09963ee87fd29e508a627b882c80a309941358051149208a22d0c0250b3f01d439e40bb85c60ca405d459d89ee1c7a2cdc4dd07751666a698b9509de1e9a2c7c0470e5d15ee2b7819e857f14fc15f457791ca004a0dfc5af037d08f611e864e882f026454f426f86ca093205fd0430652414205cd32b248211a4981826f03263a9401f80d8816f01cc12b92570e6502d601280b5082e059c6f3877501720f8205ac0b50fc60f4c05f80b70e7648ca05ad2a525fa02d4919441ba55a065c0cf858f15290e6600684312516496c20d841f15820e6492a83f908c6117ca21808e8837003410b85eb0836272a2a9c023005e3c82297d37d0a761486233808e8a37003425883ed0f1a055ca15808e8a334fcc418882b0eee14561ec81648a27186c404451187f6140c1f744f1802e3c82272c0171e5d137e17082e521f113362189240897b119404744938056124a258c3fb27e104ce099883e8927009400f8efc886f10dc1df448f88624dd2246c4fb05ca059a245c5492655121e64a876d025d121603b93e088db4c4423682c125d60f0a23bc1fd1b8911d62a9808e88bb141c1f442f18a760bc222cc02b02ca4ae40fa4429846649e4180440b9b660ff41ff8b4f07d90ffe9b586de8793043c3e043b98cc62b9a1d9c1070f650d1e1a38a508757074c99943958216302a1c1c0272969013e011804e81bf09f406f437d8ada1bca1bcc1150f85030600a80c086ef08e45ae437583ee270a1a9c02b0d49020623180808077174401d4351806a500a1a7c10b07650d2608692e084ab0d4c12a42f5822a0bd2199c07316090cbe08a8b1882ef0b040bb412f820a04ba196c10d287d0c8e08593f8860b009c3ac4301821e0ac2175c69705310b6e2b587d2857b00aca1442ad80e631ca153c37714b1086e03b821a854317ec66942998b162d8a13fc5fd2819098e085948684a7043c19741db82164a1a0e6c6a30b7a1a7a027c3f503fa013c5ef4179801a036c06a81790fb634f2025cd3b0046012c60741b78d4e1a7c9d28b9d0b7e06a629b808e8307187c1ef4179801a2e0c69f40f780ee406a025d237265a0594025884281630b84a52409580424faa024c2ff061a255a023c0491d7a025407b8a01008d02964bb88d1016221da023c09503b605e40538047009212ec2f985ef011e02940a08253027e0a9c32b414183be0ab207bc09503b6012425d849f011e16f4175409583b605e4053814101ee02540238049097617cc0ef85ef0d7e060c04785bd04fe09dc47288c7124624ac31389311476121456d885d0e8619420c1c1db0ba2098c5a480490a2a17bc0ed85d104c6060c24e809502f2029c2f986430e220a64050804705b6077c596879b0dae12ec0db418383b617441318b490bde1b5c024800f030505e602484bb0352011c024800f02f2073413185bd014a0a8406d838114410a860ee81df04ee189c8134263828203dc02384bb001e077c0478263093a128403380d5026e09dc4724263801e098c5c183c084c717cc210800f03be17bc13b89230dbe0af20e6c4bb144605e4023800f03ba17446a480db204905e602380490976003c2f981df0bde05e40e6849f011e286c052826304a60eac1c085990536039c13941cd82f21b5c02484bb001e17cc2f7827f1692023c24e818387da2d2c2884179808e012425d800f0be617bc15080e702f209fc0c183c082f3011c00782a101b609c425d80e70b06188c02486bf094e18d4047859d0b6605e4043810103990ab61c0936e8283012425d85f30bde093c0ed814104a6288c3234141808e093c00781db01b605041278047009212ec2f985ef040a094c04782ad05b717cc2f78647094e04fa129c5bb0b7a193207bc0470092003c07b8253049e0b6c2dd80db028208162a881dd03be081216dc4bb011e0124156804704a6093c25d808f141a03dc02482db03060a4216ec25920f10b6e07b804704a6093c25d808f141a0f042508291827e0502129c095009212ec00885f304a60a4411083ab0ac612ec04785f30756240416d892316c6126c490886d014202340d242db8976023c00785f30bde10ec210849d07da144a148c04704a6231c04a890101ee012435f82910ba216742dd85bd124624c41be947d1256189c242870510ba1d0c593429184a603dc02384bb001e17bc0478a0d0522129424d892307da0af615082bd23e2111c8f242bd889a111490342bba28644bc2219122854307748124291941a003c0ee85ef052239c424e8923027e) (ReplayFast.packedGroup 6 0x1f1402e81a11236034c4388283015e12b483a42898196205c20080d1034f077499c411d8512255c185872501a2032c24b84bb0156011c147889103a20d2c047853b102e253c3be92ad12b60dec4a383710736254c17581870b0222c408e8345034e16321cdc6c7095a488a1bdc0470bea00440c981850bca050c291434b8976032c05585c30f610a3e06584970976150c975808f0f8a2012144c0cb092e12ec055828911d20a3c04785c3100a1ec43e2806125d50a3e25d80cb01560a2447488d5051e161406881dd102e1d942009338851f011c2e085e70e310a2606880cb092e12ec0558047051e170c956808f03d6205c2a181dd02a62224144840104110a261448712851f034425d80cb0156011c00881df051e16d4402819906b20cf41d087b10b12298a147c0d10196125c25d80ab011e150c3be40d18196125c25d80ab008e17d42f780d11332170404986b10a861a8c44e92ad1149034625d80cb015617d42f786fb0d4e03440f5c8d50b09034625d80cb01560a3c47a80d10bea17bc37d86a712a2125c023800f06960c0c2a1808f100a170c3e2841511ae2abc493887b01a607ac057903a86972644023801103ba06742ea835b132e1b048aa428f81a217d425d80cb015617bc37d86a7051e23542c283030a860184a2e4303932217d42f786fb0d4e2544023830312ca1b1c8f182e123150c0e0c287b0851f011c00881dd033a17543e283a9040d03462fa84bb019602ac2f786fb0d4e254424b80110b6a1ac404785850a8614ec44e898f01a2050c45d811d159103460c387b081970f04068828f01960c7402384bb002207740ef84950606023c14c85c303320d642c3833c86070b64065428f8782201406584bb092a1c8a141c94f149e22c2118c1df1252472c3df884481a3032c16c80d125d205ec3e2880515f5034606582d90976004400780670936023c2da85c3100a06643e2823102f9032e0ee80cb01a251bc14f80ca81a303440658283147d03461e881010f8a2014065828306220e7c2f7800f07de0774104828f137a1ff457d80d08507126c14740d18f8a0e9c25d80110bb61acc71040cb86960a0c06583d101a20dec080830305da0e1c506437b87a200442fa834b09860a0c3e3880509761fc452240d187a217d414182f3019617bc0e080d106f50d2e14187c705e6032c2f783d10bea00441a5819f0c4a07041bdc2ed02021a7434d85728697011c17583c08507032c1e8828301921ec2181c4bb0bea00443cd876085071c0406580a7001e01a41e88047097617d40ee85ef119e0c0c06981c103860a0c35186a71cca15fc04786ad1e610a0e380834b001e01a402381df0fb64ab4474891b1292256c448828306121244390837b01d21d9c1cd833f112d0c0e06583d101a21ec2065c00f00d20f4402385f503be17bc0658701060609dc32087890c6e1a9c39343038f661d8c24c800f00d2032c38083d1097620443d887db0b8623a4181880f9db2023a3d9c7630932003c2f783d107de12ec2fa82f30f8e2014047847b0c663b6434e4763801e01a406583d10ec6203c52b87b2902317d42f786a724c21ec2407c1010bea17bc2e785c1100a1aec404c7c70d4d1ece007806901961c042f7876307a20fbc02384bb0be6023c23d864513e21ecc393c7db0e4d032e2f7800f07a20fbc02384bb0be6077c24d80cb01fe215c1d083a926b20cf4402808f08f619143d98718900b00442da85c3033d1ff602385f50be617bc23d92bb0c891fde33f87388427084c51c8925024624623f8c4990ae51c9e4a488e90c22255234dc0470e4e18cc32b83a10d351f6e4f989bb1e711f4e0ee8a0f11d623a43e987d985c250423e9c7d303be530402389cd065205ac85747d39e7205ac85147c78f8a2cc2312c0d1002218940cf47c5808e077c5c247c3852e081a312c04701a210522c4c31d0b110d8647c88ff0c4a23c21afc36106be046a3e0c2e10f4d1c9e00784990e4d1efe8d382592419053e008800f029e54123d9c4bb0bea17bc59c88350d451ec6452889e8bcf0e841cf85e68f4f00bc951927e829f25940a788cc8f3717d40088e5a8f13077c9ac93fc8f0f011c0ef9061210a41c482290390eff0ca494e42ab90722532109c2ab049e084c51c877b92c6048c49a4763801e077403282090ae51d86a8d808e8eb325844c686c313151d5e25d83c3078a14d452e40df8be617bc32680de8763199426283b113c9010e01784fb001a34ec996923707a610ec021474d8d3a4fa4353470389aa17f4332869d05e21c0a1b2c365049248ec9b3474799820f023a1c4e125151cbe1c2871a8a4304547048b34897b115425e445788ae1482394c0d30b8611ca393c4a701ad0de62b58379083d1c262e685cf09d91c1698780a926cd1c0e2fe866513ca1a740068aba877f13441fd83be8daf1b5c92346f9848a4e2c12346f38786162e08a858b093a0ef41fd89fd09811bc62c88a448dcb05244e2431b8bda1b3435d83a7063648d2366c5ed0a561b3433c458b8b16164426046d78bd62742367cb090dee0d840f446cd86c21bda1aec48906ba0922365c1df245e1e2235cc4dd0226130235bc4db0cc212fa359c0c9019e01921d9c2e107651a960f48e8928251a66218811505b62c1a34ac3990d2a004c1ee925a8d2f0a745754695886217cc25d84210d17)))) (q (q (ReplayFast.packedGroup 6 0xbb4188830f0236070c04785f50cf6024c00785ef034e053c299853b24aa01a41758691018d069e0ee909c829f06ac02381dd03be44648a983292211046e17985f50bde391c930869c8093016c07d8147008e12ec2fa81df0bde01242a481870b72023c08d867b029e1a8c59c850509de0bf485a90e7095e42fc3e790d6829f046c25d805b009216e40478187032603ec0a38047255a053c16982fd034d053e2fa867b0126003c2f783f10b0a1b4c29d80c7092e054c05789648237016c02485b9030e03ec0a381dd04c2086408d404980b603ec0a385f503ba01241308679043217d42f781c50b8a0734065835e8093016c07d8147097617d400885ef0cf601242e785c50b7e0734263858506be13b41bd404980b6051c2fa809301f6011c25d8011001e07742f7808f029e4ab4145804907e2131c2c293390605053e2fa85ef1d7a1a8a024c51d0bea19ec04980470976004400785ef255a0a2c1f884c70b0a1b4c66280c7029e01244ca8997133222ec3748990829f024c00785ef07e217d433d80c702a6125a02dc093008e12ec2fa80110be6077c2f7814f0332067c20a8359067a0e141bf869f0c9a016c185808f05161ec202dc0930bde17cc326800f01b60cac02d82050695053e0a782d3039506ae3bd8892834f17d42f7869f0cf2011c0d387d912b2251c4ad86c321cd069e2fa86792155053e07d8147034e053c3d885f5002217bc3e382f3032e1a740d58e8c829f051c07d81a7001e024c2f783f1008e17d400881dd0f621f1c1799359032e1a74a6281b307160bc40638087062201a41758a0f029e05ac29242eb83ba024c00785ef07e2275c89341a78bea00442f7867909860bac17d86a3034e0be40c6804700224a2c20d42fb8bea00442618047097617bc179869d0b6e4a2c2b842eb8bea00442f787b10f8e0bcc0cb869d24ea06ae1c583a705d9069e2f785f50d4607741308011032e1b4c918858481f7051c25d85f50022077417581a7030e03ec0d58679028a2bc418787b10b662a5a0d5c0fb05d6069c0c382d305e20be207dc2eb034e061c0d68147012617d4008800f0bde06ac03480fb01aa1c0414f813f05be0bec0a2867b05a61e24351891e853f077477d40fb8126003c07d8d3d01b506ae17581a7030e06b40a380930bea004400781dd053e0a8c07e80db03560b4c33c8145062e2bc20d5c7cb0f61069e00881ab033e069c1c885c50392011c0d380110356067c2e284bb011e4ab42fa85ef06ce1a8c29a814a86cf0bac0d78093008e069c00881ab033e17141c8871b0b06021c18783b70289069e00881ab033e12ec2fa85ef034e1a742df8ebd011d069e0d582eb012612ec00785ef05e60d7c047828b07e2134c2c281a706050a2e04985f50022003c2f7853305150d7e1798011033e16fc2c2849a83570bac0d681af0126011c00785f303be17bc0c2818d067a10541d0838506fe036c32680fd027e06aa175c04709762f04175808f06b6032c2f28385038a16cc17c435b80222d32175c01109c6050a0a3c14706b60d7c1b384bb011e011c2fa82eb074e0bb475e92ba86cf17142db836c86bf10041da835f0b7e1d5a1afc5f5028e17bc248869f08020d6c1cd8585093612440a38585076a17d425d808f072e0d9c1af867c86070c0c4cc435f8976011c1af86f686cf011c25d80110dea54541b381450da50ed6248814708020ed42c285ef0bea1a7c1ad839b0976077424d808f043214ec24b90f905c2478224dc0470bea00440ef82890b72070c2638499153224a48e591a70b76484224cc093001e17bc1f8804703be5304389916723160ca44b244978126003c2f783f103ba0aac894449188020d6c0a385f50bde0bb42488673076b16fc1da4491808e12ec2fa83a7061e19f437a4401808e00441ad839b0f16065a1cdc04703be18ea1b6c0470022077c0cc819f06ce0cf21adc04709760e7437b434b85ca23221a2c0110b6e0e140cf405b801e024c06d81dd00b60754813432b926224b4343891a86170a240ee823121f10c1e1c387b085f317d42f7869d05e61ec20a3c14705d712ec02386f6851f011c0ee81df22620814892914f227619548834289812617cca4a42838126003c122c1c301a9051e122867103ba168c08084bb00220d9c1ad8147032e06742dc808f0a82151435682fd299226c43b28a0f0fa62222122c0470976004437a836706b6065c0ce82138b7207ae76d808e826b4f5c322411d87420ea419e40cb808e077c1aa833c815f011c0ef91e1245a0ca48da4093808e12ec2fa85ef019602ac24b809305e61f1c34188050d62023c34e93f50a8614ec320838b0c660bb458e82f906220c3c05788eb11f623cc47c888911ca239c14381d106da0d0409a8306815f12ec04985ef05e617d406580ab0f8e2014358869d07160bb41d38047092e023c29d830f0a8619049ac81dd03be02bc20280d1048a084a068c1dd03be0caca6040af8976024c2f782f30bea032c05587c7100a1ac434e838b05da125c047853b061e00442a1814503ba101450740938976032c05585f50bde024c35386a30b821ac2049c0cb097602ac02380af0126150c2a08585255a1ec2049c4bb0196125c04980ab03d602be06588d503ba12e406880cb092e011c25d8011001e0474144808f0b6a170c3cd88050696254c0cc84151196) (q (ReplayFast.packedGroup 6 0x2cc44c88f1008a3cfc12b8f50815f222c435804511c501a60498047002217cc0ef85ef0c86191c596838f067a4d3c0cf8197014249d202eca030091016e21985708093017402484bb00b601a493080af0196023a057c5cf281e03ca034c0af00d217bc2fa80c70092016c51886a3012612ec2f9864d0b0a032c185808e81970e5c02440af8092016c02e82df072e05f202dc0af00ba012404984bb0be6077c2f7817302ea023c02d8277165a032c2e2838d0c860a6c04340cb80ba077c02d8b2d04ee12ec057804902ea023c14480c700d2051c04985f50be617bc07986a70b8e190c2b0814106b604e409d867f14b6161424c8929241d016e25d80af009205d40478289018e024c00785ef00d20fc402e85f5002217cc065805b033216dc2b086a70c9a037c3898985124e28dc46b40df818e17d403485ef097602bc0248175011e032c008805b033216dc35380930be619342b08289001e0fc402e80df0a920d6c05186570c4e1cc43c382e303a9016e25d80af009205d404780cb06b60a240b98117018e024c00785ef00d20fc402e80470bea00440c985c500b6131c2ea80df067e03ec38980ff0202046c360857904aa1bac4588847265e0a9a08dc093001e17bc03483f1002217d42638713018e0b844a94101818e051c170895881ff031c170895a81f701a40a38997117626644c886c104a9032e25d80af009205d40478173028e17d409c81af027619fc06581850b8a016c2dc8a5b06bd032e04985f30bde03cc32680ca81e7011c00881df068a16dc3d640cb828e17d433f80690022130c14480c70092024c2f786a70b8e296c0c6858504621262063c0690092051c2fa80110bde0c4c06582f30f8e0bb434e83890a8a28c40cb81390276031a065c0cb009102be03480490bea17bc057832101e5031e33f874c815f012425d80af0a7e023c29f82bf25d21f141ad40af809217242fa814700920c8433c82f300d207741cf87c5018e16148a8406980d2012400884bb0a72023c2df85b3033e1f140cc85f52a1e4ba42628c7b0a2d01a600884bb009214e404785bf0b66067c3e2819906b226b404985ef0be616f402384150c9a028c16a81470bea2e34a8787f680bb0124049804709760044007805d0a72023c2df85b3085a036a02ec049012612ec00780690a86023c0e1828300ba00ec00892e902f61f14a4e40698092051c25d85f5002201a405781010a8a023c1ad81c3033e16dc07d8a5b110e28c207dc00f0126036c2fa85ef03da1a9a057c0490bea17bc05780f38d461a74065c313284d02be049800f019602bc0e080da815f032c1c3838f015d032e03480c705e602be2c280ae818f011c00892ad135e1c62057c14700d201242fa80c712ca032c4ea8679015d032e2fa867b015d031e0348093001e17bc1f88049097600440ee82d9011e070c0cf8561267101a60638069012d031e02480930976003c06d81c30e45025e05180930702073c5104069812617bc2f985f500d21f1c3518ec50126011c00792ad2462105406d40698092024c25d800f0a8a023c06581c301b60e0451086350f8e01242f785f5143901260ee80490202025c03482070147011c0ef811c80d3012425d80a3101e012408085cf0d76025c02481010126011c25d85f5001e17bc02d806901b6032c1c08415144218d407d880880d30124080805b001e028c03480970126031c0a088570e0204fc14f40c78092040402d8289001e028c03480970126011c0ef8a41018e0cf41d4835906ae03fc04e8b0f0781031e00780a300d2025c04983a106fe03fc09b89de8147012405180c68197024c023800f0be617bc0e180d501b60e0420a8a210b6e31a2063c4bb0a82023c0808093001e1aec3c68406814712ec0248541011e0a2404b8101028e024c00785f30bde018c35d86bd0f1a031c07980a307420e141c080df0c9a195c313828f20f1028e02385f503be0cf406583a906b20d5c33f8a8d077a028a079c049020212ec2a0808f0d76016c04b8093008e003c2f981df0bde036c0798381082a09d42db8ec4812f012408084bb0022025c0cf811b029e023c02d86ba829f04042a089b0823707741048011012e067c2f98093084a01240808147008e12ec00785ef0236023c0e281c30b8a16fc02d82ed07e2053c55388570e021f6c4ad8953128e0aac3638f68829f024c2f981df0bde190c13b80df0c4e1cc4172894d112225644ad894711d2255448d81d106120a1c1a3411b9db6012204bc0490976084c25d804901f6040404b82ed0f61025e00784bb009203ec04985ef020217d404b80db070e0e3c353811b0b9e1aea08dc4bb03d6012204bc4bb0092025c2db81ea812f003c25d804901f6024c2f783f1060e025a07dc5b30351025e1d0839d0022065c0248101028e024c25d85f50be607742f7864d01f604fc07e81ad012e0b3421080df0cae189c373867f0a7a023c2b0828e81f7024c2f785f30c9a0e8407d874b20a503ee04985ef0be619341d0854901f610842b587871c0e189a07dc393012617bc2f9864d07420da40a380470022003c0ef80fb208a4214830906906521d6422088cd12d606fc3c8885f259a1a0c17940fb812617bc2f9864d0e95016e0638093001e1e342fa85ef00b5031e0088a4a80b707140e182ed0c0501260a384bb01f6016c02483890f8e) (ReplayFast.packedGroup 6 0x84781428781120f02141c7bd060102a614180a8816f009c05b40a9a4b610c41ef80a908450a0e92d928b07be4d2c297427988be09ce2b192d884ab09e435b42438e3a0e741c28a46846b1c3c63042318bda17ac9408c5a8427136c63d420784be2f320ead4d303aa2e52102c07703db09641ca41eb8a82101a0efc4eb04160f140eec3f3084e490a0eac4ef1151074e221929309921cd20e8c4070a8219e203fc07f158e0d220e7c02d1a9d073603b874f0345072e97e93de801f003c3e841bb801e1a220dbc00f0a2506ce0078da8835f003c5af41ab801e322a0d4c00f28f5069e0078350834b003c52a4193801e1e120bec00f0f0105d6007924a82e7003c99a4169801e4c2a0aec00f26c5054e00781ba829f003c5434147801e2bd20a0c00f102904fe00785f682770434a7a4139821e13dc5f687fb1ce904de019840a8127024c04b411d8dfa169a08dc7410f2904061f994a281ff009c2cf40fb89922d1c3ef40f989922d1a07ac63f264d0186165820b00c21e0a079c4f905c208d2074c5fd07fa00cc07440a389f2028a075c5fd001a03a61f783ff0a1e052a06fd3cf04a603465fb8cf48197042427d82e928be4ae415e40c799062fdc53d40b385c62eec39e82b70f32079c0fb8736815f1ddc0b240a583fa08d2051c01702d6013a04bc3a30d6e32dc288829907e1024e28685090a06136c336862b011d02460139466811b0414a2f408b85823a12009c00f00250226202861280d3136c65b80678786109c1f98ad080cb0fd411a405d96761ea202dc02103e61e643a987771cc23394a2f4049a6c20192023c53f0a760192022c6670872136c268861b075a3182008c313149d003e02e800f0022012402d849d0942019c24f80450166174404985f30bde01a41d08297039224ac323886d008e04fc56a40698092016c0078011093a1284032866f00cd017600780110092016c24e84a100ca019c18e809303ba1f0c06b405b818e016a023c0b312560b3c43680931246011402485d108fe011c31380fb0e5e231c09f891d0b5e2d9a02dc0490022017404980ca808b004405980490ba2024c023800f0be607740ef85ef01e6011424e84a100ca019c18e82070742028c14b891d01ae191c0e4871b027e189c829908506524112022c05b002202cc02480930be6077c2f7892100d203e407a804480d301e40ef81dd048e024c023800f01221e2c4c0806901aa06140c3895f12f61b142ee40698166248402485d1012607749c380a52049016e2138093002201240658427018d011613b872b04e500460248a030eca01245148047009217442f78093011a17cc32386431556177c2fa800f002205a4974817b06421f1418c831305be045c35180d509de06e402280d100b601a40d280490ba2011c25d937917e637644fd4069821601bc034808900562762044c10b00d2011c0ee8163265a1ed429292891e4101a600f801516ed016e0ee84ca808b2c7447c886911d223ac47381d305264cfa008c08d008a022400885ef012617cc32380490ba24e1c0ef8643071e011c596833d033e12ec2fa8701093a108402d80688113077c02280471e0e3d747a78f770b763cf2022c049012617cc04580450842127404440458116024c00780d50092025c380849d012617cc2f7808d0c86191c1c7804703ba077c06893b7015e0b8406f8329008a061419e8357013e02447e040df808e077487d40af83ba4edc024804706ea1f1c0fe8045065243ea022c873008a224a04bc08b0a52034403b89e901a2077404b82e11e41025e08580b3008e149450a4089812617cc2f7808d0c8617bc007809307da01242ef85d1008e155404b808913e222844aa81531325025e2f7800f01260fb402485df0ba2011c2aa8611011227c444a894902a625ba045c049011a0bbc05380930be617bc32186230bbe174423f800f11f221a4149808b01d21d7c3fa8097093a0fb42b98451011223d204bc0971371022e43488f900921c0424e88ef011602bc04bc1dd03be1be2046c0491406077410480b30092177c2e88093008e004400781df01be0234075857710d223c447c8277012e4e0405380d5038223ac47f81cf0a960dc41d7935911c64ba4474808b0686222447782ff093a0eac38082e51ebd02360ee8209016601242e88093008e0044007808d0aee4e041b0408d81be077410480490bbe174404980470bea003c2f7813701f6073c9c083af26b2023424e83ed0ae61aec35e8b4b036d023604981df01f609dc0e7828d00921744023938105520ea404b84bb001e17cc0ee85ef0842028437b86df0bc6069404682bb10f103ee049800f0486189a06fca29009102ce0248093001e093c0598a2901ad02ce12780930be617bc05980f30c8e037a079c049001e077425184a70cd6019418e82a481bf02cc12780490ba2024c00781dd01be1274250806500ce0c7410383a103920a4206fc0930166012406380cb880612a2063ca27009102ce12780490126032c06384a50522012406384a5049e017406581dd0412177c2e88093039249841cf862725d203ac43480b32049031e063805d03ba082402483c109421c0419085728197012404985f30bde037a063c24f0092024c2f981df0bde169406380cb01bf280c32340cb808e077c7848f3f1ea216ec7bd40c78aa20572059c09303be))) (q (ReplayFast.packedGroup 6 0x444554436d88560f121b5c5970d9d0da63328adc86cf15ac34c406180c252b21b0c56b0a410d7e21783c486b717f425842f585ea0de21acc61d0e0d0d5e085942086a304541a8430182160c021a8ca090aae2e2a190c11506410d3e08a81b109b10d0e04781150aae13042ca8aee8643155c26b4319820a4302186c10521850c1e2af881e8603041485142d986d60d0c3e640e384be0e5205ac1a50087010c07d912e8087044484c80b5008644e408180e305c60ae627d80f681c702d407180e7045303a48a340e7802e3cb2071c0e701c6010c05a80030002040c1149093286a13e46368c9084530b8407b84f92245039e02180e3016a163c0734171825212ca073c00102060b84a73851701ce00e407b9093213e2fb43fd82e102060b641eb928d068203443ef8775105e0d4c346830d0a6205c207bc001109610a4119811f26fd039e17994e705c208245ec81fd141e3c9c799884b17da51aa071c0b52242010c001800105c2038c89d83210f3248cc127825901ed038e02182e1016a425c00c8fb1002e3cac89086150b1e44fc28b82f30a02212c89e8cd709ce13840719023105a11149598e1d2796095c88140e3801a03b49da80e703860222021c0e30085088622d86de808750cc05a80432226088400b8019222e3c947d58c7b01d20ff4264911b065601f412f901c844317ec84881370243005c79240438086038e08b9432808702d4889910f000613e4021844300c71cd426493ac808750cc27c800102061afc88b858f22360bcc28b8043045211143ef92930eea04841a9404385d250cc00c8fab002e3c9427c800d02064074142804301da07dc3fd93b300c612cc18c8129192d02d608880fb01c644b4110909502060b8405a911f05723ca463d80e9026e132489a85eb0bf653d403e9131250609649e591008573003408181fd00b6032c2fe9134816b0b8401580fb212a040c05a84f9014640841558f29154a0fcc1e1832b09923ebc91f93a900de4a0c18391008443038c07d911081c7044484c911501c6040c89c82b9069e0884180807500ee406c0748c7b190a40ac264824f00f9088680f807504410d3e081911522720ae40719123060201dc038810301d204dc63d83fd0bd613241958fb91f521fcca7a432b801a0caa180c10302460e541278c8501d204dc88585fb03da453215cc2e1005613e41558aa50c160c02155c7df1a761dd428a42218206048c1ca82ab049e096464290fe81ef321488140e38206038c07b900f1e1a283ca1980270b3e1e6423b8737044103de0718f2d02061afc07b81fd00420b840b58ca513f201d403b87990f2e408c3bb925f28be058415a82b109ea04be15c81bc81ef07f401091130146032c887911b283203ac1f98e610ea22d6403a80f681c742640718f2c824713ec170802b282a2ef40918c8281c7445410481fd0042029c00681030d7e0b840b58ca513f201dc3cc87530ede1ddc730834702ca05841f980dd037216ac1e180d3099254840978a6105720bcc9ac8387037a163c13a833b01c504ce0998c7a858b0b14532434b8d5e19f217cc11505f10d1e0b5804c857b4dac394428589f616a414282bc868b4acc19fd28329e50cf601a926686434acc3f5832086574f4c9da43218886284c69c431789f2043c063430186023292189c2e100b50c4608684f9018d0c3e221825916d506662b381c303310c2e08490b6820307dc080426984d2021a183c61d27950c0e21f844b0a4e1832180d27f0f4e1e64206880085ff17ec0d542fd89b632f217dc1b90ab50be61be8d30816b0b8405a42f1a4f6067a177c33b190a27eca4e8567270d0bb619d8c85273e174a05ac10d09f202d2175c42717d60bda16fc5fb026d0af69e182bc85b300bc1eb8d0c85ab111c3ff400f8bf6003a169d2a50f7a0a62167c50105d2379a14dc26727ce021a14cc2e327ee4a32110d09b0b1e427a07dc0fb022a088407d40458cce15a430d8d15008a109207dc0fb227102ae08593d0808b011421783c3015612fa07dc48f01f5026e9ba8ae90136174a07dc61b053603ec16a92d10d5615bc21d810d05324454169802f003213e4170871f16d6379c3de825903720ad4a1a949e853310ec14c82cf05a70b4c7da42cf887600bc16c42999f5601bc3f740fba04a4b4421d80fb0536095c88a93230532186c8a382cf22850a6612b937525a212541e3862308f617042b7861b228e198c3718325069d03ee07d82431f5103ee14d802f25a2090c21d901b21fa01b408782df00320a64a1b84f905c24ec407d93ac85bf4b4421d8af8859b13e4170871f294a1de495292b327810a6e14d94ab22450a6e0868fb30ade409414d846122450a6e16a92d1059a0a6c38a9122859b01bc968843b0ade448c0ab8257004e352ca4b82cc85b301bc57c42d584864412169c25904dd0b3e0b983b884df0b8427c8b6a848715bc19d8c850ba609bc519838f0db9055e9ba92d108be055c21784950ade186c4f580eb078617b410c824318c10b36039802704ae1d6a15fc5fd26e10a4613c829085773eb41f48fb4855744a42c7912485533ed400c909a854f16b477080171f250a967d480151e450a7e00a8fb88537006484c42999f52006484742918c1e114a147c02f252e2f1a146d2b32506034606884b2808b10ac2c8856900890a2e2fe81688513) (q (ReplayFast.packedGroup 6 0x24c89741498216041485b40e18716005c00c8ef0817b0fe43294093817a278405e809301c2054c0a48ad305430a8400b80191dcd0a8678980151f310486090909081c302f40078093017a199c0a9814915a60a8417282a7000a00041cd8115197a15b469884d509a22e2c28483f907820f4431485eb0dbe03845778a8906c63a421c5cf9f002a3c621a8cf95002a3c3a0a4c0330d0a0ff463d84d100922dec2688667029203f45c583af05464c645484153817a199c08a8cbd0ada34c40a984d117160f74329434384ae05fa186c2e3000a00041098118817b02f404bc5fd0a1a025c33281152662130c2ab856109a20d0c3a683f9141611ac38d93f5073e1af2183c7d7042708b454440e7865205fa05ec0bd01ce084c83d40e781ce02f40498005000600041a8830d00f20ed482a82e1151208b41c883070fad0c36186838b1dba005c7be438b8032005477c4351817a40da073c0bd01ce084c81440e7817a024c073838b02373bec00b900e81cf3bec00a8f7e817b039c05e83b523a9039e05e80e7023600cc1708093000a00041fe8c7b0d0a2b042688049069f105c544411b81ce02f404980050002046c1a782e106322a24116811923610d3e1a78ef700320c3478f434f802a005c7d284330cc2403208dc0e7017a024c2dd811b076a0d3c00b82e1000a000418c838b21650d3e170800500020c647a9411b817a024c1a7811b0013198426d81150011046e186811a869f024c00a8017076a0c347d040e781ce00cc1fe813718f62b042f684dd09a20124250835081cf024c073834f06d3005c79e434f8716429a150c2a11dea006478e42a1802a005c7d1411b9e36006477940e7822a004c070c3a301263f1400a8f40817b024c07382a1017a445c88e911b088e097c08d8c7e817b000c000834f229e111c12f93fb0f3202f43f580c305aa03842138ac11e690d3e0a98033069e0da41c583bd9e66005c84f436985c20d3c0a983a30716427400b83691e5d0e2e26e8d1d17e60dc49cb86f2869f045415384dd1a3a004c37983e7069d0da622386fd26a90a860a983a321ed039e0738092840b3eec00a8f3481cf0a841b482050bf60d3c073909c86d304542fd801300660d3c15342058bf600cc1fe851107da10dc235415585c62a22049c3bf0bfa055410284ab077a0da403880771f064d1c81e823b02fa178404981e503d2122467843898f321e8ca1d4369877a0e241028155077e17f4015838b020604141b49012877b042c1de438b81260e2a1dfc3bf02aa0f5c085810515a6404a1ebc15520a20ef60aa8205077a0e221dfc155077e042c082830d20250efe1c48155040a0ed482a83bd80560b841828a8900e201dc1c843b58cc232dc26d809306d63514a0f84bf17d20c6a1c8cf8b0476410a18cc23b15110c1e194908882ab05544f08307072205541c4802715a60ed418c859e876b1e648eb93fb244d0e6e65b84db01260f0c6a2849d07b61b921c7c1e7161a07a2183c38905d20e440aa8205060e042c0828ad321750c1e03a80270b3e02443cc830723a50c660858318861b0e3c1a74307953633ec39b4155876a0e441c48307040a0e6c1868103020a4cc42a4815506d242f2186c075004e0e2a183c391040a0e241da83070cc20ef4082830d086642f2186c02704be0c340f8927703ee52b43ec430d888e1e643ca87eb10362b2c316854915e60c6437e830c877b0e241c883b5077201d41c4809123a50ee617491d6876b0e2403a9415056e348410243ada7922f5c05b43a983ce35340f4439185420c1e1c4820523aa01d4182d4a928290816183901d07220e241828307204e081417c901a860f0c144f0839107120c1403a80e30752445c1838ad321210ea61748075004e042c1d4859f012218749e583cd22950ea6085839501220ea2071d11b01c645321c8c00f06090c8626d809329a60c841c8430785d204140484305860a0c1c1cdc5fd0a1a025a183c39b203a0e6c1828661071201d41d6911b223a445c37e844704be084c219862d1e4a0c1c84843ad860a0a8633085fb07461444150439ba04a0c141c480930bf601d408582e1194a02440fe82131e5d0c1688c839b071240a42fe85fb2296454c8a8844704be046ca31415595960c143f2815528c90ea612b9106873744641d4839b071240a4170810b0a1a01d42d080911b661e644fc8f2e87530e6c332850d071204fc1d482d705c21a8c353873924c218e450584ff173200cc51e83aba76e3c921d4d11907360e24814810b0cca16843cc92dd187a44121cdc13707120eac1d4839b22a24464814810b00ea1684048879916023cba1d5c39b0056441403b911902160e54a2c825720590ea630c838922320e8403a90288743076c9b9839487370b84174911a872f01c403a80771f010a8615083508723140c18d438f8bda10ca1a7c13709ba34741a78d450c561f24379438b8cca14342fe838b0a92279425f800d24aa135455d874c87171cfc3f6850d1822104c21d842714160f141df939907f21c0a1c4d17f0126136c65b83c307b6162a1c2c7bb0f460ca457140f5820a03d21a7c5d7069d0ae608682b881ef043407b4347803e0d1a0abc3e902ad0bbe08882ee86ff04349ff436596120d9206fc10f01bd0df638283c086f7136c3364379821a12321bac5fd0a35073e08681ce86e3) (ReplayFast.packedGroup 6 0x2e5c89a409b8022026c008861f021600b426f824d228244fc8788501264e0b4c419424d89be004430f810b005a13e438f92a50f7a0ad41929365049e07d487c802d09f2004430f810b0e3e1ef43bc8d2506f20c940dc93651c660f541f1824c8487093c11694e48137026c121444b89920eea200c06d1f710f9e98792d90aca183a0a4c50102910c3e12b8d34840f518c9a98206853f0434085911284c3102c889810921210046008914280ff13e4086854d00fd0046008911483ab1f8c3f68ace81831e7c3f380c083a70a7c799412589ee074a08fc10d087d019e226825d0f5d00461f38011022a0f348844011889601dc22183e708020f1c08a8453035e09f4016806703aa098413b90f704b23144170832318b20c3c221810708a20494094811f165e31e40088a8e88a7045403b802d00ce118484682e106460c3e229830e88c301dc01681d5020e114400b8f3088b72dcc3d1445389de34c48504451888610b2033c4dd00ce0f12225c3e7095610048778323226e4f8c2b68b952265110689b80bb226910de00a879287cf100421b912d21e2440c221825905c20f9c609879907e61fac5618d82886f100421b910121d200bc221810f09f210fc17093b1272a01c46f382ab0a923ea40dc908f286e52f221bc10f086e01dc016843e886f10dc087840121de096427c82e108b20f9c9ad923720420f64018814f212910de087843700ee154c21fc4f903a510de200912e88674b6c94f87dd0fca2b3a216c07715062b1c5e34429a25a110c55b442580ee110c031c4f900c5108e00b90a0882b1384273821908ae158ca20440d802a031e27b80c68803450c20090f28817041c0879096880303ec8a49115064644121f8c107005e0b8455284f905550fb608a856b17290f9e12c923287bf119c4034207889a081a1eec43b1ae901ae92d928b07e601aa1edc43b27550f5e0848019018d0f2600c93d4873b008c1fa8a7a8723068c2a6838189924bc41e240f585ca13ec07a434f80e201dc7cb405d80ba3042196c07100ee3b9218ac01d0b3d07ce10c8b6e838707f465240c180ee2b2c223825d29362c8a04cc071003a030417d8c1080fb003c01980990296470c0e1915d07fa0f041e1813701d2164426485eb0bf6472c1e491c700fa09648c641c3813244440a5c09903e60cb40be834f026e052c01983fd07820f5c1e18047022208442fd8591099203a418a80ed15ca070c8f0839d23b50c5603b8427062a41420a5c077026e17ec1fe83c1084e003c07491d1239e0ba41c8814b209d0d3e19681370bd60ff41e083c30b22026401983c923210cb6007809903e605f407481370bf6444c021911b223a0dfc88b43158722474a0f9d161013300cc0f9831507fa0f0c1e0859101320cb4087817d0222011c1eb82e107020d3a1cec25900f90d3e015834e865b003c8ff432b804e1ceca46431583e6003c1fe8315225a0cac880817d078603ac02184c9226a44dc194832c8657003c896810f07fa00cc00983c301d600ac09b84c9226a17ac169880302750c560f990ee850b043c17284fb004a0f8407c8c8283df096408781ee83e70e7409b85fb07fa0f0c1e08591084e132400780e9013200cc1ed81f304220c541d18077021e0f440d98257050a420a0f7c2e31a1e07ba0f9c1370bf617ac1fe83c30782164421384c9001e03a401983c907ba07cc18acae5029e4c541eb832b038609ac75e853f07d62a4421d81f705c2210c3cc87eb2506104409d831487bb51248d941f3821e0ff41e084270786132407482e100562a2420b8a7103ee07cc3cc87eb25060b5409d904687b70e7409b85fb001e03a404c944d02160f6c1ee814b842204dc2fd83fd07860f042c88427001e03a40198ae5029e4c541eb832b03861c24135814b0a7e0fac548843b03ee360c93487e487bb00ac544822d0d6a046412c907087b704dc2f583fd07860f042c880330792003c8d443c9a8460f6a1cec22f01320b7c087803301d2004c1ce914722864524170946c873b003c0214381865610e2117c00f2271011e023815c81330f74879803307fa0f0c1e0859101320f6a0e1c4e1043208bc0e183eb01b62e9413a839d07023a340cd409987fa0f0c26480e9078200cc8bf8d4702ba02640f482b707924602024c3fd0066172c2708049094203f41d782a319fa2a421eec00f22e90f6e21c83d78bbe12840ae43d186520c1a1dfc2e315010ed617184fb01ee048a0d9c2e103650e8e170825903650a16171802b036613ec1c5825910662844142430d804e5234186873a87370764a184395808644da183c2e100560c1a1c8c2d5004e1fac1c4438b8f7a4a94a238736868701dc8d6432183fa3b82110c221234e0c5603b80711fa90be6038830485eb0b84015810b072a0f84127877519ee036a0d9c10b005606ca109c22d163506ce10986b4801f06cc007422180ee01bc7fb4153806a08820a4c6fd0629003e17a800e8127009c1a1400f801e024c8334097802a0c12007c00f012e024c9044097812e0454190400f801e0be40a98ad3004a024c1d183910292471c8e590b7231a17f403981370712157c7ac41498126054c1c8839b15a60524170838b24720b840128a8918ce46921d1c1530736024c1c891a506c647221c8c093073645ca1c5d277187a468a1b1c25700e60c341ca415385ea))))) (q (q (q (ReplayFast.packedGroup 6 0xb141b843818702068a1eac4db25150d86218856b06c219443458d748793150c20343a180ee3e1a1bfc1b115dd0dee0fd84e506ad0de679680151f6502c60588f2886af07ec84d434780d2474a132c265027d0c6e04d912484cb198426d880d09b60dec132831a864313dc413431583f6453a189c06f05b10c4603b807e85b300b418842bf820a007c0b58abe856b042c08290b8855b05ac55a42a7821213e42d8407b80f64492136c2c90cfd096e03781ce83f7188c03d412b802e4ac208ec0330375037627d811c807700eca71407b8136046c03d80dd01c60d0403e40dda22a038c0fd80dd025601ec7969025010201d4117861d28320e8420d41fb80f60d0489740dda20a04ac0fd82611e5a020406e41bd998a0f1206ec077204a111c18a825d003a1e8c3998a83055a4a7c213822d18ba037400e825d037a27720fdc12b04c201ec04d834120423ca4877910107c607b60fe80b68257038c095807b04b643aa095c07b01c607b413090f31e5a08bc84c8211014e04aa0f6c0e304c201ec35f94ab03da37dc6f98f25024243f488890eb00ee008412c873d1a961e643d194eb03ea49f40fc81fb05b1096e021817483db038c03d803503da43a4021801283db038c0f6807a849b07f406541eda95644bc03b8175049a07b4879424d80860d620c1c27f025f0864214412b8d7e3214127802105c205ac93681f508b21e643cb84f50eee497c0b0812f056101ee04d807b0237045400783cd224d0246007826c8103005c84c407b86f201ec071807d0c3e011c1fe808301020f0a03dc07b01c602440908367054e08bc2a683590306046c56592e327f5024688a807b01c608bc1bc82610256060c048854d0499024687d82b5205a01d40484183845e452412d81831e420dfc799425b806a17f413f842907fe08648a2418383060dfc8a3424d849a2ab477d424d845e1534958902482573cb411791490a9a4ac4812812b2291060e84680f521f104ae01a822f0a9a04ac2fe801f00ba01c47c98fa706420c4a095cfb321e601c4117854d00420f84399805d24be451c91b85eb0531038e04d912280f70de404d807b07c60a9c0c183d480f701ec1bc82610256038c84891111e4a407487581831f560f243cc93b71b89038e89c812b00f60de4130912f0306038c7908efb1dc2090e03683568307187c10b40e38306038c12185fd07ce0fec22e40e3849a43e4815840101c5093612680f509be42341c18f92849b03d480742438876124c12641838c3e40b487d82b507063eec12d8d4722a504ae03d83790256060c888412ba27201ec1bc82610256060c84a8f29030643bc01a82430bfa0b840fe805a8487060c07a9134830700d430f808308c6491c75782bf07ce3b3c2f683fb07d60204a0f9144825744dc30f8463248e3abc15f83e71d9e454c2f6915509c213ec535407b8136447c1bc809b1e4e424c130807b203e324c095856503063eb4036873321da48dc23b418383064dac23d412ba6ce4b64213843108763eb40368b13048610da03dc09b221e3c9c89090ed004210f42a4835702d60b84a5287530ede1ddc9419127011a12d4a7384c90cba4a2c1048fad03fa18241a3807b025510f6010861f26ce4b64962842f08ce3b3c04782e1294a1ddc893808d0292539a214c3c31a8a2dbc13f8b868847423c00b8f228837423467190f887630ff409b8c7b01060ec21f1d11f212a01f400b8f2887ab424c00b8f26808f00cc04183fd03760f0c1e08047009203f413582a30a7e2a421d8c5eb01010de68a49115220a0c8c879436788463cd2175c4db05d632da1acc4f121190bee1e1849d256d026e04d8115079a4512126c24d21e50ad617090fa851b04542b583b084db187c2b58ba1166a4b1423d8b0b06cd099629b86cc8137450c04d911481a70a34418409b813644e400880d3005a099427c8bc50fce206c213912f0886103c2a4833b190a093c31686fb06b2197c13640d381a644e20c7c2e50a31034e8978b972291026e04d91390022187c081802d09f21c7c95287bd21e60b84a1e40a5831e034a04dd1390136042c00880a5056a4e542a482ed225e00b45cb843f00ea40b2058c0151f5d0296008810b005a02c401684f90022187c085871f254a10ec22692d92032152417093450691026e04d801105f644e43318341014a4ec49ca87dd0a92206c19d8c85278a09b21a0c0fb21e50bee89c81a509f20bec0528379172e3cd41a090fa86f33ca4877834183fa1f02052c4f9034a110c79483f521de0b8405242fb8022042c01682fb087602c69d892b3016243ca17dc0110c3e4c3c76792d9261e10ac1f3856502924512167c071002a3042126cf2d204a3ecc12f81bd80da10da0a4c65d0d5a18c204dc0110136052412686bf0216084489f912d05ca14042218c8d1bce1d743ee87df064a1f9c92f882f05621a3c1a086fb0dfe44f432f826d0a922b2c0de424d821600b41269135088610fc9ca80750a9240ac19d8c85033e0334009424d89f2187435f810b005a0b941268443089210f46ff8dfb21de0b4c3f1880310662a9491f84b70d1a14b4306424d8eba0c9412642b588861134810424d82164e5417d93d0829305248a08429227d0526179824d09f2042c0a4913721f6110c9ca82cf29321d720a4c2e5078e145c37e814919c20c9420d424da2aa) (q (ReplayFast.packedGroup 6 0x356c83f4133826605f209ac61f04ce04d4a7243758b9e119c1f3436d8d7a1a8433485ff15090146028822686bf009c0108f048513009c144426f887609ba181c27f006a17f41ad8153011d098e131830286872e5c8c942ef80ee0aae017838908864acc3f58d86823f01dc017807f023e477a152c54d070a1fac941838084c7034c8d682a501a6098c8f980d32456475490a810b005e034c155900500de0f42155c43105dd0a960698263235a48ac15291ff239a01dc15442a5855647948dd807705490d0603780771fe90cae8e2831123b10c5e194810f01250b760bf809305b90c1e085830684c7034c915825f04c50c561cb8401207d0c4e2a6925284c748548d691d5021e0ca4049907a81c700f4181826304be09940714263860608448a48263007a029c89c912f224615341a48b9700fe4e541fa807107b50c0e01e830304be44548a49139220a448c194809b09164a72181d1490606082c53383f3084e0a7c01e9139220a44bc88a854d00ee2094191834909de450c502912286074524131913922120c0c2a6913286070c0c88f877f22290c0e03b807f224d0bfea5284f906d90bbe27c8bc4859f005418942cb83d2079c1d4869703390aee7c68f8106525212069c06101a50ae603887d4855748241a1807e8553042c1e842a5821e0f42144c02f05110a16941838484cb02e432587e084c700f412fc035029d090e23282670c91034e95e94ad01a60a7457f422f84520f041e284e9011108a6217842b0112269a10bc30304131e643dd8262840b099c30c8afd045607b611b8335010d077e12b802703aa4a943d281f117ae2f820d8c1e903ce08b40fb893c808f0ec4023414b80e60caa0a4c5cf0291050e17282b8823b020c1ba40ff80e60e8203dc09b00f5034e1658782818710240a540bb89aa0d7a05bc02d062d016e082805a816318bc1f740ad82160aaa04ac6190cc205cc132403da04a02b401e80d3045e448201ec03d21e5020642481a2807b034c8918081007a07ec8a1403d812a02048a2803d05de0b3a01ec0fb00fa0d040138a67084e450c12f912f088e0b5405887e5253e48dc0618dc5007a3cb2058c0fb14ce109c1a0802705aa1fb439f810f2229025604080d3015a0254058826103f60c5405b837b0552047403e40b7a22e02dc30f821704860aea05bc027226201d40e940b18162451404a820b07f644bc38a83e6816345141058a67093a102408882c508724adc587837e812b02048a280ad012a02c40fd831504c2441c88b81df017608a2058ca670b96043488280b1225e10c41bc40b181624a9c1d580b6816344340f68f34812b1024040914500fa02c404a837b058a102403e841b054a16ec102409588120252058c409228a020403e8277015a043c130911d1e4a52cc88b8a67041615349db8447093a08245dc8479176902068a282ff01020fa489740818162451405680ff07d201f40a180811e59050e1058a67093a18640b985fb07d204441628147161e141a07fc3e900fa01d430c802702e6050c13080ff0f3206c40e9c73f0fda200c1c841438c32299c0b9842700ea009c088810d0e7e1fb4209854d223a0a148aa40b18bf645140d5914501a6050c1f49101226e444403e810f254e02c416283e28287050c056826107d201f40e9812106ce16ec21141d387d2025603e8341004e03fc39f879910061fb40e9854d221a025479a41d390aa104a0a1d145028600141f4807d058a106c1528205065202ec95784eb0a9a074ca0e87a082870fa48a2807d0682009c53384270286043407f873f0f321fb4209854d0363455488e8b011e69050e162820b07f6299c24e84eb02220fa40b984390362165c0a18dbb25d10b16162814e883710f479242cf8ba63214a038a7c859b111c16741df83f60dec953910681a702b489c90f3228a02b406982cd083601d4222802903be098220dc429228d0b36056914501a60b3404d861507a705cc8a242cd80ea111401481df04c20b32190c075086d0b3603a84372291034e1669145222a03ec1e9913505c6043c32f809b0c2a2fb43da87fb251a0c94069832087a7026c30a817286db4a0c9598c1507a50b3688a82cd228a0db48a3914901764412166d115013618648a2836d0052043c16682d322690b3604d861905990db604d81a9225d0b4e16983ea860713e408792b325064ec45528233060612da1a0c07300ea4402166c10f00520b32187c5cf08ca0f9a056c00f224602b41a0809b015a185c8a282558cc2136c12a813f06da0d7c23a86cd0a822d2a14cc46525b102b6897911501360c3c056859b083611048a8829921ed1106083909c8533026c30c802916e61e643dd8298861f026c88a830f0b1e110487791010b7644da220d0f3220a095c0ee915308b612120eec445005216640ee810308590c3e897844121e64414222830f228d11062258441220a106c8a880bb22a5112e87490ef21f243ec22283290eb9110622091008537187414d44218c2e2ebc210854f0856141a033c02900cd11262dc81c8887b00547d54437888a10da214c445005210a221bc4f91cbd0f2e27c83ca885313dc225929283bb000c00084db196e07741e140c1a5b6030215ac10d05690fae3f1880307d50c2e18591c2883704542cc440180da3f321f5d3bb17ee12ca054c5eb01510b16275820b17e6) (ReplayFast.packedGroup 6 0x198426d8cb7078610ac0f582ae815f074405742cd868a0822157c36b17e102be01080572352467485982e1041205ac27c80ae845300240e88057060a08a41a780711fae3f2c7e7854d054f0b84153416983d205a40f341d1855e198426d8cb707860dac24e81d0855f0abc14a42bb85763e42163c20925664a0ca79900106463ff2160cf8f01be3e2215cc61702a210ac217932b08d2159430782191db61b3421042af812e3fec7f5900901be0ca480394850352400a155c05700ee01bc7f38f9b1fe60a7617084f9015a0cfc104429580ae0d04140c30504fb005c00a8f9c84c7008400582e704c509ee02b8103079a0ad2131d3ed2171095e00b8304844f0ca411389ec845701bc182422980ae467c8cd90b105c213e410487770119052e7bc814b1e11089e56b8d36843b15ac995820b86463bc20fac10f02123c4a0f8c10f016507b6170926e83c708dc0f28297044906c611c83310c9d06b60ec822b03da089a0cfc54d00ee0ca4087821d19962d143d187a1250618140888e750d9215f428f834d0e8a1bb20ccc54d00ee043c19482b319961eec3db87eb0f3e21041899455090a1b242408251266d05de013835f00fa416a0b4c29d04920e9c106414f82ea03fa0a2c20f03c904f619b839a8227043c017813c81ff03fc18a4111821e12d207cc0211ec9038e088857a818b043c017838b0b39018e95287a52875015e02b8ad3018a00f412f80c500c6448a062c057018a038c8ea40cd804e008478340c5818a0b8c02b80e3019a0444642814f049e006c0fa87990f2e4a0c90a84fb01f204ea062c05701c6031491440cd819a097c066805702261c5496841138226015c07191ad06c641ea089c05701c60314066807d235a042c1708113004e00847854113951208b408c9086819b033402b40c580c6015c07180c5051647ca062c057018a281c2fe80cd81c6018c8f940c5818a015c071806304be47ca062c0570b1e031407180cd0366096412b9080819b033402b40c580ae038c9044063818a018c88a40c580ae038c8ea806380c6044c0624133805e0b4a089c057078e04440d281ad0332033c1db837107920f0a045c111035a066406781a5076e022a067c43515bd033607191ac818b015c06284eb0416299c071849d01f6026c377861502e65352062c06300ae031404d8111034a163c79694ed22a103160318111034a053c0178057019e044c19d8c8516fe093c06681d90216067c160854903ce07dc18e81f1028a1e642649283096a031204bc06f012d044e02b802f00c6044c067c14f022215bc30d937525a24b14217843b08ce033c22b8afb076e067c1f9817702160c9419c81e28227018c08881a502260316900810b018a0822089c11300c6053c088802f00ae198c2c781b10ade4dd4968816902664d2c217843b019e115c1db8afb021631840cf817707e61c3419281e385020f3c15b93dc836306c48d481e300ee01bc7f941e3a4020aac90d41b18362482403b80711fa506c6087806302220694017920903620aac80182cf1ee106c621f91aa827b0b8417f411381be48a2062cffb05723db2031c057007a038c8ea8057018a123c01e948b01c6044c031858f0299018e0628057007a522c24780e3022641ac821807720de41e414a8062822746b40ef9208818b015c01e80e3018a4752071c65f059903160888057007a03145bf85d3046e04f408980e3029b41f406f906e822704442b7822905d9038e02b803d022203145bf85d3046e04f40a7814d01c6044a0a6c3c7006d04f6642861d0cc6163c176827b17d2078a062c03d018a04f483980df210d04f6062811100ae00f41e391ad027a15bc30d9375002610ac968842f029a098c01b414d84ae015c01e802f078e11ec0d885c1056e0b1c7699229064a0aba09ed1ad018a48240ea9229254a5232062c0570b1e0f1c09e80c520f504f69ba842b026611ec96840c584ee00f401783c704fa46b40d880ff04ae48241dd81d5088a10cc09e92a5018a2a3c0a68c3c859b13ac0308b9284c708bc2b185d10b9a0184232870f13ce3182099c6630b9a158c3858c6081c7038c01e4113807a018490780df2401038e5b9820881170dc42368bf280af022c68e813309ba0f0c24e84dd0226004c1b8805701c5064e01b81928267022c26e83c31a3a12742f082cd001e098c09942cd85b6022a099cb7d1a3a12740994263961e537c21c41339a3a4adc35c40e3801e0f245be408b81c6034c071826301160b341b992152456097c1bc91f302660dec740900486f704cc80281ad1c5208ec659820c86f347147b591e503fa0fd4079437382b210ac1bc82c103ce0c741b98375076d0de60ad823716fe0764043833526c90b3613194ff011504ce038807e8117485483d83790266022c0718263241248ac08680270a9a0b348ea900506330b8418c42cda44a0b347b94379826641ec03e920923e60de4915408ba0f6038c131872d011604cc013837b00ea0434915900503a600547b9437ba38a3fd47b5806d002a070a1bcc321021e4752045c26301c62dfc045820482674854071826302b210c40ad8417026608b42139005021a0db67b98b1320f508a60ac842b16fe044418782050c1e0edc0bb413382b210ac0ad93d7046e057c30f8b7f011604cc1148377010e173c76b824306d9099e7bb91d92012))) (q (ReplayFast.packedGroup 6 0x1cf41c491cd018e475c05dd1d50352474a056c1cd0fda1324663831280c7018c00282d305b24732031d1bb000b00ec02b8063000a3f4400280ad0032015c85940af878a0f0c202860e815b015c00280ad017646a4166919c815b001402b80ad015e041c85940af81fe467497e904303aa4682056c03b000a06bc056830504124acc94194f31f9e01c48cf40ad9f960be48cd40058076015c0028063801e011e023807c80a7000c0008062800b02b400280030002038401d8057015e0b84183820915120c9419392b30eee1fac941822d29e654a408c825901ea14040298b8f02ce0fcc24181b9037e16bc1e0878f084e4c343fc819b1a22113a07ac057029604540d783cd01e9052e0a5801921b2163c86a414b9ffe163c7fe40af800a00040578115035e0f341708a890eaa418a057c0050002015c1708a89045a54a412c814b0b1e02bc862801902863fa20a5cfed0032431a057cfef0032432a056c0af01c2015c96880bb0876052c017830500de02b20a5c30500de3faa070c0e1029600ec02b80bb0812015c0e5814f03de074486d8deb1bde085c80b40e1829600ec02b81cb029e07bc0fa801901c107d67fc81df1f2107be0d781a503a20b34a0d41d18032039c8004111803206642a681290221072e02b814f219a00647f8414f800a000c1e8414b821600ec1d680af060a01bc0a5814f057606bc163414f9fe20c8c7f6414b80de052c80282b907da053a0a5c1a9200902be01d8305000e02bc15540e785c213e407b40af835e03fa01dc03b1eba00ec7a780af0076039c00782af1de6003c15780570456006478d40e7815e00ec02b81cb02963bb4073800303a23ba40fa8eeb07d20a2c77881ef1de907d602b8edf0366050c12c8ef50b1e3bc2073c1d11dd207d477594ab01ce01cc76e41f5865a0c120e8c0df1dea163c778825905de3bac13792d0829708ac00c80571e2d039e1f4828b2956052c1d681ef1e1502be01d8057015e3c44772801901ce0c141968f4b01770fb408a80ba81cf00ec02b80af1e22041c7728f571e9a07440fa8007065a01b47a58eff07d2039c7a88f55031f13ec0c741f5807602bc77280571e22006418241d19e9a015c7888f4902f300bc14e40af807602bc08581791dee0ca40498edd07a20cb410e8eea82f3015c037822b003205e2057c03b00ae02bc0e5c1f5020e3c52057c0af039608ac77b8eed254e3b7410583e9140a3bac277832d050a39d2057c0af0397000c0e5801907a23bda0e5c00300ae05e61e88f1e815f08ac7748ef71dda00bc19480df060a521477a82ab1de206a4057415780e2035a005c02100ae002c39e82e7071247ac9f690d482ab008400582e723da4fb486c4097a3de487c1779204807700ec04b91d4829f0b047c24097807646b4057809681af110c06b81ca81eb42042c79086817702ec2b582cb06ba53c4352819c81c3405c0ef90d081af109c14740af80de401201dc057015e003c15a80d72322035c01d80af01c201cc03b806f1f0652ac7ed40e181ae02bc01d8b110042015c15080dd8e7a0e248e940d7815e00ec06b80e101ba06dc0ab92d107ca004a06ecfd100e2468206bc057012e01cc03b806f01ae52ac7c540d7801e03fc7f98f9b006a07f4170805b019617f4110409780ae0a0201dc0af001e015c15a80af012e00ec8c840b1a3320e448c6403b815e025c007803b00e601dc0378fe51fb63f747c183e901ce3f8406e8fe2807702bc04b80570542008439e838900760fa48e9403b804202bc04b805705421cf41c483ad0162035c01d800f01e900ee0078057006a053c2fd846f007628120a7c00f217a33bc8e740b1801e02c407ad059209e074c82640b18bfa2a8c32e8035060609fc27380b1078a1884660836b08de281433c826d1b761a4c13840d7801e478c8e581d323a1025e04b80d71fa1039e231811d02e9035e07383e901c2020c007802100ae01b40a781552612035c8249011208203d482240d787d200d423192df01ae0e34279414f80da410c2318175023a46ba073c00f00ae038418a814f01ce08842fe865d06062a8c07584e70c4233041e2846f140a0dac0bc867904da36ec42681c104d21922073c0e7069e01c41268fce81cf467c12690b081c3015c114409780420a541f4809701c20eb40e88f9101ce3e320e8c08307d200d42318175023a07440bf832920110746127825901ae402c984815481c3008402b801701c23e94073c25901cd02be13d80ae81a3015c15a40af815e464405780d100de3f7a068c0af00ae0a840e882af04fa00848dd826300ae0a848dd873f10061f8c068805705421cf41c482af075a0bfc18e86ab23b909f68c882d30042015c39e838905fe09f48dd82cf04c50bfe2c791d283a302bc8c880af00ae074417f806f1f323f641f680a31fb90bfe02b82a1075a008439e838905fe185c0d4825505720c76825904f018e415a17fcfe1237a0fb416791ce85a701dca04427d9fb23f740638fe283a3002405791bb06564732057c0af055e074413e42718c9209c4134427d80ae46748d480a3216508a6114830483a30abc02b827d03a10abe26d8cb70786011424e84390bae101a0e8c1d1060a01bc010805725a210ec056cffb1fd63e7417084f9015a4ec20e8c02105560c12057c05703a202bc114c017002a3e5a057c229015e) (q (ReplayFast.packedGroup 6 0x5c0f8400b81920204047800b01ae522c056400b8016023c06480812916035c080809703be0bbc0bc9070812f030ca4480ed0062025c12780d1087603541c6820f29f209d2080c0c30c2a05740b981df0299002e040808f01ae01dc08381010b1e041400b8179001504161778f708203015c040808f01ae01dc01781070202005c059817902a904067b680df1ee9035e17e80c2811f023c8dd40d180ee04043ce87e50436273c208408f820a0324040948b011e46440ef9050811f032406180812916023c0ae919105de474a04bc03101da0af492c408f81920204a459191005e0bbc051842d08760bfc8e98077005e028c1f0876d01861cfc09e87ed012e07940f48e8903ee342c15b8cf1236e322414b82a3196619240c080a1034206d438784270262145c236808f0432104c2a383f314f60ba45d94097818606ac03b802f07c21db439e87a30e7e1fb435f822d0482086c69b824f04a20c9404b839f058633ac0ff81f71a1614ac64486490992139c270870f271e023c06781a102621d241748e7a8147005c7ae4097847e17a410785490e22494c32484270e8d0206051810701920204049c02b0631020604b80d10146041c0f7919d23ee01dc19483850fd64a0c04980810625024e049905c81a3028c08380c901a202c601580b081a3032404b80a301860024068815d233a00ac03b830523ee01dc0838329070a05fc9418259022247aa068c0970146467401591f700ee041c11380171ec9025e06480a3012e041c01783188163030ca1c82c91d020764a7e83251c5207dc0f64097812e028c0f78107016246a48d88321208502c603b81df060a02c40bc9076816301dc0838385250604448374097816206bc0518097015b05e48d440978186032405881af014605740568179012d02c605181ef0162034405183f507e246a2068c2210163082c7a740ad80ee041c1e840a3a376032406180a328721cb471482c903ee02b4058905116e61e646e291d2816353ec740823b049502b606480a31c5250e411d8cf10546028421380ad1eba41441fa8606815b032405194391c5233c40f182a32586015c11d81410142109c0d08185052e02b415b872d005e036415a843b092a11cc2e7933b07861324058801702621dac69d83f5079d02c67b181d11eb502b606480a3018638a4a1c8cf10546078c96181890799028e0f780d10192047c0f780a3015a01dc8c840ad805e030c39f80d70fc61fb4567905102ba474a051c0ad00ee3d1c051918e815b00bc39f87ed10063d748e680b1015a476208fc0c9002e07bc7ae816f037e047c1a19198837f463c17791ce82df07bc00180c3239a06fc0aec03101da05bc0ee815d080607cc04441bf837e077c188905883bb03b4018847104890656357935e819303248f280c9238a055e0f7817923fd03260648feb00e2006418291ba819306540648179005e04240618fdf003201c40ab80c723a651dc8eb4195800a0324255806380c64642064c0c9032a0774061800923d1077601781070186077400c80710166055c97e87e30406485ca3b92128407030c3308cb709b60bec17b41dd80123fea0cac0c92376030c7ef8071005e473404a83468193001406180c9001246e2064c0c3019246448e681dd20a10326064803a827b1fb43f180c30cc20baa064c1af23990256a3b84db01920252028c051046e06540f240518c3a014411c813c80a301440f441ef8012030a0e6d4fb29ca38cc1018b7482db10ac37880ae8187030c0e640fda1c6163c87040c3818605b430f942303de030c0b68057001e05640ad80fd084e00fc1168191200a4854084836c8323187c5b4819102e907be8f981ef23aa05b408980c283df48540b681ef0185084e7b68b1320dd07be0af81ef02b108262ae829883df04542b5832f098105b60b680c300ae50e47408e2909120b447368355047a03b4678416d82da48220eac2a1003201f47ec416da3aa07bc18280712009032600783c3078a2c3c24e92b70872537c4e240c3a35a0734109820923aa0014061810700ae10c4945896d02a206f438481d50bb216546ba8ad902da118ca0280c91ee600840cd832502fe09648fc416d88f605b430042098426475400280c3005e015c11492b3041108a6218925b02a20fcc0ea83dd079d084e8ea800506c2030e06191ac820348dc69d802f079e04049b440c3a41208a403e91f303be41ec02b80c304264754114803101da05bc13583f321be0fc490a4229a3aa015c7b990df044301dc12b42138426003c8f981df035e41ea109c1cd23aa084c7b9807705c234cc5e1421d802e008408286d527d9085e1d78489071d084e8ea8057042601dc15490e6842701dc12b820b820e01dc1e88f768187030c00291948187030c00291c88187082c061803a8417018c01d8005237e077c0d7905483eb041c1854027805e009c82f40f9805e03e20a7c1e9029e079a0f7c0192009075620c8be9037b06f41e040fd8066020c1fe83b118f609ac0b7853f040203f20e8c54d03464b9420741cd80ae437a056c0210159072e0828c950e6634dc3b68751042506fe03f91b0829f4d7c18f838e815b042403b801719e602b20a5c019002a3c5a07fc1e90d2e079a07ac18701b1038600d801280c700140318fdf00ae006485d4063800a3f7c02b800500c60ad403791bb005e) (ReplayFast.packedGroup 6 0x42ec86280c521c100c601880050016030c0e68239291253ec0438ed70c3e0ddc02b815f02b2540c35086ad00a1001602b804d000a42ea018c0570016030c0d4803b00f2187c32e8a85006205440ad934b261a029203cc00b012a030a026c0c30016025c0588093001601e4061804900f2013400580b101860334051c61f248e0dac056404d801602c404b80c30126028c00c800b0162187c04b8079001e013408380c3010601240a8815b18d6109c11681910166084c133818f1eea2c4c83e40b38016025c03c83e9009a041c91394a70165028e00580b100f2030c05e82790106028a05ec0bd0016025c03c83e9009a041c8049007031e400a05ec079001e3fea04bc00b00f20134061865d0bfa2a140024079809a002c06180970162187c02280d1017a0064061800b02b20dac03c80ad23ea009c8f4905f00da07c203cc00b0226030c005815906d601e40569213242e0534103921881a351cc2ff80c98cbe056c11c823702b210bc215829b058633ac18f867d09c2086425e8272817b002c05880c30c3e011404b804d020e3fac7fd8133200d01e60ac836b02b608e4217842b00f217b42108465097a08643658edb0d020b0c09a407982b6056421593d700f208e4217861f027e053c16191b706ee090c04ec2190d99025e061800b016200c402b815902b64c3421581a9014a002c04e80b080a3025c307403182b608e411b8159085e10ac028809506d652240a480870062183a058c005009b018c02640a3852208646a2406380ae030c0058049010600ec30f815918d606440ad822d084e003c15a8fdf20a22c4c7ae4049958231ec1d88048809b46ec026800b02b2030c30f804500c600bc05185ff036e0dac7ef91cd00320424056905100da031c8eb40ad82b608e40ac842b0c3e0dd40d682190c1e0b0c76d868081470134005815b00ae0564986842b0186018c0518051014b0cec968856f2962066a028c65d02b210ac20a805105860d2a051c04d001602760ad8239046e015c0ac930d0856030c1b581490c1e0254a448087012f15940e28335033500c60188457038e076406d409582b210ac1b5814902b608e411b815f0c3e023c20382c307860ddc04386751dae1a82031c04d0016030c0d480630127197c76a40638186002c0ac836b00c501e60ad823902b210ac30f948906ee090c034c219015d018e0ad823902b210ac102830f073e0b0c675821903fe1a02022c04504a9013603180c3001600eca448661196e136c022816d06d6157433c86b70a1646da005c00b00ae433c034804d0216024c02680570016025c00790d300d201e406190b3012a438c58883a321b9025e005805700d2013406190c5012e522c871800921a6043c1e580b12029025e0058057218a01a403c804d21660bbc86e809701be025407e40978016015c061800921a502560cc8ad7033d01a6034807d009a002c02b8f9d00e2052c1824069809a002c06180571f3a4314038802f000a01a486980df021e4384a3b843f21b901a67ce807100d2025486e404d80ae42ec005c0ad013a025c02b800b001e01340fa8093012e002c02680c30146197c4ff920a81470274026920b0016030c03e809700ae023c15b82c92a060294026800b078e05dc06185fd1546028c04b80570016003c02681f505c205ac1d982b1151213243da8223078a18ac99692b702c206e40cd40a58592540c16185fd154600d40a9833d06062fa40ec80bd03ca0894a8c80a4817b08dc11180870382066a04bc097015b002c007804d014607f406591fe8147002c026807d1ed5027602691c4812f030c005804d012e02f404e81832415027602691a1009a002c02b800f03ea02741d69066813b0134005807d002e3daa04bc00b00fa00ea026c0a300ea01dc0038003013a025c005807d020e024c7a781fd015a0bcc0fe8079020e030c02b82e102d6210c0f68a890f3208fc05e8d470ea61ddc32d817b009a3984046816115720fdc2d5829316cd02b62fe82e100b600d482140a3813a025c005807d015a041c049810701863d3c1e881b31eee09645888f70813b002c03e800f013a028c0388eef03fa3fec06590068147025c05180ad802e070a051c09d001601f404b8107001e3db4051801902463dd2051c107076a3bd204ec00b00fa025c04e80711dde01d42fe81fd1f160b8401a805a813b095c18280191ddd025e02b800b001e02b415a807d012e028c03b8075019208eca1c8e2903ee33c415181e3013a050401a90571e02032c82740c99e8e463c12691968147028c7ae802103fa032204bc0c3012e01dc03a80d1047650e47148cf10546078c04e8141006a414204bc057001e0ad404b823b287238a415b8cf1054602740d0880b1eb9025e0518f5d0042003c8e680c32322025c06e40d1a07a09fc05e812e812f2c4404b40ad80ae002c1e381d500fa003c15a80ad1eba00840fe80c900e23f7a064c3b9191102b602b800f056a00ec06185fd154618740078f5d004247347ef8071012f074c8ec4081870e4e32005c00b01024792047c65d03d206541c740818102002c0ab4081a38a002e00580c90102522c8ce8097011e002c1d191f0812f0324040800b2916467406180810c2a05cc064808f0016041c03b809702ba417c18691f4812f01dc040808f0016030c06b861502e603e48f491f51eca)))) (q (q (ReplayFast.packedGroup 6 0x3360d0930d153a04b2064c20904ca05b41be40c580e605d481b40c3833a11240cb40bf813643b205ec2e501770a0c1f540b989f602ca05ac02f035502ce1728772816300f405c8068815f008c063409f8046027a04ec38f042e0b441068e76811700e400b83508113001407d406983f643d202ac10f0139013e002803c809b17f40264045807a448c0d39142806b00141f4803d226e00d40d3846f140a4434277802700ee01f402b836705e900be02a8089015e0b8c049806909ee022c002803d008a04245f6809d005e0f643fd83250006013c25b93030a924cac7949101034a0ca41ca40af815e0152045c09300aa01a40228089011601dc01780af800a17e48a3402f821200bc5f687b50ff61ccc0b88d0c81170154002803d01260224022810900d217e40459303064a027419d89a922a902765f687b52519022e002803d221613dc171813917da44343da87fb07b2010c68682330252013c0d28f228113009c02a404580aa027402a8005008a03ec0348057012617e401e909f2142099499584f705c6423c2a487ce808b01a402a8057000a024c2fd85f90116011401e9095213e022409c8a0f016a4282022c057000a0114847408b812601a42fc80550116027602b90ba8117015c002909f021e17ac099408985c613dc087802f0bda1cdc54587990f2e0adc941925f105e12cc25b928d0d1a1a3c26483250d521b1c118867d21cd01a602a80050bf6448a02ad0f3011645c402a85eb00d24d2c0a8860f085e3b6c04e917e80d311942b28bae80ab0154058806917d2158c0578089078210ac10c917e80d301a4057846525a101a62f685eb016625b4064806909c21074307870f0db21b8c33b80fe816702cc31e9440816717b44b680b30bd602ec11780bd03ae2fa40de84ed198a10ac29f820129c202fc36d87ab1606079205fcb2b199e07a205ec5ed0bd61b642c98c60817717342b18c6081670f0c1e280af080a0394217823480d3115423280688163022c8b84055811645c402a80a392da3f0202ac5ed0bf2024c05180b1021a08444b685eb0ade4b4435580b3269610ec232863d02d2086437182b707860c941f980bb074a015481d40bb8fbe497c1599160816717b42b792d126ea18f49ed40b18146024c2fc85ed021a02c43558ed5205d02c6014806d1daa456c2068f36815301dc08782a4811717ec8b5808b012645842fc85fb2302145c17984f7021e00b417283eb0f7a0ac415b81e71d0a342c8db8bdc8117024c8b085f90bf617ac05191811e7a0fd4011810f081213dc9a193bb0fbe4a0473a84b309920f0c24e84070bae10e4a1183bb2306456481b80770116338c85340a585ca0232051c5fb22d5027e00e9032812f034c8bf409581a645e2049c05122e902061df804480f34dd42b792d1067632142e98b8101c64fba012c075004a497416a406388764e52029c005220901460029138809b00148a6805703f50116002803d009a002c0029113221e015c04d9091008a13349958fab0a9201bc00c81ce808b00148898043008901360058211000a444c8878057002201340d284cd265604847d5854904b50136002800b0422443c008805704c2444c8888077008a163c88d84f7034a04841ce8f24808b00148888077221e01fc88e403ba12e44b47958077043900c67958017212d009e0029114801700248a280058016030c002803b008a07bc0188027001600144e3928b099246a4129919c8063002c00289c7004e00c48d7404580f2009e022800b000a123c03181ef009a014402980270101018e02682890062014400580c3000a271c02982770862496c3a18151080e17c42e8936b094a06040a78717083e2b6411681e1058606340c3814507260b5c08c810b20fe02fc16e404d80160014026803503750136018800b0186014c2ff94610016018c002804d0185018e0f7800b000a030c02b805102164a2c92d874309ce101c22b80cf01e235d40c3854901b200ac127817f0652438c90c91f7054e3dda029c00b12da0012028c0050016030c01d80510016030c002925b07e60f544b6805323a5014600580050862014434a86d680a3001400580c32516139c3a184571aea152402b83d5056a013492d83f3099200c420391cd019e12d40c587fb01c2475c9de91ba806300c4074800b000a271c02b8051216607bc028803100c60206005800501862cdc026805721a6438c18b901480a307bc0288081001600144e391a902f24672028c00b000a123c02880810016030c0d481ef004f041c01382dd065248640bc91f68103018c03cc00b000a271c8c8406380a207bc0058063000a496c1f98053a376015c15a802f00f2014c712905080f31f8c1e7844d20a1018e05d800a80a3002c061800500620136218928b09ce0f7c14340318016030c002803b00610116061800b000a00ee945925b0732020c0a38807043100c600580c300620014218925b0e86101c9b584a5083e064c04f4031801600140188e8903ca08341518431014100c60058005091e001400580c3011e0b0c107865d015210c4945925b0e86139c33a840708ae020406780f101ea107a002c00b018600c4024803b00ae0134018800f21a6043c061800b000a187ca5790e105c60fa486e8f9d02960e0c80a94ab014500ee03180318016030c002861f0062013402b804521a6) (q (ReplayFast.packedGroup 6 0x9c00d404580c2006c002803d008a006c002803d034e4c0c02d832500a901a6041805a80c7007c01e4061a20a00148ac405b80b645aa010d0370042389202dc0052245014e0049178806f099401b404f899a3ef2023c6151455003e664821e801702a42c791828013035c00480dd00a60224002800b001e43fc01e912b008e013c18d405381ba0024002800b0ad6004601e932b00210026004800f01b60024002811a8013014c06e8009000a3cc400280a080a7002402d80d121ee002c0298077006a383c705805f00ae427202fc2e1005a005c076929a80b700e40049132809f185c2348ba08017002c00d4045810601ea01bc037003600140fd8044806f006c002809a803743cc8bf809f003600dc8b8804f0476522c740943923060b242a6805b00ea40dc0ec824b29fa32cc077818500c6036202dd17f009e522c02f836b086a109c8c19423013e034c673801b078e00dc8b88069010a1fa494081a309920f0c0f58a7e809f00dc8b8804f00e23f02027d17f01a6013c02d808a809f027c8bf80d319ce018401b91710e7e013c3f684c9078a0f0c213849d010a4adc07e405b813e45fc0698ce729f65224034805b230606c419d8c85010e0e340464069813e006c01b917100b60c8481b404f806e45c4030936d0a9215348c185d3067608e4027405d9f860354854401ba1e645ac00d8025812e429a00dc03722e2027c0848083206e01d4012805d00f2522c00d918306d2074a012c03722e2027c04190370212026408b807d004a022c0368fc30256514c2a48069230501b6084917d006e45c42239453012201b2012c037013e020c03e9037021202648b880a7015600640128f3e815701f477140a7884e2b0479e40998132027e06e9174813b010c8bf4099822e042439680dd005e04dc045803722e2069c81b80750362004c102950300360e7c0e9809901230cec8c1404faa06013a030c01b002500de01b800f00c202fc04f80c9006d018604f809d006e187c02d9423039a08e42b58b35012208140308209073e072204fc09f013a187ca1180b0813f027401b800f0c3e45ac146856b166a2e848c08061087645840dc80aa813b0b6c01b400d801a031204cc00d0185023600682f08107003419e407f801a030203cc00d24cd01b6006809880d300341764061801a2c1a02ec00d02f9016e00687e080270034009404f801a067201bd17522c2003402e803700b6043c30f815b284608b48b5817502fa3f04027903680bb109c0ac404f96263cf201bd17f00b600dc0ad82370c3e508c03c8365015900de00684f9078e016c009861f2846013c81b803700c23f0403683d7214d016e01e8265017e097c034404f801a27d2026c10b01650086010809e808f0c8c0134043801202d201cc00522e100d6053803c805700340d2401f82ea003601a800d008e17f401583ff003d00ae01580970085007e01580f9008603c401a800d009a45c401c80df003e02a403b80470bfa040c02d944b002e013c2a4805c80b700ac01a800d008e0d6c06790a7009f00d402380eb07e603c40158043001a01348b8803901be007c03b85fd0206005c64a81cb02d6038c02e876d0eea0c940fb81e503ce033415b819b090e06e42568162807300ac01c9158809b00d402380e9008600e408e839901061c54072804d0139011e023802b2301013601a800d023a2e2422f89b6807300ac879802b006a45fc01c804701e2040c069804d23023cf407590a7230617f4a3c9477003e0fe400b917122fa074ca298071206e060c7e0404d808e00d401594192301011e021802b01f203c48bf80390d060bcc17284fb0206034c8538f3d028605ac00f808d01721dc499682b70ed21fec0f481e7019a04ec40981271459010e01590f2807300d403e8399009100d6015803922d500ae01c80052246011c02b80f905c2001407884ab008600f40fd802b03fa3cd479781a707d228147918b611e5100ae02b8005009e03e40fd804705c203c4006802b1e5e032c026805a805700ac07c810301e207b4002804f007a12ac021804705c200340178035034e016c1948f22809f03c425580570056001401c80f90206013ca00803d06ae010c01a81a703da0ca4847404781e212ac02b8046809f015c0028a0f00ae001401c940105be0d5a01cc07f01f20b8400280f109f200b40818057009e13241e183f307e203cc6078349141e1f7c2ba80390eea059418484ce80ff03c427c802d01f201fc8b890f322fe2f1421893e51f820f5c036806f206e456430f80791d9e02b203fc0f1095603fc017807f28d245fa03fc0ff01e243cc8c1807f062201c48ac872d1f8103fe8be80f101f20f1c22193950a924eb426484f9005a2e5c2048103178a10fc1e18077093a456405f917f01fb460c30e833b2916197c37786e0809f03e4170802b01e2003408184f9247e4eb43fd843b265a48dc0b3923316f2013a07dc00522c103e6013916081e30454078917481eb00148ba40f1800a045489c40ed802e0b845e182bf03b6329427e8a7506de07e436840e5875e0e9c1248e8881c7007c3dc8e6081c300bc2ff40df881201f479e40db801245b2045c3510116036a06ec00922fd036e00c8ee281af00248ea40a1835e00f202fce81047638a41e080a10546017c10640d5858a015c8bf40d1800a45fa067cbe90ab1) (ReplayFast.packedGroup 5 0x12c3da8a2e8003000402d80630036000402d8005001a034407d805b002a00140698003214e3cf46719180800701f40198005037601248bf4001803600241e38003000a00440008015005640dc039802901c2008401c802309ee031c00d800522fe034c0db918300ce429c8be80190145008e00291808043004400284292301005600480f480230014180810d000a034c029400380120a7c00140078012009c02b840a800700f401580018012006c01b83c70006000400a80070042008c7958f3305c613dc79880431e6a02043e78f290a920042011c01b000e154c0008003002a0084011802d00ee015c01a802f213e3844709805e805f006c03b873d0f322c02016c009003644b489a9133008644dc1948054804700dc0048021000e154c01e8003000200541e384cd0022091c2a482f30a2e451c89c801b05c613dc23e8c31042a1ea2010d0f3000f000c0008015000a027c016801b000a001c010896d22e201dc05b4021803600147e3806f044e0132003c0c7008a001a00ac00900360f1c013911522be3ce48b38023018e0fac03b806f0042013c01c400181f200240008003005e005402b8031077a0b8c27b83eb01ee1de495293bf06a60104786401586b23c8400a80d51f4d00be004801b005e001401f8f3b22fe034c023808b230625b40549170807f001400b803f00a2025c0454051803600144b691710152013604e9182807f0024002804c8007002404d8005007e03ec0018f3b002e013604a90a48007001479e80030002001400a8017009a025c856404d800a4d0c02e8125007210c47e0403f8012006c002803f22be3ce48b380af00ee01bc01c806b1f7900fe01f8045800a025a01fc009000a0f1c02282b703ce00fc8528f3b0e260bcc28b944d10260ab201fc045056e07a401f82d9000f006c27b8005000e01dc03783eb268600e43bc84311dc602947ca403f8012006c00283c71e86008c3898bc505b20b3c01f930d00ee3f1c56c8038808b01140168005009a3d0c4dd80ba809b002400d8005078e02f43898bc505b20b3c03b8fc7086200e2022c009000a0f1c8528f3b279a45ec389816b009900de108801b808a018400d8005007a01a400480610036001402b809b0c32163c0b9913900c2006c002803700a2454a01bc0610036001401e803722650146030801b000a153488c80610036001401e809b259e4c0a022c0610036015c028804500c2006c002911a80a301b402d8051008a018400d8005007a07ec8a6803715da4c0c89a9155064a26a2036c04500c2006c002803d03f6069c8a64051808a0184004801b000a44fa022c00900c2006c028804500c2))) (q (ReplayFast.packedGroup 3 0xadc8be825d001d001e00880090036000c0028007005640dc02d801324b64a2c4b683f300b213240f29291045a0ccc8bb401180220024001800522ea006c0018005000e00ac81b807300b60b6400c80248023000c0028fc0800f002402d800700064a2c92d84c907e600149489174801b034400140078012006c00180051e7a3f041679174800700f4003802b0005001e879805700c601ec000861707a5000e004801b00c6016c87980570076006c879800700ae018c03d805b00020b6403b858f0005001e00490f300ae018c02d8027007a00ac01880e709f20b847868a0f00c9000e00d8007004e3ca489b82e109f2) (q (ReplayFast.packedGroup 2 0x7400b807f0cb100260018001000a00248c1858f22f9002600d8003000a0024003803901524582005c01b000600240038039000a0004006800b22c10036001800522fa006c0048003000e109401c40098012024a003c01b0006001400080070516460c00f903700e603a41f4800d01a603ec04783010652) (ReplayFast.packedGroup 1 0xc002917f0036000c00280d30602002c02d801f206e00040748007007201dc0048f3d214e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39971 : (runProg 6 (evenMask 217) (s39971,get4 s39971 0) p39971).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1.H3 := by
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
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z88 := (m.sepC 2 (by decide))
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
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
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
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
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1379 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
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
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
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
  have Z1572 := (m.sepC 30 (by decide))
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
  have Z1631 := (m.upC 31 0 [30, 63] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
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
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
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
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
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
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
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
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2337 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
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
  have Z2463 := (m.upC 47 0 [45, 63] (by decide))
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
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2641 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2643 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2644 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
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
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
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
  have Z3320 := (m.conC 1 (by decide))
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
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 62] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5903 := (m.poolC false [18] [15, 63] 1 0 (by decide))
  have Z5918 := (m.poolC false [34] [15, 63] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [63] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 53] [15] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [63] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [15] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [15] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [63] 0 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6153 := (m.poolC false [6, 54] [15] 0 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 20] [63] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [63] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 36] [63] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 53] [15] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [15] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6229 := (m.poolC false [9, 60] [15] 0 0 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6231 := (m.poolC false [9, 60] [63] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6357 := (m.poolC false [17, 24] [15] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 24] [63] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6369 := (m.poolC false [17, 36] [15] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 36] [63] 0 0 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6381 := (m.poolC false [17, 53] [15] 0 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [15] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [15] 1 0 (by decide))
  have Z6389 := (m.poolC false [17, 57] [15] 0 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6391 := (m.poolC false [17, 57] [63] 0 0 (by decide))
  have Z6393 := (m.poolC false [17, 58] [15] 0 0 (by decide))
  have Z6395 := (m.poolC false [17, 58] [63] 0 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6405 := (m.poolC false [18, 24] [15] 0 0 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [15] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6433 := (m.poolC false [18, 54] [15] 0 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 24] [15] 1 0 (by decide))
  have Z6451 := (m.poolC false [20, 24] [63] 0 0 (by decide))
  have Z6452 := (m.poolC false [20, 24] [63] 0 1 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6473 := (m.poolC false [20, 53] [15] 0 0 (by decide))
  have Z6474 := (m.poolC false [20, 53] [15] 1 0 (by decide))
  have Z6476 := (m.poolC false [20, 53] [63] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 54] [15] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 58] [15] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6514 := (m.poolC false [24, 53] [15] 1 0 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6518 := (m.poolC false [24, 54] [15] 1 0 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6526 := (m.poolC false [24, 58] [15] 1 0 (by decide))
  have Z6527 := (m.poolC false [24, 58] [63] 0 0 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 60] [15] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6603 := (m.poolC false [36, 40] [63] 0 0 (by decide))
  have Z6610 := (m.poolC false [36, 53] [15] 1 0 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6634 := (m.poolC false [40, 53] [15] 1 0 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6638 := (m.poolC false [40, 54] [15] 1 0 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6642 := (m.poolC false [40, 57] [15] 1 0 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [15] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [15] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [15] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 60] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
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
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 60] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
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
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 53, 60] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 54, 58] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [40, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 60] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h11 h50 h52 h66 h69 h75 h77 h83 h89 h98 h116 h118
  have u11 := posOk (f:=f) (i:=11) ((cell (p:=z) (x:=10) (s:=0) (by decide) (by decide)).mpr h11)
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := posOk (f:=f) (i:=77) ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mpr h77)
  have u83 := negOk (f:=f) (i:=83) (fun eq => h83 ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u13 := (R u77 Z618 77)
  have u32 := Z1625
  have u96 := Z1626
  have u34 := (R u98 Z1712 98)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u51 := (R u50 (R u49 Z2490 49) 50)
  have u53 := (R u50 (R u49 Z2491 49) 50)
  have u57 := (R u50 (R u49 Z2492 49) 50)
  have u33 := (R u50 (R u49 Z2493 49) 50)
  have u17 := (R u50 (R u49 Z2494 49) 50)
  have u114 := (R u50 Z2522 50)
  have u54 := (R u52 (R u50 (R u49 Z2523 49) 50) 52)
  have u58 := (R u52 (R u50 (R u49 Z2524 49) 50) 52)
  have u18 := (R u52 (R u50 (R u49 Z2526 49) 50) 52)
  have u97 := (R u113 (R u98 (R u65 Z1695 65) 98) 113)
  have good : Claims4 f s39971 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3704,Z7021,(R u1 Z3 1)⟩,⟨Z1027,Z4840,(R Z7800 u58 58),Z1027⟩,⟨Z1853,Z5389,Z1853,Z1853⟩,⟨(R u52 (R u50 Z2639 50) 52),(R Z6374 u18 18),(R u52 (R u50 Z2639 50) 52),(R u52 (R u50 Z2639 50) 52)⟩⟩,⟨⟨Z255,Z4038,(R Z7167 u58 58),Z255⟩,⟨(R u32 Z1203 32),Z4960,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R u48 Z2032 48),Z5563,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R Z2998 u114 114),(R Z6532 u89 89),(R Z2998 u114 114),(R Z2998 u114 114)⟩⟩,⟨⟨Z405,Z4314,(R Z7504 u18 18),Z405⟩,⟨(R u32 Z1420 32),Z5064,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u11 Z2209 11),Z5724,(R u11 Z2209 11),(R u11 Z2209 11)⟩,⟨Z3232,(R Z6737 u89 89),Z3232,Z3232⟩⟩,⟨⟨Z617,Z4614,(R (R (R Z7625 u54 54) u83 83) u118 118),Z617⟩,⟨(R u96 Z1600 96),Z5239,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u48 Z2361 48),Z6035,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3452,Z6889,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3826,(R Z7087 u18 18),(R u1 Z91 1)⟩,⟨Z1070,Z4880,(R Z7830 u58 58),Z1070⟩,⟨(R (R Z1920 u69 69) u97 97),Z5423,(R (R Z1920 u69 69) u97 97),(R (R Z1920 u69 69) u97 97)⟩,⟨(R Z2731 u118 118),(R Z6416 u83 83),(R Z2731 u118 118),(R Z2731 u118 118)⟩⟩,⟨⟨(R (R Z296 u66 66) u69 69),Z4106,(R Z7214 u18 18),(R (R Z296 u66 66) u69 69)⟩,⟨(R u96 Z1242 96),Z4983,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u112 Z2071 112),Z5607,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z3048,(R (R Z6612 u54 54) u118 118),Z3048,Z3048⟩⟩,⟨⟨Z474,Z4386,(R Z7532 u18 18),Z474⟩,⟨(R u96 Z1458 96),Z5093,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u48 Z2247 48),Z5779,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨(R u48 (R u32 Z3274 32) 48),(R (R Z6793 u18 18) u83 83),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨Z671,Z4718,(R (R Z7662 u54 54) u118 118),Z671⟩,⟨(R u96 Z1645 96),Z5309,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u48 Z2403 48),Z6102,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3522,(R Z6914 u58 58),Z3522,Z3522⟩⟩⟩,⟨⟨⟨Z155,Z3869,Z7111,Z155⟩,⟨Z1138,Z4923,Z1138,Z1138⟩,⟨Z1988,Z5480,Z1988,Z1988⟩,⟨Z2833,(R Z6451 u89 89),Z2833,Z2833⟩⟩,⟨⟨Z322,Z4182,(R Z7246 u89 89),Z322⟩,⟨Z1347,Z5002,Z1347,Z1347⟩,⟨(R Z2131 u97 97),Z5665,(R Z2131 u97 97),(R Z2131 u97 97)⟩,⟨Z3108,Z6652,Z3108,Z3108⟩⟩,⟨⟨(R Z506 u66 66),Z4454,(R Z7551 u18 18),(R Z506 u66 66)⟩,⟨(R u32 Z1520 32),Z5140,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u112 Z2285 112),Z5846,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3328,(R (R Z6815 u58 58) u83 83),Z3328,Z3328⟩⟩,⟨⟨(R u77 Z764 77),Z4751,(R Z7703 u89 89),(R u77 Z764 77)⟩,⟨(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u114 114),Z5340,(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u114 114)⟩,⟨(R u112 Z2435 112),(R Z6158 u58 58),(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3566,(R (R (R Z6966 u54 54) u83 83) u118 118),Z3566,Z3566⟩⟩⟩,⟨⟨⟨Z187,Z3886,Z7141,Z187⟩,⟨Z1172,Z4940,Z1172,Z1172⟩,⟨Z2015,Z5534,Z2015,Z2015⟩,⟨(R u113 Z2927 113),Z6492,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z359,Z4250,(R (R Z7285 u54 54) u118 118),Z359⟩,⟨(R u11 Z1374 11),Z5033,(R u11 Z1374 11),(R u11 Z1374 11)⟩,⟨(R u98 Z2176 98),Z5697,(R u98 Z2176 98),(R u98 Z2176 98)⟩,⟨Z3156,(R Z6717 u18 18),Z3156,Z3156⟩⟩,⟨⟨(R u11 Z533 11),Z4522,(R (R (R (R Z7583 u54 54) u83 83) u89 89) u118 118),(R u11 Z533 11)⟩,⟨(R u96 Z1558 96),Z5195,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u77 Z2334 77),Z5958,(R u77 Z2334 77),(R u77 Z2334 77)⟩,⟨Z3393,(R Z6837 u89 89),Z3393,Z3393⟩⟩,⟨⟨Z920,Z4779,(R (R Z7730 u58 58) u89 89),Z920⟩,⟨Z1808,Z5362,Z1808,Z1808⟩,⟨(R u112 Z2482 112),(R (R Z6214 u54 54) u118 118),(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3649,(R Z6988 u89 89),Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3733,(R (R Z7030 u54 54) u118 118),(R u1 Z12 1)⟩,⟨(R (R Z1038 u83 83) u116 116),Z4850,(R (R (R Z7809 u54 54) u58 58) u118 118),(R (R Z1038 u83 83) u116 116)⟩,⟨Z1871,Z5393,Z1871,Z1871⟩,⟨(R u52 (R u50 Z2643 50) 52),(R Z6386 u18 18),(R u52 (R u50 Z2643 50) 52),(R u52 (R u50 Z2643 50) 52)⟩⟩,⟨⟨Z261,Z4058,(R Z7171 u58 58),Z261⟩,⟨(R u32 Z1212 32),Z4968,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R u48 Z2041 48),Z5573,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z3009,Z6576,Z3009,Z3009⟩⟩,⟨⟨(R u1 Z415 1),Z4334,(R (R Z7509 u18 18) u58 58),(R u1 Z415 1)⟩,⟨(R u32 Z1430 32),Z5073,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2226,Z5733,Z2226,Z2226⟩,⟨Z3248,Z6744,Z3248,Z3248⟩⟩,⟨⟨(R u77 Z650 77),Z4638,(R (R Z7630 u58 58) u83 83),(R u77 Z650 77)⟩,⟨(R u96 Z1604 96),Z5253,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u112 Z2375 112),(R Z6050 u83 83),(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3458,Z6894,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3831,(R (R Z7092 u18 18) u58 58),(R u1 Z101 1)⟩,⟨(R Z1093 u69 69),Z4907,(R (R (R Z7846 u54 54) u58 58) u118 118),(R Z1093 u69 69)⟩,⟨(R (R Z1950 u34 34) u54 54),Z5438,(R (R Z1950 u34 34) u54 54),(R (R Z1950 u34 34) u54 54)⟩,⟨Z2797,(R Z6424 u83 83),Z2797,Z2797⟩⟩,⟨⟨Z302,Z4122,(R Z7223 u83 83),Z302⟩,⟨Z1250,Z4990,Z1250,Z1250⟩,⟨Z2079,Z5620,Z2079,Z2079⟩,⟨Z3052,Z6622,Z3052,Z3052⟩⟩,⟨⟨Z479,Z4402,(R Z7537 u18 18),Z479⟩,⟨Z1484,Z5101,Z1484,Z1484⟩,⟨(R u48 Z2254 48),Z5797,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨(R u112 (R u96 Z3300 96) 112),(R Z6798 u18 18),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨(R Z695 u13 13),Z4734,(R (R Z7668 u54 54) u118 118),(R Z695 u13 13)⟩,⟨(R u96 Z1649 96),Z5319,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u48 Z2407 48),(R Z6120 u83 83),(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3530,(R Z6947 u18 18),Z3530,Z3530⟩⟩⟩,⟨⟨⟨Z160,Z3874,Z7117,Z160⟩,⟨(R Z1145 u118 118),Z4927,(R Z1145 u118 118),(R Z1145 u118 118)⟩,⟨Z1994,Z5487,Z1994,Z1994⟩,⟨Z2837,Z6462,Z2837,Z2837⟩⟩,⟨⟨Z335,Z4202,(R Z7262 u58 58),Z335⟩,⟨Z1351,Z5010,Z1351,Z1351⟩,⟨Z2136,Z5669,Z2136,Z2136⟩,⟨(R (R Z3130 u53 53) u57 57),(R (R (R Z6680 u54 54) u58 58) u118 118),(R (R Z3130 u53 53) u57 57),(R (R Z3130 u53 53) u57 57)⟩⟩,⟨⟨(R Z511 u66 66),Z4474,(R (R (R Z7560 u18 18) u54 54) u118 118),(R Z511 u66 66)⟩,⟨(R u32 Z1530 32),Z5151,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨Z2295,Z5859,Z2295,Z2295⟩,⟨Z3337,Z6820,Z3337,Z3337⟩⟩,⟨⟨(R Z775 u75 75),Z4758,(R (R Z7709 u58 58) u89 89),(R Z775 u75 75)⟩,⟨Z1770,Z5346,Z1770,Z1770⟩,⟨(R u48 Z2463 48),(R Z6178 u18 18),(R u48 Z2463 48),(R u48 Z2463 48)⟩,⟨Z3595,(R Z6971 u89 89),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3986,Z7148,(R Z191 u66 66)⟩,⟨Z1184,Z4944,Z1184,Z1184⟩,⟨Z2019,Z5540,Z2019,Z2019⟩,⟨(R Z2942 u89 89),(R Z6504 u89 89),(R Z2942 u89 89),(R Z2942 u89 89)⟩⟩,⟨⟨Z378,Z4266,(R (R Z7489 u18 18) u83 83),Z378⟩,⟨(R u11 Z1380 11),Z5043,(R u11 Z1380 11),(R u11 Z1380 11)⟩,⟨(R u98 Z2180 98),Z5701,(R u98 Z2180 98),(R u98 Z2180 98)⟩,⟨(R Z3181 u58 58),Z6722,(R Z3181 u58 58),(R Z3181 u58 58)⟩⟩,⟨⟨Z565,Z4542,(R Z7598 u83 83),Z565⟩,⟨Z1572,Z5200,Z1572,Z1572⟩,⟨Z2338,Z5982,Z2338,Z2338⟩,⟨Z3412,Z6855,Z3412,Z3412⟩⟩,⟨⟨(R (R Z934 u66 66) u114 114),Z4799,(R (R Z7777 u54 54) u118 118),(R (R Z934 u66 66) u114 114)⟩,⟨(R Z1812 u97 97),Z5366,(R Z1812 u97 97),(R Z1812 u97 97)⟩,⟨(R u112 Z2487 112),Z6226,(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3666,Z7002,Z3666,Z3666⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3759,Z7041,(R u65 Z31 65)⟩,⟨Z1042,Z4860,Z7817,Z1042⟩,⟨(R (R Z1894 u33 33) u53 53),Z5403,(R (R Z1894 u33 33) u53 53),(R (R Z1894 u33 33) u53 53)⟩,⟨(R u52 Z2647 52),(R Z6393 u18 18),(R u52 Z2647 52),(R u52 Z2647 52)⟩⟩,⟨⟨Z267,Z4074,(R (R Z7204 u18 18) u89 89),Z267⟩,⟨(R u32 Z1219 32),Z4972,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u48 Z2048 48),Z5580,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z3028,Z6588,Z3028,Z3028⟩⟩,⟨⟨(R u77 (R u65 Z437 65) 77),Z4354,(R (R Z7514 u18 18) u89 89),(R u77 (R u65 Z437 65) 77)⟩,⟨(R u96 Z1444 96),Z5078,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2236,Z5743,Z2236,Z2236⟩,⟨Z3252,Z6752,Z3252,Z3252⟩⟩,⟨⟨(R u77 Z657 77),Z4674,(R (R (R Z7638 u54 54) u89 89) u118 118),(R u77 Z657 77)⟩,⟨(R u96 Z1608 96),Z5269,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u112 Z2385 112),Z6070,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3465,Z6900,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3856,(R (R Z7096 u83 83) u89 89),(R u65 Z115 65)⟩,⟨(R Z1116 u18 18),Z4911,(R Z1116 u18 18),(R Z1116 u18 18)⟩,⟨(R u98 Z1957 98),Z5448,(R u98 Z1957 98),(R u98 Z1957 98)⟩,⟨Z2816,(R Z6434 u83 83),Z2816,Z2816⟩⟩,⟨⟨Z309,Z4142,Z7230,Z309⟩,⟨(R (R Z1278 u17 17) u57 57),Z4994,(R (R Z1278 u17 17) u57 57),(R (R Z1278 u17 17) u57 57)⟩,⟨(R Z2105 u33 33),Z5646,(R Z2105 u33 33),(R Z2105 u33 33)⟩,⟨Z3088,(R (R Z6634 u54 54) u118 118),Z3088,Z3088⟩⟩,⟨⟨Z484,Z4418,(R Z7542 u18 18),Z484⟩,⟨(R u77 Z1500 77),Z5114,(R u77 Z1500 77),(R u77 Z1500 77)⟩,⟨(R u48 Z2261 48),Z5824,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3317,(R (R Z6803 u18 18) u58 58),Z3317,Z3317⟩⟩,⟨⟨(R u77 Z704 77),Z4739,(R (R Z7681 u54 54) u118 118),(R u77 Z704 77)⟩,⟨(R u96 Z1653 96),Z5328,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u48 Z2411 48),Z6134,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3543,(R Z6952 u18 18),Z3543,Z3543⟩⟩⟩,⟨⟨⟨Z173,Z3878,(R (R (R Z7123 u54 54) u89 89) u118 118),Z173⟩,⟨Z1149,Z4932,Z1149,Z1149⟩,⟨Z2002,Z5513,Z2002,Z2002⟩,⟨(R Z2864 u54 54),(R (R Z6473 u54 54) u118 118),(R Z2864 u54 54),(R Z2864 u54 54)⟩⟩,⟨⟨Z346,Z4218,Z7271,Z346⟩,⟨(R Z1356 u89 89),Z5015,(R Z1356 u89 89),(R Z1356 u89 89)⟩,⟨(R u98 Z2164 98),Z5683,(R u98 Z2164 98),(R u98 Z2164 98)⟩,⟨Z3141,Z6694,Z3141,Z3141⟩⟩,⟨⟨(R u11 Z521 11),Z4490,(R (R Z7564 u18 18) u58 58),(R u11 Z521 11)⟩,⟨(R u32 Z1534 32),Z5160,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R Z2319 u13 13),Z5870,(R Z2319 u13 13),(R Z2319 u13 13)⟩,⟨Z3352,Z6825,Z3352,Z3352⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4768,(R Z7716 u89 89),(R u48 (R u32 Z796 32) 48)⟩,⟨(R (R Z1789 u33 33) u51 51),Z5352,(R (R Z1789 u33 33) u51 51),(R (R Z1789 u33 33) u51 51)⟩,⟨(R u112 Z2474 112),Z6186,(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3616,(R (R Z6977 u54 54) u118 118),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4002,Z7154,(R u1 Z201 1)⟩,⟨Z1194,Z4948,Z1194,Z1194⟩,⟨Z2023,Z5545,Z2023,Z2023⟩,⟨Z2984,(R (R (R Z6516 u54 54) u89 89) u118 118),Z2984,Z2984⟩⟩,⟨⟨Z383,Z4282,(R (R Z7494 u18 18) u83 83),Z383⟩,⟨(R (R Z1409 u75 75) u89 89),Z5050,(R (R Z1409 u75 75) u89 89),(R (R Z1409 u75 75) u89 89)⟩,⟨Z2191,Z5705,Z2191,Z2191⟩,⟨Z3191,Z6727,Z3191,Z3191⟩⟩,⟨⟨Z591,Z4574,(R (R (R Z7607 u54 54) u83 83) u118 118),Z591⟩,⟨(R u32 Z1576 32),Z5205,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨Z2342,Z6002,Z2342,Z2342⟩,⟨Z3422,(R (R Z6874 u54 54) u118 118),Z3422,Z3422⟩⟩,⟨⟨(R (R Z959 u17 17) u51 51),Z4812,(R (R Z7787 u54 54) u118 118),(R (R Z959 u17 17) u51 51)⟩,⟨(R Z1817 u97 97),Z5374,(R Z1817 u97 97),(R Z1817 u97 97)⟩,⟨(R u113 Z2515 113),(R (R Z6350 u18 18) u83 83),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3675,Z7008,Z3675,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3764,(R (R Z7082 u18 18) u83 83),(R u1 Z40 1)⟩,⟨(R (R Z1064 u17 17) u53 53),Z4871,(R (R Z7826 u54 54) u118 118),(R (R Z1064 u17 17) u53 53)⟩,⟨Z1905,Z5414,Z1905,Z1905⟩,⟨(R u113 Z2720 113),(R (R Z6405 u83 83) u89 89),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z289,Z4090,(R (R (R Z7210 u18 18) u54 54) u118 118),Z289⟩,⟨(R u96 Z1235 96),Z4977,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u112 Z2064 112),Z5597,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z3044,Z6600,Z3044,Z3044⟩⟩,⟨⟨Z470,Z4370,(R (R (R Z7519 u18 18) u58 58) u89 89),Z470⟩,⟨(R u96 Z1451 96),Z5085,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R Z2240 u75 75),Z5765,(R Z2240 u75 75),(R Z2240 u75 75)⟩,⟨Z3260,Z6760,Z3260,Z3260⟩⟩,⟨⟨(R u77 (R Z666 u69 69) 77),Z4690,(R Z7642 u89 89),(R u77 (R Z666 u69 69) 77)⟩,⟨(R u32 Z1633 32),Z5288,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u112 Z2389 112),(R (R Z6084 u54 54) u118 118),(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3505,(R Z6906 u89 89),Z3505,Z3505⟩⟩⟩,⟨⟨⟨Z141,Z3861,(R Z7103 u83 83),Z141⟩,⟨Z1126,Z4916,Z1126,Z1126⟩,⟨(R Z1974 u118 118),Z5458,(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨Z2827,(R Z6444 u83 83),Z2827,Z2827⟩⟩,⟨⟨Z316,Z4162,(R Z7241 u89 89),Z316⟩,⟨Z1313,Z4998,Z1313,Z1313⟩,⟨Z2110,Z5659,Z2110,Z2110⟩,⟨Z3101,(R Z6642 u58 58),Z3101,Z3101⟩⟩,⟨⟨Z497,Z4434,(R (R (R Z7547 u18 18) u54 54) u118 118),Z497⟩,⟨(R u77 Z1508 77),Z5133,(R u77 Z1508 77),(R u77 Z1508 77)⟩,⟨(R u112 Z2275 112),Z5828,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3323,(R (R Z6807 u83 83) u89 89),Z3323,Z3323⟩⟩,⟨⟨Z724,Z4745,(R Z7698 u89 89),Z724⟩,⟨(R u96 Z1657 96),Z5335,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u112 Z2431 112),(R (R Z6150 u54 54) u118 118),(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3559,(R Z6957 u18 18),Z3559,Z3559⟩⟩⟩,⟨⟨⟨Z177,Z3882,(R Z7127 u89 89),Z177⟩,⟨Z1161,Z4936,Z1161,Z1161⟩,⟨Z2009,Z5524,Z2009,Z2009⟩,⟨(R Z2891 u116 116),Z6480,(R Z2891 u116 116),(R Z2891 u116 116)⟩⟩,⟨⟨(R Z350 u69 69),Z4234,Z7276,(R Z350 u69 69)⟩,⟨(R u11 Z1363 11),Z5020,(R u11 Z1363 11),(R u11 Z1363 11)⟩,⟨Z2169,Z5693,Z2169,Z2169⟩,⟨Z3152,(R Z6708 u58 58),Z3152,Z3152⟩⟩,⟨⟨(R u11 Z528 11),Z4506,(R (R (R Z7573 u54 54) u83 83) u118 118),(R u11 Z528 11)⟩,⟨(R u96 Z1548 96),Z5173,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2329,(R Z5903 u83 83),Z2329,Z2329⟩,⟨Z3384,(R Z6831 u89 89),Z3384,Z3384⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4774,(R (R (R Z7726 u54 54) u89 89) u118 118),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1798,Z5357,Z1798,Z1798⟩,⟨(R u112 Z2478 112),Z6200,(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3620,(R Z6983 u89 89),Z3620,Z3620⟩⟩⟩,⟨⟨⟨Z247,Z4018,(R (R Z7163 u54 54) u118 118),Z247⟩,⟨Z1198,Z4952,Z1198,Z1198⟩,⟨Z2027,Z5559,Z2027,Z2027⟩,⟨(R Z2993 u114 114),(R Z6526 u89 89),(R Z2993 u114 114),(R Z2993 u114 114)⟩⟩,⟨⟨Z398,Z4298,(R (R Z7499 u18 18) u83 83),Z398⟩,⟨Z1413,Z5058,Z1413,Z1413⟩,⟨(R u11 Z2204 11),Z5711,(R u11 Z2204 11),(R u11 Z2204 11)⟩,⟨(R Z3210 u118 118),Z6731,(R Z3210 u118 118),(R Z3210 u118 118)⟩⟩,⟨⟨(R Z612 u75 75),Z4598,(R (R Z7615 u58 58) u83 83),(R Z612 u75 75)⟩,⟨(R u32 Z1580 32),Z5225,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u48 Z2351 48),(R Z6018 u58 58),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3430,Z6879,Z3430,Z3430⟩⟩,⟨⟨Z995,Z4820,(R Z7791 u58 58),Z995⟩,⟨(R u98 Z1845 98),Z5380,(R u98 Z1845 98),(R u98 Z1845 98)⟩,⟨(R u113 Z2612 113),(R Z6366 u18 18),(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3684,Z7015,Z3684,Z3684⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3706,(R (R Z7027 u54 54) u118 118),(R u1 Z4 1)⟩,⟨Z1029,Z4843,Z7801,Z1029⟩,⟨(R u98 Z1857 98),Z5390,(R u98 Z1857 98),(R u98 Z1857 98)⟩,⟨(R u52 (R u50 Z2640 50) 52),(R (R (R Z6381 u18 18) u54 54) u118 118),(R u52 (R u50 Z2640 50) 52),(R u52 (R u50 Z2640 50) 52)⟩⟩,⟨⟨Z256,Z4042,Z7168,Z256⟩,⟨(R u32 Z1206 32),Z4961,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R u48 Z2035 48),Z5564,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z2999,Z6570,Z2999,Z2999⟩⟩,⟨⟨Z406,Z4318,(R Z7505 u18 18),Z406⟩,⟨(R u32 Z1424 32),Z5065,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2217,Z5725,Z2217,Z2217⟩,⟨Z3234,Z6739,Z3234,Z3234⟩⟩,⟨⟨(R u77 Z645 77),Z4618,(R (R (R Z7626 u54 54) u83 83) u118 118),(R u77 Z645 77)⟩,⟨(R u96 Z1601 96),Z5248,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u48 Z2362 48),Z6036,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3454,(R Z6890 u89 89),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3827,(R Z7088 u18 18),(R u1 Z92 1)⟩,⟨Z1077,Z4904,Z7832,Z1077⟩,⟨(R (R Z1922 u69 69) u97 97),Z5432,(R (R Z1922 u69 69) u97 97),(R (R Z1922 u69 69) u97 97)⟩,⟨Z2787,(R Z6418 u83 83),Z2787,Z2787⟩⟩,⟨⟨(R (R Z298 u66 66) u69 69),Z4110,(R (R Z7216 u83 83) u89 89),(R (R Z298 u66 66) u69 69)⟩,⟨(R u96 Z1244 96),Z4985,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u112 Z2073 112),Z5610,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z3049,Z6614,Z3049,Z3049⟩⟩,⟨⟨Z475,Z4390,(R (R (R Z7534 u18 18) u54 54) u118 118),Z475⟩,⟨Z1463,Z5096,Z1463,Z1463⟩,⟨(R u48 Z2248 48),Z5780,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨(R u48 (R u32 Z3280 32) 48),(R Z6794 u18 18),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨(R Z692 u13 13),Z4722,Z7663,(R Z692 u13 13)⟩,⟨(R u96 Z1646 96),Z5316,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u48 Z2404 48),(R Z6114 u18 18),(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3524,Z6915,Z3524,Z3524⟩⟩⟩,⟨⟨⟨Z156,Z3870,(R (R Z7113 u54 54) u118 118),Z156⟩,⟨Z1142,Z4924,Z1142,Z1142⟩,⟨Z1989,Z5481,Z1989,Z1989⟩,⟨Z2834,(R Z6452 u89 89),Z2834,Z2834⟩⟩,⟨⟨Z323,Z4186,(R Z7247 u89 89),Z323⟩,⟨Z1348,Z5004,Z1348,Z1348⟩,⟨(R Z2133 u97 97),Z5666,(R Z2133 u97 97),(R Z2133 u97 97)⟩,⟨Z3109,(R (R Z6674 u54 54) u118 118),Z3109,Z3109⟩⟩,⟨⟨(R Z507 u66 66),Z4458,(R (R (R Z7557 u18 18) u54 54) u118 118),(R Z507 u66 66)⟩,⟨(R u32 Z1521 32),Z5143,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u112 Z2286 112),Z5855,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3331,(R Z6816 u83 83),Z3331,Z3331⟩⟩,⟨⟨(R u77 Z765 77),Z4754,(R Z7705 u89 89),(R u77 Z765 77)⟩,⟨(R (R u98 (R (R Z1762 u66 66) u97 97) 98) u114 114),Z5342,(R (R u98 (R (R Z1762 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1762 u66 66) u97 97) 98) u114 114)⟩,⟨(R u112 Z2436 112),Z6162,(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3575,(R Z6967 u83 83),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R Z188 u66 66),Z3974,(R Z7142 u58 58),(R Z188 u66 66)⟩,⟨Z1173,Z4941,Z1173,Z1173⟩,⟨Z2016,Z5537,Z2016,Z2016⟩,⟨(R u113 Z2930 113),(R Z6498 u89 89),(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨Z360,Z4254,(R (R Z7286 u54 54) u118 118),Z360⟩,⟨Z1375,Z5035,Z1375,Z1375⟩,⟨(R u98 Z2177 98),Z5698,(R u98 Z2177 98),(R u98 Z2177 98)⟩,⟨Z3157,(R Z6718 u83 83),Z3157,Z3157⟩⟩,⟨⟨(R u11 Z534 11),Z4526,(R (R Z7584 u83 83) u89 89),(R u11 Z534 11)⟩,⟨(R u96 Z1559 96),Z5196,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2335,Z5962,Z2335,Z2335⟩,⟨Z3394,(R Z6838 u89 89),Z3394,Z3394⟩⟩,⟨⟨(R Z931 u114 114),Z4787,(R Z7732 u89 89),(R Z931 u114 114)⟩,⟨Z1809,Z5363,Z1809,Z1809⟩,⟨(R u112 Z2483 112),(R (R Z6216 u54 54) u118 118),(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3651,(R Z6990 u89 89),Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z3735,Z7032,(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨(R (R Z1039 u83 83) u116 116),Z4851,(R (R Z7810 u54 54) u118 118),(R (R Z1039 u83 83) u116 116)⟩,⟨Z1873,Z5394,Z1873,Z1873⟩,⟨(R u52 (R u50 Z2644 50) 52),(R (R Z6389 u18 18) u58 58),(R u52 (R u50 Z2644 50) 52),(R u52 (R u50 Z2644 50) 52)⟩⟩,⟨⟨Z262,Z4062,Z7172,Z262⟩,⟨(R u32 Z1215 32),Z4969,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u48 Z2044 48),Z5574,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z3018,(R (R Z6582 u54 54) u118 118),Z3018,Z3018⟩⟩,⟨⟨(R u11 (R u1 Z420 1) 11),Z4338,(R Z7510 u18 18),(R u11 (R u1 Z420 1) 11)⟩,⟨(R u32 Z1431 32),Z5074,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2227,Z5738,Z2227,Z2227⟩,⟨Z3249,Z6746,Z3249,Z3249⟩⟩,⟨⟨(R u77 Z651 77),Z4642,(R Z7632 u83 83),(R u77 Z651 77)⟩,⟨(R u96 Z1605 96),Z5254,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u112 Z2376 112),Z6054,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3460,(R (R Z6896 u54 54) u118 118),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u11 (R u1 Z102 1) 11),Z3852,(R Z7093 u18 18),(R u11 (R u1 Z102 1) 11)⟩,⟨(R Z1094 u69 69),Z4908,(R (R (R Z7847 u54 54) u58 58) u118 118),(R Z1094 u69 69)⟩,⟨(R u98 Z1951 98),Z5442,(R u98 Z1951 98),(R u98 Z1951 98)⟩,⟨Z2807,(R (R (R Z6430 u54 54) u83 83) u118 118),Z2807,Z2807⟩⟩,⟨⟨Z303,Z4126,(R (R Z7224 u58 58) u83 83),Z303⟩,⟨Z1255,Z4991,Z1255,Z1255⟩,⟨Z2083,Z5624,Z2083,Z2083⟩,⟨(R Z3075 u58 58),Z6624,(R Z3075 u58 58),(R Z3075 u58 58)⟩⟩,⟨⟨Z480,Z4406,(R Z7538 u18 18),Z480⟩,⟨Z1488,Z5105,Z1488,Z1488⟩,⟨(R u48 Z2255 48),Z5801,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨(R u112 (R u96 Z3306 96) 112),(R Z6799 u18 18),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨Z697,Z4735,(R (R Z7678 u54 54) u118 118),Z697⟩,⟨(R u96 Z1650 96),Z5322,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u48 Z2408 48),Z6122,(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3531,(R (R Z6948 u18 18) u89 89),Z3531,Z3531⟩⟩⟩,⟨⟨⟨Z161,Z3875,(R Z7119 u89 89),Z161⟩,⟨(R Z1146 u118 118),Z4929,(R Z1146 u118 118),(R Z1146 u118 118)⟩,⟨Z1995,Z5493,Z1995,Z1995⟩,⟨Z2838,Z6464,Z2838,Z2838⟩⟩,⟨⟨Z336,Z4206,Z7263,Z336⟩,⟨Z1353,Z5011,Z1353,Z1353⟩,⟨Z2140,Z5671,Z2140,Z2140⟩,⟨(R (R Z3131 u53 53) u57 57),(R (R Z6684 u54 54) u118 118),(R (R Z3131 u53 53) u57 57),(R (R Z3131 u53 53) u57 57)⟩⟩,⟨⟨(R u11 Z513 11),Z4478,(R (R Z7561 u18 18) u58 58),(R u11 Z513 11)⟩,⟨(R u32 Z1531 32),Z5154,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2306,Z5863,Z2306,Z2306⟩,⟨Z3339,Z6821,Z3339,Z3339⟩⟩,⟨⟨Z777,Z4760,(R Z7710 u89 89),Z777⟩,⟨(R (R Z1786 u33 33) u51 51),Z5347,(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,⟨(R u48 Z2471 48),(R Z6180 u18 18),(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3613,Z6973,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R Z193 u66 66),Z3990,(R Z7149 u58 58),(R Z193 u66 66)⟩,⟨Z1188,Z4945,Z1188,Z1188⟩,⟨Z2020,Z5541,Z2020,Z2020⟩,⟨Z2973,(R Z6506 u89 89),Z2973,Z2973⟩⟩,⟨⟨Z379,Z4270,(R (R (R Z7490 u18 18) u83 83) u89 89),Z379⟩,⟨Z1382,Z5044,Z1382,Z1382⟩,⟨(R u98 Z2182 98),Z5702,(R u98 Z2182 98),(R u98 Z2182 98)⟩,⟨(R Z3182 u54 54),Z6723,(R Z3182 u54 54),(R Z3182 u54 54)⟩⟩,⟨⟨(R u11 Z567 11),Z4550,(R (R (R Z7600 u54 54) u83 83) u118 118),(R u11 Z567 11)⟩,⟨(R u32 Z1573 32),Z5201,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u77 Z2339 77),(R Z5986 u89 89),(R u77 Z2339 77),(R u77 Z2339 77)⟩,⟨Z3413,(R (R Z6858 u54 54) u118 118),Z3413,Z3413⟩⟩,⟨⟨Z941,Z4802,Z7778,Z941⟩,⟨(R Z1813 u97 97),Z5367,(R Z1813 u97 97),(R Z1813 u97 97)⟩,⟨(R u113 Z2511 113),Z6229,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3668,(R (R Z7004 u54 54) u118 118),Z3668,Z3668⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u69 69) u97 97),Z3761,(R Z7042 u89 89),(R (R (R (R u65 Z34 65) u66 66) u69 69) u97 97)⟩,⟨Z1044,Z4862,(R (R Z7823 u54 54) u118 118),Z1044⟩,⟨(R (R Z1896 u33 33) u53 53),Z5404,(R (R Z1896 u33 33) u53 53),(R (R Z1896 u33 33) u53 53)⟩,⟨(R u52 Z2648 52),(R Z6395 u18 18),(R u52 Z2648 52),(R u52 Z2648 52)⟩⟩,⟨⟨Z270,Z4078,(R Z7206 u18 18),Z270⟩,⟨(R u32 Z1221 32),Z4973,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u48 Z2050 48),Z5581,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z3031,(R Z6592 u58 58),Z3031,Z3031⟩⟩,⟨⟨(R u65 Z441 65),Z4358,(R (R Z7515 u18 18) u89 89),(R u65 Z441 65)⟩,⟨(R u96 Z1445 96),Z5080,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R Z2237 u75 75),Z5744,(R Z2237 u75 75),(R Z2237 u75 75)⟩,⟨Z3253,(R Z6753 u89 89),Z3253,Z3253⟩⟩,⟨⟨(R u77 Z660 77),Z4678,(R Z7639 u89 89),(R u77 Z660 77)⟩,⟨Z1624,Z5271,Z1624,Z1624⟩,⟨(R u112 Z2386 112),Z6074,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3500,(R Z6903 u18 18),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3857,(R Z7098 u83 83),(R u65 Z118 65)⟩,⟨(R Z1119 u54 54),Z4912,(R Z1119 u54 54),(R Z1119 u54 54)⟩,⟨Z1959,Z5453,Z1959,Z1959⟩,⟨Z2821,(R Z6436 u83 83),Z2821,Z2821⟩⟩,⟨⟨Z310,Z4150,(R (R Z7233 u54 54) u118 118),Z310⟩,⟨(R (R Z1279 u17 17) u57 57),Z4995,(R (R Z1279 u17 17) u57 57),(R (R Z1279 u17 17) u57 57)⟩,⟨(R (R Z2107 u33 33) u57 57),Z5653,(R (R Z2107 u33 33) u57 57),(R (R Z2107 u33 33) u57 57)⟩,⟨Z3094,(R (R Z6636 u54 54) u118 118),Z3094,Z3094⟩⟩,⟨⟨Z489,Z4422,(R (R Z7543 u18 18) u58 58),Z489⟩,⟨(R u77 Z1502 77),Z5122,(R u77 Z1502 77),(R u77 Z1502 77)⟩,⟨(R u112 Z2269 112),Z5825,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3319,(R Z6804 u18 18),Z3319,Z3319⟩⟩,⟨⟨(R u77 Z705 77),Z4740,Z7683,(R u77 Z705 77)⟩,⟨(R u96 Z1654 96),Z5330,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2428 112),Z6136,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3553,(R (R (R Z6954 u18 18) u54 54) u118 118),Z3553,Z3553⟩⟩⟩,⟨⟨⟨Z174,Z3879,(R Z7124 u89 89),Z174⟩,⟨Z1151,Z4933,Z1151,Z1151⟩,⟨Z2004,Z5516,Z2004,Z2004⟩,⟨Z2876,(R (R Z6474 u54 54) u118 118),Z2876,Z2876⟩⟩,⟨⟨(R Z347 u69 69),Z4222,(R (R Z7273 u54 54) u118 118),(R Z347 u69 69)⟩,⟨(R Z1357 u89 89),Z5016,(R Z1357 u89 89),(R Z1357 u89 89)⟩,⟨Z2166,Z5684,Z2166,Z2166⟩,⟨Z3147,Z6696,Z3147,Z3147⟩⟩,⟨⟨(R u11 Z522 11),Z4494,(R (R Z7565 u18 18) u58 58),(R u11 Z522 11)⟩,⟨(R u32 Z1535 32),Z5164,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2326,Z5872,Z2326,Z2326⟩,⟨Z3357,(R Z6826 u58 58),Z3357,Z3357⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4769,(R (R (R Z7723 u54 54) u89 89) u118 118),(R u48 (R u32 Z797 32) 48)⟩,⟨(R (R Z1791 u33 33) u51 51),Z5353,(R (R Z1791 u33 33) u51 51),(R (R Z1791 u33 33) u51 51)⟩,⟨(R u112 Z2475 112),Z6188,(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3617,(R Z6979 u58 58),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4006,(R Z7155 u58 58),(R u1 Z206 1)⟩,⟨(R Z1195 u83 83),Z4949,(R Z1195 u83 83),(R Z1195 u83 83)⟩,⟨Z2024,Z5547,Z2024,Z2024⟩,⟨Z2985,(R Z6518 u89 89),Z2985,Z2985⟩⟩,⟨⟨Z385,Z4286,(R (R (R (R Z7496 u18 18) u54 54) u83 83) u118 118),Z385⟩,⟨(R (R (R Z1410 u75 75) u83 83) u89 89),Z5053,(R (R (R Z1410 u75 75) u83 83) u89 89),(R (R (R Z1410 u75 75) u83 83) u89 89)⟩,⟨(R u11 Z2193 11),Z5706,(R u11 Z2193 11),(R u11 Z2193 11)⟩,⟨(R Z3206 u118 118),(R Z6728 u58 58),(R Z3206 u118 118),(R Z3206 u118 118)⟩⟩,⟨⟨Z605,Z4578,(R (R Z7609 u58 58) u83 83),Z605⟩,⟨(R u32 Z1577 32),Z5213,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨Z2348,(R (R Z6010 u54 54) u118 118),Z2348,Z2348⟩,⟨Z3424,(R (R (R Z6875 u54 54) u58 58) u118 118),Z3424,Z3424⟩⟩,⟨⟨(R (R Z960 u17 17) u51 51),Z4814,(R (R (R Z7788 u54 54) u58 58) u118 118),(R (R Z960 u17 17) u51 51)⟩,⟨Z1818,Z5375,Z1818,Z1818⟩,⟨(R u113 Z2517 113),(R (R Z6357 u18 18) u89 89),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3677,Z7009,Z3677,Z3677⟩⟩⟩⟩,⟨⟨⟨⟨Z88,Z3821,(R Z7083 u18 18),Z88⟩,⟨(R (R Z1065 u17 17) u53 53),Z4875,(R Z7827 u58 58),(R (R Z1065 u17 17) u53 53)⟩,⟨Z1911,Z5416,Z1911,Z1911⟩,⟨(R u113 Z2724 113),(R (R Z6406 u83 83) u89 89),(R u113 Z2724 113),(R u113 Z2724 113)⟩⟩,⟨⟨Z293,Z4094,(R Z7211 u18 18),Z293⟩,⟨(R u96 Z1236 96),Z4978,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u112 Z2065 112),Z5599,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z3045,Z6602,Z3045,Z3045⟩⟩,⟨⟨Z471,Z4374,(R (R Z7520 u18 18) u89 89),Z471⟩,⟨(R u96 Z1452 96),Z5090,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R Z2241 u75 75),Z5771,(R Z2241 u75 75),(R Z2241 u75 75)⟩,⟨Z3261,(R Z6761 u58 58),Z3261,Z3261⟩⟩,⟨⟨(R u77 (R Z668 u69 69) 77),Z4706,Z7652,(R u77 (R Z668 u69 69) 77)⟩,⟨(R u32 Z1642 32),Z5289,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2390 112),Z6086,(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3506,Z6909,Z3506,Z3506⟩⟩⟩,⟨⟨⟨Z152,Z3862,(R Z7105 u83 83),Z152⟩,⟨Z1127,Z4920,Z1127,Z1127⟩,⟨Z1977,Z5459,Z1977,Z1977⟩,⟨Z2829,(R Z6446 u83 83),Z2829,Z2829⟩⟩,⟨⟨Z317,Z4166,(R (R (R Z7243 u54 54) u89 89) u118 118),Z317⟩,⟨(R Z1328 u18 18),Z4999,(R Z1328 u18 18),(R Z1328 u18 18)⟩,⟨Z2113,Z5660,Z2113,Z2113⟩,⟨(R Z3103 u116 116),Z6646,(R Z3103 u116 116),(R Z3103 u116 116)⟩⟩,⟨⟨Z498,Z4438,(R Z7548 u18 18),Z498⟩,⟨(R u77 Z1512 77),Z5137,(R u77 Z1512 77),(R u77 Z1512 77)⟩,⟨(R u112 Z2279 112),Z5831,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3325,(R Z6811 u83 83),Z3325,Z3325⟩⟩,⟨⟨(R u11 Z741 11),Z4746,(R (R (R Z7700 u54 54) u89 89) u118 118),(R u11 Z741 11)⟩,⟨(R u96 Z1658 96),Z5336,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2432 112),(R (R Z6152 u54 54) u118 118),(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3560,(R Z6958 u18 18),Z3560,Z3560⟩⟩⟩,⟨⟨⟨Z184,Z3883,Z7137,Z184⟩,⟨Z1162,Z4937,Z1162,Z1162⟩,⟨Z2010,Z5526,Z2010,Z2010⟩,⟨(R (R Z2892 u116 116) u118 118),(R Z6484 u58 58),(R (R Z2892 u116 116) u118 118),(R (R Z2892 u116 116) u118 118)⟩⟩,⟨⟨(R Z352 u69 69),Z4238,Z7277,(R Z352 u69 69)⟩,⟨(R u11 Z1368 11),Z5029,(R u11 Z1368 11),(R u11 Z1368 11)⟩,⟨(R u98 Z2170 98),Z5694,(R u98 Z2170 98),(R u98 Z2170 98)⟩,⟨Z3153,Z6712,Z3153,Z3153⟩⟩,⟨⟨(R u11 Z530 11),Z4510,(R Z7576 u83 83),(R u11 Z530 11)⟩,⟨(R u96 Z1549 96),Z5186,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u77 Z2330 77),Z5918,(R u77 Z2330 77),(R u77 Z2330 77)⟩,⟨Z3385,(R Z6832 u89 89),Z3385,Z3385⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4775,(R (R Z7727 u58 58) u89 89),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1799,Z5358,Z1799,Z1799⟩,⟨(R u112 Z2479 112),Z6202,(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3644,(R Z6984 u89 89),Z3644,Z3644⟩⟩⟩,⟨⟨⟨Z249,Z4026,(R (R (R Z7164 u54 54) u58 58) u118 118),Z249⟩,⟨(R Z1199 u83 83),Z4956,(R Z1199 u83 83),(R Z1199 u83 83)⟩,⟨Z2028,Z5560,Z2028,Z2028⟩,⟨(R Z2994 u114 114),(R Z6527 u89 89),(R Z2994 u114 114),(R Z2994 u114 114)⟩⟩,⟨⟨Z401,Z4302,(R (R Z7500 u18 18) u83 83),Z401⟩,⟨(R u32 Z1414 32),Z5059,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R u11 Z2205 11),Z5712,(R u11 Z2205 11),(R u11 Z2205 11)⟩,⟨Z3211,(R Z6734 u18 18),Z3211,Z3211⟩⟩,⟨⟨(R Z613 u75 75),Z4602,(R Z7616 u83 83),(R Z613 u75 75)⟩,⟨(R u32 Z1581 32),Z5227,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u48 Z2352 48),Z6026,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3433,Z6880,Z3433,Z3433⟩⟩,⟨⟨Z997,Z4822,Z7792,Z997⟩,⟨(R u98 Z1846 98),Z5381,(R u98 Z1846 98),(R u98 Z1846 98)⟩,⟨(R u113 Z2613 113),(R Z6369 u18 18),(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3699,(R (R Z7017 u54 54) u118 118),Z3699,Z3699⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3708,(R (R (R Z7028 u54 54) u58 58) u118 118),(R u1 Z5 1)⟩,⟨(R Z1036 u83 83),Z4846,Z7802,(R Z1036 u83 83)⟩,⟨(R u98 Z1859 98),Z5391,(R u98 Z1859 98),(R u98 Z1859 98)⟩,⟨(R u52 (R u50 Z2641 50) 52),(R (R (R Z6382 u18 18) u54 54) u118 118),(R u52 (R u50 Z2641 50) 52),(R u52 (R u50 Z2641 50) 52)⟩⟩,⟨⟨Z258,Z4050,Z7169,Z258⟩,⟨(R u32 Z1209 32),Z4966,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u48 Z2038 48),Z5565,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z3005,Z6572,Z3005,Z3005⟩⟩,⟨⟨(R u11 (R u1 Z408 1) 11),Z4322,(R (R (R Z7507 u18 18) u54 54) u118 118),(R u11 (R u1 Z408 1) 11)⟩,⟨(R u32 Z1425 32),Z5067,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2218,Z5728,Z2218,Z2218⟩,⟨Z3235,Z6740,Z3235,Z3235⟩⟩,⟨⟨(R u77 Z647 77),Z4626,(R (R Z7627 u58 58) u83 83),(R u77 Z647 77)⟩,⟨(R u96 Z1602 96),Z5250,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u48 Z2363 48),(R Z6046 u18 18),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3455,Z6892,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u11 (R u1 Z99 1) 11),Z3829,(R (R (R Z7090 u18 18) u54 54) u118 118),(R u11 (R u1 Z99 1) 11)⟩,⟨(R Z1089 u69 69),Z4905,(R (R (R Z7843 u54 54) u58 58) u118 118),(R Z1089 u69 69)⟩,⟨(R (R Z1923 u69 69) u97 97),Z5434,(R (R Z1923 u69 69) u97 97),(R (R Z1923 u69 69) u97 97)⟩,⟨Z2795,(R Z6420 u83 83),Z2795,Z2795⟩⟩,⟨⟨(R Z299 u66 66),Z4114,(R Z7220 u83 83),(R Z299 u66 66)⟩,⟨(R u96 Z1245 96),Z4986,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u112 Z2074 112),Z5611,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z3050,Z6616,Z3050,Z3050⟩⟩,⟨⟨Z476,Z4394,(R Z7535 u18 18),Z476⟩,⟨Z1466,Z5097,Z1466,Z1466⟩,⟨(R u48 Z2249 48),Z5785,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨(R u48 (R u32 Z3283 32) 48),(R (R Z6795 u18 18) u89 89),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨(R Z693 u13 13),Z4726,(R Z7664 u58 58),(R Z693 u13 13)⟩,⟨(R u96 Z1647 96),Z5317,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u48 Z2405 48),(R Z6115 u18 18),(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3525,Z6916,Z3525,Z3525⟩⟩⟩,⟨⟨⟨Z158,Z3872,Z7114,Z158⟩,⟨(R Z1143 u118 118),Z4925,(R Z1143 u118 118),(R Z1143 u118 118)⟩,⟨Z1990,Z5482,Z1990,Z1990⟩,⟨Z2835,Z6458,Z2835,Z2835⟩⟩,⟨⟨Z326,Z4190,(R (R Z7260 u54 54) u118 118),Z326⟩,⟨Z1349,Z5006,Z1349,Z1349⟩,⟨(R Z2134 u97 97),Z5667,(R Z2134 u97 97),(R Z2134 u97 97)⟩,⟨Z3115,(R (R Z6676 u54 54) u118 118),Z3115,Z3115⟩⟩,⟨⟨(R Z509 u66 66),Z4466,(R (R (R (R Z7558 u18 18) u54 54) u58 58) u118 118),(R Z509 u66 66)⟩,⟨(R u32 Z1522 32),Z5146,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u112 Z2287 112),Z5856,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3333,(R Z6817 u83 83),Z3333,Z3333⟩⟩,⟨⟨(R u77 Z766 77),Z4756,(R (R (R Z7707 u54 54) u89 89) u118 118),(R u77 Z766 77)⟩,⟨(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u114 114),Z5344,(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u114 114)⟩,⟨(R u112 Z2437 112),Z6164,(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3589,(R (R Z6968 u58 58) u83 83),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R Z189 u66 66),Z3978,Z7143,(R Z189 u66 66)⟩,⟨Z1177,Z4942,Z1177,Z1177⟩,⟨Z2017,Z5538,Z2017,Z2017⟩,⟨(R u113 Z2933 113),(R Z6500 u89 89),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z366,Z4258,(R Z7290 u58 58),Z366⟩,⟨(R u11 Z1376 11),Z5036,(R u11 Z1376 11),(R u11 Z1376 11)⟩,⟨Z2178,Z5699,Z2178,Z2178⟩,⟨Z3158,Z6719,Z3158,Z3158⟩⟩,⟨⟨(R u11 Z536 11),Z4530,(R (R (R Z7585 u58 58) u83 83) u89 89),(R u11 Z536 11)⟩,⟨(R u96 Z1560 96),Z5197,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u77 Z2336 77),(R Z5974 u18 18),(R u77 Z2336 77),(R u77 Z2336 77)⟩,⟨Z3395,(R (R Z6851 u54 54) u118 118),Z3395,Z3395⟩⟩,⟨⟨(R (R Z932 u66 66) u114 114),Z4788,(R (R Z7771 u54 54) u118 118),(R (R Z932 u66 66) u114 114)⟩,⟨Z1810,Z5364,Z1810,Z1810⟩,⟨(R u112 Z2484 112),Z6218,(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3663,(R Z6991 u89 89),Z3663,Z3663⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3756,(R Z7035 u58 58),(R u65 Z25 65)⟩,⟨(R (R Z1040 u83 83) u116 116),Z4854,Z7813,(R (R Z1040 u83 83) u116 116)⟩,⟨Z1886,Z5396,Z1886,Z1886⟩,⟨(R u52 Z2645 52),(R (R Z6390 u18 18) u58 58),(R u52 Z2645 52),(R u52 Z2645 52)⟩⟩,⟨⟨Z263,Z4066,(R (R Z7202 u18 18) u83 83),Z263⟩,⟨(R u32 Z1216 32),Z4970,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R u48 Z2045 48),Z5576,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R (R Z3023 u51 51) u57 57),(R (R Z6584 u54 54) u118 118),(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩⟩,⟨⟨(R u11 (R u1 Z421 1) 11),Z4342,(R Z7511 u18 18),(R u11 (R u1 Z421 1) 11)⟩,⟨(R u32 Z1432 32),Z5075,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2229,Z5741,Z2229,Z2229⟩,⟨Z3250,(R Z6750 u18 18),Z3250,Z3250⟩⟩,⟨⟨(R u77 Z654 77),Z4646,(R Z7635 u89 89),(R u77 Z654 77)⟩,⟨(R u96 Z1606 96),Z5255,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u112 Z2377 112),(R Z6058 u89 89),(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3462,Z6897,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u11 (R u1 Z103 1) 11),Z3854,(R Z7094 u18 18),(R u11 (R u1 Z103 1) 11)⟩,⟨Z1095,Z4909,(R Z7852 u58 58),Z1095⟩,⟨Z1954,Z5443,Z1954,Z1954⟩,⟨(R (R Z2813 u51 51) u53 53),(R (R (R Z6432 u54 54) u83 83) u118 118),(R (R Z2813 u51 51) u53 53),(R (R Z2813 u51 51) u53 53)⟩⟩,⟨⟨Z306,Z4130,(R Z7225 u83 83),Z306⟩,⟨(R Z1275 u17 17),Z4992,(R Z1275 u17 17),(R Z1275 u17 17)⟩,⟨Z2084,Z5627,Z2084,Z2084⟩,⟨Z3081,Z6626,Z3081,Z3081⟩⟩,⟨⟨Z481,Z4410,(R Z7539 u18 18),Z481⟩,⟨(R Z1489 u13 13),Z5106,(R Z1489 u13 13),(R Z1489 u13 13)⟩,⟨(R u48 Z2259 48),Z5818,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨(R u112 (R u96 Z3309 96) 112),(R (R (R Z6801 u18 18) u54 54) u118 118),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨(R u77 Z702 77),Z4736,(R (R (R Z7679 u54 54) u58 58) u118 118),(R u77 Z702 77)⟩,⟨(R u96 Z1651 96),Z5326,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u48 Z2409 48),Z6124,(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3533,(R Z6950 u18 18),Z3533,Z3533⟩⟩⟩,⟨⟨⟨Z162,Z3876,(R Z7120 u89 89),Z162⟩,⟨(R Z1147 u118 118),Z4930,(R Z1147 u118 118),(R Z1147 u118 118)⟩,⟨Z1996,Z5498,Z1996,Z1996⟩,⟨Z2839,Z6466,Z2839,Z2839⟩⟩,⟨⟨Z343,Z4210,Z7264,Z343⟩,⟨(R Z1354 u89 89),Z5013,(R Z1354 u89 89),(R Z1354 u89 89)⟩,⟨(R Z2158 u34 34),Z5679,(R Z2158 u34 34),(R Z2158 u34 34)⟩,⟨Z3134,(R (R Z6688 u54 54) u118 118),Z3134,Z3134⟩⟩,⟨⟨(R u11 Z518 11),Z4482,(R Z7562 u18 18),(R u11 Z518 11)⟩,⟨(R u32 Z1532 32),Z5156,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2312,Z5864,Z2312,Z2312⟩,⟨Z3341,Z6822,Z3341,Z3341⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4762,(R (R (R Z7713 u54 54) u89 89) u118 118),(R u48 (R u32 Z787 32) 48)⟩,⟨(R Z1787 u33 33),Z5349,(R Z1787 u33 33),(R Z1787 u33 33)⟩,⟨(R u112 Z2472 112),(R Z6182 u83 83),(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3614,Z6974,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3994,Z7150,(R u1 Z195 1)⟩,⟨Z1189,Z4946,Z1189,Z1189⟩,⟨Z2021,Z5543,Z2021,Z2021⟩,⟨Z2976,(R Z6508 u89 89),Z2976,Z2976⟩⟩,⟨⟨Z380,Z4274,(R (R Z7492 u18 18) u83 83),Z380⟩,⟨(R (R (R Z1407 u75 75) u83 83) u89 89),Z5047,(R (R (R Z1407 u75 75) u83 83) u89 89),(R (R (R Z1407 u75 75) u83 83) u89 89)⟩,⟨Z2185,Z5703,Z2185,Z2185⟩,⟨(R (R Z3184 u54 54) u58 58),Z6724,(R (R Z3184 u54 54) u58 58),(R (R Z3184 u54 54) u58 58)⟩⟩,⟨⟨(R u11 Z568 11),Z4558,(R (R Z7602 u58 58) u83 83),(R u11 Z568 11)⟩,⟨(R u32 Z1574 32),Z5202,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u77 Z2340 77),Z5994,(R u77 Z2340 77),(R u77 Z2340 77)⟩,⟨Z3417,(R (R Z6864 u54 54) u118 118),Z3417,Z3417⟩⟩,⟨⟨(R Z957 u17 17),Z4805,Z7780,(R Z957 u17 17)⟩,⟨(R Z1814 u97 97),Z5368,(R Z1814 u97 97),(R Z1814 u97 97)⟩,⟨(R u113 Z2512 113),Z6230,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3670,Z7005,Z3670,Z3670⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3762,(R (R Z7048 u54 54) u118 118),(R u1 Z36 1)⟩,⟨Z1050,Z4868,(R (R (R Z7824 u54 54) u58 58) u118 118),Z1050⟩,⟨(R (R Z1897 u33 33) u53 53),Z5405,(R (R Z1897 u33 33) u53 53),(R (R Z1897 u33 33) u53 53)⟩,⟨(R u113 Z2718 113),(R Z6402 u83 83),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z287,Z4082,(R Z7207 u18 18),Z287⟩,⟨(R u96 Z1229 96),Z4974,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u112 Z2058 112),Z5585,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z3032,Z6594,Z3032,Z3032⟩⟩,⟨⟨(R u77 (R u65 Z450 65) 77),Z4362,(R (R (R (R Z7517 u18 18) u54 54) u89 89) u118 118),(R u77 (R u65 Z450 65) 77)⟩,⟨(R u96 Z1446 96),Z5082,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R Z2238 u75 75),Z5751,(R Z2238 u75 75),(R Z2238 u75 75)⟩,⟨Z3254,Z6757,Z3254,Z3254⟩⟩,⟨⟨(R u77 Z663 77),Z4682,(R (R Z7640 u58 58) u89 89),(R u77 Z663 77)⟩,⟨(R u32 Z1631 32),Z5277,(R u32 Z1631 32),(R u32 Z1631 32)⟩,⟨(R u112 Z2387 112),Z6076,(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3501,(R Z6904 u83 83),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3859,(R Z7099 u83 83),(R u65 Z127 65)⟩,⟨(R (R Z1121 u18 18) u54 54),Z4913,(R (R Z1121 u18 18) u54 54),(R (R Z1121 u18 18) u54 54)⟩,⟨(R u98 Z1963 98),Z5456,(R u98 Z1963 98),(R u98 Z1963 98)⟩,⟨Z2822,(R (R Z6440 u58 58) u83 83),Z2822,Z2822⟩⟩,⟨⟨Z314,Z4154,(R Z7235 u58 58),Z314⟩,⟨(R (R Z1280 u17 17) u57 57),Z4996,(R (R Z1280 u17 17) u57 57),(R (R Z1280 u17 17) u57 57)⟩,⟨(R (R Z2108 u33 33) u57 57),Z5657,(R (R Z2108 u33 33) u57 57),(R (R Z2108 u33 33) u57 57)⟩,⟨(R Z3099 u116 116),Z6638,(R Z3099 u116 116),(R Z3099 u116 116)⟩⟩,⟨⟨Z492,Z4426,(R Z7544 u18 18),Z492⟩,⟨(R u77 Z1506 77),Z5128,(R u77 Z1506 77),(R u77 Z1506 77)⟩,⟨(R u112 Z2273 112),Z5826,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3320,(R Z6805 u18 18),Z3320,Z3320⟩⟩,⟨⟨(R u77 Z706 77),Z4742,(R Z7685 u58 58),(R u77 Z706 77)⟩,⟨(R u96 Z1655 96),Z5332,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2429 112),Z6138,(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3555,(R Z6955 u18 18),Z3555,Z3555⟩⟩⟩,⟨⟨⟨Z175,Z3880,(R (R Z7125 u58 58) u89 89),Z175⟩,⟨Z1155,Z4934,Z1155,Z1155⟩,⟨Z2006,Z5520,Z2006,Z2006⟩,⟨(R (R Z2887 u116 116) u118 118),(R (R Z6476 u54 54) u118 118),(R (R Z2887 u116 116) u118 118),(R (R Z2887 u116 116) u118 118)⟩⟩,⟨⟨(R Z348 u69 69),Z4226,Z7274,(R Z348 u69 69)⟩,⟨(R Z1358 u89 89),Z5018,(R Z1358 u89 89),(R Z1358 u89 89)⟩,⟨(R u98 Z2167 98),Z5686,(R u98 Z2167 98),(R u98 Z2167 98)⟩,⟨Z3150,Z6700,Z3150,Z3150⟩⟩,⟨⟨(R u11 Z524 11),Z4498,(R Z7566 u18 18),(R u11 Z524 11)⟩,⟨(R u96 Z1546 96),Z5167,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2327,Z5879,Z2327,Z2327⟩,⟨Z3359,Z6827,Z3359,Z3359⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4770,(R (R (R (R Z7724 u54 54) u58 58) u89 89) u118 118),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1796,Z5355,Z1796,Z1796⟩,⟨(R u112 Z2476 112),(R Z6190 u89 89),(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3618,Z6980,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4010,Z7156,(R u1 Z207 1)⟩,⟨(R Z1196 u83 83),Z4950,(R Z1196 u83 83),(R Z1196 u83 83)⟩,⟨Z2025,Z5548,Z2025,Z2025⟩,⟨Z2988,(R Z6520 u89 89),Z2988,Z2988⟩⟩,⟨⟨Z386,Z4290,(R (R Z7497 u18 18) u83 83),Z386⟩,⟨(R (R Z1411 u75 75) u83 83),Z5055,(R (R Z1411 u75 75) u83 83),(R (R Z1411 u75 75) u83 83)⟩,⟨(R u11 Z2202 11),Z5707,(R u11 Z2202 11),(R u11 Z2202 11)⟩,⟨Z3207,Z6729,Z3207,Z3207⟩⟩,⟨⟨Z606,Z4582,(R (R (R Z7613 u54 54) u83 83) u118 118),Z606⟩,⟨(R u32 Z1578 32),Z5214,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u48 Z2349 48),(R (R Z6012 u54 54) u118 118),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3427,(R (R Z6876 u54 54) u118 118),Z3427,Z3427⟩⟩,⟨⟨(R (R Z962 u17 17) u51 51),Z4817,(R (R Z7789 u54 54) u118 118),(R (R Z962 u17 17) u51 51)⟩,⟨(R u52 Z1828 52),Z5376,(R u52 Z1828 52),(R u52 Z1828 52)⟩,⟨(R u113 Z2519 113),(R (R Z6358 u18 18) u89 89),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3680,(R (R Z7011 u54 54) u118 118),Z3680,Z3680⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z3823,(R (R Z7084 u18 18) u89 89),(R u1 Z89 1)⟩,⟨(R (R Z1067 u17 17) u53 53),Z4878,Z7828,(R (R Z1067 u17 17) u53 53)⟩,⟨(R Z1918 u97 97),Z5420,(R Z1918 u97 97),(R Z1918 u97 97)⟩,⟨(R u113 Z2725 113),(R (R Z6408 u83 83) u89 89),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R (R Z294 u66 66) u69 69),Z4098,(R (R Z7212 u18 18) u58 58),(R (R Z294 u66 66) u69 69)⟩,⟨(R u96 Z1238 96),Z4979,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u112 Z2067 112),Z5600,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z3046,Z6603,Z3046,Z3046⟩⟩,⟨⟨Z472,Z4378,(R (R Z7521 u18 18) u89 89),Z472⟩,⟨(R u96 Z1456 96),Z5091,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2242,Z5775,Z2242,Z2242⟩,⟨Z3262,Z6762,Z3262,Z3262⟩⟩,⟨⟨(R u77 (R Z669 u69 69) 77),Z4710,(R (R Z7655 u54 54) u118 118),(R u77 (R Z669 u69 69) 77)⟩,⟨(R u96 Z1643 96),Z5298,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2401,Z6094,Z2401,Z2401⟩,⟨Z3519,(R (R Z6912 u54 54) u118 118),Z3519,Z3519⟩⟩⟩,⟨⟨⟨Z153,Z3866,(R Z7107 u89 89),Z153⟩,⟨Z1129,Z4921,Z1129,Z1129⟩,⟨Z1983,Z5466,Z1983,Z1983⟩,⟨Z2830,(R Z6448 u83 83),Z2830,Z2830⟩⟩,⟨⟨Z318,Z4174,(R Z7244 u89 89),Z318⟩,⟨(R Z1330 u58 58),Z5000,(R Z1330 u58 58),(R Z1330 u58 58)⟩,⟨Z2116,Z5661,Z2116,Z2116⟩,⟨(R Z3104 u116 116),Z6648,(R Z3104 u116 116),(R Z3104 u116 116)⟩⟩,⟨⟨Z501,Z4442,(R (R Z7549 u18 18) u58 58),Z501⟩,⟨(R Z1514 u89 89),Z5138,(R Z1514 u89 89),(R Z1514 u89 89)⟩,⟨(R u112 Z2280 112),Z5832,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3326,(R (R (R Z6813 u54 54) u83 83) u118 118),Z3326,Z3326⟩⟩,⟨⟨(R u11 Z742 11),Z4747,(R Z7701 u89 89),(R u11 Z742 11)⟩,⟨(R u98 Z1749 98),Z5337,(R u98 Z1749 98),(R u98 Z1749 98)⟩,⟨(R u112 Z2433 112),Z6153,(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3561,(R (R Z6960 u83 83) u89 89),Z3561,Z3561⟩⟩⟩,⟨⟨⟨Z185,Z3884,Z7138,Z185⟩,⟨Z1164,Z4938,Z1164,Z1164⟩,⟨Z2013,Z5529,Z2013,Z2013⟩,⟨(R u113 Z2921 113),Z6486,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z353,Z4242,(R (R Z7283 u54 54) u118 118),Z353⟩,⟨Z1371,Z5030,Z1371,Z1371⟩,⟨(R u98 Z2171 98),Z5695,(R u98 Z2171 98),(R u98 Z2171 98)⟩,⟨Z3154,Z6713,Z3154,Z3154⟩⟩,⟨⟨(R u11 Z531 11),Z4514,(R (R Z7580 u83 83) u89 89),(R u11 Z531 11)⟩,⟨(R u96 Z1556 96),Z5193,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2332,Z5954,Z2332,Z2332⟩,⟨Z3388,(R (R (R Z6834 u54 54) u89 89) u118 118),Z3388,Z3388⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4776,(R Z7728 u89 89),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1800,Z5359,Z1800,Z1800⟩,⟨(R u112 Z2480 112),Z6204,(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3645,(R Z6985 u89 89),Z3645,Z3645⟩⟩⟩,⟨⟨⟨Z250,Z4030,(R (R Z7165 u54 54) u118 118),Z250⟩,⟨(R Z1200 u83 83),Z4957,(R Z1200 u83 83),(R Z1200 u83 83)⟩,⟨Z2029,Z5561,Z2029,Z2029⟩,⟨(R Z2996 u114 114),(R Z6528 u89 89),(R Z2996 u114 114),(R Z2996 u114 114)⟩⟩,⟨⟨Z403,Z4306,(R (R Z7501 u18 18) u89 89),Z403⟩,⟨(R u32 Z1418 32),Z5061,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨(R u11 Z2207 11),Z5714,(R u11 Z2207 11),(R u11 Z2207 11)⟩,⟨Z3222,(R Z6735 u83 83),Z3222,Z3222⟩⟩,⟨⟨(R Z614 u75 75),Z4606,(R (R (R Z7623 u54 54) u83 83) u118 118),(R Z614 u75 75)⟩,⟨(R u32 Z1582 32),Z5229,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u48 Z2359 48),Z6030,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3434,Z6884,Z3434,Z3434⟩⟩,⟨⟨(R u52 Z999 52),Z4833,(R Z7794 u58 58),(R u52 Z999 52)⟩,⟨(R u98 Z1848 98),Z5385,(R u98 Z1848 98),(R u98 Z1848 98)⟩,⟨(R u113 Z2615 113),(R Z6370 u18 18),(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3701,Z7018,Z3701,Z3701⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3710,(R (R Z7029 u54 54) u118 118),(R u1 Z8 1)⟩,⟨(R (R Z1037 u83 83) u116 116),Z4848,(R (R Z7808 u54 54) u118 118),(R (R Z1037 u83 83) u116 116)⟩,⟨(R Z1869 u116 116),Z5392,(R Z1869 u116 116),(R Z1869 u116 116)⟩,⟨(R u52 (R u50 Z2642 50) 52),(R (R (R Z6384 u18 18) u54 54) u118 118),(R u52 (R u50 Z2642 50) 52),(R u52 (R u50 Z2642 50) 52)⟩⟩,⟨⟨Z260,Z4054,(R Z7170 u58 58),Z260⟩,⟨(R u32 Z1210 32),Z4967,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R u48 Z2039 48),Z5571,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z3006,Z6574,Z3006,Z3006⟩⟩,⟨⟨(R u1 Z414 1),Z4330,(R Z7508 u18 18),(R u1 Z414 1)⟩,⟨(R u32 Z1426 32),Z5068,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2223,Z5731,Z2223,Z2223⟩,⟨Z3236,(R (R Z6743 u54 54) u118 118),Z3236,Z3236⟩⟩,⟨⟨(R u77 Z648 77),Z4634,(R Z7628 u83 83),(R u77 Z648 77)⟩,⟨(R u96 Z1603 96),Z5252,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u48 Z2364 48),(R Z6048 u18 18),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3456,Z6893,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3830,(R Z7091 u18 18),(R u1 Z100 1)⟩,⟨(R Z1091 u69 69),Z4906,(R (R Z7844 u54 54) u118 118),(R Z1091 u69 69)⟩,⟨Z1924,Z5435,Z1924,Z1924⟩,⟨Z2796,(R Z6422 u83 83),Z2796,Z2796⟩⟩,⟨⟨Z300,Z4118,(R (R (R Z7222 u54 54) u83 83) u118 118),Z300⟩,⟨(R u96 Z1247 96),Z4988,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u112 Z2076 112),Z5612,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z3051,(R Z6618 u58 58),Z3051,Z3051⟩⟩,⟨⟨Z478,Z4398,(R (R Z7536 u18 18) u58 58),Z478⟩,⟨Z1477,Z5100,Z1477,Z1477⟩,⟨(R u48 Z2253 48),Z5787,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨(R u48 (R u32 Z3284 32) 48),(R Z6797 u18 18),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨(R Z694 u13 13),Z4733,Z7665,(R Z694 u13 13)⟩,⟨(R u96 Z1648 96),Z5318,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u48 Z2406 48),(R Z6118 u83 83),(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3528,(R (R Z6946 u18 18) u83 83),Z3528,Z3528⟩⟩⟩,⟨⟨⟨Z159,Z3873,Z7116,Z159⟩,⟨(R Z1144 u118 118),Z4926,(R Z1144 u118 118),(R Z1144 u118 118)⟩,⟨Z1993,Z5483,Z1993,Z1993⟩,⟨Z2836,Z6460,Z2836,Z2836⟩⟩,⟨⟨Z334,Z4198,Z7261,Z334⟩,⟨Z1350,Z5009,Z1350,Z1350⟩,⟨(R Z2135 u97 97),Z5668,(R Z2135 u97 97),(R Z2135 u97 97)⟩,⟨Z3121,(R (R (R Z6678 u54 54) u58 58) u118 118),Z3121,Z3121⟩⟩,⟨⟨(R Z510 u66 66),Z4470,(R (R (R Z7559 u18 18) u54 54) u118 118),(R Z510 u66 66)⟩,⟨(R u32 Z1523 32),Z5148,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2292,Z5857,Z2292,Z2292⟩,⟨Z3335,(R Z6818 u89 89),Z3335,Z3335⟩⟩,⟨⟨Z770,Z4757,(R Z7708 u89 89),Z770⟩,⟨Z1765,Z5345,Z1765,Z1765⟩,⟨Z2453,Z6166,Z2453,Z2453⟩,⟨Z3591,(R Z6969 u83 83),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3982,(R (R Z7147 u54 54) u118 118),(R Z190 u66 66)⟩,⟨Z1178,Z4943,Z1178,Z1178⟩,⟨Z2018,Z5539,Z2018,Z2018⟩,⟨(R u113 Z2936 113),(R Z6502 u89 89),(R u113 Z2936 113),(R u113 Z2936 113)⟩⟩,⟨⟨Z377,Z4262,(R Z7291 u58 58),Z377⟩,⟨(R u11 Z1379 11),Z5042,(R u11 Z1379 11),(R u11 Z1379 11)⟩,⟨(R u98 Z2179 98),Z5700,(R u98 Z2179 98),(R u98 Z2179 98)⟩,⟨(R (R Z3180 u54 54) u58 58),(R Z6720 u89 89),(R (R Z3180 u54 54) u58 58),(R (R Z3180 u54 54) u58 58)⟩⟩,⟨⟨(R u11 Z538 11),Z4538,(R (R Z7586 u83 83) u89 89),(R u11 Z538 11)⟩,⟨(R u96 Z1561 96),Z5198,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u77 Z2337 77),(R Z5978 u83 83),(R u77 Z2337 77),(R u77 Z2337 77)⟩,⟨Z3397,Z6854,Z3397,Z3397⟩⟩,⟨⟨(R (R Z933 u66 66) u114 114),Z4794,Z7774,(R (R Z933 u66 66) u114 114)⟩,⟨Z1811,Z5365,Z1811,Z1811⟩,⟨(R u112 Z2485 112),(R Z6224 u58 58),(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3665,Z7001,Z3665,Z3665⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3758,(R Z7039 u18 18),(R u65 Z26 65)⟩,⟨(R Z1041 u116 116),Z4859,(R Z7815 u58 58),(R Z1041 u116 116)⟩,⟨(R (R Z1892 u33 33) u53 53),Z5397,(R (R Z1892 u33 33) u53 53),(R (R Z1892 u33 33) u53 53)⟩,⟨(R u52 Z2646 52),(R (R Z6391 u18 18) u58 58),(R u52 Z2646 52),(R u52 Z2646 52)⟩⟩,⟨⟨Z265,Z4070,(R Z7203 u18 18),Z265⟩,⟨(R u32 Z1218 32),Z4971,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u48 Z2047 48),Z5579,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R (R Z3025 u51 51) u57 57),Z6586,(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩⟩,⟨⟨(R u1 Z426 1),Z4346,(R (R Z7513 u18 18) u89 89),(R u1 Z426 1)⟩,⟨(R u96 Z1440 96),Z5076,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2232,Z5742,Z2232,Z2232⟩,⟨Z3251,(R Z6751 u83 83),Z3251,Z3251⟩⟩,⟨⟨(R u77 Z656 77),Z4650,(R Z7636 u89 89),(R u77 Z656 77)⟩,⟨(R u96 Z1607 96),Z5257,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u112 Z2378 112),Z6066,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3464,Z6899,Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3855,(R Z7095 u83 83),(R u1 Z104 1)⟩,⟨Z1103,Z4910,Z1103,Z1103⟩,⟨(R u98 Z1955 98),Z5446,(R u98 Z1955 98),(R u98 Z1955 98)⟩,⟨Z2815,(R Z6433 u83 83),Z2815,Z2815⟩⟩,⟨⟨Z308,Z4138,(R Z7226 u83 83),Z308⟩,⟨(R (R Z1276 u17 17) u57 57),Z4993,(R (R Z1276 u17 17) u57 57),(R (R Z1276 u17 17) u57 57)⟩,⟨(R (R Z2104 u33 33) u57 57),Z5631,(R (R Z2104 u33 33) u57 57),(R (R Z2104 u33 33) u57 57)⟩,⟨Z3082,Z6628,Z3082,Z3082⟩⟩,⟨⟨Z483,Z4414,(R (R (R Z7541 u18 18) u54 54) u118 118),Z483⟩,⟨(R Z1490 u13 13),Z5107,(R Z1490 u13 13),(R Z1490 u13 13)⟩,⟨(R u48 Z2260 48),Z5822,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨(R u112 (R u96 Z3310 96) 112),(R Z6802 u18 18),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨(R u77 Z703 77),Z4737,(R (R Z7680 u54 54) u118 118),(R u77 Z703 77)⟩,⟨(R u96 Z1652 96),Z5327,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u48 Z2410 48),(R Z6126 u89 89),(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3542,(R Z6951 u18 18),Z3542,Z3542⟩⟩⟩,⟨⟨⟨Z165,Z3877,(R Z7121 u89 89),Z165⟩,⟨Z1148,Z4931,Z1148,Z1148⟩,⟨Z2001,Z5502,Z2001,Z2001⟩,⟨Z2840,Z6468,Z2840,Z2840⟩⟩,⟨⟨Z344,Z4214,(R (R Z7267 u54 54) u118 118),Z344⟩,⟨(R Z1355 u89 89),Z5014,(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨(R (R Z2162 u34 34) u58 58),Z5681,(R (R Z2162 u34 34) u58 58),(R (R Z2162 u34 34) u58 58)⟩,⟨Z3135,(R Z6692 u58 58),Z3135,Z3135⟩⟩,⟨⟨(R u11 Z519 11),Z4486,(R Z7563 u18 18),(R u11 Z519 11)⟩,⟨(R u32 Z1533 32),Z5158,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R Z2318 u13 13),Z5869,(R Z2318 u13 13),(R Z2318 u13 13)⟩,⟨Z3351,(R (R Z6824 u54 54) u118 118),Z3351,Z3351⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4767,(R Z7714 u89 89),(R u48 (R u32 Z793 32) 48)⟩,⟨(R (R Z1788 u33 33) u51 51),Z5351,(R (R Z1788 u33 33) u51 51),(R (R Z1788 u33 33) u51 51)⟩,⟨(R u112 Z2473 112),(R Z6184 u83 83),(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3615,Z6975,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3998,(R (R Z7153 u54 54) u118 118),(R u1 Z200 1)⟩,⟨Z1190,Z4947,Z1190,Z1190⟩,⟨Z2022,Z5544,Z2022,Z2022⟩,⟨Z2982,(R (R (R Z6514 u54 54) u89 89) u118 118),Z2982,Z2982⟩⟩,⟨⟨Z382,Z4278,(R (R Z7493 u18 18) u83 83),Z382⟩,⟨(R (R Z1408 u83 83) u89 89),Z5048,(R (R Z1408 u83 83) u89 89),(R (R Z1408 u83 83) u89 89)⟩,⟨Z2189,Z5704,Z2189,Z2189⟩,⟨Z3190,(R (R Z6726 u54 54) u118 118),Z3190,Z3190⟩⟩,⟨⟨(R u11 Z569 11),Z4566,(R Z7603 u83 83),(R u11 Z569 11)⟩,⟨(R u32 Z1575 32),Z5203,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u77 Z2341 77),Z5998,(R u77 Z2341 77),(R u77 Z2341 77)⟩,⟨Z3418,Z6867,Z3418,Z3418⟩⟩,⟨⟨(R (R Z958 u17 17) u51 51),Z4807,Z7781,(R (R Z958 u17 17) u51 51)⟩,⟨(R Z1815 u97 97),Z5372,(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨(R u113 Z2514 113),Z6231,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3672,Z7007,Z3672,Z3672⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3763,Z7052,(R u1 Z37 1)⟩,⟨(R Z1063 u17 17),Z4870,(R (R Z7825 u54 54) u118 118),(R Z1063 u17 17)⟩,⟨Z1899,Z5411,Z1899,Z1899⟩,⟨(R u113 Z2719 113),(R Z6404 u83 83),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z288,Z4086,(R Z7208 u18 18),Z288⟩,⟨(R u96 Z1232 96),Z4976,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u112 Z2061 112),Z5592,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z3035,Z6596,Z3035,Z3035⟩⟩,⟨⟨Z459,Z4366,(R (R Z7518 u18 18) u89 89),Z459⟩,⟨(R u96 Z1450 96),Z5083,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R Z2239 u75 75),Z5764,(R Z2239 u75 75),(R Z2239 u75 75)⟩,⟨Z3258,(R (R Z6759 u54 54) u118 118),Z3258,Z3258⟩⟩,⟨⟨(R u77 (R Z665 u69 69) 77),Z4686,(R Z7641 u89 89),(R u77 (R Z665 u69 69) 77)⟩,⟨(R u32 Z1632 32),Z5286,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u112 Z2388 112),(R (R Z6082 u54 54) u118 118),(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3503,Z6905,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R (R Z139 u75 75) u83 83),Z3860,(R (R (R Z7102 u54 54) u83 83) u118 118),(R (R Z139 u75 75) u83 83)⟩,⟨Z1122,Z4915,Z1122,Z1122⟩,⟨(R u98 Z1968 98),Z5457,(R u98 Z1968 98),(R u98 Z1968 98)⟩,⟨Z2823,(R Z6442 u83 83),Z2823,Z2823⟩⟩,⟨⟨Z315,Z4158,(R Z7240 u89 89),Z315⟩,⟨Z1307,Z4997,Z1307,Z1307⟩,⟨(R (R Z2109 u33 33) u57 57),Z5658,(R (R Z2109 u33 33) u57 57),(R (R Z2109 u33 33) u57 57)⟩,⟨(R Z3100 u116 116),Z6640,(R Z3100 u116 116),(R Z3100 u116 116)⟩⟩,⟨⟨Z495,Z4430,(R Z7545 u18 18),Z495⟩,⟨Z1507,Z5132,Z1507,Z1507⟩,⟨(R u112 Z2274 112),Z5827,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3321,(R Z6806 u83 83),Z3321,Z3321⟩⟩,⟨⟨Z723,Z4743,(R Z7697 u89 89),Z723⟩,⟨(R u96 Z1656 96),Z5334,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 Z2430 112),Z6142,(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3557,(R (R Z6956 u18 18) u58 58),Z3557,Z3557⟩⟩⟩,⟨⟨⟨Z176,Z3881,(R Z7126 u89 89),Z176⟩,⟨Z1160,Z4935,Z1160,Z1160⟩,⟨Z2007,Z5521,Z2007,Z2007⟩,⟨(R Z2890 u118 118),Z6478,(R Z2890 u118 118),(R Z2890 u118 118)⟩⟩,⟨⟨(R Z349 u69 69),Z4230,(R Z7275 u58 58),(R Z349 u69 69)⟩,⟨Z1360,Z5019,Z1360,Z1360⟩,⟨Z2168,Z5687,Z2168,Z2168⟩,⟨Z3151,(R Z6704 u58 58),Z3151,Z3151⟩⟩,⟨⟨(R u11 Z525 11),Z4502,(R Z7569 u83 83),(R u11 Z525 11)⟩,⟨(R u96 Z1547 96),Z5171,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u77 Z2328 77),Z5883,(R u77 Z2328 77),(R u77 Z2328 77)⟩,⟨Z3375,Z6828,Z3375,Z3375⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4772,(R (R (R Z7725 u54 54) u89 89) u118 118),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1797,Z5356,Z1797,Z1797⟩,⟨(R u112 Z2477 112),Z6198,(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3619,Z6981,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4014,Z7157,(R u1 Z213 1)⟩,⟨(R Z1197 u83 83),Z4951,(R Z1197 u83 83),(R Z1197 u83 83)⟩,⟨Z2026,Z5558,Z2026,Z2026⟩,⟨Z2991,(R (R Z6524 u58 58) u89 89),Z2991,Z2991⟩⟩,⟨⟨Z389,Z4294,(R (R (R Z7498 u18 18) u58 58) u83 83),Z389⟩,⟨(R (R (R Z1412 u75 75) u83 83) u89 89),Z5057,(R (R (R Z1412 u75 75) u83 83) u89 89),(R (R (R Z1412 u75 75) u83 83) u89 89)⟩,⟨Z2203,Z5710,Z2203,Z2203⟩,⟨(R Z3208 u118 118),Z6730,(R Z3208 u118 118),(R Z3208 u118 118)⟩⟩,⟨⟨Z607,Z4590,(R Z7614 u83 83),Z607⟩,⟨(R u32 Z1579 32),Z5223,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u48 Z2350 48),Z6014,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3428,(R (R Z6877 u54 54) u118 118),Z3428,Z3428⟩⟩,⟨⟨Z989,Z4818,(R (R Z7790 u54 54) u118 118),Z989⟩,⟨(R u52 Z1837 52),Z5379,(R u52 Z1837 52),(R u52 Z1837 52)⟩,⟨(R (R u113 (R Z2521 u97 97) 113) u114 114),(R (R Z6359 u18 18) u89 89),(R (R u113 (R Z2521 u97 97) 113) u114 114),(R (R u113 (R Z2521 u97 97) 113) u114 114)⟩,⟨Z3682,Z7014,Z3682,Z3682⟩⟩⟩⟩,⟨⟨⟨⟨(R u11 (R u1 Z90 1) 11),Z3824,(R Z7086 u18 18),(R u11 (R u1 Z90 1) 11)⟩,⟨(R (R Z1068 u17 17) u53 53),Z4879,Z7829,(R (R Z1068 u17 17) u53 53)⟩,⟨(R (R Z1919 u69 69) u97 97),Z5422,(R (R Z1919 u69 69) u97 97),(R (R Z1919 u69 69) u97 97)⟩,⟨(R u113 Z2726 113),(R Z6414 u83 83),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R (R Z295 u66 66) u69 69),Z4102,(R Z7213 u18 18),(R (R Z295 u66 66) u69 69)⟩,⟨(R u96 Z1241 96),Z4981,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u112 Z2070 112),Z5603,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z3047,(R (R Z6610 u54 54) u118 118),Z3047,Z3047⟩⟩,⟨⟨Z473,Z4382,(R Z7531 u18 18),Z473⟩,⟨(R u96 Z1457 96),Z5092,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u48 Z2243 48),Z5776,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3264,Z6763,Z3264,Z3264⟩⟩,⟨⟨(R u77 (R Z670 u69 69) 77),Z4714,Z7660,(R u77 (R Z670 u69 69) 77)⟩,⟨(R u96 Z1644 96),Z5299,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u48 Z2402 48),Z6098,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3521,Z6913,Z3521,Z3521⟩⟩⟩,⟨⟨⟨Z154,Z3868,Z7110,Z154⟩,⟨Z1133,Z4922,Z1133,Z1133⟩,⟨Z1984,Z5473,Z1984,Z1984⟩,⟨Z2832,(R Z6450 u89 89),Z2832,Z2832⟩⟩,⟨⟨Z320,Z4178,(R (R Z7245 u58 58) u89 89),Z320⟩,⟨(R (R Z1333 u18 18) u58 58),Z5001,(R (R Z1333 u18 18) u58 58),(R (R Z1333 u18 18) u58 58)⟩,⟨(R Z2130 u97 97),Z5662,(R Z2130 u97 97),(R Z2130 u97 97)⟩,⟨Z3105,Z6650,Z3105,Z3105⟩⟩,⟨⟨Z504,Z4446,(R Z7550 u18 18),Z504⟩,⟨Z1519,Z5139,Z1519,Z1519⟩,⟨(R u112 Z2281 112),Z5836,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3327,(R Z6814 u83 83),Z3327,Z3327⟩⟩,⟨⟨(R Z748 u13 13),Z4750,(R (R Z7702 u58 58) u89 89),(R Z748 u13 13)⟩,⟨(R (R u98 (R Z1759 u97 97) 98) u114 114),Z5339,(R (R u98 (R Z1759 u97 97) 98) u114 114),(R (R u98 (R Z1759 u97 97) 98) u114 114)⟩,⟨(R u112 Z2434 112),Z6154,(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3564,(R Z6963 u83 83),Z3564,Z3564⟩⟩⟩,⟨⟨⟨Z186,Z3885,(R (R Z7140 u54 54) u118 118),Z186⟩,⟨Z1167,Z4939,Z1167,Z1167⟩,⟨Z2014,Z5531,Z2014,Z2014⟩,⟨(R u113 Z2924 113),Z6488,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z354,Z4246,(R (R (R Z7284 u54 54) u58 58) u118 118),Z354⟩,⟨(R u11 Z1372 11),Z5031,(R u11 Z1372 11),(R u11 Z1372 11)⟩,⟨Z2172,Z5696,Z2172,Z2172⟩,⟨Z3155,Z6714,Z3155,Z3155⟩⟩,⟨⟨(R u11 Z532 11),Z4518,(R (R Z7581 u83 83) u89 89),(R u11 Z532 11)⟩,⟨(R u96 Z1557 96),Z5194,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨Z2333,Z5955,Z2333,Z2333⟩,⟨Z3392,(R Z6835 u89 89),Z3392,Z3392⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4778,(R Z7729 u89 89),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1801,Z5360,Z1801,Z1801⟩,⟨(R u112 Z2481 112),Z6206,(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3647,(R (R (R Z6987 u54 54) u89 89) u118 118),Z3647,Z3647⟩⟩⟩,⟨⟨⟨Z251,Z4034,(R (R Z7166 u54 54) u118 118),Z251⟩,⟨Z1201,Z4958,Z1201,Z1201⟩,⟨Z2030,Z5562,Z2030,Z2030⟩,⟨(R Z2997 u114 114),(R Z6530 u89 89),(R Z2997 u114 114),(R Z2997 u114 114)⟩⟩,⟨⟨Z404,Z4310,(R Z7503 u18 18),Z404⟩,⟨(R u32 Z1419 32),Z5063,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u11 Z2208 11),Z5718,(R u11 Z2208 11),(R u11 Z2208 11)⟩,⟨Z3228,Z6736,Z3228,Z3228⟩⟩,⟨⟨(R Z616 u75 75),Z4610,(R (R (R (R Z7624 u54 54) u58 58) u83 83) u118 118),(R Z616 u75 75)⟩,⟨(R u96 Z1599 96),Z5231,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u48 Z2360 48),Z6034,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3451,(R Z6887 u18 18),Z3451,Z3451⟩⟩,⟨⟨(R u52 Z1008 52),Z4839,(R (R Z7798 u54 54) u118 118),(R u52 Z1008 52)⟩,⟨Z1851,Z5386,Z1851,Z1851⟩,⟨(R (R Z2626 u83 83) u116 116),(R Z6371 u18 18),(R (R Z2626 u83 83) u116 116),(R (R Z2626 u83 83) u116 116)⟩,⟨Z3703,Z7020,Z3703,Z3703⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39971 ok39971)
