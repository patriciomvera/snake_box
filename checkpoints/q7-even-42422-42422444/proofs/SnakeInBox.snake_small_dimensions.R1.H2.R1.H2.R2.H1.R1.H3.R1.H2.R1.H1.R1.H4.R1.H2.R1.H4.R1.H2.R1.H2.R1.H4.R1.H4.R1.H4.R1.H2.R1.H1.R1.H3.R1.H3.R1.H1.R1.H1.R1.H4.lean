import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1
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
private def s41263 : Store4 := (node (node (node (node (node (node (lf 2113540) (lf 945849388893880362) (lf 2113540) (lf 2113540)) (node (lf 8560118009301034123400) (lf 7453223277486374420500) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 1679437) (lf 9224281854147646013476) (lf 1679437) (lf 1679437)) (lf 16980590828)) (node (node (lf 3020136465) (lf 7453232278088559411208) (lf 3020136465) (lf 3020136465)) (node (lf 8781505959783715651750) (lf 9224443974938138624020) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 117112082825364) (lf 1071947978699030566) (lf 117112082825364) (lf 117112082825364)) (lf 3326235)) (node (node (lf 963870386017198214) (lf 7305577264003856629774) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 12416524441) (lf 9224281846451064619030) (lf 12416524441) (lf 12416524441)) (node (lf 1071984270166769830) (lf 9224281871739832057924) (lf 1071984270166769830) (lf 1071984270166769830)) (lf 3440993)) (node (node (lf 270361) (lf 7748515294555805351950) (lf 270361) (lf 270361)) (node (lf 1663171) (lf 909811794909413402) (lf 1663171) (lf 1663171)) (node (lf 9372026984762097385646) (lf 1071967769774112842) (lf 9372026984762097385646) (lf 9372026984762097385646)) (lf 7600842268271616311320))) (node (node (node (lf 2483200005) (lf 5534689829625983565832) (lf 2483200005) (lf 2483200005)) (node (lf 3288703019) (lf 9224119715764967358484) (lf 3288703019) (lf 3288703019)) (node (lf 61029271330887) (lf 1071946879187402788) (lf 61029271330887) (lf 61029271330887)) (lf 3162371)) (node (node (lf 1216014783430770703) (lf 7305793433487435923464) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 11879686289) (lf 7453223278585886048278) (lf 11879686289) (lf 11879686289)) (node (lf 8120901657) (lf 8560181056392919564330) (lf 8120901657) (lf 8120901657)) (lf 3326247)) (node (node (lf 1269787) (lf 8707538820807587446798) (lf 1269787) (lf 1269787)) (node (lf 12550758555) (lf 1071939182471790614) (lf 12550758555) (lf 12550758555)) (node (lf 16040960235) (lf 1071964471373447236) (lf 16040960235) (lf 16040960235)) (lf 3342703)) (node (node (lf 1026915284316102788) (lf 8560199055398266290190) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 1468220762757857351) (lf 1071941381629263898) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 974965) (lf 1071972167954841682) (lf 974965) (lf 974965)) (lf 7600842270470639566876))) (node (node (node (lf 13355835527) (lf 6272568599774962565128) (lf 13355835527) (lf 13355835527)) (node (lf 846773498580123812) (lf 8781532965983954173972) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 1974479) (lf 7748515307749944885286) (lf 1974479) (lf 1974479)) (lf 3211529)) (node (node (lf 11879456911) (lf 9224263824355973709832) (lf 11879456911) (lf 11879456911)) (node (lf 11363716799950966136852) (lf 9224119716864478986262) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 6241869853) (lf 945849388021465130) (lf 6241869853) (lf 6241869853)) (lf 3375425)) (node (node (lf 120409073868939) (lf 9224065669270903930894) (lf 120409073868939) (lf 120409073868939)) (node (lf 16980091061) (lf 6272640667264605274138) (lf 16980091061) (lf 16980091061)) (node (lf 1639371844329504812) (lf 945864781318471750) (lf 1639371844329504812) (lf 1639371844329504812)) (lf 981891931620196380)) (node (node (lf 819750800968704134) (lf 9224416950041839468558) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 48933166964805) (lf 7305676355290286866468) (lf 48933166964805) (lf 48933166964805)) (node (lf 8121147447) (lf 1071986461606002796) (lf 8121147447) (lf 8121147447)) (lf 9298086841542593069086))) (node (node (node (lf 92919001391241) (lf 8781343808202534502408) (lf 92919001391241) (lf 92919001391241)) (node (lf 97318524510351) (lf 909808496508747796) (lf 97318524510351) (lf 97318524510351)) (node (lf 117661972979906) (lf 9224281855247157641254) (lf 117661972979906) (lf 117661972979906)) (lf 3227925)) (node (node (lf 954848893111279748) (lf 1044909888126124040) (lf 954848893111279748) (lf 954848893111279748)) (node (lf 101717107859607) (lf 882787998121885718) (lf 101717107859607) (lf 101717107859607)) (node (lf 1892547) (lf 1125993373519216682) (lf 1892547) (lf 1892547)) (lf 3162443)) (node (node (lf 12617752724) (lf 7748380186566983991310) (lf 12617752724) (lf 12617752724)) (node (lf 12819292319) (lf 765696606967513114) (lf 12819292319) (lf 12819292319)) (node (lf 62129856700463) (lf 1126008766682021958) (lf 62129856700463) (lf 62129856700463)) (lf 6420223621556246741008)) (node (node (lf 97318121824393) (lf 8559964871516177481748) (lf 97318121824393) (lf 97318121824393)) (node (lf 1044945627757707400) (lf 882795694837497892) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 8255135803) (lf 7600878309163263246382)))) (node (node (node (node (lf 1138823) (lf 111059332415562) (lf 1138823) (lf 1138823)) (node (lf 1342104577880981547) (lf 738671710534139924) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 7315497029) (lf 945846089486581796) (lf 7315497029) (lf 7315497029)) (lf 69827243663455)) (node (node (lf 5167751197) (lf 747672312853348360) (lf 5167751197) (lf 5167751197)) (node (lf 8781505959233624260750) (lf 6051225692985136201750) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 65426781003847) (lf 1125991174495977510) (lf 65426781003847) (lf 65426781003847)) (lf 3408159)) (node (node (lf 31337759285257) (lf 8707529813608332689422) (lf 31337759285257) (lf 31337759285257)) (node (lf 33539064422427) (lf 945838392905187350) (lf 33539064422427) (lf 33539064422427)) (node (lf 1621361844068098088) (lf 945863681672626244) (lf 1621361844068098088) (lf 1621361844068098088)) (lf 3211625)) (node (node (lf 24741763391493) (lf 882783600075374606) (lf 24741763391493) (lf 24741763391493)) (node (lf 1459212463588810756) (lf 8781596019677272358938) (lf 1459212463588810756) (lf 1459212463588810756)) (node (lf 62129856946225) (lf 1126010965705261130) (lf 62129856946225) (lf 62129856946225)) (lf 6346391615862070296604))) (node (node (node (lf 11074084997) (lf 7231790284410349322248) (lf 11074084997) (lf 11074084997)) (node (lf 4094009387) (lf 7748398204264028389396) (lf 4094009387) (lf 4094009387)) (node (lf 16040714443) (lf 1125990074984349732) (lf 16040714443) (lf 16040714443)) (lf 3252619)) (node (node (lf 113811198828687) (lf 8707745983091911983112) (lf 113811198828687) (lf 113811198828687)) (node (lf 16174686353) (lf 8781388851895389683734) (lf 16174686353) (lf 16174686353)) (node (lf 67626072694859) (lf 891806192627138602) (lf 67626072694859) (lf 67626072694859)) (lf 3260715)) (node (node (lf 50031738740763) (lf 9224047654872394416142) (lf 50031738740763) (lf 50031738740763)) (node (lf 9224227824150619963546) (lf 1125982378402938902) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 16846282987) (lf 1126007667170394180) (lf 16846282987) (lf 16846282987)) (lf 3449251)) (node (node (lf 30239724216359) (lf 909805197973864462) (lf 30239724216359) (lf 30239724216359)) (node (lf 118211393167559) (lf 1125984577426210842) (lf 118211393167559) (lf 118211393167559)) (node (lf 974931) (lf 1126015363751788626) (lf 974931) (lf 974931)) (lf 7896125283639350624284))) (node (node (node (lf 7305658333200028598407) (lf 8559964864919107715080) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1062952877763674276) (lf 7453376399873705295892) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 1679505) (lf 882796794214907942) (lf 1679505) (lf 1679505)) (lf 3195149)) (node (node (lf 10182836931263069331460) (lf 8781559980984648679432) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 12685058197) (lf 7748398205363540017174) (lf 12685058197) (lf 12685058197)) (node (lf 8389369933) (lf 8781695107665167712298) (lf 8389369933) (lf 8389369933)) (lf 3178821)) (node (node (lf 981886983818403978) (lf 7305649321597894688782) (lf 981886983818403978) (lf 981886983818403978)) (node (lf 1564735) (lf 8707610884998695272474) (lf 1564735) (lf 1564735)) (node (lf 132507057627309) (lf 1044943972986585158) (lf 132507057627309) (lf 132507057627309)) (lf 7526956208386795044880)) (node (node (lf 1035927981531652230) (lf 9224434964440348983310) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 57729259970569) (lf 8707628904894762926116) (lf 57729259970569) (lf 57729259970569)) (node (lf 7986667575) (lf 1126029657402949740) (lf 7986667575) (lf 7986667575)) (lf 7600842277067709333544))) (node (node (node (lf 7379454313395251101828) (lf 6125057697579801018376) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 131403519221903) (lf 8781596016378737475604) (lf 131403519221903) (lf 131403519221903)) (node (lf 48933972369477) (lf 945847189132427302) (lf 48933972369477) (lf 48933972369477)) (lf 3162391)) (node (node (lf 1237015) (lf 1062924286635638792) (lf 1237015) (lf 1237015)) (node (lf 105015642742935) (lf 7748524306153106620438) (lf 105015642742935) (lf 105015642742935)) (node (lf 15638241477) (lf 8560181070686570725444) (lf 15638241477) (lf 15638241477)) (lf 3293515)) (node (node (lf 52228882915343) (lf 7231889366900686536718) (lf 52228882915343) (lf 52228882915343)) (node (lf 17114325151) (lf 8560172040397571784730) (lf 17114325151) (lf 17114325151)) (node (lf 132507192090831) (lf 945866980207509578) (lf 132507192090831) (lf 132507192090831)) (lf 7822194185559232315408)) (node (node (lf 128104447402121) (lf 9224047658170929299476) (lf 128104447402121) (lf 128104447402121)) (node (lf 181425459003467) (lf 8560181053094384680996) (lf 181425459003467) (lf 181425459003467)) (lf 140204578791643) (lf 9298086850338686091310)))) (node (node (node (node (lf 1089541) (lf 7231763262812585050120) (lf 1089541) (lf 1089541)) (node (lf 102816082665643) (lf 7231871355800711905300) (lf 102816082665643) (lf 102816082665643)) (node (lf 15906480325) (lf 1044925281288912932) (lf 15906480325) (lf 15906480325)) (lf 17114808558)) (node (node (lf 1207006484530167812) (lf 7453250292487068925960) (lf 1207006484530167812) (lf 1207006484530167812)) (node (lf 7583703087) (lf 7748326147769501958166) (lf 7583703087) (lf 7583703087)) (node (lf 118211661586583) (lf 8560172049193664806954) (lf 118211661586583) (lf 118211661586583)) (lf 3260709)) (node (node (lf 84122774184073) (lf 9224038647673139658766) (lf 84122774184073) (lf 84122774184073)) (node (lf 12685107371) (lf 8781695096670051434518) (lf 12685107371) (lf 12685107371)) (node (lf 132506789388457) (lf 1044942873474957380) (lf 132506789388457) (lf 132506789388457)) (lf 3195245)) (node (node (lf 1315079681447600132) (lf 7748524301755060109326) (lf 1315079681447600132) (lf 1315079681447600132)) (node (lf 125908377247941) (lf 1044919783730774042) (lf 125908377247941) (lf 125908377247941)) (node (lf 132507192107241) (lf 1044950570056351826) (lf 132507192107241) (lf 132507192107241)) (lf 6862963500321660567580))) (node (node (node (lf 13221798021) (lf 8559955857719852957704) (lf 13221798021) (lf 13221798021)) (node (lf 7315234853) (lf 765693308298412052) (lf 7315234853) (lf 7315234853)) (node (lf 16040714383) (lf 7748398214159633039398) (lf 16040714383) (lf 16040714383)) (lf 3318163)) (node (node (lf 7600842271574581174410) (lf 9224254817156718952456) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 12483739828) (lf 6272640665065582018582) (lf 12483739828) (lf 12483739828)) (node (lf 138003407855819) (lf 8707773023381373927466) (lf 138003407855819) (lf 138003407855819)) (lf 3391797)) (node (node (lf 1270064576834289691) (lf 7231817309306648477710) (lf 1270064576834289691) (lf 1270064576834289691)) (node (lf 8389107765) (lf 7231862351899992031258) (lf 8389107765) (lf 8389107765)) (node (lf 16846250155) (lf 8781560015069509140550) (lf 16846250155) (lf 16846250155)) (lf 3391869)) (node (node (lf 161631833489447) (lf 8781596013080202592270) (lf 161631833489447) (lf 161631833489447)) (node (lf 127008023109831) (lf 7453232293481722200100) (lf 127008023109831) (lf 127008023109831)) (node (lf 8121131061) (lf 9224435013918372233320) (lf 8121131061) (lf 8121131061)) (lf 6420241643651337650206))) (node (node (node (lf 40134926016521) (lf 9224047651573859532808) (lf 40134926016521) (lf 40134926016521)) (node (lf 25841409253391) (lf 8781541973183208931348) (lf 25841409253391) (lf 25841409253391)) (node (lf 1728595) (lf 8707755006783841157158) (lf 1728595) (lf 1728595)) (lf 3211535)) (node (node (lf 99516071190661) (lf 8560235080896750436360) (lf 99516071190661) (lf 99516071190661)) (node (lf 846777897163456660) (lf 765694407810039830) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 6376054815) (lf 8781713122063677227050) (lf 6376054815) (lf 6376054815)) (lf 3342661)) (node (node (lf 4093878299) (lf 8707601871202370748430) (lf 4093878299) (lf 4093878299)) (node (lf 4228309023) (lf 9224119719063502241818) (lf 4228309023) (lf 4228309023)) (node (lf 9298240007368016167116) (lf 1062958371496099910) (lf 9298240007368016167116) (lf 9298240007368016167116)) (lf 7379400270195359711248)) (node (node (lf 22542605918217) (lf 78073245368334) (lf 22542605918217) (lf 22542605918217)) (node (lf 110514274869385) (lf 9224137738959569895460) (lf 110514274869385) (lf 110514274869385)) (node (lf 2039992) (lf 137447141720180) (lf 2039992) (lf 2039992)) (lf 7527055302971760164908))) (node (node (node (lf 10403045515) (lf 7453223270889304653832) (lf 10403045515) (lf 10403045515)) (node (lf 105015105904783) (lf 1044916485195890708) (lf 105015105904783) (lf 105015105904783)) (node (lf 64327403610181) (lf 1044926380800540710) (lf 64327403610181) (lf 64327403610181)) (lf 3293463)) (node (node (lf 1252047979033067543) (lf 9224443968341068857352) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 8120639513) (lf 891795197510860822) (lf 8120639513) (lf 8120639513)) (node (lf 15369543845) (lf 891820486278299716) (lf 15369543845) (lf 15369543845)) (lf 3424597)) (node (node (lf 105014032031895) (lf 8560054940210190172174) (lf 105014032031895) (lf 105014032031895)) (node (lf 1564857) (lf 9224254827052323602458) (lf 1564857) (lf 1564857)) (node (lf 140203773485231) (lf 8781695125257353756746) (lf 140203773485231) (lf 140203773485231)) (lf 7527109330774125920272)) (node (node (lf 128105521160357) (lf 8781343814799604269076) (lf 128105521160357) (lf 128105521160357)) (node (lf 113813212455051) (lf 891802894092255268) (lf 113813212455051) (lf 113813212455051)) (lf 1144052860663447738) (lf 9298113888429124780108)))) (node (node (node (node (lf 4630585349) (lf 8707502788712033533960) (lf 4630585349) (lf 4630585349)) (node (lf 1053937981860438154) (lf 8560036929110215540756) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 61028197556295) (lf 1062939679798427684) (lf 61028197556295) (lf 61028197556295)) (lf 1056895)) (node (node (lf 43433863553039) (lf 8781415865796572561416) (lf 43433863553039) (lf 43433863553039)) (node (lf 11879702697) (lf 693636813906198550) (lf 11879702697) (lf 11879702697)) (node (lf 118211594469526) (lf 882798993372381226) (lf 118211594469526) (lf 118211594469526)) (lf 3211559)) (node (node (lf 84122707067016) (lf 7305586271203111387150) (lf 84122707067016) (lf 84122707067016)) (node (lf 12819325099) (lf 8781713111068560949270) (lf 12819325099) (lf 12819325099)) (node (lf 8855486620552901755048) (lf 1062957271984472132) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3211631)) (node (node (lf 99517413499013) (lf 891790799330131982) (lf 99517413499013) (lf 99517413499013)) (node (lf 8412634141899923931268) (lf 1062934182240288794) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 132507192074417) (lf 1062964968565866578) (lf 132507192074417) (lf 132507192074417)) (lf 7895981168451274506268))) (node (node (node (lf 11208302727) (lf 666607519560531976) (lf 11208302727) (lf 11208302727)) (node (lf 130303739125925) (lf 7453367392674450538516) (lf 130303739125925) (lf 130303739125925)) (node (lf 131405532684431) (lf 765703204037279782) (lf 131405532684431) (lf 131405532684431)) (lf 3482023)) (node (node (lf 1140973577) (lf 8707754990291166740488) (lf 1140973577) (lf 1140973577)) (node (lf 1482805) (lf 7748380190965030502422) (lf 1482805) (lf 1482805)) (node (lf 120410617757850) (lf 9224281857446180896810) (lf 120410617757850) (lf 120410617757850)) (lf 3440955)) (node (node (lf 120409073885339) (lf 8707556835206096961550) (lf 120409073885339) (lf 120409073885339)) (node (lf 12685107357) (lf 8781388854094412939290) (lf 12685107357) (lf 12685107357)) (node (lf 68727060930605) (lf 8560235114981610897478) (lf 68727060930605) (lf 68727060930605)) (lf 3383707)) (node (node (lf 100616656707719) (lf 8707908115977032499214) (lf 100616656707719) (lf 100616656707719)) (node (lf 8486430125394151096454) (lf 747687705881919524) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 66528305913909) (lf 127551268618344) (lf 66528305913909) (lf 66528305913909)) (lf 6862972508620426952734))) (node (node (node (lf 9740205152083657170948) (lf 7453178234893030866952) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 34637770711055) (lf 7748542319452104507412) (lf 34637770711055) (lf 34637770711055)) (node (lf 6107619411) (lf 8560199068592405823526) (lf 6107619411) (lf 6107619411)) (lf 3457297)) (node (node (lf 117108525670533) (lf 945830696458010632) (lf 117108525670533) (lf 117108525670533)) (node (lf 65425170161703) (lf 7453367393773962166294) (lf 65425170161703) (lf 65425170161703)) (node (lf 1892581) (lf 1071950177588068394) (lf 1892581) (lf 1892581)) (lf 3293511)) (node (node (lf 103364630364308) (lf 9224110705267177717774) (lf 103364630364308) (lf 103364630364308)) (node (lf 12819325103) (lf 8560054946807259938842) (lf 12819325103) (lf 12819325103)) (node (lf 9298226494919463764140) (lf 1071965570885075014) (lf 9298226494919463764140) (lf 9298226494919463764140)) (lf 9150287701274697891856)) (node (node (lf 97318121824421) (lf 6124994653782087483412) (lf 97318121824421) (lf 97318121824421)) (node (lf 15638012101) (lf 8560172045895129923620) (lf 15638012101) (lf 15638012101)) (lf 69827377979451) (lf 8855355984270085161004))) (node (node (node (lf 13624369291) (lf 738665113598590984) (lf 13624369291) (lf 13624369291)) (node (lf 131404458746023) (lf 1062930883839623188) (lf 131404458746023) (lf 131404458746023)) (node (lf 102762974726248130400632852) (lf 1062940779310055462) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 3195163)) (node (node (lf 118208171532423) (lf 5682263785514463297550) (lf 118208171532423) (lf 118208171532423)) (node (lf 16711622839) (lf 8707773012386257649686) (lf 16711622839) (lf 16711622839)) (node (lf 15638257831) (lf 8707773037675025088580) (lf 15638257831) (lf 15638257831)) (lf 3318163)) (node (node (lf 104464276209806) (lf 765690009897746446) (lf 104464276209806) (lf 104464276209806)) (node (lf 1515697) (lf 8781541976481743814682) (lf 1515697) (lf 1515697)) (node (lf 9372026984762366017742) (lf 8781713139655863271498) (lf 9372026984762366017742) (lf 9372026984762366017742)) (lf 6346382606463792283672)) (node (node (lf 6789194545579406164104) (lf 6125057704176870785044) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 8043708269824413548682) (lf 8707773020082839044132) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 2072701) (lf 945840592800858138))))) (node (node (node (node (node (lf 1106053) (lf 93466273333281) (lf 1106053) (lf 1106053)) (node (lf 8560118009301034107016) (lf 8560027921910960783380) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 59928551710789) (lf 8560235096289913225252) (lf 59928551710789) (lf 59928551710789)) (lf 16980590780)) (node (node (lf 5167620113) (lf 7748380183268449107976) (lf 5167620113) (lf 5167620113)) (node (lf 8781442908838841073806) (lf 81371780251668) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 14295793812) (lf 9224443984833743274022) (lf 14295793812) (lf 14295793812)) (lf 3375389)) (node (node (lf 963870386419851398) (lf 7453151216593801478158) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 16711622825) (lf 8560235088593331830806) (lf 16711622825) (lf 16711622825)) (node (lf 1908841) (lf 8560235113882099269700) (lf 1908841) (lf 1908841)) (lf 3514795)) (node (node (lf 270353) (lf 8560172033800502018062) (lf 270353) (lf 270353)) (node (lf 1728707) (lf 909811795043631130) (lf 1728707) (lf 1728707)) (node (lf 9372022478413690945710) (lf 1071967769908330570) (lf 9372022478413690945710) (lf 9372022478413690945710)) (lf 7600896311467144855576))) (node (node (node (lf 4630683653) (lf 6051198663690790535176) (lf 4630683653) (lf 4630683653)) (node (lf 33538124898341) (lf 7231889370199221420052) (lf 33538124898341) (lf 33538124898341)) (node (lf 52232104501263) (lf 9224443983734231646244) (lf 52232104501263) (lf 52232104501263)) (lf 3195139)) (node (node (lf 87420906365067) (lf 7453367386077380771848) (lf 87420906365067) (lf 87420906365067)) (node (lf 16174686381) (lf 7748371183765775745046) (lf 16174686381) (lf 16174686381)) (node (lf 1794139) (lf 8707755008982864412714) (lf 1794139) (lf 1794139)) (lf 3162411)) (node (node (lf 32437673631771) (lf 8781325797102559870990) (lf 32437673631771) (lf 32437673631771)) (node (lf 16845856939) (lf 1071939182606008342) (lf 16845856939) (lf 16845856939)) (node (lf 16846266603) (lf 9224444001326417690692) (lf 16846266603) (lf 16846266603)) (lf 3457393)) (node (node (lf 1026919682362613892) (lf 8707773007988211138574) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 179225630408775) (lf 9224443978236673507354) (lf 179225630408775) (lf 179225630408775)) (node (lf 1007733) (lf 9224444009022999085138) (lf 1007733) (lf 1007733)) (lf 7379517370382741323804))) (node (node (node (lf 11208417415) (lf 7231799291609604079624) (lf 11208417415) (lf 11208417415)) (node (lf 8707709976289488486564) (lf 882786898610257940) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1695889) (lf 8560172046994641551398) (lf 1695889) (lf 1695889)) (lf 3293449)) (node (node (lf 11879456905) (lf 7748542312855034740744) (lf 11879456905) (lf 11879456905)) (node (lf 12416622757) (lf 7231889371298733047830) (lf 12416622757) (lf 12416622757)) (node (lf 6241820749) (lf 945849388155682858) (lf 6241820749) (lf 6241820749)) (lf 3408193)) (node (node (lf 837756402579759242) (lf 6125057700878335901710) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 12684992669) (lf 7231871359099246788634) (lf 12684992669) (lf 12684992669)) (node (lf 1639378441399271468) (lf 9224317901636362715206) (lf 1639378441399271468) (lf 1639378441399271468)) (lf 963886881576763476)) (node (node (lf 1035927981531660455) (lf 8781713106670514438158) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 57729259987013) (lf 7453250307880231714852) (lf 57729259987013) (lf 57729259987013)) (node (lf 66528440148023) (lf 9224444023316650246252) (lf 66528440148023) (lf 66528440148023)) (lf 9371873817837565493278))) (node (node (node (lf 110512261243017) (lf 693629117190586376) (lf 110512261243017) (lf 110512261243017)) (node (lf 131403519221931) (lf 9224281845351552991252) (lf 131403519221931) (lf 131403519221931)) (node (lf 119860996235458) (lf 8560235097389424853030) (lf 119860996235458) (lf 119860996235458)) (lf 3277077)) (node (node (lf 954862087519273109) (lf 1044909888260341768) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 12819292327) (lf 882787998256103446) (lf 12819292327) (lf 12819292327)) (node (lf 1925315) (lf 1125993373519233066) (lf 1925315) (lf 1925315)) (lf 3195211)) (node (node (lf 1302559) (lf 8707610878401625505806) (lf 1302559) (lf 1302559)) (node (lf 17114325175) (lf 9224137733462011756570) (lf 17114325175) (lf 17114325175)) (node (lf 1648379043718479918) (lf 8560235117180634153034) (lf 1648379043718479918) (lf 1648379043718479918)) (lf 6862963493724590800912)) (node (node (lf 128104984289447) (lf 8781325800401094754324) (lf 128104984289447) (lf 128104984289447)) (node (lf 1663051) (lf 9224254832549881741348) (lf 1663051) (lf 1663051)) (lf 140204713140443) (lf 7896134300734210031662)))) (node (node (node (node (lf 1597575) (lf 5460875831733246869512) (lf 1597575) (lf 1597575)) (node (lf 163830319906859) (lf 738671710668357652) (lf 163830319906859) (lf 163830319906859)) (node (lf 13758980293) (lf 945846089620799524) (lf 13758980293) (lf 13758980293)) (lf 115457138711704186634616894)) (node (node (lf 1206988891270283268) (lf 9224119709167897591816) (lf 1206988891270283268) (lf 1206988891270283268)) (node (lf 1450033) (lf 6272586621870053474326) (lf 1450033) (lf 1450033)) (node (lf 47834326425623) (lf 7305793452179133595690) (lf 47834326425623) (lf 47834326425623)) (lf 3178789)) (node (node (lf 48929945329673) (lf 8781316789903305113614) (lf 48929945329673) (lf 48929945329673)) (node (lf 67623924883483) (lf 945838393039405078) (lf 67623924883483) (lf 67623924883483)) (node (lf 1621357445551554600) (lf 945863681806843972) (lf 1621357445551554600) (lf 1621357445551554600)) (lf 3309929)) (node (node (lf 10773132750418941878276) (lf 882783600209592334) (lf 10773132750418941878276) (lf 10773132750418941878276)) (node (lf 1459212463857246212) (lf 945840591928442906) (lf 1459212463857246212) (lf 1459212463857246212)) (node (lf 13577380161132323242032) (lf 1126010965705277514) (lf 13577380161132323242032) (lf 13577380161132323242032)) (lf 7526983236581629083676))) (node (node (node (lf 13221568645) (lf 7305577260705321746440) (lf 13221568645) (lf 13221568645)) (node (lf 7315234859) (lf 8560054943508725055508) (lf 7315234859) (lf 7315234859)) (node (lf 13893197967) (lf 7231889380094826070054) (lf 13893197967) (lf 13893197967)) (lf 3260675)) (node (node (lf 6420178585566483398790) (lf 8781532959386884407304) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 8855234388183685070992) (lf 738672810045767702) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 50033349713947) (lf 9224263843047671382058) (lf 50033349713947) (lf 50033349713947)) (lf 3309867)) (node (node (lf 1270046982769180699) (lf 6051225688587089690638) (lf 1270046982769180699) (lf 1270046982769180699)) (node (lf 4094124077) (lf 1125982378402955286) (lf 4094124077) (lf 4094124077)) (node (lf 16040943819) (lf 7748542346939895201862) (lf 16040943819) (lf 16040943819)) (lf 3187075)) (node (node (lf 1324087980348211239) (lf 9224281842053018107918) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 127007486189767) (lf 6272640672762163413028) (lf 127007486189767) (lf 127007486189767)) (node (lf 1007699) (lf 8781713156148537688168) (lf 1007699) (lf 1007699)) (lf 8855355975473992138780))) (node (node (node (lf 1122313) (lf 8707538817509052563464) (lf 1122313) (lf 1122313)) (node (lf 1062952877965025444) (lf 7748524305053594992660) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 1974473) (lf 882796794349125670) (lf 1974473) (lf 1974473)) (lf 3244301)) (node (node (lf 10182981046451145187332) (lf 909801899304763400) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 12148056213) (lf 8560054944608236683286) (lf 12148056213) (lf 12148056213)) (node (lf 6241755165) (lf 1044928579823796266) (lf 6241755165) (lf 6241755165)) (lf 3195205)) (node (node (lf 981886983952621706) (lf 7453223274187839537166) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 4228341807) (lf 8781397861293667696666) (lf 4228341807) (lf 4228341807)) (node (lf 139104127590605) (lf 1044943973120802886) (lf 139104127590605) (lf 139104127590605)) (lf 6346382602065745772560)) (node (node (lf 1384489) (lf 1071934784425279502) (lf 1384489) (lf 1384489)) (node (lf 12101532535098123534344) (lf 8781415881189735350308) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 69826975031351) (lf 130849803501678) (lf 69826975031351) (lf 69826975031351)) (lf 9150368779262130241576))) (node (node (node (lf 7379454317793297612932) (lf 6272631650169745866760) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 105015105904807) (lf 945837293393559572) (lf 105015105904807) (lf 105015105904807)) (node (lf 64327135158341) (lf 9224317884044176670758) (lf 64327135158341) (lf 64327135158341)) (lf 3211543)) (node (node (lf 47830836387863) (lf 1062924286769856520) (lf 47830836387863) (lf 47830836387863)) (node (lf 855785096552431766) (lf 8707754997987748134934) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 15638241445) (lf 8707755023276515573828) (lf 15638241445) (lf 15638241445)) (lf 3342667)) (node (node (lf 86441664369572614550798358) (lf 7305676343195658960910) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 9371806279240076607646) (lf 8781532969282489057306) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 132507192090799) (lf 945866980341727306) (lf 132507192090799) (lf 132507192090799)) (lf 9371720687753653223440)) (node (node (lf 97318121808009) (lf 6272586620770541846548) (lf 97318121808009) (lf 97318121808009)) (node (lf 181425459019851) (lf 8707755005684329529380) (lf 181425459019851) (lf 181425459019851)) (lf 140204578660539) (lf 9371873826633658515502)))) (node (node (node (node (lf 73733) (lf 7453124191697502322696) (lf 73733) (lf 73733)) (node (lf 102816082649227) (lf 7305658332095684329492) (lf 102816082649227) (lf 102816082649227)) (node (lf 129756131049668) (lf 1044925281423130660) (lf 129756131049668) (lf 129756131049668)) (lf 17114808510)) (node (node (lf 1171471) (lf 7748398197666958622728) (lf 1171471) (lf 1171471)) (node (lf 7583703085) (lf 8707556839604143472662) (lf 7583703085) (lf 7583703085)) (node (lf 14430126278) (lf 8707746001783609655338) (lf 14430126278) (lf 14430126278)) (lf 3309861)) (node (node (lf 101715094462613) (lf 6051207674188580175886) (lf 101715094462613) (lf 101715094462613)) (node (lf 12685107355) (lf 1044917584707518486) (lf 12685107355) (lf 12685107355)) (node (lf 132506789159081) (lf 1044942873609175108) (lf 132506789159081) (lf 132506789159081)) (lf 3244397)) (node (node (lf 99517413531813) (lf 8560181040999756775438) (lf 99517413531813) (lf 99517413531813)) (node (lf 117111747289221) (lf 1044919783864991770) (lf 117111747289221) (lf 117111747289221)) (node (lf 16175194349) (lf 1044950570190569554) (lf 16175194349) (lf 16175194349)) (lf 7379472334386467536924))) (node (node (node (lf 882795696851320965) (lf 8707529810309797806088) (lf 882795696851320965) (lf 882795696851320965)) (node (lf 97318390292645) (lf 765693308432629780) (lf 97318390292645) (lf 97318390292645)) (node (lf 131405532717255) (lf 8707628905994274553894) (lf 131405532717255) (lf 131405532717255)) (lf 3326211)) (node (node (lf 7600842271574581174406) (lf 7453376393276635529224) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 1491124) (lf 7231871356900223533078) (lf 1491124) (lf 1491124)) (node (lf 120410684874907) (lf 8781559999676346351658) (lf 120410684874907) (lf 120410684874907)) (lf 3473717)) (node (node (lf 87421711769739) (lf 7305604285601620901902) (lf 87421711769739) (lf 87421711769739)) (node (lf 8389107741) (lf 7305649328194964455450) (lf 8389107741) (lf 8389107741)) (node (lf 15772246187) (lf 909835984165224518) (lf 15772246187) (lf 15772246187)) (lf 3416479)) (node (node (lf 161631833538599) (lf 945833994858676238) (lf 161631833538599) (lf 161631833538599)) (node (lf 118211393151111) (lf 7748380198661611896868) (lf 118211393151111) (lf 118211393151111)) (node (lf 8389566549) (lf 1071984262448529512) (lf 8389566549) (lf 8389566549)) (lf 7527046288075924013086))) (node (node (node (lf 40134926082057) (lf 6051225685288554807304) (lf 40134926082057) (lf 40134926082057)) (node (lf 61026049810471) (lf 891794097865015316) (lf 61026049810471) (lf 61026049810471)) (node (lf 50033618231379) (lf 8781541983078813581350) (lf 50033618231379) (lf 50033618231379)) (lf 3244303)) (node (node (lf 117108257235077) (lf 8707809033486695284744) (lf 117108257235077) (lf 117108257235077)) (node (lf 1499191) (lf 765694407944257558) (lf 1499191) (lf 1499191)) (node (lf 8523603999) (lf 1062942978333311018) (lf 8523603999) (lf 8523603999)) (lf 3162439)) (node (node (lf 6241361947) (lf 8781388847497343172622) (lf 6241361947) (lf 6241361947)) (node (lf 8523341871) (lf 7231889373497756303386) (lf 8523341871) (lf 8523341871)) (node (lf 9298240007368016167084) (lf 1062958371630317638) (lf 9298240007368016167084) (lf 9298240007368016167084)) (lf 7526974222785304559632)) (node (node (lf 57727112241189) (lf 1125977980356427790) (lf 57727112241189) (lf 57727112241189)) (node (lf 15638012103) (lf 7305793448880598712356) (lf 15638012103) (lf 15638012103)) (lf 16712007864) (lf 8043564137036567134252))) (node (node (node (lf 11476787339) (lf 7748371176069194350600) (lf 11476787339) (lf 11476787339)) (node (lf 131404458746027) (lf 1044916485330108436) (lf 131404458746027) (lf 131404458746027)) (node (lf 48933972254741) (lf 1044926380934758438) (lf 48933972254741) (lf 48933972254741)) (lf 3326231)) (node (node (lf 1252047979033116695) (lf 74774710485000) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 12416639157) (lf 9224263832052555104278) (lf 12416639157) (lf 12416639157)) (node (lf 1062977070777794724) (lf 9224263857341322543172) (lf 1062977070777794724) (lf 1062977070777794724)) (lf 3473749)) (node (node (lf 855771350710796430) (lf 8707628892800135020558) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 1564849) (lf 7748524308352129875994) (lf 1564849) (lf 1564849)) (node (lf 140203773452495) (lf 1044946172009840714) (lf 140203773452495) (lf 140203773452495)) (lf 7822338300747308433424)) (node (node (lf 128104447385737) (lf 693635714260353044) (lf 128104447385737) (lf 128104447385737)) (node (lf 120410282221707) (lf 9224263839749136498724) (lf 120410282221707) (lf 120410282221707)) (lf 1144052860663316666) (lf 9371927887421373104206)))) (node (node (node (node (lf 172037) (lf 8781289765007005958152) (lf 172037) (lf 172037)) (node (lf 1053944578930204810) (lf 8781397857995132813332) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 43435743043599) (lf 1062939679932645412) (lf 43435743043599) (lf 43435743043599)) (lf 1056893)) (node (node (lf 1215997190170869775) (lf 765686711228645384) (lf 1215997190170869775) (lf 1215997190170869775)) (node (lf 11879702673) (lf 9224065673668950442006) (lf 11879702673) (lf 11879702673)) (node (lf 5973401673) (lf 9224254835848416624682) (lf 5973401673) (lf 5973401673)) (lf 3227943)) (node (node (lf 101165338640532) (lf 7453160223793056235534) (lf 101165338640532) (lf 101165338640532)) (node (lf 12819325083) (lf 1062931983217033238) (lf 12819325083) (lf 12819325083)) (node (lf 9150634525732254580904) (lf 1062957272118689860) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3244399)) (node (node (lf 125906229502117) (lf 891790799464349710) (lf 125906229502117) (lf 125906229502117)) (node (lf 8412670170696942895236) (lf 1062934182374506522) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16175177961) (lf 1062964968700084306) (lf 16175177961) (lf 16175177961)) (lf 9150359765465805717532))) (node (node (node (lf 13355786375) (lf 9224038644374604775432) (lf 13355786375) (lf 13355786375)) (node (lf 130304812884139) (lf 7748515297854340235284) (lf 130304812884139) (lf 130304812884139)) (node (lf 1071970524325265550) (lf 9224137740059081523238) (lf 1071970524325265550) (lf 1071970524325265550)) (lf 3514795)) (node (node (lf 10035244966473436872712) (lf 8781541966586139164680) (lf 10035244966473436872712) (lf 10035244966473436872712)) (node (lf 64325524299813) (lf 8781397859094644441110) (lf 64325524299813) (lf 64325524299813)) (node (lf 137453652033690) (lf 8560235099588448108586) (lf 137453652033690) (lf 137453652033690)) (lf 3473723)) (node (node (lf 102815008776331) (lf 8781343811501069385742) (lf 102815008776331) (lf 102815008776331)) (node (lf 16980091067) (lf 738675009069023258) (lf 16980091067) (lf 16980091067)) (node (lf 62129722466349) (lf 8707809067571555745862) (lf 62129722466349) (lf 62129722466349)) (lf 3408255)) (node (node (lf 127005875314855) (lf 8781695092272004923406) (lf 127005875314855) (lf 127005875314855)) (node (lf 8486466154191170060422) (lf 747687706016137252) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 68727329169461) (lf 1126027458379677800) (lf 68727329169461) (lf 68727329169461)) (lf 7600842271570151194654))) (node (node (node (lf 92918464454789) (lf 7748326140072920563720) (lf 92918464454789) (lf 92918464454789)) (node (lf 61026049777679) (lf 8707773011286746021908) (lf 61026049777679) (lf 61026049777679)) (node (lf 1522266157846528083) (lf 8781559997477323096102) (lf 1522266157846528083) (lf 1522266157846528083)) (lf 3490065)) (node (node (lf 117110136348821) (lf 9224317867551502254088) (lf 117110136348821) (lf 117110136348821)) (node (lf 65424633159703) (lf 7748515298953851863062) (lf 65424633159703) (lf 65424633159703)) (node (lf 1925349) (lf 1071950177722286122) (lf 1925349) (lf 1925349)) (lf 3342663)) (node (node (lf 10537353364) (lf 6272640660667535507470) (lf 10537353364) (lf 10537353364)) (node (lf 12819325087) (lf 8707628899397204787226) (lf 12819325087) (lf 12819325087)) (node (lf 9298240007367613317292) (lf 9224444002425929318470) (lf 9298240007367613317292) (lf 9298240007367613317292)) (lf 9371648630159615164432)) (node (node (lf 101716168335525) (lf 6272568606372032331796) (lf 101716168335525) (lf 101716168335525)) (node (lf 13490495625) (lf 8707745998485074772004) (lf 13490495625) (lf 13490495625)) (lf 8389615675) (lf 9298077842039919706156))) (node (node (node (lf 13624500363) (lf 9224110701968642834440) (lf 13624500363) (lf 13624500363)) (node (lf 131403384938639) (lf 9224434967738883866644) (lf 131403384938639) (lf 131403384938639)) (node (lf 117112149942421) (lf 1062940779444273190) (lf 117112149942421) (lf 117112149942421)) (lf 3244315)) (node (node (lf 118209782210711) (lf 6051198666989325418510) (lf 118209782210711) (lf 118209782210711)) (node (lf 12416622761) (lf 8781559988681230073878) (lf 12416622761) (lf 12416622761)) (node (lf 16040911047) (lf 8781560013969997512772) (lf 16040911047) (lf 16040911047)) (lf 3342687)) (node (node (lf 104464276177038) (lf 9224137726864941989902) (lf 104464276177038) (lf 104464276177038)) (node (lf 104466222612656) (lf 891797396399898650) (lf 104466222612656) (lf 104466222612656)) (node (lf 9372026984762366017710) (lf 1062960570519355466) (lf 9372026984762366017710) (lf 9372026984762366017710)) (lf 6420178589958019465240)) (node (node (lf 8560118009301034123428) (lf 6272631656766815633428) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 8634004080183119200394) (lf 8781559996377811468324) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 68727732084845) (lf 84670314455066))))) (node (node (node (node (node (lf 1138821) (lf 107759924707361) (lf 1138821) (lf 1138821)) (node (lf 1400875) (lf 8707601874500905631764) (lf 1400875) (lf 1400875)) (node (lf 5167996997) (lf 8707809048879858073636) (lf 5167996997) (lf 5167996997)) (lf 16980476092)) (node (node (lf 5167751185) (lf 8707610875103090622472) (lf 5167751185) (lf 5167751185)) (node (lf 8781505959783715651726) (lf 1125981278891311124) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 1761367) (lf 91267384901670) (lf 1761367) (lf 1761367)) (lf 3490077)) (node (node (lf 1253401) (lf 7748299121773691174926) (lf 1253401) (lf 1253401)) (node (lf 16711622809) (lf 8707809041183276679190) (lf 16711622809) (lf 16711622809)) (node (lf 66528037642313) (lf 8707809066472044118084) (lf 66528037642313) (lf 66528037642313)) (lf 3539297)) (node (node (lf 1351717) (lf 8707745986390446866446) (lf 1351717) (lf 1351717)) (node (lf 1613893) (lf 8560235090792355086362) (lf 1613893) (lf 1613893)) (node (lf 1974385) (lf 9224444004624952574026) (lf 1974385) (lf 1974385)) (lf 9298086838244058185752))) (node (node (node (lf 4630814725) (lf 6124985639985762959368) (lf 4630814725) (lf 4630814725)) (node (lf 3020251173) (lf 7305676346494193844244) (lf 3020251173) (lf 3020251173)) (node (lf 61028197523471) (lf 90167873273892) (lf 61028197523471) (lf 61028197523471)) (lf 3219847)) (node (node (lf 96217938911367) (lf 7748515291257270468616) (lf 96217938911367) (lf 96217938911367)) (node (lf 11879653521) (lf 8560027923010472411158) (lf 11879653521) (lf 11879653521)) (node (lf 52232909840411) (lf 8781541985277836836906) (lf 52232909840411) (lf 52232909840411)) (lf 3195179)) (node (node (lf 50029859676187) (lf 675618017215954958) (lf 50029859676187) (lf 50029859676187)) (node (lf 16845856923) (lf 9224443976037650251798) (lf 16845856923) (lf 16845856923)) (node (lf 15906726091) (lf 107760059318340) (lf 15906726091) (lf 15906726091)) (lf 3482023)) (node (node (lf 1026919682631049348) (lf 8781559984283183562766) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 179226167279687) (lf 84670315135002) (lf 179226167279687) (lf 179226167279687)) (node (lf 958547) (lf 115456640712786) (lf 958547) (lf 958547)) (lf 9150485866255372320796))) (node (node (node (lf 13355901063) (lf 7453160220494521352200) (lf 13355901063) (lf 13355901063)) (node (lf 1062946280693907620) (lf 882786898744475668) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 1679561) (lf 8707745999584586399782) (lf 1679561) (lf 1679561)) (lf 3326217)) (node (node (lf 1220629) (lf 8560199052099731406856) (lf 1220629) (lf 1220629)) (node (lf 12416622741) (lf 7305676347593705472022) (lf 12416622741) (lf 12416622741)) (node (lf 8389369941) (lf 9224317886243199926314) (lf 8389369941) (lf 8389369941)) (lf 3473729)) (node (node (lf 981871590655615114) (lf 6272631653468280750094) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 16980091053) (lf 7305658335394219212826) (lf 16980091053) (lf 16980091053)) (node (lf 132507057823949) (lf 8707908146763358076998) (lf 132507057823949) (lf 132507057823949)) (lf 5756068777307456864272)) (node (node (lf 1035923583082487942) (lf 1062927585170522126) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 40136939708425) (lf 7748398213060121411620) (lf 40136939708425) (lf 40136939708425)) (node (lf 8523800663) (lf 129750291873900) (lf 8523800663) (lf 8523800663)) (lf 9372026940224896368670))) (node (node (node (lf 6198790635083801870468) (lf 693629117324804104) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 97318524477583) (lf 8560235087493820203028) (lf 97318524477583) (lf 97318524477583)) (node (lf 119861130453186) (lf 8781596026274342125606) (lf 119861130453186) (lf 119861130453186)) (lf 3293461)) (node (node (lf 954862087250813060) (lf 9224416946743304585224) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 12819292311) (lf 9224254824853300346902) (lf 12819292311) (lf 12819292311)) (node (lf 128658297356482) (lf 7453376426261984362564) (lf 128658297356482) (lf 128658297356482)) (lf 3244363)) (node (node (lf 17044242358287) (lf 747675611254013966) (lf 17044242358287) (lf 17044242358287)) (node (lf 12819226783) (lf 7305793443383040573466) (lf 12819226783) (lf 12819226783)) (node (lf 13503584177088541343790) (lf 8707809069770579001418) (lf 13503584177088541343790) (lf 13503584177088541343790)) (lf 7379472327789397770256)) (node (node (lf 101716168335497) (lf 675621315750838292) (lf 101716168335497) (lf 101716168335497)) (node (lf 1486237360290627659) (lf 7453376408669798318116) (lf 1486237360290627659) (lf 1486237360290627659)) (lf 140204713140411) (lf 8855364992568851546158)))) (node (node (node (node (lf 1597579) (lf 6051171642093026263048) (lf 1597579) (lf 1597579)) (node (lf 163831125213227) (lf 9224110708565712601108) (lf 163831125213227) (lf 163831125213227)) (node (lf 15906480331) (lf 9224317882944665042980) (lf 15906480331) (lf 15906480331)) (lf 115457138711704186097745982)) (node (node (lf 1207006483456327684) (lf 7231889363602151653384) (lf 1207006483456327684) (lf 1207006483456327684)) (node (lf 3288719401) (lf 7231817313704694988822) (lf 3288719401) (lf 3288719401)) (node (lf 65426781003799) (lf 7453367404769078444074) (lf 65426781003799) (lf 65426781003799)) (lf 3195173)) (node (node (lf 84628054252200188107210760) (lf 666610817961197582) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 11585104751533025091626) (lf 9224317875248083648534) (lf 11585104751533025091626) (lf 11585104751533025091626)) (node (lf 1621361843598065704) (lf 9224317900536851087428) (lf 1621361843598065704) (lf 1621361843598065704)) (lf 3342697)) (node (node (lf 1315075283132653572) (lf 9224254820455253835790) (lf 1315075283132653572) (lf 1315075283132653572)) (node (lf 125908377215173) (lf 945840592062660634) (lf 125908377215173) (lf 125908377215173)) (node (lf 13577380161132323209264) (lf 8707908153360427843666) (lf 13577380161132323209264) (lf 13577380161132323209264)) (lf 9150341751067296202780))) (node (node (node (lf 11074183301) (lf 7453151213295266594824) (lf 11074183301) (lf 11074183301)) (node (lf 4094009381) (lf 8707628896098669903892) (lf 4094009381) (lf 4094009381)) (node (lf 16040714439) (lf 7305676356389798494246) (lf 16040714439) (lf 16040714439)) (lf 3285391)) (node (node (lf 7600770206283894702214) (lf 882780301540491272) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 12550856885) (lf 738672810179985430) (lf 12550856885) (lf 12550856885)) (node (lf 67626072629275) (lf 7748542331546732412970) (lf 67626072629275) (lf 67626072629275)) (lf 3326251)) (node (node (lf 1270064574955225115) (lf 6125012664882062114830) (lf 1270064574955225115) (lf 1270064574955225115)) (node (lf 4094124061) (lf 6125057707475405668378) (lf 4094124061) (lf 4094124061)) (node (lf 16040943787) (lf 8560199086184591867974) (lf 16040943787) (lf 16040943787)) (lf 3219847)) (node (node (lf 1324087980348211239) (lf 8560235084195285319694) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 127008023060679) (lf 7231871364596804927524) (lf 127008023060679) (lf 127008023060679)) (node (lf 8389599349) (lf 1062977063193772136) (lf 8389599349) (lf 8389599349)) (lf 9371864809538799108124))) (node (node (node (lf 22541666230281) (lf 675614718681071624) (lf 22541666230281) (lf 22541666230281)) (node (lf 1433647) (lf 8560181044298291658772) (lf 1433647) (lf 1433647)) (node (lf 1646737) (lf 9224254833649393369126) (lf 1646737) (lf 1646737)) (lf 3293453)) (node (node (lf 10182981059645284720644) (lf 909801899438981128) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 101716973625493) (lf 8707628897198181531670) (lf 101716973625493) (lf 101716973625493)) (node (lf 8389369885) (lf 1044928579958013994) (lf 8389369885) (lf 8389369885)) (lf 3227973)) (node (node (lf 1286173) (lf 7748371179367729233934) (lf 1286173) (lf 1286173)) (node (lf 4228341791) (lf 747682208323780634) (lf 4228341791) (lf 4228341791)) (node (lf 139104127590573) (lf 9224416980828165046342) (lf 139104127590573) (lf 139104127590573)) (lf 6420169578360718196752)) (node (node (lf 26940786663461) (lf 1071934784559497230) (lf 26940786663461) (lf 26940786663461)) (node (lf 13490512069) (lf 765702104391434276) (lf 13490512069) (lf 13490512069)) (node (lf 66528440393833) (lf 1126030756914561134) (lf 66528440393833) (lf 66528440393833)) (lf 9371729708147047514152))) (node (node (node (lf 7379454317793767399558) (lf 7231862342004387381256) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 96218744414351) (lf 945837293527777300) (lf 96218744414351) (lf 96218744414351)) (node (lf 46734814781461) (lf 8707908129171172032550) (lf 46734814781461) (lf 46734814781461)) (lf 3227927)) (node (node (lf 1252030385236410391) (lf 1071931485890396168) (lf 1252030385236410391) (lf 1252030385236410391)) (node (lf 3825639465) (lf 8781541974282720559126) (lf 3825639465) (lf 3825639465)) (node (lf 15906676933) (lf 8781541999571487998020) (lf 15906676933) (lf 15906676933)) (lf 3277139)) (node (node (lf 86441664369572614550765582) (lf 7453250295785603809294) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 96718788214909369626001440) (lf 882790197145141274) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 140203907735783) (lf 9224317903835385970762) (lf 140203907735783) (lf 140203907735783)) (lf 7379481334988652527632)) (node (node (lf 128104984289445) (lf 7231817312605183361044) (lf 128104984289445) (lf 128104984289445)) (node (lf 120410416455883) (lf 8781541981979301953572) (lf 120410416455883) (lf 120410416455883)) (lf 138004481663163) (lf 9371873840927309676616)))) (node (node (node (node (lf 1409359877) (lf 7748272096877392019464) (lf 1409359877) (lf 1409359877)) (node (lf 837765199746654346) (lf 7453232284685629177876) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 1695823) (lf 9224416962136467374116) (lf 1695823) (lf 1695823)) (lf 140204511707326)) (node (node (lf 25840603766799) (lf 8560054936911655288840) (lf 25840603766799) (lf 25840603766799)) (node (lf 7583703057) (lf 8781343815899115896854) (lf 7583703057) (lf 7583703057)) (node (lf 14430126230) (lf 8781532978078582079530) (lf 14430126230) (lf 14430126230)) (lf 3326245)) (node (node (lf 101715094462601) (lf 6272568603073497448462) (lf 101715094462601) (lf 101715094462601)) (node (lf 16845873339) (lf 1044917584841736214) (lf 16845873339) (lf 16845873339)) (node (lf 9150666052579048063176) (lf 9224416979728653418564) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3309933)) (node (node (lf 99517145063557) (lf 8707754993589701623822) (lf 99517145063557) (lf 99517145063557)) (node (lf 8412670172896167502018) (lf 9224416956638909235226) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 132507192107185) (lf 9224416987425234813010) (lf 132507192107185) (lf 132507192107185)) (lf 7527046286976412385308))) (node (node (node (lf 9597689991) (lf 8781316786604770230280) (lf 9597689991) (lf 9597689991)) (node (lf 130304007577771) (lf 9224137730163476873236) (lf 130304007577771) (lf 130304007577771)) (node (lf 113813078204559) (lf 8781415882289246978086) (lf 113813078204559) (lf 113813078204559)) (lf 3350935)) (node (node (lf 7600842271574514024582) (lf 7748524298456525225992) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 1523892) (lf 7305658333195195957270) (lf 1523892) (lf 1523892)) (node (lf 138003407855771) (lf 909820591002435626) (lf 138003407855771) (lf 138003407855771)) (lf 3359035)) (node (node (lf 120407194837147) (lf 7748326143371455447054) (lf 120407194837147) (lf 120407194837147)) (node (lf 12685107381) (lf 7748371185964799000602) (lf 12685107381) (lf 12685107381)) (node (lf 9224444023324234301610) (lf 909835984299442246) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3441021)) (node (node (lf 100617059377319) (lf 945833994992893966) (lf 100617059377319) (lf 100617059377319)) (node (lf 8486466157489772093634) (lf 8560036937906308562980) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 8389566517) (lf 1071984262582747240) (lf 8389566517) (lf 8389566517)) (lf 7895981169550786134046))) (node (node (node (lf 9740205143287027277828) (lf 6272586614173472079880) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 61027123585067) (lf 891794097999233044) (lf 61027123585067) (lf 61027123585067)) (node (lf 5839167571) (lf 891803993469665318) (lf 5839167571) (lf 5839167571)) (lf 3293455)) (node (node (lf 117110136316053) (lf 8781596009781667708936) (lf 117110136316053) (lf 117110136316053)) (node (lf 31339772698647) (lf 9224137731262988501014) (lf 31339772698647) (lf 31339772698647)) (node (lf 105785658223678075989245982) (lf 1062942978467528746) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (lf 3211591)) (node (node (lf 85837127663781805736280084) (lf 738668411999256590) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 8523341855) (lf 7305676349792728727578) (lf 8523341855) (lf 8523341855)) (node (lf 8855504637150434525356) (lf 9224434995226674561094) (lf 8855504637150434525356) (lf 8855504637150434525356)) (lf 7822122127965194256400)) (node (node (lf 57727112241161) (lf 1125977980356444174) (lf 57727112241161) (lf 57727112241161)) (node (lf 13490512009) (lf 7453367401470543560740) (lf 13490512009) (lf 13490512009)) (lf 2056315) (lf 7527109346167288709164))) (node (node (node (lf 13624270987) (lf 8781388844198808289288) (lf 13624270987) (lf 13624270987)) (node (lf 131403384971407) (lf 9224416953340374351892) (lf 131403384971407) (lf 131403384971407)) (node (lf 64327672045637) (lf 9224416963235979001894) (lf 64327672045637) (lf 64327672045637)) (lf 3424537)) (node (node (lf 118209782161559) (lf 1125974681821544456) (lf 118209782161559) (lf 118209782161559)) (node (lf 12416639145) (lf 7748542320551616135190) (lf 12416639145) (lf 12416639145)) (node (lf 16040927463) (lf 7748542345840383574084) (lf 16040927463) (lf 16040927463)) (lf 3539285)) (node (node (lf 87421510402190) (lf 8781415869095107444750) (lf 87421510402190) (lf 87421510402190)) (node (lf 1548473) (lf 8560181047596826542106) (lf 1548473) (lf 1548473)) (node (lf 140203773452463) (lf 1044946172144058442) (lf 140203773452463) (lf 140203773452463)) (lf 7896125277042280857616)) (node (node (lf 128104984289417) (lf 693635714394570772) (lf 128104984289417) (lf 128104984289417)) (node (lf 120410416439435) (lf 7748542328248197529636) (lf 120410416439435) (lf 120410416439435)) (lf 1135045110511911098) (lf 9298276037806919712880)))) (node (node (node (node (lf 303109) (lf 639585921662042120) (lf 303109) (lf 303109)) (node (lf 1053944579064422538) (lf 747678909788897300) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 52232104534031) (lf 9224434976534976888868) (lf 52232104534031) (lf 52232104534031)) (lf 1056889)) (node (node (lf 1216014782356914191) (lf 765686711362863112) (lf 1216014782356914191) (lf 1216014782356914191)) (node (lf 16174686383) (lf 6272631657866327261206) (lf 16174686383) (lf 16174686383)) (node (lf 5973385289) (lf 7453376411968333201450) (lf 5973385289) (lf 5973385289)) (lf 3260711)) (node (node (lf 101165338640520) (lf 7748308128972945932302) (lf 101165338640520) (lf 101165338640520)) (node (lf 16845889723) (lf 1062931983351250966) (lf 16845889723) (lf 16845889723)) (node (lf 9150666052579047833768) (lf 9224434994127162933316) (lf 9150666052579047833768) (lf 9150666052579047833768)) (lf 3285391)) (node (node (lf 810742502202318980) (lf 9224263827654508593166) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 8412670172895966150788) (lf 9224434971037418749978) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16175177905) (lf 9224435001823744327762) (lf 16175177905) (lf 16175177905)) (lf 9371720694350722990108))) (node (node (node (lf 10134610055) (lf 5682272789415183171592) (lf 10134610055) (lf 10134610055)) (node (lf 130304007577765) (lf 8560172037099036901396) (lf 130304007577765) (lf 130304007577765)) (node (lf 1695949) (lf 7305793449980110340134) (lf 1695949) (lf 1695949)) (lf 3547567)) (node (node (lf 97316511015049) (lf 891787500795248648) (lf 97316511015049) (lf 97316511015049)) (node (lf 64324987297813) (lf 747680009300525078) (lf 64324987297813) (lf 64324987297813)) (node (lf 137453651968154) (lf 8707809052178392956970) (lf 137453651968154) (lf 137453651968154)) (lf 3506491)) (node (node (lf 120407194820747) (lf 693632415725469710) (lf 120407194820747) (lf 120407194820747)) (node (lf 12685058221) (lf 738675009203240986) (lf 12685058221) (lf 12685058221)) (node (lf 1639378441600868428) (lf 8781596043866528170054) (lf 1639378441600868428) (lf 1639378441600868428)) (lf 3473791)) (node (node (lf 100617059360903) (lf 1044913186661007374) (lf 100617059360903) (lf 100617059360903)) (node (lf 8486466157489704943750) (lf 9224119724561060380708) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 8523817079) (lf 1126027458379694184) (lf 8523817079) (lf 8523817079)) (lf 9150368773764572102686))) (node (node (node (lf 92919001325701) (lf 8559982879317617229832) (lf 92919001325701) (lf 92919001325701)) (node (lf 91277957943850287122137102) (lf 8781559987581718446100) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 120410953392339) (lf 909818391979180070) (lf 120410953392339) (lf 120410953392339)) (lf 3522833)) (node (node (lf 117110136283269) (lf 8707908112678497615880) (lf 117110136283269) (lf 117110136283269)) (node (lf 12416639143) (lf 8560172038198548529174) (lf 12416639143) (lf 12416639143)) (node (lf 1876163) (lf 9224443987032766529578) (lf 1876163) (lf 1876163)) (lf 3457353)) (node (node (lf 103364630364308) (lf 7231871352502177021966) (lf 103364630364308) (lf 103364630364308)) (node (lf 17114325179) (lf 8781415875692177211418) (lf 17114325179) (lf 17114325179)) (node (lf 1957999) (lf 108859570946118) (lf 1957999) (lf 1957999)) (lf 6346391609265000529936)) (node (node (lf 92919941079177) (lf 7231799298206673846292) (lf 92919941079177) (lf 92919941079177)) (node (lf 128106595131529) (lf 8781532974780047196196) (lf 128106595131529) (lf 128106595131529)) (lf 8523833435) (lf 9371864818334892130348))) (node (node (node (lf 909820593553129611) (lf 6272640657369000624136) (lf 909820593553129611) (lf 909820593553129611)) (node (lf 131404458745999) (lf 1071938082960162836) (lf 131404458745999) (lf 131404458745999)) (node (lf 14295908548) (lf 9224434977634488516646) (lf 14295908548) (lf 14295908548)) (lf 3277083)) (node (node (lf 819742003801809030) (lf 6272559595874242691086) (lf 819742003801809030) (lf 819742003801809030)) (node (lf 12416622745) (lf 909809595886157846) (lf 12416622745) (lf 12416622745)) (node (lf 16040911015) (lf 909834884653596740) (lf 16040911015) (lf 16040911015)) (lf 3375457)) (node (node (lf 270367) (lf 7305793436785970806798) (lf 270367) (lf 270367)) (node (lf 1614019) (lf 891797396534116378) (lf 1614019) (lf 1614019)) (node (lf 8855513644349823500462) (lf 1062960570653573194) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 6420223625954293252120)) (node (node (lf 8560081976655523119240) (lf 7231862348601457147924) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 8634058123378647646346) (lf 909817292467552292) (lf 8634058123378647646346) (lf 8634058123378647646346)) (lf 114852675792889672658288700) (lf 84671053348890))))) (node (node (node (node (node (lf 1597573) (lf 107760797515844) (lf 1597573) (lf 1597573)) (node (lf 1342104577880981547) (lf 8781388850795878055956) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 7315497035) (lf 8781596025174830497828) (lf 7315497035) (lf 7315497035)) (lf 69827243729007)) (node (node (lf 5167751173) (lf 747672312719130632) (lf 5167751173) (lf 5167751173)) (node (lf 8781505959783715618958) (lf 1125981278891327508) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 65426915254343) (lf 1125991174495961126) (lf 65426915254343) (lf 65426915254343)) (lf 3359007)) (node (node (lf 13745439023113) (lf 8559955861018387841038) (lf 13745439023113) (lf 13745439023113)) (node (lf 1531963) (lf 8781596017478249103382) (lf 1531963) (lf 1531963)) (node (lf 62129453998121) (lf 8781596042767016542276) (lf 62129453998121) (lf 62129453998121)) (lf 3178857)) (node (node (lf 29140078370853) (lf 8781532962685419290638) (lf 29140078370853) (lf 29140078370853)) (node (lf 1459208065542299652) (lf 8707809043382299934746) (lf 1459208065542299652) (lf 1459208065542299652)) (node (lf 62129856946281) (lf 111058594201674) (lf 62129856946281) (lf 62129856946281)) (lf 9371873814539030609944))) (node (node (node (lf 10000343173) (lf 6272559592575707807752) (lf 10000343173) (lf 10000343173)) (node (lf 59926403964965) (lf 7453250299084138692628) (lf 59926403964965) (lf 59926403964965)) (node (lf 13893198023) (lf 1125990074984333348) (lf 13893198023) (lf 13893198023)) (lf 3227907)) (node (node (lf 113810124955783) (lf 8560172030501967134728) (lf 113810124955783) (lf 113810124955783)) (node (lf 16174686377) (lf 8707601875600417259542) (lf 16174686377) (lf 16174686377)) (node (lf 67626341195803) (lf 891806192492920874) (lf 67626341195803) (lf 67626341195803)) (lf 3244331)) (node (node (lf 50031738724379) (lf 675618017350172686) (lf 50031738724379) (lf 50031738724379)) (node (lf 138001260044443) (lf 82471291879446) (lf 138001260044443) (lf 138001260044443)) (node (lf 15906726059) (lf 1126007667170377796) (lf 15906726059) (lf 15906726059)) (lf 3252619)) (node (node (lf 1368103) (lf 909805197839646734) (lf 1368103) (lf 1368103)) (node (lf 179226167328839) (lf 1125984577426194458) (lf 179226167328839) (lf 179226167328839)) (node (lf 1007735) (lf 1126015363751772242) (lf 1007735) (lf 1007735)) (lf 7822338307344378200092))) (node (node (node (lf 13356032135) (lf 7748308125674411048968) (lf 13356032135) (lf 13356032135)) (node (lf 1062952877965025450) (lf 9224254823753788719124) (lf 1062952877965025450) (lf 1062952877965025450)) (node (lf 1974477) (lf 8781532975879558823974) (lf 1974477) (lf 1974477)) (lf 3178765)) (node (node (lf 46732801155093) (lf 8707773004689676255240) (lf 46732801155093) (lf 46732801155093)) (node (lf 12685058213) (lf 7453250300183650320406) (lf 12685058213) (lf 12685058213)) (node (lf 6241820701) (lf 8707908131370195288106) (lf 6241820701) (lf 6241820701)) (lf 3522881)) (node (node (lf 981886983952629915) (lf 7231862345302922264590) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 16980091037) (lf 7748380193164053757978) (lf 16980091037) (lf 16980091037)) (node (lf 139104396091565) (lf 8781695123058330501190) (lf 139104396091565) (lf 139104396091565)) (lf 6420151563962208682000)) (node (node (lf 1035927981128999046) (lf 1062927585304739854) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 57729259986953) (lf 8560054952304818077732) (lf 57729259986953) (lf 57729259986953)) (node (lf 8523800631) (lf 1126029657402933356) (lf 8523800631) (lf 8523800631)) (lf 7379481348182792060968))) (node (node (node (lf 7379382255801213173892) (lf 9224065665972369047560) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 131403519221927) (lf 8707809040083765051412) (lf 131403519221927) (lf 131403519221927)) (node (lf 1744981) (lf 945847188998209574) (lf 1744981) (lf 1744981)) (lf 3326229)) (node (node (lf 954862087519248516) (lf 8781713103371979554824) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 12282290327) (lf 7453376400973216923670) (lf 12282290327) (lf 12282290327)) (node (lf 15906709733) (lf 7748524331441874059332) (lf 15906709733) (lf 15906709733)) (lf 3260747)) (node (node (lf 34636696870927) (lf 747675611388231694) (lf 34636696870927) (lf 34636696870927)) (node (lf 17114325167) (lf 7748515301152875118618) (lf 17114325167) (lf 17114325167)) (node (lf 1648386740299874350) (lf 8781596046065551425610) (lf 1648386740299874350) (lf 1648386740299874350)) (lf 7527046280379342618640)) (node (node (lf 128105521160359) (lf 675621315885056020) (lf 128105521160359) (lf 128105521160359)) (node (lf 181424653697099) (lf 7748524313849688014884) (lf 181424653697099) (lf 181424653697099)) (lf 139105067032763) (lf 9150512897748741242926)))) (node (node (node (node (lf 106661890015364) (lf 6272532570977943535624) (lf 106661890015364) (lf 106661890015364)) (node (lf 163831125229611) (lf 6272640663966070390804) (lf 163831125229611) (lf 163831125229611)) (node (lf 130305886871749) (lf 8781695104366632828964) (lf 130305886871749) (lf 130305886871749)) (lf 140204578824383)) (node (node (lf 1207006484530069508) (lf 7305676339897124077576) (lf 1207006484530069508) (lf 1207006484530069508)) (node (lf 3288719377) (lf 7305604289999667413014) (lf 3288719377) (lf 3288719377)) (node (lf 65426780905495) (lf 7748515309948968140842) (lf 65426780905495) (lf 65426780905495)) (lf 3227941)) (node (node (lf 84628054252200188107194376) (lf 666610818095415310) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 11585104751533025091610) (lf 8707908120375079010326) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 132506789388489) (lf 8707908145663846449220) (lf 132506789388489) (lf 132506789388489)) (lf 3178861)) (node (node (lf 1315079681179164676) (lf 7453376396575170412558) (lf 1315079681179164676) (lf 1315079681179164676)) (node (lf 117111478853765) (lf 8707908122574102265882) (lf 117111478853765) (lf 117111478853765)) (node (lf 13577380161132188991536) (lf 8781695129655400267858) (lf 13577380161132188991536) (lf 13577380161132188991536)) (lf 6420241642551826022428))) (node (node (node (lf 13221666949) (lf 7748299118475156291592) (lf 13221666949) (lf 13221666949)) (node (lf 59927477723173) (lf 8781415872393642328084) (lf 59927477723173) (lf 59927477723173)) (node (lf 13893165199) (lf 7453250308979743342630) (lf 13893165199) (lf 13893165199)) (lf 3293443)) (node (node (lf 7600842263877932630150) (lf 882780301674709000) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 12483739828) (lf 9224110709665224228886) (lf 12483739828) (lf 12483739828)) (node (lf 104576584825608357357961242) (lf 8560199070791429079082) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3457327)) (node (node (lf 1270064576834273307) (lf 6272586617472006963214) (lf 1270064576834273307) (lf 1270064576834273307)) (node (lf 8389107771) (lf 6272631660065350516762) (lf 8389107771) (lf 8389107771)) (node (lf 16846250187) (lf 8707773038774536716358) (lf 16846250187) (lf 16846250187)) (lf 3375485)) (node (node (lf 161631296618535) (lf 8707809036785230168078) (lf 161631296618535) (lf 161631296618535)) (node (lf 118210990497927) (lf 7305658340891777351716) (lf 118210990497927) (lf 118210990497927)) (node (lf 8121131093) (lf 1062977063327989864) (lf 8121131093) (lf 8121131093)) (lf 9298113862040845713436))) (node (node (node (lf 40133852274697) (lf 675614718815289352) (lf 40133852274697) (lf 40133852274697)) (node (lf 34637770743847) (lf 8707754996888236507156) (lf 34637770743847) (lf 34637770743847)) (node (lf 1974417) (lf 7748524314949199642662) (lf 1974417) (lf 1974417)) (lf 3326221)) (node (node (lf 10182981059645553156100) (lf 9224281838754483224584) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 103915996881045) (lf 8781415873493153955862) (lf 103915996881045) (lf 103915996881045)) (node (lf 6376087631) (lf 9224416965435002257450) (lf 6376087631) (lf 6376087631)) (lf 3293509)) (node (node (lf 1946378261) (lf 8560027918612425900046) (lf 1946378261) (lf 1946378261)) (node (lf 8523341883) (lf 747682208457998362) (lf 8523341883) (lf 8523341883)) (node (lf 139104127393965) (lf 8781713137456840015942) (lf 139104127393965) (lf 139104127393965)) (lf 6862891436130552741904)) (node (node (lf 31338833174565) (lf 9224443971639603740686) (lf 31338833174565) (lf 31338833174565)) (node (lf 128106595147973) (lf 765702104525652004) (lf 128106595147973) (lf 128106595147973)) (node (lf 2040040) (lf 1126030756914577518) (lf 2040040) (lf 2040040)) (lf 7600878305864728363048))) (node (node (node (lf 7379454317793767399556) (lf 7305649318299359805448) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 131403384971431) (lf 8707908119275567382548) (lf 131403384971431) (lf 131403384971431)) (node (lf 64327135158293) (lf 8781695105466144456742) (lf 64327135158293) (lf 64327135158293)) (lf 3277079)) (node (node (lf 1252047977422454807) (lf 1071931486024613896) (lf 1252047977422454807) (lf 1252047977422454807)) (node (lf 8120639529) (lf 891795197376643094) (lf 8120639529) (lf 8120639529)) (node (lf 15906676901) (lf 891820486144081988) (lf 15906676901) (lf 15906676901)) (lf 3391829)) (node (node (lf 87421577519247) (lf 7748398200965493506062) (lf 87421577519247) (lf 87421577519247)) (node (lf 1564861) (lf 882790197279359002) (lf 1564861) (lf 1564861)) (node (lf 132507191861423) (lf 8707908148962381332554) (lf 132507191861423) (lf 132507191861423)) (lf 7600842263873569800208)) (node (node (lf 101716168319113) (lf 7748326146669990330388) (lf 101716168319113) (lf 101716168319113)) (node (lf 129206509478091) (lf 891802893958037540) (lf 129206509478091) (lf 129206509478091)) (lf 1144052860663447770) (lf 8855392030659290234956)))) (node (node (node (node (lf 2483101701) (lf 8559928836122088685576) (lf 2483101701) (lf 2483101701)) (node (lf 1053944579064430763) (lf 7748380189865518874644) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 52232104534087) (lf 8781713118765142343716) (lf 52232104534087) (lf 52232104534087)) (lf 17114710206)) (node (node (lf 43432789811215) (lf 8707628889501600137224) (lf 43432789811215) (lf 43432789811215)) (node (lf 11879702701) (lf 693636813771980822) (lf 11879702701) (lf 11879702701)) (node (lf 14430027926) (lf 882798993238163498) (lf 14430027926) (lf 14430027926)) (lf 3162407)) (node (node (lf 101715094446217) (lf 7231799294908138962958) (lf 101715094446217) (lf 101715094446217)) (node (lf 103916399583387) (lf 9224416954439885979670) (lf 103916399583387) (lf 103916399583387)) (node (lf 9150666052579048063144) (lf 8781713136357328388164) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3342701)) (node (node (lf 125906229469349) (lf 8781541969884674048014) (lf 125906229469349) (lf 125906229469349)) (node (lf 7822338331541218279556) (lf 8781713113267584204826) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 16175194345) (lf 8781713144053909782610) (lf 16175194345) (lf 16175194345)) (lf 7822194192156302082076))) (node (node (node (lf 10134560903) (lf 666607519426314248) (lf 10134560903) (lf 10134560903)) (node (lf 103915460059301) (lf 7305793440084505690132) (lf 103915460059301) (lf 103915460059301)) (node (lf 131405532717199) (lf 765703203903062054) (lf 131405532717199) (lf 131405532717199)) (lf 3416479)) (node (node (lf 1187857) (lf 8560181037701221892104) (lf 1187857) (lf 1187857)) (node (lf 1523894) (lf 7453232285785140805654) (lf 1523894) (lf 1523894)) (node (lf 138003407790235) (lf 909820591136653354) (lf 138003407790235) (lf 138003407790235)) (lf 3391803)) (node (node (lf 102814874558603) (lf 8559982882616152113166) (lf 102814874558603) (lf 102814874558603)) (node (lf 12685107373) (lf 8707601877799440515098) (lf 12685107373) (lf 12685107373)) (node (lf 1941613) (lf 9224281872839343685702) (lf 1941613) (lf 1941613)) (lf 3473789)) (node (node (lf 127005338443943) (lf 9224317870850037137422) (lf 127005338443943) (lf 127005338443943)) (node (lf 7896134315035445444742) (lf 8707610890496253411364) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 7852433461) (lf 9224444021117626990696) (lf 7852433461) (lf 7852433461)) (lf 8855211861385427648542))) (node (node (node (lf 9740205152083120300036) (lf 7231817306008113594376) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 61026049810447) (lf 9224263830953043476500) (lf 61026049810447) (lf 61026049810447)) (node (lf 6107603027) (lf 891803993603883046) (lf 6107603027) (lf 6107603027)) (lf 3440913)) (node (node (lf 99516339626117) (lf 945830696323792904) (lf 99516339626117) (lf 99516339626117)) (node (lf 65424767508519) (lf 7305793441184017317910) (lf 65424767508519) (lf 65424767508519)) (node (lf 12987084340327049003040) (lf 9224434979833511772202) (lf 12987084340327049003040) (lf 12987084340327049003040)) (lf 3227975)) (node (node (lf 103914386186389) (lf 738668412133474318) (lf 103914386186389) (lf 103914386186389)) (node (lf 12819325111) (lf 7748398207562563272730) (lf 12819325111) (lf 12819325111)) (node (lf 9298240007368015970476) (lf 1071965570750857286) (lf 9298240007368015970476) (lf 9298240007368015970476)) (lf 8855139796094808195088)) (node (node (lf 57727112224777) (lf 6051207677487115059220) (lf 57727112224777) (lf 57727112224777)) (node (lf 128106595147913) (lf 7748515306650433257508) (lf 128106595147913) (lf 128106595147913)) (lf 69827377979483) (lf 7822338316140471222316))) (node (node (node (lf 11476885643) (lf 738665113464373256) (lf 11476885643) (lf 11476885643)) (node (lf 105015105872015) (lf 1062930883705405460) (lf 105015105872015) (lf 105015105872015)) (node (lf 64327135043605) (lf 8781713119864653971494) (lf 64327135043605) (lf 64327135043605)) (lf 3522841)) (node (node (lf 100615985488007) (lf 1125974681821560840) (lf 100615985488007) (lf 100615985488007)) (node (lf 12416639129) (lf 8560199059796312801302) (lf 12416639129) (lf 12416639129)) (node (lf 15638257863) (lf 8560199085085080240196) (lf 15638257863) (lf 15638257863)) (lf 3359067)) (node (node (lf 104464276209814) (lf 765690009763528718) (lf 104464276209814) (lf 104464276209814)) (node (lf 1548465) (lf 8707755000186771390490) (lf 1548465) (lf 1548465)) (node (lf 140203773255855) (lf 9224416983027188301898) (lf 140203773255855) (lf 140203773255855)) (lf 9371864802941729341456)) (node (node (lf 128105521160329) (lf 9224065672569438814228) (lf 128105521160329) (lf 128105521160329)) (node (lf 8634058124478226456770) (lf 8560199067492894195748) (lf 8634058124478226456770) (lf 8634058124478226456770)) (lf 1144052309766652090) (lf 945840589646340122)))) (node (node (node (node (lf 565253) (lf 639585921796259848) (lf 565253) (lf 565253)) (node (lf 1417261) (lf 747678909923115028) (lf 1417261) (lf 1417261)) (node (lf 61028197556239) (lf 1071946879053185060) (lf 61028197556239) (lf 61028197556239)) (lf 1056881)) (node (node (lf 1216014783430656015) (lf 9224137723566407106568) (lf 1216014783430656015) (lf 1216014783430656015)) (node (lf 11879686313) (lf 7231862349700968775702) (lf 11879686313) (lf 11879686313)) (node (lf 5973286937) (lf 7748524317148222898218) (lf 5973286937) (lf 5973286937)) (lf 3309863)) (node (node (lf 101165338624136) (lf 8559964868217642598414) (lf 101165338624136) (lf 101165338624136)) (node (lf 138001528610987) (lf 9224434968838395494422) (lf 138001528610987) (lf 138001528610987)) (node (lf 9150666052578913616040) (lf 1071964471239229508) (lf 9150666052578913616040) (lf 9150666052578913616040)) (lf 3309935)) (node (node (lf 1026919682631073957) (lf 7748542316153569624078) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 1630279) (lf 1071941381495046170) (lf 1630279) (lf 1630279)) (node (lf 1085498367919587504) (lf 1071972167820623954) (lf 1085498367919587504) (lf 1085498367919587504)) (lf 7527055294175667142684))) (node (node (node (lf 11208351879) (lf 6051207670890045292552) (lf 11208351879) (lf 11208351879)) (node (lf 130304812884133) (lf 8707745989688981749780) (lf 130304812884133) (lf 130304812884133)) (node (lf 1695945) (lf 7453367402570055188518) (lf 1695945) (lf 1695945)) (lf 3178761)) (node (node (lf 9731956873) (lf 891787500929466376) (lf 9731956873) (lf 9731956873)) (node (lf 11363716799950966136868) (lf 747680009434742806) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 1126020317460381850) (lf 8781596028473365381162) (lf 1126020317460381850) (lf 1126020317460381850)) (lf 3350935)) (node (node (lf 120409073901723) (lf 693632415859687438) (lf 120409073901723) (lf 120409073901723)) (node (lf 12685058205) (lf 9224110711864247484442) (lf 12685058205) (lf 12685058205)) (node (lf 1639378441600868396) (lf 945864781184254022) (lf 1639378441600868396) (lf 1639378441600868396)) (lf 954870333855924252)) (node (node (lf 127005875364007) (lf 1044913186795225102) (lf 127005875364007) (lf 127005875364007)) (node (lf 1646665) (lf 7231889378995314442276) (lf 1646665) (lf 1646665)) (node (lf 8121147479) (lf 1071986461471785068) (lf 8121147479) (lf 8121147479)) (lf 9371729702649489375262))) (node (node (node (lf 110511187370117) (lf 8707556831907562078216) (lf 110511187370117) (lf 110511187370117)) (node (lf 97318524510375) (lf 909808496374530068) (lf 97318524510375) (lf 97318524510375)) (node (lf 981902380739748034) (lf 909818392113397798) (lf 981902380739748034) (lf 981902380739748034)) (lf 3178773)) (node (node (lf 810733705035423876) (lf 8781695088973470040072) (lf 810733705035423876) (lf 810733705035423876)) (node (lf 12416639127) (lf 8707745990788493377558) (lf 12416639127) (lf 12416639127)) (node (lf 1925351) (lf 93466408157226) (lf 1925351) (lf 1925351)) (lf 3539273)) (node (node (lf 12617752730) (lf 7453232281387094294542) (lf 12617752730) (lf 12617752730)) (node (lf 12819292335) (lf 765696606833295386) (lf 12819292335) (lf 12819292335)) (node (lf 69826572574767) (lf 1126008766682005574) (lf 69826572574767) (lf 69826572574767)) (lf 7526983229984559317008)) (node (node (lf 128104447402149) (lf 7453160227091591118868) (lf 128104447402149) (lf 128104447402149)) (node (lf 15638012041) (lf 882795694703280164) (lf 15638012041) (lf 15638012041)) (lf 8523833403) (lf 8855401020266358947884))) (node (node (node (lf 5167521797) (lf 7231871349203642138632) (lf 5167521797) (lf 5167521797)) (node (lf 7010555477762724118670) (lf 1071938083094380564) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 14295908500) (lf 1071947978564812838) (lf 14295908500) (lf 14295908500)) (lf 3293467)) (node (node (lf 963857191877664902) (lf 7231790287708884205582) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 16711622837) (lf 909809596020375574) (lf 16711622837) (lf 16711622837)) (node (lf 15503777959) (lf 909834884787814468) (lf 15503777959) (lf 15503777959)) (lf 3408225)) (node (node (lf 270365) (lf 7453367389375915655182) (lf 270365) (lf 270365)) (node (lf 1630403) (lf 9224263834251578359834) (lf 1630403) (lf 1630403)) (node (lf 9372026984762365821102) (lf 9224434997425697816650) (lf 9372026984762365821102) (lf 9372026984762365821102)) (lf 7379481339386699038744)) (node (node (lf 8560118005452542083208) (lf 7305649324896429572116) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 8634058124478159274122) (lf 909817292601770020) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 139105067180221) (lf 945849385739436065))))))
set_option maxRecDepth 524288 in
private def p41263 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3dc600780d301fd3dbe01c800e9edb087c0cf4f6b874e3da66f386a49ecf1c6c36b4f65882a3d42723ce4703653d667ac83a69ec73d5c36b471b8e4e1c6a7b0cdd90d953d7e05b80ac9ebb12b41f5462f800218bc34f4f5b803a06327acc6d70c0e3d5e393871b0acd3d562458f509ea7123c7a8c3a70dab000436a872d0c453d3e0158e2c8baf17642eb8e5a9e9b181c2b34f4b8dc6159c38cc72d0e313d2620a83ea8f23394c0d947638faa1e4404187629e8f0c1c2518f45880e08ac7394f4387860e1a7a0c1dd034139ce739820c9e7f0c8c2f84e1d82ca194e050806f80023874329406d80de000c0364f3d81b20d0c0b04f3b8dd21c7a79cc2e5056e0d6c07e458d8c3e163279bc2910b1508461088ed69e6b0a841234f3386f60b0c1204ded805613a46f64f3185ee046a797c4ed07313cb601e80aa9db300b476c4e61800239840954f2b806a02f40f580689e53009c0074f278d4206c2792c26d04393c8e17382b29e2f0f3c78b4f2185ce040a381c4f50a2d196e381865a81a303440074f1f86fe00ac1e883989e3b0f440354f1b8a6613926f0c37f1bc11b16362858e9e330f44034479d861608323b5c4fb0af11d6e3ce875b01121daa3cec083010a1e7234cc0710d311ca622e8494873713c41cd46758e5219d278bc4e90a29195e33a87290cad1ce603a87228e6b03d408e470189be154a32cc4d70cea1ca438046398c721962343c7390d0d1bc639a86f09caf395c1f34f1580f6003a789c02f0739397e08881009bdb0f741cc46b18716197672f818e8c7b01cc6f646378c7a197215fc6370d620afa3bbc0810eed3c460388723807e003a2adc3871cbe06322abc6390e45147e2ad84db0aad147628f84d90a391b7639286dc9e1f07cc0d04f0d80f2003a785c3a51e130e24783c6c90da53c1614a858e8e631ccc3984f03804a0e2c780c6d11c72064277fce650361397e34986cf8df21b3a34ac0250d2a397c1c547358e521cd233bc63d0ced160616882b28aff160426f857e9dfb0c8415b4efb86420aba77cc077001d3bde19282b69deb01c40a54ef3864a050a778c4fb07793bbe0b781449ddb000402c863f0c411d9e202822501721d9a728c6970c7f1cac31f46a18d4239441d24eeb89220ef2774c071001d37a615e8de89dcf0d6c09d8178877b0dfc1de4137826e003a772c2fd05653b8e19c82b49d8f0cfc7634ee186723b7e1ab837a9dbb0bf417b82b29db713c40d14ed989d6068a76bc297048d3b5612881aa8d871b0c1b64ed386b23b461af82b69d9f161c2b14ecd83f2080c27c81c89d970df41cd4ec986c20d6c15b46858326080a31dc685061e18ec35e4ec781b60582382c63d0e093b1617d82f505653b0e29584e48ddf1ccc377462d895a18b233cc6790cd71cb4335467b8e4e19ea760c4e907353afe135821c9d7b0c7417182b09d7713fc2724eb986e60dbc2988523048d3a4e749866a9d6f0c7475ac2e3056d3ace29185549d630a7c19e819304813abe19b82b49d5b14c42724eab89f21392754c4e709c93a9e19e8ea5853e0dea751c52309c93a8620d83a29d3f0b340ed81a29d3b14a474546a98cfa1c743544e9b97fe3a662d08bfc9c230f9c708820c9d2f0d641944e958836339a328c6511d271cb43714e9181423a3e74386d69d1b37643714e8b89f61392744c0a10d363a1e39386529d0b0bcc1754e83870214cc1ff4e818a623a0235ac7390d691bf61c186fc9d030c8c10e4e7f8a52139273ec4fb09ee303a1dac37f076939ee1698e6e9cf3187c2c686c586da1c8c39286c48a7f186c30f853e8dfb11ec231462d826219f431686e707d51bde26b86f70e721bf273bc37d079e0ed273ac6a30e1f1cac3874e739c220fa2738c2511bfa1a941054e6f860e0ada34ec69d0cdf1c743374e479c8e0e8a36cc6f90db139b670f83ea9cd7397410746278c4e0002734c251041d399e0d7818f1ccb1a2c34b4e63803638bc0008e619c3a19ea356c163026118d631a86ac9cbf18d43684e5d8d5618c6000862f8c6218ba72dc3eb1cb338441074e579c120e8a72ac6350d41394e35083a71ca318d436d4e4f82ca04c405086791c9b1cb43284e4b892201140814e4980520682723c6d90df21a7a722c02b001d390e016800e9c8300ac6f64e3f82c6040a372c7270dc938f601281909c7700740c846a7804a18a6353818d0c521a3a71cc6350d2938de1138e35832238ce34586a29c63053c00d80909be700046f981908cbf1cac32f4e2f829e04ba06ec0dd001d38b601b800e8ddb1c743764e2b84a6082a714c25b0365389e1e183a29c4b053c00d80ce8d171cac34546478e56191a711c02f08f6039a710c3e91c3f00043728e1d8e4e189a70dc0250319386637483ea9c2f100c0128e1587d2384e70283869c231aac374c6f90dd11a66020800e8c4b189434c8dff9bfe0ada707c4191c1b0fac705c3a71c13379c3714e0787d20e2c702c6e10d931cac3644e0380460e2a700c2d3056d37fe16981b29bfb189434c81ae9bf70b6c0d84df9807a003a6fbc18f1beb00046f9c68b0e5618826f8c0210462101c6f7c14f012137b601a800e9bd7100c1c54de9804206426f3c72d0da9379639386a69bc7189434c81b29bc312442324ddf9baa37760d98ddb8d4a376639686989baf10641d34dd584a6083a6e9c1b503f5) (q (ReplayFast.packedGroup 6 0x43f60098e5ca1f70af40c750f9870e43de36486a28ab700942ad50f58706430a879ce550e1943c616990ef85720aca876c52109c9401680283e6a1d7149c27250e98a4e430a873c16501413c067808386a1cb074c0d850e384b606ba870c03b1e511a9e353820ca1bf066415a50dd8e62135a86dce190d55436603b83270439435e31781b0a1ab08943458f5aa1a7106472b50d18026188a867c6450db51cf62ab873ca19b077486541418282003a865c0390389432600f90c787860e1c862cf070745430e27784e4a18314842bc50bf8a4a0fea85ec2f90ba542ee0ad815f067e039285cc33902bd42de03a800ea16b00c41cc50b38686091a858c047039142be1418285008e0a640e350ad86ca05e2031c0630602047a855ce31143942a625a8462a14f1b541d150a5877e14626efc2b505660c1c1698ddea14710641f350a18c9e1baa84fc11f01f94276201909b871642661f4909788ce42562518462a12739741065091829e0244847c64b0c4d4236302903ca1170b2c15a5089890a421e2338460a10b13d42725083896a11927eec21f1fb9420620a83a6a0ff0a7c123507d87063ba283dc62b0cfa04b283cc071029141de19e829706f541d627d83b8a0e73f842f850718b9a1432837ce5d041541b62358a1ca0d70b1c7e7506180021b246f546f789f24182257c6f7095d41a616981b0a0cf0b0c175506589120e92831c441077141860ef81c4a0bf1b941f4505d85f6080282dc02308ee37aa82cc22b011d415e27581f307ae1462802d0050dd514ee1f3853b0ac5415626c83b8a0a718d43904e9f87ba3a7a828c4a308c9413e2488ec1087e0eea826c46708c5412e288857ca093006431350478c4e40643728fbaa08b411400c801513f9411643680231045410e2169000a08337d40c6503f85a63f5a81ec5f120770d8c30b50398bee17bc19d8604a06f06d428e503585f21742819c42d20630f4c1dc502f892e1182396c41b0e5940b63478de5041940ae0158401072d40a6813820c8e5b1cb41d15027860e17da812c4e9079e0e62811cfe907153eee1df8fbaa043128c80fc48508c940762fa860506de185a80dcc4104a22602170c4f905c140667f48386a02f1b641d342e183ce0b840e35015802a18aa809c5870a15404627c8267201f078c0e2500d81ea01aa805c6550d55402632786d09c27384c1f3500785b606ca802c6350415400e01583d11d9540061e683b89fff13dc1e783b89f6f07447db4ffd84ae082a74fc02b1d3d3fee21e83989ff3005c3184ff789460faa1b6c25103650b666ee820a85af0b6416b836c9feb146428a8303860617427f9ce3304153fc61be84e909c93fbe0888fed804e01aa7f5ce0507cd3fa6364800085630ae418382b09fcf006c3184fe589460fa27f1c25104153f861a086049fbf0f1c1d24fdd839606827edc1dd03393f6620d8e0b07cd3f5e08380151fab03c4337862a9fa71bac1f34fd1802a188a7e7c31505693f362788ea6859f0b3c0d24fcb868e05827e4c30704193f1e27e82671f8b07640e24fc386c205ea7e0c0150c613efe05c808e9f7b089c7dc4fbb9e3a0ee2701c40308da380a7dcc1d71f6f005c0c64fb5890a10541de4fb38c4e00046f2868b1f6308340c88faf860e1c4a7d6c4a30be93eae32686aa9f5309ec0e24fa7868a18127d2c1c9038e09340e5862904153e8e12685850af93e8617382b69f3f0b9c77b4f9d8d9a1bec2a14f9b84163e660e5824d03893cde19b82469e6704440704f2f8456101c2a14f1d882a0f9a78cc32505693a9e01881a48e6701c46fc472d87ce1cae1df840107311c9e0be8de707491c961e8803b00cd1c7620383e68e270ae415a470988360e9a383c33d1e651bfe30f8f368df300ac78e46bf80563c6230cc2fb1d4d05560bf81548c171864305460d8c3218322c7c61f0b1d043e0c0810e821b060408645fd8c3617f22c5c61f0b15188e35f86228d031afc34046738d7e19ca333c6bf0ccd193e35f864e8c8b1afc322467f8df219fa338c6f90ce1199637c86648c9b1be432646438df2190a357c7250d5d1ade39986b68cfb1c7433e46638e3a198a37dc7270e25192e393864a8c831cb438446338e5a1902310c72b0e0d135e37f84d689ab1bec26a40018c420002311c633000105f6311800082d705f40b540bb830602ea0b6c17d02d90e6e018839a9e570df47974211866e0842789c0291e553c1630f8f049dd70df47894ec1808a3baa74fc37d1d813a0e0168e9e87330df41cc43fb87020fea1cbc37d072d0e761be839c88c30e0c230445f8706117a1cac37d07290eee1bf83ba876f0dfc1db43b986fe0ee2231c38308c511961c1846487ef0e041fb43ff87020ffa1fcc38107f10ff61c083fc9bdb0df46f64e5f8686057a382c07b1d051b1e01b8e5e86db0db426b87050d8d1b061b6830f0d6a1b027cbc16f01593e5627d84391deb01041de428982de3bd2141c28306e60a227c9cde70d193e46017800e9f1f01cc136803f01693c960398f249f1b01dc190821c9e43010c7904f8b9e0e0e927c4ce0907d518ae31580009f0f09b401f81c89e133c241d14f85804a0e227c1c0d705a13e060d88f7f85a60aca78dc3811e353df603980b48cab1be432a4f7b804e38b2358c0250d613de624783a69eef00e47224f7583aa06c27b9c0250715) (ReplayFast.packedGroup 6 0x149c11c819f034a0014014821923f20aca94bc01907920e2294ac1a1000a086a949c30102353aee1bf8ebaa523164428b528f87864482946d1ed05654a2e15b833505a144a621f9128a513109412d8790a50f0c44912528589be0d7c14c8281050e0dec0398311056a186410d52838012044477380fca503123c1d2527f8e361a6a6e9c37506ee374a93ec29704fd0a46148858ca4f7264c4dd8419134149e614c835f036a09fa93bc01f20451b1614a86c4a4eb08e410b52739c4a197c00051ff8a4647fa938c24d016149be27a8ff0a4db14842c884f50af549ae29091fea4d310dc90e458b852a162a35ac6b5061d387e70f83e6a4cf107c12b9004a4cb14c42fa52638a5e1392930c2970495497e18982b4a4bb112c222851ea4b70c4415a5259844a063292bc4e124ab00d4774525382fe060c045525185fa035408f524f84da0712926c2570ac504d609a815ea49703ec0bb51a78a66469a924c2ff0ba5491e20783fca48b14b413a821ca487111483a43bd877610fc1de4e359c6a0832920c16501d948fe221844f0afd48f61a2923b852e0902887d10f041d48e61fe9237887a0ffa91ac603067648ce16382b4a46300ac1cb522f8c821a328cfc019233d48b620f8e6ca4570c84845522988ce039a777c0051ddd489e190910ca44b09c4130837aa4470ad4910c2f3056d487e2979038a26f106489b8dd6a43b14ac1ff439b86fa0e6a348c2251c4a06443318690a43713dc1e784e90a3148660ef8518a42f08c47ad521589fa09bc2be4e659cca0632909c3c50d0f07442ad46838bb6150a0b5c15502d61a1c3414f01804a3c02908c3330bf9031e364868b0712031c0c7520f8c6605f2906c3150be1482e17b81c6a3db0bec17981c6a34b11dc76cc3c90b9a0e248f6850c83df0b2c76c40b389be13640f7837b046e469410d40b181620024059520986260dea903c07102de48160b08142a4070f5c01d83b8a4030194226806a84930acc19a82b6848b09141bb8248a3ff139c84251fd88363d428fdc37906ea0bcc0d1819d09de091a713c4251c4d195e14a858c89430bc4250810d0cae02ea8fcc2f5053206d410051f7806e040a8f9d1f3056e47d61ad8178a3e70d840bc51f1847e08f41bd51ef8a4a430a8f6c6cf0e1547ae03a843507f547a62be857f0a521e4a8f3c44b20c54796220844b22d53ea601f84fd1f51478e225844f00d14786295843707f5477e31f805685d3010c17481c88ccf199c36851dd83ba00a401c84eb09f21bdc0d18f4123b7071c1af82f320ed476624a83bca3af0da40bc51d5800606540e251d38432001400491d1a3a207128b0c4fd22c1474626c81a0a35313e40ef84eb05fe0be48d481a28bd717ac30951cf8a660d7c1ab910aa39b14cc8d391cb888a0ee28e4c5870a81471e11c84ef0ab1437686e85fca38b093410c51c38a5a08628e0c4fb0af946fe2028feb071546f6299910d04320d6414c837aa377069417d81a0a373193c38b51b7805207bc0d151b587920e1a8d9c49708c91a0634086eaa2d7011c8b551b1805207748d651af807e13f413d81c8a35b068419e81a2a357077c27c81a12353000c0e351a780f60fea8d2c3350349468e7a081dd09b2071a8d0c33f03493f6e0148fda8c8b1914368519f878a0e1a8cec03903ca0702858c4ff2161466e0838058a33345b4286519787860e228cac4b108c9464e10e83370431464612f82a7054607140048218a31f19cc078518d83d2432a8c5c52d09fa160a8c4c41f07d5461e27f8047038a460c10e518580f614cc27f8047221607148c1c21906ae460617a917aa2ff08748bd8218a2fb0d8407d817a8ca3107c1f5865101414436299910ca2f70a7c19b837aa2f311dc1c4517783be13e428d5175807e09b4055517388da0e2a8b8c55322df0d04301516d8db21c2a8b5c4ff077145a626f84d922cf15642238552a2cb009c2768eeb88f63bac2228ecaa2c703cc1d386738ce61b6a8b0c57b0882160a8afc0030022379c3198dd9074a01640d88485020a0b4c080515d89620ff28adc40307cd45661ad813f02ed170e6ec8de7074a170c0d8515780ea14bc1fe5155867a3aba8a9c0b3015e03ec1b0807102ed1e4e1b186128ecb103c85f47518ea2020c04487648ea31e4c0428750a2a3075428690f303613eae11590591f56082a8a7c4eb033d45362588462a29713d42c8857ca29316442aa4fb59c9a19ac0508fb501e53aa62918ea8a28f08d410c51459fd20e228a1c5cb0acd450624283a0a27f100420a83fa8fe31a2c0c6465d804a19741c447d5886a0ffa29cc5390fe11ece33780ec8f2b1f543ca81230f6538461158e10a27b14c4193821aa27700c40d051398616083a89bc4ad1f1143fe1be90fea26b123c16d8f26a2673edc898c0171be93e5e0388f96a1b314c486c512f80ee052a896c2271f6516061758580a25712b41858e5aa25311fc1cb51278e1e1b82892c07d001d448e17582b2a1f7008487d5121804a0e1a88fc025077e0e2288ec46b0711446e02381c6a233128c1fb51178df6150288ac1cb049a432a889c043038919e60b281310cf203ca888c03520f9443e80580a0a21b01ec10d510b80f60872884c41b1cad441e02383baa20b08ac1055103805e0e627a0c0291e811afe01d86be9cb339641f3510183a606ba87fc031001d))) (q (ReplayFast.packedGroup 6 0x5056a019348a8270af423b8666a823089c1054667880a199a7cdcf9b24b1503e8ad8e051bd5503623b8a289ddb0f2408381d71dd9502e12b8e1ca8130f248cd540799a6139c6655405938a139c4de5013a45e404a7f5cfeb2241500e20193f6a803100489053ff84ae083a9fec3071cc14fee31790e2a7f31a4c9fbc6cf0dd23eec89053f5896e0ff29f9c46b08da297a9f8d1c51c354fbe2d289a6a7db08c49f5c0230812053c804838aa68718c49a15117a22e0e2a9f4c22727cf095c83752bba5764a9a9f2c67d02610fb61ff83fb07da4f8e222916aa7c30f1c08381d500b14f7e0ea81aea7bb168468553db8b42366a9eccb6d09da2e62537d3d909d213b453753d9947a139c51f53d7880e4a929eac01f25494f4e2d293ba8b3f167c22582a9054e01a29e8c403279f008c9e6c477204542862038df121420fa29e5c41b1cd94c061ad81769f133e249804e0d883638322b1c5870ac54f262428708a78f169468c533da67a13a42768daca78b106c70e53c39ae613a467e53c197fa13bc6bd53b3a76613bc2738c10a77f2aac2758b12a77b2cec2758b90a7772ff42758d72a7732c6c2738b12a76f31e42738c70a5f30f0c97c53b599a613bc5e653b398324ec62758daca7534ec427793a8a76335bc2758bf8a75f32ec2738cbca75b32c42738caea75729dc2738a70a753139c5fb53a79ae6139c6bd4fd38c46106c7e953a58dd6428a9d1c3c3195d199e712866707154e863268692a73f188c36d8e26a73b007c1e19018a73730642768bdea73308ac0485397845608329abc16526ad4e5660484ef1b314e4e60484eb1b2140268048090a673008499c5391803a08946f9538f9b3213b4684538d846237ca9c5ccbb09d2323a9c4cd0909d236429c3cb9109ce2e629c2cd9109ce36629c1c409046202429c0cae109e22aaa9bfc1d324b14df61158deea6f7007400d89fc9ccb074c7329100a6f308946f45377857a1a42939c2bd24e54dd62049022a6e708c46f45371803e2efa9b7c15906720d0c10d536d803e006c511536b803e006c523536984f645829b0c46d26c14d9e236846b14ed4cde99b8c10a6cb10247a1519788d6465a9b1c23118654d862358a30a6bf0d7c2bd535d9c9a027232cc0211475043e32c810ea6b708040ce5359884a096c70e5357891e03ca9aac42504ae05948875353896e0ffa862c3c521894d462fc92d6a69f005c984534d844e38d29a5c0b700d14d2611386930d563e6c70d534788ce3d44242845ea68b0f0c36d86d1074644fc94753438d563f8a9a0c4251ea14cfe1138fe2a67b34642738d10a67706348e29100a6730af46f9533789e23442834c1d320d1460e26d84d904da3e1c92391831e494316862919ea66b16945dc504b89b6136413d904b1f514cce0e281c905ea080a2dcc1d70b7145b61d1916d20251bee37d8540a6631694529532f9a92139c6a8532d8b4a34ca995c015078a45e2994c5a516754c9e1e283a2a64b11dc6cc53238646086a990c5a514bd4c7e2558e6ca63b16945555293a52601a298dc48b0e4d4c660da9317823601926a1cd430b4634fa88bd1170d994c561859092a6270f14468527f878a3c222b1c56324fe4402988c5a31a114c3e9878d94a6174c2c6d4530f8b4e364a986c5a31b3d4c2e2d18da4a61337d47de530785360dea982c02503ae041c1e492970c8a0162981c017004220a2980c48b074d4bfe129906ea5fb072c7d452fb8b4a33ba82fcfe9252d0d961b281769c0712ac701840320be1b3297cc48b07494bde16e81c8a5eb26242d28980a5e709bc0e452f189120e9a95dc047240607a40e3903525754bbe0e981d1102d4bb62019046a5d7136c18c82b706be0872974c311067a086a973c3c30e4d4b961138df2a5c70bf408e52e183ae197296fc26703854b7616e81c2a5b7072c0c752d9867a0b4296bc1910a861bee37d868ea4430b441919220a5ab3e4c1d152d386be41da968c4db09b210b42c985790bc6147a967c99908ee2402950c3c507494a1694292a0a59b0f5403352cb86ae0d64858433b8bce0cec30152c98072071a963c4db09b21654133857ca58b180c28f52c38b9a266a960c48308c14afe1b2817aa57b10b42c991e8a5770ea4220851ca57309bc8c952b789560fa295ac26f03894ace219924307f54ac61299100a55f094c4b752ad87860e92955c3230569471610f91c4a55310549015237896248dc8ae52a780760f5c1dd52a589563882951c321056916e60c785b90a194a86482847713654a7e08e80dea50b11ac236890c9bbf094c6ef4ed980323b62059c02901651b1617a92848307060c362469180361a428d2c019234948261ab9208a53313dc827529189de4a628f4c4fb23d1031e01280c6a37b01ec8de5187a30e42c293ac4f5252144a621e9128a4b3007492c51fb85ea47ea7dfc0131f7d46168c290b0a49f149c93a5211899a4842923c03f249d07fe292924683fb07fc1bc81fca42b14b490a514b8a42452a8aec52f22b9468e01c91a2a35713ac8d5517580e645d28bbc4eb22ed462e137918aa25f0c84897505789ee415a819c4fb20651be601d86f8a4970d84925524580e64912901c4f724054a761b48612a20f13fc883529b860a174a89ec077227917ae1ae85eaa21714cc88550b589e242d2170c04305c1170e2e1850ca533) (q (ReplayFast.packedGroup 6 0x47a2ab3c6130af555961ea8068a3a30a848e84f0f89d63c3aab1c361020205d2ab0c03d0201557e2f28612aabb00dc07e4f0d87023c32aadc0f505d5556639e860c85370a6c2bf555789de0682099c13302f1555626c84df0aa14c1e1af93068e5f0a8412046b58d6a1cbaaa9c35705d5554627881a0826f04dc85c554f80e60c847c682b520ee086aaa6c23303d60682330c64b0cc142ce14f90b2aa970a84152819c900713fca3847ff8ffe16944015549890a1182aa3c2ad08ca118c06d8147029201c48be5545828e550e19f81608e6b0bdc39a5541803605f289ac1d5078e44d276fc2f31dbd4c8e12981ae9f8b09947e252d385e64c8c9698e80a833506410554098c861b3c02c8389020a119c0724e519eea07547289408aa7f057c06f553d860e0ad2a9dc5a51b1154e627b84e48c8b11dc32251a583aa4692a9bc1cb21ad54d67eb901505a6198c15982b9019954ce06181f507be01b2a98c0d5023554be49a899f095a26daa96c5310bed537613994dcaa5714b427e91910af554a617182e702ed3afe299807b06323afaa93c04301f9549624184629db700c476d552385c607028e3c527238d54860028218aa3f01ec2998218aa3b13bc2a9551b85ba010ca8882b2aa3313b48b484e4a3a7097c8e955178dc6545638c8f4caa27053c064506d8aae1aea742c2b71d0a0ad250bca17188231242378a10942f544c8368a16aa2711dc2368c66aa230b7c17e80fcaa1f050c1b082b6a3a707648e9550d82ee02aaa85c24b0a4e08728eac03f0381474e11991d309be136c8ea550980860b9c0e05507864201dc10a550582ee02c2a81c3190646184a8e9c23304be474a063c0230c7e07440638058819b041c00a80cc8d73139c35c43458aaa15441a28602aa03137c91c54ff878e429aa7dd4fb1d9553f620283e8a9f711141ce506387a6418c28a54f9992a096c61554f784a2095c632540d88d65032a7ac5ab13a553ce2d48db4a9e307447db91c5035d53be15c82190566093416981aaa9db08949a141ef83e607ba053c0a7029553ae2758ccaa9d3035c0b046678036199a059c1eb01654f8600a93e0a6cb007c9b246c5837e1b120c1c61f03054a660229298863f01cc18f52638702498aa38c03928e1466e00a919aa59b00ec96652378a5e48daa65c4eb299508de0168236a9cf0e0c75652f389fa4bca9d8c4ef27614dee00f937aa57314b495c53238a624c8a93ac4e724e91c960158724a7eb01e49fa535380f24d4a11dc07704754a9e27b92a6a9cb0e0402090b6a9c70284251830702c6052aa70c25313953c561c08f14a9bf09bc27e81c4a9bb098c1bd546b808e13fc8f3946a80b7016c999546980e651a2a6dc00d1d5953667b09296a8030efca0054d7810a015aa6ac1d329353bc62198ef0a3ab067c8ea81a08def13ac37b52bb89f24aea964c4f903d24b2218fc53109f20c7aa69cdf51f6d43861bf90e0a967011ca5954d183e6533e01481a2a99b01cc10d518380e6460aa65c00700161bdaa64c4a32439531e00c887aa8ff10d4020947ea967480c1eb81e9004e52ca39cc3810e713bd621a8ef48d73164428a46758cea1ae27b3cecf1ece0e8aa62c2b91be542966f38dd9074642940d7431f84da3c949238219063e079c8bd54c3880a408a9fac52f27e94d4e2979352a5b70ae496d54c185b60db2a5fc5a5199552f600f86228def13e437b54bb85a652327c4c4ab08323e2299dc6930d3e4cea18bc69f21c508ee293823b062e086aa5cc5a50b522e92a5bc1d11bfb37f40be54b589560faaa59c44300d114662c88518a14b072c852540980465022a58c251136152be1b48616a95b006443c54ab854a07eaa54c62f1c51529e6ec8e28a94b18bc1b64fb582ca3ed2a51c10701e1528600c8630a93f0594098549d880a0894739549b9dfe0632a2bd4570b5616a46715499961a16a459554978c2e17ba37dc6fb031952562d28cb4a677074c99d549384a65042a48c30b1cd13eee36886eb1f75523e1139314a91b0594a42d4850c5551fea3f83b8a7cb05949f2862aa91716a42d28c24a913007c318548782be038aa42c66f01e5520e29783fe846f08dc167548184de14b48c3547784a618c434f86ab28ed51fe22291ea8c8b008c1e481d5252e19148cd547d8b4a29f2a3dc01f26e951e6129947784163f740d75475861650f2a39c4ad07d151c68d890cd03ba3d040e381a3052e0d7c8f6837aa3b710e49014fbb88063eea37bc6f703be068c8ed81a0a8df47b483b546d86ba185aa35c43904f647a48d7546984da461a959c52b25653eee7dd8386a8cf31a42d08c66a8cb2c2ca31c5a116115186661945f8b423302986d30d1b4551762d38da4a8b7302ca2cc5a71819515e66285a31981515653694538b4229aaa28cb8b0b422e32a27d30b289b16842d38da6a8973684a24c5a11b3d2c3658685a31611511e6b594458b4235a2a21cd6d0b4635a2a20c62f200d50fe20f940aa87b39746ea543b9946139c65054399a5e139c69654379a72139c69d543597de13ac6a4543388da50c62558e06a85f11b494b8fd10da150b60e993faa857053c9c154299cba39a2a13c25b0141378e371824d1bc550961288e1ca8470064a0f542186720562a0fc3c92031507623b905ea8370efc2338388a83339d42a05413804a504aa0bc5a111b1) (ReplayFast.packedGroup 6 0x22b2b54c36f06ee09fab53c4090456150a8bcc02322f10ffe26d84d907f60ffc22385eb0af1473e1918ea7856a473c15b439b806213c475381a10572072c066919b08ce0e6ab52cffd084a3da41d1519f8812467a100c29904fe0dc410056a389f610cc8e656a18872596c22791e8ad3f107c20283e6a39f0bcc885910d239e41dab4ec2ad20795a6e1728319055d3a96016823703463a940d2405780ae06ba88dc4ff22354b561e392d51f715a660178ffaad2f10f48b550cfa19e0162b4acf2d088602d2b49c1112c76028cab14fef806e3fbab48c037004e04449004eff9dfe063aa7bc07b246d4b5e204823125ad05160a294f702915a3e2be96690ed54b861e492e117c95a36917850ca27b1214843838881f303e40a54f3d80ee42a425a913d064e3cf40a4568b808a0ee2884c40322113c0620482311e015a260e995b4ad0f1b643679685874644fc1c356839e860e1c1e488b4aceb1244b3a568188f642a2b3fcaff092234d285dd0bb01c159f697180e0acf7136cb3cc4b300f248e2b3bc3c31f164d9202bc09900ad3a5674a8980aceb0114b0b5673800610f421f8396ace30b9c858566f856a488c83b47b380ee3bdc96992a28ae31ecc3154369854e0bd41bd416b865a048c075816a86cf0d9c2b88369050159b618e85f706c60adab35c36f06ee0a1282ac03b1e3e0f4482a566986ce184a91ec551247a1552b33c433081a0fdaaafc68d1bce1c2214dc2a905352cdeb228b2f04562cdaa7bc35b02f53bbe7778732860b0c142e8435d86ba557a618cc31044a08c46514c3197d608ac5e0496192c253dc618566584b6094c4bd5663839255bc8f682b72cc30cd41ac837aacbf007411884070df7161c37d565d89fa4bdab2dc43922a63e52aa8c031008e13fc0e2911b1db655441af946ea90301dca4056598eca10fcad85657846646f40ce565589b6137c7fa501383ae404c7de5653801210fc1fd56518832094c72d564f85b6123c078564d86ee0dbc10d82150a5a0a1a28cc4f509ce1462501c9f903aa280a55cc1d310492ad655a8abf09122ae2b25c0250042326423d8a32a0df089400e906eaac7558c0bc4a0584562812b24c0251bd55036a068c8f08de288a9b0d361192d28fe51f936714cd591e5cc822716bd5916118822516b52f6e5ed840517f1590e14a80ba9dd700bc7755641896a3bdcaa38f189f3708947cd563f89fe0ef2744d00702ca3a22b1ec43f1ff541ee00d814f20f5583e07f960f0205413e01e816f01fd1a76022904e8c2b06cc34e80f286d30da4298852d0c29545e20f951707d558ee08880fe83cb07840f2837aac7310f4b1bc3d9073158d625e84648c5318a4106563387063aa2b18c3d7007601a2b17c37505f654fab16c96f2c5716a44bc5629979e16a45e256278a5e51fab12ce53035d588e00384e4a5970adc15992cb066a0deab10c1d51db149fe00c927eac3f00ec435561da0e60ad2b0dc5a3179958665e685a1179d585e26c83bcac2b102cb0a800507f50e4e1c99615879a102c1fd8399001241521c9c00507260feab09c01f2af149a603a92688a9300c4aa88edb216a152428e961185fe174211ec23d054e5542b07c2f7023d582601583d109220edc1dd843d2c113c762008f1ca7434e847df560d88360faab05c47f073939de27b8e76ac1313641d58398a27713c489d50ed89da43b2b03c4ed081e1d940028398ac0b00ac85b560388360f9ab00c4f71d5157fe1f9800eabfb002403355fb88323d72afcc40f0a4a1542afbc41f07cd50f608390150cc60322787c0291e1d1896a1e825302fa0c1c31255f5860e39aaaf9cdf32be30ae495555ef894653f2af6c4f91d5157ae15c95ccabd312b471055e7895a4f928f0c07523c1579601390b6abc7128c9f2502d844a40b492c55e1878a429aaefc2571cd53a2e2908e8aabbb0094aedc2251f6541ee0b2907aabb3009c7b746838d561c54341820cabaf09bc8e155d5844a082aae9c37f0a5a3a2aae8c3071c6901be037809eab9f139c87555cd803a37ca1cdc3bf0735555e11c9556a67718c499d55cb88f61182ae4c323056d571e20090b4ab8b14b49375141882a45028e2c09f238a022a350c6a10365570e20f94b4ab83007411290928f8f13d473f477d844a53523b0c7c70ec2013c3be55bf9cba44e23b4c79701061da2adec6e30dd63764addc6352b730db473d8e68ab6f008c31155a1ab4239a2adac025031d084e298821304de40f2ad9c41b0e1238241f255b1881e3caaad7c4f91fe156b600b81d11bed56ae0e583bf1e4d56a620293ceab4f161ca0c55a589fa566aad1c1df09f2070a8a8c3c70b9a45427f1cfe32b43376c1b6559f860e3a12acecfe70d551d1e02980510e8d3a761bf8e9cab37148486155998a46430aacbc4a32311436e86d820aab2b3794a9ed53d0419564e6fa8fb8ab230944732558f9bd211dc34a558d884a0e9a85bc381216d562e12881aeab1311b4811558786fe3a2aac2ce331fc5401612984192009534627594d0ab070a7c10050b7806a42daac0c35d065155fe08f9526aafb0b0c159557b83760aca766c2b700860dcc1ac8f392a120444766557987863c2aabbc4051c0d55d60188edb22f60692ab9c497258155c600181b9033955be0e38299039155b6291903caad7078413290caaad3011c13381c5054e)))) (q (q (ReplayFast.packedGroup 6 0x94412b8c46acfb59f4073578389b2109c8e6578188124062320c3c703aa19042e1577f802e074477f47038b321c0aaacc2251299162eaac858aaefb0a640da81f8a303460415a5129808e13fc015912920015dee2029422869b075c00b818e82d70d340b55695807a5a52766c2e51d99029625a80a49f3b00747ce516189fa4582b69c2f52da55a8602096a0ac730064b1c52d7803e4b5a9aec01326b93d2e20f8f4aaccf14bcb33565786f2595abb7d76f1f995a661e89698ab0f14bcac3563f808e58fab2dc0412cb55de600f91beaa1f0c6ca875777aafa174aabac4f12ae955a627e9568a43313e490c5775a9d62f32342c2fb0d09182e269860aada31694b6856af807e5aba401c029100558ee01b963aabf313b4afc56098076582211ec0310479410e27d90429f8b00fc7e2552b84be54aa35cc4f50d715536014954ca4670c449195471805251c2b9bc4392e6d463627c918c8b73005c2dc5273803649cabb9c01920bd5dc612f9146aedf42d48b7844b0a3d433e1e381d5219e3f7aa4bc04305ce0402907c023020e483a7c8c37d1f211b0601d80291e290bb615980d501f90aeeb369496851b009411386930d56386c0c8820d04160bb414682bb06961b02bb6cb710b462db2858c2311f6d07f610181fd05ea42c2ba6c2252e995dae112823112e55da6212841b1af13eae2048faaaecf08c41128cd0adc7113cb715765930e094c4b45763903a168440f5761939616844e6575f804a4d0a397c5ff0e5d5d7620d90a698df074411292be989f268c2028984940b08945024ab5956a313c62b848b18d1313e246848f189d2786128825718dd27664f081d513b10d6e1ad813f02f12ae61ac9076907b20f40a788208d0b0a7c3424a0391c616a4468485d829e2172265cab90996280a378caf115fe106c493458f898a1bc2149c2930b1d5d6e5ec88a703a621fabacc6eb0c6a1b8434582271f614ba629682f3055a4ba4a6e821caeaf5724969d2d3255559be03b83211f1a59bc10d415785ce010c038816f2a36055c15b831b06f65abc13282a50155055e0ab831302855d560139110aea70f1489ec6230e4e1b4489e4e8984b63a22ba8c52f09620fdaba6c22b12a11d96276840f2e9a1d92ba7c07500824acaa8ad3ff04ae5454352574d887e440aba5cac12e93168c55e553185fa54c2ba3c21f1e1d5d161e28419214d5d0e55e85a1157d5d060f5819cae7f1c74009840701721b843239058ae7b0c84753573b84ea01ccb9cc449015d5cde02090748d971b4471c86cb1bb206c487895b4ae6b0a641af81b5050150f600a943ca31f123c08383c7231e4a02afec04709fe07122a4c1f307ba1522ae3c4b300f2109c1fc52bfa646376c7155229877e571a86cc6a50e32414e2ee85669d9f04442644365815a0d9405747b984ae3ff48298ece814b0e0c03b8f3d064e4364007814b014a4afa3d7c6470d9202441c5814d2451196e11884071f7d132e0e881d714310d5632d80ba86a70d3c1aa83530f71132600295fc8987130c26484cb0f5d5cce13c858297b321b45ec81d517592ae64188ab910455cc61b0837aae5f15b430b572d83a2074c44a572b83a222329b0d40d26c23302305c3550c1553a619f94e8ad1b075cb468fbc8def00c437b572980865c9e17396629e0f3d0c78392ac9c17382c1f257258a5e0fdab91c42f00825c861e683b6ae3f0f0c8bc570bae16422ab8ec1d31dfd598eb3182b2ae3759ec7755615884e5852071c73501be038c002845d247142f627390bcae3355bc0e491ed2cc15c5e2748eeaae2b0b247e74f9d881208c47ce838aae270de42e884df09b65954153851aae2301d491b570f89220114b07570d805e13c4b85c2cb2303460415956fdadfa227ab84c5a7113d5c1e0108622ae0b45f40a5570389564f2ab80c8932dff169444d56fd8b46226ab7dc5a111355be61e1913d2559117e21583fa877712541dd40a981524afa1d0c3c500320e841f5848509460e24233845eadef19bc077555d82225572144ceef05120ce40b0520fa41e0152363c4930d8d5a6601d9699077119a631f8668adeb46b412356f3856a0acc18396f185a6568242cc8590806217ab77c3c311c13b86abe82cb2dd60ad4159929f06ae460419c8ee109b213bcb6991d3033a3b5c0e2462d82ca18b2b76c8790b4221dab75c2cb1e45458613c916106c60722b74c8c10b4622f2b73c89b0b422272b72c3c320c95b8e2248554adc30b6c30a56df9076168c41b56dd8b4620eab6dc1ed03415b662d08838adaf0e0c3e356d5803e006c0098828ada70bac0ec837aa8bb51744528015147551760118019105d369eb68945d1b4d5b462d585a91ba15b3eb678d270b563422b67c5a30b4a3432b66ccf30b4633bab65c5a51b015b264d385a5133d5b1e64b85a5191d5b16212940aad8716846b556c18b422e2ab5fcced16ca2b5c4be943f19c95af6919837aad77327cb5cc5a5194d55f616e957cad6f0b0c83b4f4b9e964622b58c1e92d614d7605c935d02f91f5603a87d4ac730f1480c46f18bfa1bc423c51478a4e451a76fc3351dbd532e274802b2c72480a755c4eb29963aaaa9cc37f2a7146061ab81a52302068ab5ac5a919a95ace1df919aad6300e41ee802b1bda11240344feb880a3faab57c26503813b9608d8f311dc95ab645796ab8b42) (q (ReplayFast.packedGroup 6 0x4dc06f518389ba49528b9c465056e0ad48be95472a893e6e18593e49ebf168c1f247138c461bac1f590211ea1114e3188e6b0d260c1c389818e87cb0fb4a028055274e4cf49d9840508a63d7ca03822507ca4cbc01d94331f7e19348b94f5f80aa4e9c99e84051f36114c00493b3267a009401d804728664edc31886931ebd0f9602a93a7267a10141f2445380aa4e9c99e840508a63e6e1f2932e88a74cf402a93a7080a4ecc99e8055274e009426c904687cb01549d383ed280a4ecc99e8025083647f481186231c7e1bac9c2845307c938fe8fe908920450fb69d984d907da4edc8c1803f280e38fc34986ab1f3538fe02a93a7267a10143678e3f286601549d383ed276e00fc9d9933d004a13649fb8387078a4cba71fc3ed276e460ca0393b31c7e445626c86930d56496488a95d4a30f0934aea43ed80aa4e9c9d9933d004a13741f69433080a38fc8b994070c7a009c311902327561bac233846d270a57bc23151738d561a4c99e879727653d7e9d981d1267a009426d8fb7031e087c15c8219049a0acc169862f035538fe9d9933d004a18c21f6d3b3267a07440d4c02502b300040be868b1bb2025ea9e818e812b10149fc925880ab5fa4a038ee32fd2501c03d93b3267a009426d84d9270e015404b932f28fe00ec8709405239a4eac20a814f000205f43238e4d238a025470e93b92cea4e140ac85ab09ce473c6dd4097a70e0154bf4940700f64ec436886db27664cf401284db012e501401a90b7004e4eac0a7862b000219f432381a9082a0e9c24283ed1cc6128c1fe8465080245cc9c243edafd238fca0341a980f61c141fd84a3080204b404681631ebd025e9c380552fd2501c03d93b10da21b6c9d9933d004a137426d83ed2d0a0efc04b93ab1ef64ee40d484150e0a450625193e51c7f0c1c75341a9804a000434581a927e2387204bd3b3267a00949d886d10db6136cbf4940700f65a141df805529de00040be86471c9a376404b83a7090a06a49dc8037029e471404a81b301420b4c71f41a982fa3934315866f0396059470e809d035202dc076810500d9025e99e93b3004a0004323862b0cfa5fa4a03807b09b6105438283fb094610040a7809687db4e1c02a97e9280e01ec9d9933d004a137426d93b72bb24eac3158001029e19f432383ed082a1c141fd84a30802025e096809701190fb699e93b3004a0154bf4940700f613749db95d9275605f472680010c8e053c26d91c5012a38749b34095849a02549fe821c80ab5fa4a03807b27664cf401284db286653c49db9183280a18ac000817d0cfa18fc7269141270a0fb499783c52c7210048d384150e4e3d5424293b9008602e4be7805502c6041407f43edafd2501c8c1940500f6136c1f69187082a093405c809ea2835fa4a0393b10da21b6c9d9933d004a450499780472f0545061e296390712100423391a722821182a78d43327665fa4a03807b267a009426d800102fa1a2c6ec94f0afd71a4c34f94f0a9df5fa4a03807b27664cf401284db000205f43458dd91c36063c10f94eeafd34eccaee933cafcf128c73157e584a218c434f95f583660b4cafa82b6a9a70894a6957e383964802a9ed0f1036150ce47084e711d14fd61288206a7634ecc99e80250c454d9e9dc92eb80860b9cbed41599b324cf41c292eb080210149d3848102b24e1c9fa85ab1b8d056699e93ab08da04840ac52eba67a4eac6cc846d276600941c2838b0d9a1b446f28e3925d64e9c240936702b305642d591cf1b8d4d9e99e93b30f2e3b8ca0352eba75636649d9933d004a0f8c9759433270d4bae9d3933d080a0e1420993b327623b8ca038245044a0e146cc848126ce1f5a771c4db00ee4bacb374797844a38f415c953c82b34e1c9d5814f27624ecca038245044a1a443cb82b91dc60562b8cc03f2e315f8601297df8c4e188c37297dd8da24272bedc4d92cc55f6603880b4aefb0bd4bbe57d78c320acabeac40904624e8490b4f1da2963c748a457a586e65e928a4c52109ce4522be9d26923c210dc922827522b2112405854c9882a5322be8c1e521955f3e20083fd07f6128c20a812d010602726fec2511bf95f3634282b2af97136ca8197c9842e186415a57c7af8e2fa42738beaaf8f13bc2758d449cb7107c12b8e5aaf8b11ec27956998c5e06ca965c22b28314a36023956f251a4b2a894c4ff2d3244a2be1c4251ef14e66203814f00364e62be0cfcf05660b741bd57bf88323de2bdec2b70bea0ad41a082f306f55eeeb8a837b058a5ee616f82b2af6f0f0c85357b583ea0dea60ac5a718295ece185951490d3005443457b18b4a307ab7bc165020e5bdc80a57af8b523572bd6c5a516995eae43185a110c95ea67eb88f2af4f169466c500ba016027abd2c2a52a195e8e4d985a3136d482e180920aaf4359ac999579f86e2080abceca312f37168451957998b4a3492bcbc01b0c55476626c91d8891b52342468c98af2b16ac2d48d28a7374e6c2778d18af272f4c2778ceaaf23101c00d92a4a5f74bec673578f844e1ee2bc6c41f0f7144c6898834caf131694bc4578b824e0832bc4c5a91a495e1e11895ccaf0b405433180ccaecb3ed40be4f8f8b4a347a3bfc5a5192d1db62d38be28ec3111c28a47478a661c147c791591e4901363b087470eda01343bf54f9a9f25d944ae54f9a9f2) (ReplayFast.packedGroup 6 0x109cb0a84db0816585426f83cd28da4002602c22b044a3012c05c3cd21693cde14f8f36a2f745ec75351bd80ea01041b2844d077145ee7628311063245ec8de58099d7e0deac03c02b006a0f6c05f8066a00711ec80150558892110c82a546d80060e628cdcafd1196041c52f4669a94619a48cd50f3844e39c2765c22b257d0e4e9ef90f3072511fe23f83cd1d960e540019038a0070f3401d90032462136481cc43d2001407681c946d203960166cd8da10b0e364ac01c40b2ea210fc1cc4b37966e053c5028a26afff0b6cad057fd85b61852ad3c2532b4d527e206852500f2109c1fd46a9861644e4354949eafbb13dcb194ff589ce13dc2cd8ff488bf01d422f57d588220f6c0158f2aac6f13b42089636aed74884ae4975b86825a72ba6c5210aaa47c41af83630afd38268518e091bad5a8e37597dcab773954add4c4380f212cca804bd983a25f52285d75b17b2142c0eb8c42a93311442d594989047006c00e8013104553d62d294f484ff007c204827ead1f16846615667a79e2992acec8db0b46235a7d1d3df1f460e4aac4c0191ec246d2219c40d07f50396072843309f614acac483fb00120ee4225968eab13039421984fb0a56111cb475311a6223432a29c5a9138d11be23792729ca30b6c728415b803e5622072c43301ca002402292370a56056c1fd53eb8b52514a992ca450b42290a959d455247716a49f54a6b85b652320adc4fb088a12541da40e5a06614acb0a80e502b60fce241914c82b710cc27d838107e65664b5180e526a6056c91d84fb07720efc95985a914d5402600f9009070d4ace992979925664fae2d28a82a56711b42d28ba52566337a992ccc31a1629b45c693251b4929ae535937d8036007c51d4a6b94d616846844a6b870e1b3432585a1198229ac9be8b8aa64b11dc959c22b27d5056e27d838107e6566421983b92d4603949a9852b2e9e11340ad844b07aa15f42e7824d2476102499292b2ab0f16944565325881216a464c8a4525a3567488252b3914a34245b38d0b1302340c51d814f0b9a02e43ac523ba47649f69ed8d98a47716942d48dc4947f28fc91d8d0508de346291dc46d26490fceac3843309f60ee495996a30a5613ccb3383f308964b442be923b067a3f3a87ccc8f197a2f145ab93ed145109fe87c910481cb10cc27d852b2e9e0e04072827f234e0fec1fb80090772112c1e683d30afa1dac30785e309ca49f428f82cb09e55b6e00e801310d949f6a37927cad1716a464752e38b4226ca921c5a5239716a466f461f8b4a24f2285c1d117b10e4e0ea850a84ff10cc072827f0c3e4b8c9a997ff23960e4c85d51cb8866490a30fc43309f6187a886d6db06f53bc60e895b488fb5d34bb5894484ff10cc27d8ef081cb5ffc21984fb2ffa0dbc1bb837508fa039407383430672443413f861f023a3bc601d91ca8c3f1114b45427f89f610cc295974f07f600241dc8ef108960f542be873504fe187c88d447d886613ec1c983b924865d441e6847c872710cc2958392affb5ffc219852b2ffa600c1c9c009246e0e4c23e58038a565854bff97fd0866490cba8847cb003005ca6957ff800a000c95957fd88664d4c0af80e6a1ab43543514fa585ce3e92b9ac25127bd37761298ddd1c55542e1af835706e60dbca858214ab2b07640ed837aa6330b7498c51f9879e5cda86ec225080a1e9caea4fe58806150a3fac38b1e061b3415c95948f4f007435586a30c9a1b3c345808f224201440c6449f9c7a3c0c34984670dd23f94231410f893e0604027810e82ff05fc26690dc8c3f06d4159461d8c3e186c30e87f48ee711fc76540b385ea47e414c835f2e6a07ec143807301651d563b98755010a1e9a3b9c08101121dca30ac16504a21852bfdc4db20e55fe626d831d056e0ad41b190729e3759d424894e71e3658d2bfbcf8f1a0d5fd62d085a91a11305660a8c12acc316846d3427195c21684571426184c209c483b966129995fce18897f2aacf136c26c9566afe70cf410b5741805208ccba057f1a91a40849f257b59d8a5ed2bf7d6d303395f2626d83112f9150ce0108fb28d4f089c35350cd84be3fce188837a89bb089c7f98190842300e4bed82dd25d6136426e90cd28660844bf6c2cb023508467ed821105693b860168ee0afd3136401d83d50772110c03680691dba009c08d57cf83ae3b62bc1c2b52df30adc74282f306de0b428b9c4b522e55a162ff920cabdf0d347c9cf931fbd551e012818f1c36142c15c821f0b0a0ad419d851ea9df1b6436794ef074946660eb83c723323f7a2d8c5b10a19451e1888073228e0dea061c00909923fb406181faaa8b01ec91c553d89b640e2a78c485232953be24290871f0904ce0e58df68147044401b8ecf00d60a9405181fb06e20bec09980de89bb13740148f6ea86707749f854079cf606aaa02c2d329354ff636d96f8a7f3074c16d8efea7e300240029200a7730adc2fa85f30a5240ea9dbc60527670d047e753b1800a0c9478c84b729d205229d5c1e12d5d4e1e8bf83191e494cbe26d84d906f6099c0e283692acd45ce26d8325265e01c48b953858592497a9b3c04120f94cf615b82b50292551caa1532fac820c9425a85f51f9605227b5c4251ed64ffa991c079246d495624284a31c1947362d283e4a38b074499141378012001426e82cb056a))) (q (ReplayFast.packedGroup 6 0x2e4c7518b9b276e3eb4c3e8b609f5b074c113801d2cbe101cbac862917420fa418385291f59621600b9883a9aa0b4cae84ffb805600ec1e88ffb077161ee6f4984907be3a8c2d08b9103a661ecc3ed5c9003a1a9ac3dd64716be0074a02d4052ba15b0616d94d49bd361241ef96c11bd261e6c3d8b8c9bd313a41be96331dd639fca738b9b13ea2e845b08253044e5044351868b1bd22e92b60c3df309216a4b6084e906fa58cc7758e7f29ce16844f99647173e2d7c010987184a661c4ae858759c6638aa751c37d09da3a8ac38c2d305b143662d38b70a13b10149fb43df87be4274c2d4f3b84a6106486c85df0bc2159c79d83eaa1b31064129965121b2083ac2dcba929b7168c5d25401843e452628c940122914af62019602a51f087c10b509d87be382a78dc21f1c79382e2d085a7174d381e15b8de5060e083a1efc3df0ef909ce13994e68efb61dc5b746a785a6381a2a6c2b92e390f7e1ef86a705a6153459e8b4f172600943be8b611c0f57c4b8e477d969e0b4c012877c8a9b1a9c1ef8e0684e70c8c2988f1b04e63a14ab6835f0a9a085a703d84930fe0b4c01285a1172218bc8724b69844e100c012928e84e70c8c34e8e8504e64af21efd4b907bd2d26a6d92d287bf17545c083df0ff61ff459e8b6f171a58cc5cd8ba516922d845d28b9b0806009419192ab276e499415c84a31c0e16cc96b4b49804a0a3436786e921390f7ec3b987f2d822e043538b4930922da484c802505a62e049db832325a64aac549926500e60ae425183df12735a8c71c885f846238f21efc02517022ddc49c841b080a5dfc77f8e0b10be072c24283dea1330094c39987508065d6411390989eaf06cc3c8869b0b8a3d5a5a4cb8130920dfc75480250b422d245c5840325322a4cc399647251f5d6484cd0990fe941c6020985a9de30ae47784b4986fe3aa4c3a4a93a9ce0c8cbfc8e848d4f2e043538b3d169e2dbc5a4987b167a2e34b198b9b080657241598a9316c11a9e353987f0b5261dcc38907130911b2e0e986cb251d41c615982b930f22dcc5c29071171561e62d08b7b17220f0cb4494ef0d2541c60e983c320e161c6c3b984916d20094ae498730b42591cae8c2b321df0adc15c95d096d358ccb6046a7a97261c43538b3d169e2dbc5a4cb9303a600941598b41857237da353d8710d4e2da45988b4316ce0acc34e82b9151a00749fc46a7b0e22e04c3c98490d4e2d245a384032b920acc5a08a938572089c24f46a7804a57248778a93170a2e1c0e98e6f0d4d2a4e15982b70d3a0ae41838e35044e2e3c9fc8a92a1df43bcc3e588189e6539ac3cd87930ff16845a65879b092009429185a130f161f65ac8b5727f21a74545587986fe2e445c584e52cea2a5c87793f8b0e361c4c3c987b8b4a2e92c3cc5a930e149de2029276b0e32e04c388b3d16de2e3401297dd2fbe2e6ac38cb8130e261de2d08b6cb0e361dcc389875080661242d0822717160acc15c849eb0ef5724c3958758b422e62c39c5a116bd61c61bf8ea8b0d70ae4bbf50ada15a03f2b4bd697216949d681a9274ae1b5c34845586580563fbc3b9569b89166192943c3d130d53a96165969b1d490986130821ca28f4a1c18c9146b0df109412d9624a0af00a40f99057089e58c2c36cecf30da3fbac35cecf1fde61acc36c2a505ea07eac35d0e1004e61a6051955c8bd317a425e55a3a9a23a7ca9881f31bda0f74224806c87bf0f7cad1570b805a5c2a339c67329455a4e1c180371ef60444b4983df0991568e7f792c0a45f0f147c25071a0e248bcada51a383ba00e48d18ab9038146aead18ab92355619e2338f0ab0cb005408390ceb0c7125ca99d7bb022254cac30c0732ead593e083964eb0bf0a9c1bd585da0d60deaa6cd4d91ee93d8694b8f6127bd616e21783b8970710bc1db4b81970216845c1585985660ad41ab82eb05ea0bdc7f64f639bae10647b15857803e5e02c2ac03b085a0f5483a510987864422affc4151f4548c6015837d07b657fc918585384a24412c28c3c71e4d613e59f8b3b8b462ceac26c6db1caa1b4c31081d51eea1704286584b844a007471a5849967a168459d4f6fa75607940158f6f06f60bf49f8584798662d243d98c7ca5274a4c03341e386f6078c175584587865d7293dd27b308a35c420d8d46b08b109420f8d2cb087157c73c5841885e125ac1fc107144137761128ddc9ca7394c0d8583d96a2169c5a7583bacca3372c1cd56301fd60de6fa937eaf170244bc583e89eb7101c1158f5b003a1a4c314864d0dd260d6048812707d160cebed84e4a99b08e4a665831844a39c2b5bcbc5153a37845e04ed19da25adab90c04509225c827ded4111c663ef21a3c34702bd60be44188d103a621cac16c35f0afd60ae295842907ed60a6220844b2c0d0d162768344b04f0cf4168837904950d162928344b04b00bc23d83cd072d608ec11825b04ae30bac11c95f04a625b24b0c55d12c14abe001800507f6137c1dc496192c2096c9574ec1a3d610d426f8ec123796086295842907f53bd677a91eab03f16844d3581d902622041288890b03723340838a609f2f00f47cb511180564442c0ccec902ed0e4e2c383929deb137c77a5817936226dc30389b4b02b26bc2c389acb0270cf4123581184de070ac07d17f0432464c1b9824ab01b117400294faa8db) (q (ReplayFast.packedGroup 6 0x12bc8a34f3189b23bac26f92ab24425fcc1a0857524192d1627e84fb1689156e84c9849095e62ac26c8b810ab6451cbe58feb0efa43ac77584fd315e60dcbd59879151a007411295d105ce3cc4c03587988325e3cc3c89f530ff008438958798b425f545cc58378832089496a57c99ff20d327f5c01d306d156e84c9849095e62ac5c0914707865f2c2ad90eb09fa62bc20c8fea8ab70f0c0e98225080a156ab49c64102f9559e0128225080a1fd2aafc5c9074d4266c4098ab09fe42648755147972616845c85099b15612bcc2484fb21321684be58ba1200a2e4a84cd8ab095e612427d97cb17222e7c802c2251c0d12be25798a490c3122494444af895e62a23c8c25b1e990986039914704c20ad2257c4af315613dc27a84f909be13645c08791168a37745a58861169d1e46c5584af09ea137c26c87911bba13dc5be8b8109ea2e845b78f63883227dc23397788f2362ac25784f509be13643c88ddd9dd62d1a3c8cb81315613d427b84af3092620426f88610f222daa430c5a1083227dc233977916d91e4619197572b924aac03982d3057247cc49d977f2ed621843c88485091e58ec54a479188361e44aaf824d251e38f25a3d76b255512be5a38b81315612bc26c8eeb09ea13dcc2498811bba2e844fa8f5780424ad26eec4f930fe13d427b984931025f2c84c8253166637725bfc5a716fd12be2578b47b15613d45a38ba10b522e225a3c4f9168e2e04c3c8f63083216a45ab825316663d5a7b1c4f716fa16a45b94b338b92171c7b14a8d927e168449e44afb15613dc27a84f9170212bc599900516862dbc5b58b53151a0b6c6ee4b3396622cf45998b3915121014c4f44af970262ac257877d200b13d427c9567315e1064be58405044a5de424f90050b6e2d324fbc4612f92118a257d8ab095e13dc27a8b8116622ccc59c84051c121214b4992c0895f2e04c5584f909ea13dc25789f72ace5eac3be98ad083262be84c8ba0b15b0f147fb49f7804a27daab3c4f7310112be5988b2d165e2ccc59c885304a610641e284af264d46468c89566b1570c7cc54ce0b30b5629e2d18ba8a867123c8fe42ff8ba240d417f82b287bf12248fe431fa8660f7c18f8fad16b66296a5c9450b14711ec23086fd2f9312142518e0ea86750ccc2d94331c1540fe242903ea86752e418f83df2f9250ca71dc2251c7550cea199450b14300847a954339d465ca4c24943316c22e6c5d2822726723ee44fa5647890a3e4aa19c5a116be591c7dc943313e53ee623d902e9f273e4c7dc589b974a27d41139338b1032df42d08b7aaf930f7c18f8ea32e526124a2897c92f9661dcc4085a117362e4c9a78864b1032e645c8934f10c561de02396630056400c1e88f3122d6110c033587393ea16844f957cbb0e62d82be4c0472f5b3ffc2208302aa8f00745985415895239b2807c03f04ca403a18fd4b9063d4ad620c8712a3db408473651e7883245d66eb85b1a0420faa18fd451063e16c4c2d4f07808e14b4979826f23ce1e4c2bd405ba2ea09b40399247054a016c0074a9785c60b74023826f256a5f2499745b19c160c7e1ef831f167a2dbc5c085b117362da45ad8b608b632dbc5c0821316c22e940128405044a127c2db87f4869b075c349870b0b620d32545c2dd2c7e3adcb8a91ed06f50c7e18f8a9731022a5c18f8a8a972f123c7834a8b97020e0c1ef9729282a61242798e7f30ee5eb40128b97151610645b49893171d5056c2498770b4261cc3fe8b98a3db011c21782650182454a54bc3df152e084e291975706464aacae48eb7001247b410981c525fb186410b421384be084c88ac5ff06f52a5ec3b831f07be2e0488a8a96a5030f0c9404a97ae52612401285a117222dec54b83c3091e3c2ca7798931e0e119c349870b0832106c2008463173e24f497e9546a22b0c7c1ef8b810706148c2729849008e61cc202822527ee1684349911517223ee443150998b422e7a3fec04728290c7e18f87fd30b527de00b88568ffb0c7c70547fb90c23f5c4f844719fae27da18fd45131361754c2483df170258cc84c87fb0ffa2dbc5cd8ba516fa11c4012840316c20c7c71f893ea1336124c3b963307be2e0484c8b5ba9ce14c49db97572b923adcc4c8f3f00125f2a545cb5b1516100cc4fc48f1c11626ec2483df17025144b19989b16de5f845cd589bb0ee58cc023989b313b539c29893b72eae572475b98991e7e5f2e10997cb2569626ec4d9633008e40cc5cbcb9716d22d72c4dd8770aba58cc84c98998a624edc955969d2b914266b199098b12f0f4c8385895804218c2c49c3c31fef0e8c78486d708ce1b947fb8462b1230074318588faa220b42c46c2312265622e5ca85a317216226ade83eab10f089c703586b85a661aa8b6c41922d961f68108708b0cb0f74c32587b9536168c54b58699e720ca26ffc3071bfd4e9631193a4af5b2ddc5b48b5497472e8c2d18b9eac932dfc2d18b7aa2b72d8c2d18b5e9c0f094c71586a51bb24402267c2d32b9112be72386d705a6381a238c403051a1b3c374964922b60fa42388475099e12ba79fd3b71e7d5d665a495c8968f5eb45a343df87be43aec3f8b4e87bf0f7c875985aa43761b4c3450ed880237b2875c3df1c153c5e25e86fc8607486c1818f169f5b0df427690ea9bd30df487643df87be2e04c248de930f6) (ReplayFast.packedGroup 6 0x406423583bf00d262e466c58cb8db614bc2d2840d07f6372c20a92f0a7bf009431886ab319216a49ef8978b19300940be8e4d0c461b6c9ac84252952096c1d392f101420b4c2428163056647dc15c939115a56316227851c81c7473c0715631804e58c2c59c2311bdd4ac664c8a6b1585038e00e80e287e3169440e40e3b192038c1f898b32c4e18c4355869f318a03942d298cb13964ac44de58cba4c60156128941122020152c64c0e307e262cc31898c50d56589c07285a531924f7c4e558c9870214bc28186ab04a2504402a84e4b18f223464a831712d1631692180e2b187009c03458c18b5223bac59c3f109ee038cc5981d3248662fe00e86310d264962c5dc5a519bd62e605b8225011d1cbe26c844f0aaa1cbcaaa58b38b4a16a46dc589f83a606a2c3cc5a5137956461139590b063294cc17c5a114a943ce0e990f2b00310048f057af99d6089c645934312f9596627a8d58a9db53b43d34f7f85723dfc1b6540d824e02429efc2251c554ebe01596588fa7103c6f647a799421bee0e981588d2b13d42d48d5887e3038c1d5c5a52f5d038e1f880e30d2a13ec27b83ab00ea01ec37d90f90fa61e9a37dccbb0f1e26b21d5c4fb0a5e00748e783ab0df647ac9d790f88df7074c1c084010df6368465f90f924b2089402084350d1a1a4c6ec864d1bf637bc0478b0714d202dc7bd80af11aa09349ef46fba00a10040e986fb081a32f29d7d42d0f4d3fbe92c8a288f4f61e44b743ab803a13dc27d81a70702363c6c98cbb044a38ac12986a50d5639346ec9007160601143d3840123d60fec4d68415075660c404f80b91fce072cc178fef14c91e9e355864d1bde29947bd8f9111a21e9c681521f9b2616846c850f9b17232fa794c9af0df7007411886fa9a8f0094a1647b1806a3ca234ad8b101c712c41f8852f08ca038c27d83b107ee0aec20693b681c7038c1f8412592fa24049f6899481c7038c258846508c6119c242852f24725514b8884d9034e0494652896b194e5b5c85c801d195232842418c8b14d65f3c5628f9d111d049607184b108c6119c29795452e221ec46a3982b080242e4092899312fa1a549bf50b9896214bc91c800509b2600a6a3d89f1a8d0496128852f09625c4407187b108c604848f99545034e1404c158483081a5c5490f815f0aea04927cec00524361114c1547d1896246ca3d8c46308ce1194242966d09ea35644cb8d57003a49cc535980114a22bb4a9988ba81c712c42328463090a14bc91c80092cda5c4409091f32a8a13642ae87b10fa2185c2fb90b912c2120c4f0896b003a32a45358ac52a660bb415680e293c3377c15c975e92c312c42979239000a600a092c24502491f460d3855d0a011ec629784b1034e1574232966d1bc20ec474283f705760c54206860487e314bc1c083f109c91a1e23b927287e327843d8850331760fc4a1b84e919ce34fcc598f9d2ebd0c5e0e88ff9062d0fc6b1398bf0242473c27384e90a0615740d38961191e4ebc141896f1982091420482310fa20fc434390e117b2224a343d40d21f10fc600483f10772480c1df8687112562fe27384e92ebe0ae4b7989b3135e26047cec5b70b6a3e72c5dc7b113c21574b199891896261d6297901c8f6327843d898751a724014c595875ac4e61d4c4891cf12dd624612d98bb2202624434f58bba39e32eac3ad62730ea26b4c3cd5591c0d61d6baf82b92de5399e00b81d11ccd5d7e00e822530ea06423d8c55d0f62152e93184b10a5e0aec9db854b084e5d423d8d4f72e221ec44b58ca10fa70074a1647b18f1e40144c9478f803a53b2092cc310f1e1f4c09287b093c32784c3c98b101ca62ec07296271362498c27484e71a0e5d7c6cb58bd844e4d0abafc2272ebd61e629789e1096258cc9318ff130f2039480e5879a29a119ca7b9711186261e44b5897d132a62d600e84090fe961e6a7b914d08ce140cc3c943b191600749ba5879a9ee30c400e934293c32784c3c80e52c4e62d4c5c98bba39e32fac5cd6e1136162d6b1380e503a61a748ca94f7090a62d44e6892312ea0b6c00e98b7844a526ac5ad6e119b62b3c00e8a6ab0f32784c3c98b0b167473c64f58b19a8262962d08d3eb0f3074cb8894f730f2266cc188ca8b0f31684c3c8998b13f265cb708ca4b0f35b84c1bc5a1194d0e461c8982aadc30074aa3c2252b2127864f08d471a7212c4931926913264534a7b8ca104a2551c29b91052f8a1aac7f38a4caa8f3514206982a93c3069c07296271b1e26ec34e8b11232a0594a7b8485199236d44f096e0a38701cc13a91c2a973007473654ab84b6545a84cc4191ea211647364b45a972156ca28492d803a08947d846f9807658241e8802b1dca4a4c37c8ec52955156e2ad985b0ab6382a257c4af3116156e25798ab1702156cc248feb0d4e24b45a284fd1e622d0a5a2cb81315612bc2ad98491fd61a9c4968b449bbb0d041684b45ab924aac179832309be136481e8341168a3adc0df837b042e08d4c4c4b459bba2d0a496c025213213f45a28323248a61144965099a132140426f83232b924aac75b81bf0572185c10b85f7043e128c71e8693228f1ba4a7e509989fe43aa353d8ab0ab63facc2495c921323cc435380252a8d426695582b92b920b4cc2481d309be136484c8ddd2a8e3bfa84cc2b905a6074c0128efe9fd7))))) (q (q (q (ReplayFast.packedGroup 6 0x102c8f04dff844a5c44297926f0eca37fc7f386930d564de47158d9e8ecb007403a83810eca1ec431886930d56081c1f890b11b2d37fe4f08a689bab5c44a30418b80aa01d400e85a90c621aac34980e31baa08949bf8e2b031658146ff8a730eca36bc85888e29bff089400e86270c9618c434993791bde10048f08db2831714bc03a801d0b52189c32586310d3e1a4c1c0926f1bfe23bc0e881b121e2062a6ffcded0f6210046f78a7e9bab0074318869300ea3754b02972d242e37fc3b286fb198d37fe00e86310d263754b02972d1bfe43ec37d8cca9bff00746ea86fb1455375603a801d0b52189c32586310d3e1a4c6ea889d03a242c40d88cd505a61d940ff8a3309460adc1838e629bab007403a8381005637b41ee87b12b62100451998b319a9081e355869f04a637fc6ea4187878a3edcb43869281c701540718187040d11be112801d0c62189c34986ab0c964dfc7158a651b1e60046f74207ae220074103846f114a534c647446f840e5c4400e846f2bb6224a237c01d02fa18cc0e883c52266535cb1c4207870201d43d8801d0c621aac3499711125a28a49b092731981061e02a8187003a18c410385a531a1081e00e86310d561a4c0d485a503a224b444d4187803a188c3688631040e061c23798d18d561a4c4968c96830f053c00e862b0cc6189c32581a908da072c7c28e2501960efc0c394f1820a022c05b806c840f007431886ab0d2601d41c085a50f6224b45184055a39e081c02a94f130a7089400e8fb2a9e325c49b9c01d0df5170e25886fc80ab1e3c02a820701c6614c2e150b989da12c4bfc953d229a0e4430b454d85a615322e1c01d0c621a4c2e184ed0df6331c65d8ccb09621bf49b98a2a8b870074318869f0d26007485c8005005648dc449972d1976330c1e385c2a173498c00e94f131a242e465d8cbd03a6485ac68c9612b6232ec1df81d30b85614e00e86310d3e16a4a78c01d199a074ca7890e480ab081c02a801d0df63242a78d0f11bed0ac67678f7a840f0154297820729e2614c15898c909d249bc4b0881518de26c2c64c9890b42262a158c0e300aa081ca789853056237b4207847d1bda1004297926f09d2007431886270d56192c7158def13623bac48542b1930245348ca852f096259b41cf82b0b0a725a44b784e91dd6453447e897708ce49caa78c78f30a6081c02a80e30a5e0e04c6484e924de0074a788961197d53c621283171ea253c444958c9911a631c0e88ff924d61a4c90b8c92b0a71e3c103805501c6614c2058decb0a70e7c2978c8f09621194231966d0563618c241420780aa14bc15882072fd7005cb15c1d10c621a7caacc1b105a60acc3e9c2b92b59081e00e8631040e1aac4078811044a49bc715881a840f18c434f86ab040e5bfa158c05501c60074158962b0c621aac29782251c5616a44c5926f13990ac600e86310d3e1aac3e9820784a20db4169822527220ac410347d38a5e1f4c937877e8fa718c435585a919321f4cc294055a39e01527bfc0250acb0f14b4397ea80ab159402a8f7ea9272344b7088929eff00940d4863103a60744b96869f1efe205a02ac56501c6015401285cb0c4618c40be86db0d3e18cca49896f2ab244cc40a549380ae3dfc4494057804a074499383c500ad0fc644988d52926234a02ac565035207441f88381004a06a40e886310d3e1aacc6887c724d6015423598c880ab015444d58d1804a18c4355869f03520744c6582d3056e0c1c2d2889b1baa23b2c65d4a906da2262c64c5a9204610244755347a68e408a9efc48f14d515968e78564a0cb4f7c6f9456581c641942b298c93196633e01285cab197009431886930d3e3dfc9bf89acb193159483298c8aaf312142339578b193009407185cb004a330c65d81d30786170e311817d0e1a170a2b2d5dd0ac962e634986ab125956e6c5c82b2aabf0094bf2504d8d561a7cadc4565a0ca0094071856512de172e258846308ce11942428f512046105420097508acb140c8328025070215949318ea90b964134aaf937519a9557e28185a10b954136012800108ce11dc8a68a29197a009cbc3823108124f7a2e5ccc10e5e0f922b2c02501c618c435586230db6419427a8565209a172cc29504d997e3344397c4b1209a51ea2e5c4252abe52a22b2c4f520ca009407185cb1986159465f45cb89ea009431186d10a5e12c491c84632cda001400484670c2e1cbc2f78ec503ea44522b2c17d1c9a18c434f86230e421b6c87184252952096c0e583a70746027c2e583bf016e15940368585060a1472c29c17d1c9a188c36d985326b21094a54825b074e0b4c050848502c647dc58e949315a5419601286310d561a4c0d481d320ca6324c6558cda9520db466458c9804a18c434f81a903a64194c64472f804a408c7c28401077e1cbc03458cb925a25c2c64c5a519963dfe7bf9390b1730ae49c853df85721eba832d3df20ca009431886ab317211f46f982b9056a0c1c2d2820d12ed62e601286310d561a7c1c098b909ea632473f58c5b18a01a2c64c5a500aa472ac5cc6310d5616a4c29ccdb30a637029efd06501c60094c64847d1be60ae46ef962aa0cb038c0d481cb004a188c29783811d5249ac9ef98cb004a188c36886db000a0024c5c84010e5e01a41df9065223a372ac5cc009000a0094313864b2046) (q (ReplayFast.packedGroup 6 0x2427b82b91f7656b46fb85d111a6072cc62446980fa32f487090b11125116e20292a488af101409092a50a46101402a971505820f2c4d681d3283e2054870807d06462d0415a43cb8c62188c34986eb2d3e1e3c1e581d32d1243c486b43cb9b1e32ec19195c9056a0bcc15c94dd068f4a3c6f94263830e059c02a8263133e0f2c6b283470582358a1e5c0010c8e18c4349823121621024bc09217011e230c1df81cb016e00ecc61434783a65b8486b8331899e32b2160c37f2c01098e02a989f030e059c160947b0b4a098a160d89f0002191c3188693018a11a42358263046242c4bc09383242e37cc0a881cf05820f2c36e86b284c735ec29b8523274e54e46b9422d80aa4fba0c3c167030e08b431186eb29fa10148119019093a188c37580010c8e18c438a86930baa128c252826304623f949c1853f1be60cc42dd817e84c710141bf8263282637bc11292852d3e28fc29193612cda367c19181a92f79098e4828a672d3e29a49358a6503a63fbc26790d6845b015452c86871ad1061e11686230dd653f402a989f00021b240b3837f030e240c4d0846d27da13dc7b98ea9189d061e02a80010cbe18c435593f3030d08b625580550002197c31886ab08ae08b44819273134d08b62558055030f169452f8e2505720ad41838323196a08949fa4167830e059a0d4c523064608d41318216830f015431186eb030e06a4a7e8d2a8353188c37594fd2659061e02a86230dd618c435586930242128c0c389911a561014b4f90231a7a119c0d4892d193d06a6294966d034e0c8cae482b50bea0bcc96982b9068e0bac00295ad1e6622d20c3c4ab2659059e02a818702ce116c255846d24e634ca0b3ca490956292a086c62b0cfa000432f84a320f6053c731812d060e059c15a82b92b5a37cc6fb8e25019208b40e78473021a19d4186415b880a056a0c3c18708b616940d4907b1331116e69594131a7d06a631586ed00021b2432f846d1f0a116c24d81a9039e074c0e883cb0dbe19dc08698e6830f4cc452540a7ab92327202ac0a72e22061c02a80a7246e01e4c244187830e12dc2e58949014e170c258805508ca121420597513056105449a98dc9293029c2e584b709622d6423245cb896e061c05384b100aa069c2e598e326f6119491b84851292007cb6d935317ba3e7454f97fd17c1252605384b10b964dec23284b7073e14bc4a496db2cda618a4a4c01f0b9701542e5893797be16845f045cb814e172c25b4935a02e081a25bc4b728da029c25b85c300aa061c4a498d513fd12de02a84b7014e24ce258846501ca152e2a583b12ea21034c4844b797a601540c3820529ad061e02a80a7096214bc4998187096e170c49a954531a524d605380551266061c25b85c3096248dc03d8463128a27ec233840b2f2e60ac3319800896f12c429784b72a8a2efa25bc4b129ee11942318bc7090a119cb09418780aa029c0c384b728da53dc9b844b7814e12c402a84b729ee11944a296b7090a29ac5e7493380aa029c4988187246e001449984e9300524ce053805529ee4dc42e58bbe92630394bee9890830f473c5e040a7830e015425b98db014e2cd247cc01f25cd061e02a84b731b603dc59a405591f2029c47c971100aa12dc0c38b67239e2d5c297801d044a27845c4926f31062e120c3c055096e23e48e78b57070201d42978225004a24c45b9818710b61ec44f7893717124784200958f171524c6112974f28fe2e247038b8491f303dc47c492f84624e8485848f99266015425b892f126a12c43c789310b86102c47c893d30560af4c7549358f1e24d2497c93300aa007449784b731ae12c48e7846516a62d66242840b1eca5d42497c055096e635c00e892e926703dc02a84b716b224cc01297d2926f0894012987092674bfcaaf893301ca08942a5893b1c0e13dc49b57ff860e5ffa97fc02516e6039411292ff17112d665ac8055096e633cc6b4b59804a015425b98d7125f473c258932916aa24bc2ae825b08ca152c27b83b116b25d44732840d2c895f4e2e597d2b1af473c5ab57d3aabe24d2b9dc40d2ea14ec605380f6a6a74a2473d8f6a86a34d0c21282270307094c9a186530c4637f40be942d2952088c1a88721039e39349268183013d2d965b280e516d54ca65aa80e516b912de99480a7096d4ca607b84b7b1ae12dc994461fafa600f4b9d44b78c3e63a4053c4b726a601d41c093b1064a029c774586b9e3261ac77b58e9b0a663a28efd1df0da5187e30f80f780f212dc07b461fb1ae63a43c7861e81ef03dcc7758f185b652a2c77cef7064a3f0c0a558ed844a4f9ac74d8d731d1194e128865281ef01e425b838127623bdc192800f01ee052ac75d75f127563a62d291cf16bd5cee21b973b23c1639e0a7846d019563962f5857ab1c7007c4a358e1803e2f82c6fcbc101ca2f2ac6ec01b140d5a1e1e29686abeb094cafa547f89ee51fac6dc05531ae6366c688c08b1af0154a4558d59fce4132c69c01b13f563462d08c0ab167255c2d08954b0032f2c4fd94a921e23892a6bc9491782522482654d3880258e2981d7f51a153fb61288207084a1954873417986e205e26ffc0252605375618e82b68ecb2b7c99f891688df22bc0e890fb1a49062e10388ee80ab473c02a40e3877e3fb202ac0e300aa062cb888dd51bfe11bc6ea97110eca) (ReplayFast.packedGroup 6 0x1244b1d4183a9da029e0818055014e5c5c27496d70306116e2988b46830713a4b6b8ded0802532c01581830c46189c3758de52c6e57dc22d4183870624d2053c10300aa069c053818316b22644627c0c51292189c32595c905a652a46278df119d5313e28197df1a9e504c1f296d696b3188c053818725325f7490192a7082a12140b38b592d464ac25acccd514d62b32532d7fb0569061e31186271bca2d64318818714c92d66b51933f191529968268ca2830f188c39086310706139c0c3904d04b6107c2b394a90b8e32a20c1c103034e060c4c881830206292c23e95c925560ae41918531034e3a141af83469497292c4a48a4e949708c4af94949a55614c41c1926b2ed5060e02a8103014e04840c1929924064a9c20a84851012059c4a441299cd604a4736494993b629ac5194183814e0e0c09081831476252464596bf24d65eba51dc38300fa3dea4a4c47d2fca140c1c18ac50c625f7ca1d81871952107c744447d806e25220c1c383146e28945b48a4f24d6294420f8182814f11f405381a713234a64bee84f71525029e281838325560ae431897872872029a4a4c1111e7254ca23ec3830c4e379449a92992fba480c9538415090a252499f847c92932b1c5358cb6926b140c64e82510c4e18c46f280a7282250e2404c07d21c11306a0b88d68847009468580252fe9040e00e81028313106c128818885ab01f47a7413184a200844048aff1aea059430a82d503a6440416996250d3e0adc21186d90caa19c433f8307074a026c077812b02621304087492f8b4232d20c4d0db07d606243718dd92b15241630285f08f4f0df4376c03b22491b7e2d288f28dbb33fc35fc5a119f91ae62d485a51b951ace2d486958b4a361a2a6cd2f118e532c67c41038a9a040c2524653a4363dea0b3c2511cda194c0948e6a8207059c02a854d288e040c20d862302fa18c437d86eb1bb241346c98cbb27be14c419195c916060ad416982f305ca52a40d9871d1b1e09346c681a92fe60dea081c16700aa153408194468b9714a49374519a29610fc17f86b88207188c0be86310dd61c846ec85cb209a47f420d8cc30d2a040c294926f197a4af4647410389ce5d741df91fd090a376420d812127be1a5427a859124d61464852800b0396093412881b124da2b2416991d702051a568268cbf04b6450ca544677839650022a6c54d093919d64d1912d12d90e5627683948a9b01540b386310d3e15342e5c5310646572415a85bb85a60ae40d9824d068d1536318904d0c461baca4a841b296912de31a8fba88fb509457c445b9a9e4cfc652445789f637a2198ce9d1ae1098e2739538845b5f94b5c41878f8e4134652416780aa059c131822d030e26444cf89af080e623440a803b07a2532c4d681d31e52485c4d8869320ea1ba420a871c830f08b4131816700aa115c22d818706fa04841188331080e24bcaf9807d292600ec72243319ac65b8419894d4830f3634b7081871979116e1be84e9299613dc3e38ead08b611f4203892f1126278446a447d9ace2784656445b91a6365c6378cbc88af34ec11884571a725b84a6a84cf193d115e02a8d2b04620df427484070f8e34f420f92670e3a327c37195c91bb20b4c714422d84c6059c02a845708b611f411694530462101c95b86e10c8e1a2c047818d016e072c35f92ee88fb13dca6584e906fa01543e3975908fa18c434f84b727ae3ecc4b644b79032270c8e2897288b7263c9eb899488af098c0b3805508ae12dc22d86310d561a4c2a6878f27ae16ec74e86fb239916ee66881871b5515362a68231242e4cfc6f981d32be232ba2a6cd6f03a65b8486b84cf196112de27b94cb09d2188c37586311d3a5d6425b9767268633449eb8cb2896f570c18b904d1121115e131816700aa115ca7683232b920ad416982b92f0e5c746a2445b8c461bac31895c308b5115e31186eb0c620df427480a70f8e570c9eb8d4e84c7115c13184a5a5c626d2131c45702ce62c427682c11d3a12dc16084a504c512de6c7818721f112964f085a11986061c6c9445788ae12762d485a513a1115e0b3805508ae015431186eb094a570c3c786310d3e13b41608e9d0b4a36cc24e8cd8894b13b4318869f05823a7422d8d7103a65b840d884cf1965116ea1694a9209a0b4cae48cae88af0df4276845708b61e3c318869f0a461e9c19195c9056a0b4c15c81b32b9a0934947449da0d2572222dc6230dd6570c29186951fe1115e31880a71a5a074cb708df72be23272053c7c71a6252a482682d3014d059e02a816708ae116c6738cf513023414203892f114a08c431880010d26191c90b8df1011e072c0e98a3b016e58c4681445b88b625fc9eb898488b7116c9eb93c688b718c43558cf904624cfc6f995f11919115e0b3845719ce26041608d032dc2061c647445782ce4bd40b3805508b6115a24dd1ff1929116e3c782c10b4a116a239d4dd042d11ae2d08c9888b734440c38c9688af188c3758ce50f1e570c6458ced0646572415a82d325a60ae4006971d24d633a21e5c2d305723bfa131cd912dc233040c3c3232b92153415a4167830e059c02a826308ae116c1e54469a0ca00021e5c121079626bc1189133102a438403e83232bd60ad21e5d715080a0484318878f0c46406434983bf08d214c419195c925a60f2c15a82f3000a))) (q (ReplayFast.packedGroup 6 0x168449241258796015c0818383034e237c3b285312556572417982d106de0ddcbf98341241a0a1c2bb926b24064b3c09248df96d222dcbee88c7938e16844e248b7933216844cd476592d600ecbee84f725da25ca1e5c05700aa263c02a8057020600ec09091f30eca16ecbab92ab2b92001417983cb1093046cbf147658eca1bec4d047d389224b023b2d7dd0ce91b762d088ae80af007402b44cf89da3baa1e5d2ab079657221a8c0452cea1244775846101fe119c9288ddf2556323494b8cae830f34c494c8afa821b22cc94c884481df1b746bc40a791d65f7c457405782fa376431986230db603bc053810300aa061c1a8810d08361c240b384852b96133c02b94ff0fa632421a8c17d1bb20d440e8955886a33fbc3138de507060d440c1889086a30d4499f81ab919249ac4634187820603bc05380550eca07440c3817d1bb204848f986fb0fa653b470395ad05720acc15a82d3060e06acbf8825115951d9602a8103014e03bc0c3810d1632237c09081a70df622dc27d869d10921d94ae4827315251d960be8dd9112a53044714187ae2e292c0e8893502fa37643e981872fba4a643b28251280e39aa3b2c7d30c4e3794ad682b905660ad416983072fe21d94bef8acc8fa71f4c9554a4bae2e24d40d38a4b2fba13dc94c8a9316b25b5cbfc889704a2567c7354897912e22325acc631209a631c44bd7df112d292e1c1818711425724bef82d3117252a493588ba926b189c6f28a4b03a205f46ec8935253256b415c82b3056a4aac169830703565fc41288ac6926b18c43498383126a339477892aa9497069c45997dd09ee4a64463933f15262242077ca4b02063fbc07744cf83061bec44a40ef814e03bc0818bd9024247cc37d81d102fa376431884cf2e1e56b415c82b3056a4aac16983072fe22d62267d04d0362133c6504bd981de029c081812123e61bec45b970f1092069c47182db2fe20c1cbc148df8df6237a58cc41f29524fec0b382d32b925cb2525c055014e03bc086c6310d2604340e8818f057205f46ec86fb05664aac1698ed5195d043637d88c481df03bc0818fef021911be2428fd8857b438cc37869f090a1ba4acb8464821b03bc05381030a060154311817d0c621b6c3198dd90d26043429496d709ea3fc415e805708de233215ec8a314720af49e1446f80ae1684465410d821a189c6f2805508de35e422d86dda67e32ca237c05506a20c5c22d8890821b05f46ec8055021a074418b958b129232ca086c055119225241a8889081df029c081805501de1b74086846f149313dc1818447088228ee81280031ffd11be318869302065f7428180a714762924b6b8a4b2fbe11bc5224a4b87ca29e415e88ea949318c4bee8a49209a6264c634a49afba5f7c6e0831711d528ee3138de502fa376427b81032fba029c0d38a3b2dae292454987651bf65304b9547658eca2b0a524c5032fbe292251dc4f72fba069c5498a3a949316841f24a3b8c4e37945248a3b2fbe4cfc5614a4982fa376416d8dfb03a2632a51dc84b062e2c62086c10d02051b760819299021b043427496d7014e18c422d904d194a0c5c44742bd83a243ea086c0550206029c077818700aa040c05380ef189e292a077c6dd2fba13dc94c810d057a2bfc0b2862b0c4e19bc6f280ef077a00240018a3b09d258f473b4a3b99f25d5c99f8c8c857b069c51d8a6b02fa12146ec83bd1bf6401c00481d12eae6072086d2992fba043415e81650c5619bc52480ef890a606c0774a4988c2119423384a326ea41ec52d42bda532277c42295ad057a2bf2086c5d5021928ee0d38845152607446fe8ac6821b28ec53582db02fa121486b8dd908ca07441b6810d105928ee57c8bd910891b7652488b303a23fe434990fb1a65194e01386528937126c6494189944a532c51140a7803a060c053413188f61bf492a8460814f029c081812100aa47cc7ce9017004a04c420d81891476419436e847b0dfa118425184852b660f6c8154a3b88360484b8b8a3b0dbb2b0c0b28c99091e0b6c8b14131a02e0094081812123e6015483490651fca1b7423d916508c2121483a97fd026141d657b90f315f141a61c181212e2e28ec6468ad91fda33ec9358cf9044e3f8c16d8cfea02f040c7f78121020647cc02a901720ca1bec83a5065804e0e0c0d3963b1ef65574b48848524360b4cad55017824228ec83490170c4e37948325017870649ac80b5069958e4f7c65b4f9d803a3e720c4c189209a128c36c93c908c90b561c182d49f3b040c0538fef1f3a029c02a817d0df63764657836d05a60acc124906920eb2bdc9ef8d74a0d304848f98037311d3e7605381031f3a3fbc1c180550c4e379480b926b1fca419699f8af927be35f280bc631209a2b1c9ac8cb29f3b040c0538f9d1fdf106c3894f9d806e048402a91f302fa37647f2836d05a63e727f2c92f196d3e761598249311d029e00e80a69ecb347c799c5a11a413ca62d08cfe9d130f6c722ccf10b4233ba6d5c1fb240116ee95585312cea264474e976a814f029c0c1d2ab2b920c8c298817d1bb216ea053c0a70206060c01d812123e61bec6d58e0782fa3764b3a8e4b1d3a0b4cc664b4780762d1a6f7ce291d1a46226d5c63116b236ac8268ccc9b5705f46ec8a6b05b61214c6696171d392d668268aca968f124408895631323) (q (ReplayFast.packedGroup 6 0x1cc68968cea8a9b18c4896869f2bea35e2025c04b225a15320e6ca3914ba073452d43dfabb60f7a361d4fd0dc21bac345853d8c6a24b228cd7eb11310f7e02b986124850c9e95a897484b332ec7758a2a844734f4b8b8a50839f4354aea40efa1c2480c1eb84431d9d02961938077070612d4052908280af007407781cf00aa015c5a2834f044608be24e84a4845b61e44d6422380aa015c5a28ef705a63c6415c834f0f665c741168d8d044632ea116c05500ae2d1477b82d3294a015402b8b450f663c6415c8ef705a65c74a5f42239c6e4cfa052cf3d0149073e0e780ef00aa015c5a2834f0446129407781cf093a088e02a8057168a3c6477b82d305720d3c3d9971d0446529465d422380aa015c5a28ef705a63c6415c971d0f66088ca5283df1999088e02b822300aa2d1477b82d31e320ae4b8e85370b5216946a583e51d39088e02a8b451dee0b4c78c82b92e3a1ecca5294a91991073e077805500ae2d143d98f191dee0ae4169971d1342529465741cd86fa47fa07cc37d1e9d03be07780f900aa015c5a2834f094a127407cc05500ae2d1477b82d31e320ae41a787b30a06175407c94a50ffe088c116855d0a5249bc9218cbd1002323c2018eff2c06073c0e686e30dc2376434586c90e1e06cc71e8deb04b208bc3618e790e6214f42d984c50bf908b677b82d31e320ae43d987650f663bdc16985188447015402b8b451dee1ecc111805700aa2d1477b82d301f252941a787b328c201545a28ef705a65294116481388d6325a116cef705a61ecc1168489317508b62d2928919b103e602a8057168a3c6415c834f0f66140c07c822d1026518412884dd1a763a749ed83e49027015c02a8b450f663bdc1a780f9045a0b4ca52852900aa015c5a283251e3241cc3078f191dee0bcc0d382eb0f662064b5c422d80aa2d1477b82d31e320ae43d997e5271a08b23b2ccbf197a107c12d8e290d3e1a5c34d86e90d161c6c29d81908a3316a4a548cda845b52a466842238446146207cc2c1045a62c2077c05500ae2d141a780ee814b029407c800e8e7b205ca60434f896a3c6477b83252c824ee417993b305a103be02a80ef2d91088e93c927481df03bc281805500ae2d142ea87b31e323bdc15c82d30e7a32b4128836d0d3e1a5c34d86550d9e1a2c6f2871b267e359429182231ace49bc67a95b50cee38f2111c42527fe3ff4926809f0ace0d3c1118f0520da0c3a39ec05500ae2d1477b82d30f665294a4a460b8e7a182a077c0552d92015402b8b45102613a427380ef19ea35943d98f19195a0ae499f82271c6638f2077c05500ae2d143b284e709b601540d387b31e323bdc19282f320e60d8c07782eb265a206602290329027015402b8b45102634ac3d98ef705823a7465682d31aca359c71488179bb64cfa409c0550eca204a077cd31058239740774813ad963a74996476580aa015c5a28ef70ddb0b4ca5445cd9a723a746c74351883252d216ace8f21cd060e2e6919880af5fac02b4125878a005c31187270da21214843922e820710647fb4057824a015c08182d506a2060c012839f1f72632233ad81f1351060e02a810300ae04941a887652e2e63240c18383256a5f7cbb0926b118d0d4600e835088fb1684487435180ae1d9402b82d5024a040c02a835108fa4ad43768811103613a4b6b447d80aa040c02b812505aa0d441c192b508fa19d42748e9f2dae119c4859273139519d6313864b11fe261c9358df1130911f608181252fbe4ad402b867486a30e0c409863106a21a7cbab92ab2b92001400482d305e621240d842d582060b540928057024247cc40b802508fa4194bb1447dae2e11f4408481782060b54090805523e6049402b881920ca1bec40b4819ae2e11f440988110ddb0e0c95a97df103649ac40c42d5803a015c16a87648c87008437d42d5824a015c08180550c86007409092b50dda240416a852924de6322481c5a113110b564c3989905a924061c1926b1292261c16ac2d510351bb6bef8675918e0e0c93597608c87015402b89030042040c0c1c38303060d46318869f12da19d4afa926b1349049602b810300aa049445b86ed1212240400b81d1008a124423081211bc260e408280d50d3a13ec251804b23e60acc16981b10d3e190c36786e900b20efc1db841507d60d444d249098206015402b8125116e4a6427b97dd1492005c0e881a7152619d44848ff9126a5f7c34f8dfb138d242648b892116d22452376c8b70dda048402581791203005c0e886fb0c62247c34f8dfb137d05e602284913072583c0bc811e8ddb22dc94c84f72fba292400b81d1034e2a4c33a86ed1fa218c449a96a30d2643ec4e246ed91fe24245b488fc824b007402b9763024a015c376876491bf16844df478d8b422662376c1210206015c02a81a708fa22dc87097dd09ee2a4c03e4125824a00ac02b81030242069c4cb86ed2eae4aacae488df00120bcc1688901132626640a78377067e074c6d581fb25364b0c3c646ed8206015c092802b0706048402a86ed116d265e27496d708b6292427496d7132e18944b54a4b8c5e37ea092c057020604944be89350df6260a49ac1a72fba13dc94c8985152644b44b4412580ae04943b248dfab924aac17997570012001419191f30b763a1408d83731b551d9637d8577937e16844de43cb924e) (ReplayFast.packedGroup 6 0xf7c0d3801d26fe0894c5c868d0d1e18a43268665310a57446ec8de5060e0b4c0d682b5049a0ae42a693030c8651547c892872d422352321c14f0116032405b81052cb61c9446a454d803a1b0c202854c8b9b01046c785cd1b2613ecc5c85a107ca500c9c4425984b24014321482d89225c8a321c82d04b207dc02b88971202190c45d49358b42325a480d861003a2404496cad10b422b4a480d861092259d46f084611dd6128c2339577102522eec30979c912f61844c9482d84b24014400c05707be6184a3047ff8b4223823edcd4b0b42352212cc05700960f7c0fb986113c232ec5658ca1007a1244b3a8de108c2128c23382590042118423380011cda1b2420a83b7077e3e14b918c9084b3096400e9577192107de9b981f68e63168457e46df88ca118425184671c5e3ebc348467787aa0eda0fbc3df00aa012c02b8af71a5a358cc309675195e27840fb46058b521b7a2dbc37f1d1514660388816893716942d48b2686633334111c5a1199507de1988d2c8317008400b882c814f232c2d288c28097012c3d9804b069e029a06cc73301b23bba0c4c4f7312d029e02b804b00e2029c40b818b03123c6415c84e906fa1f1c038881730d65d7c46a418b803a029c02b804b00e2205c0c5804b00ae01c440b84e906fa3c643e382b92b5a073631298c0831761acb7f4189b0d6224a053c01d014d02f61928f1900e205bc903833f1de5012e00e805730c201545a28189017a012c0e681f70b3213a4b6b86230c620004375869f0d56191c111849b2fd616840c5449b91da07440d882d3056e0c1c112820c84471aac6f684010b6d07de0e684e92dae3bac95a8a2f0a323a7c233927319b1073627496d71dd60e140fb912d0c4a18c40e6869326f236020fbc4e91dd6289c0fb97eb112107de74f846724e632d20c4c04b09d202f4b6b8eeb00aa29241ef8b45031207dc312822311760744318869321f6355a0fbc88f144a0744318869321f6329a0c4ca4909d25b5c74f84670312189411193771aad062674f846709d23bac5248385031249cc65340bd80aa2d141ef804b017a126c274837d0f8e07dcbf588d483ef18c410381f6893713a41be8ded0802000432386310d56188c37587c709364e9465f85b787d21536112940d0419126e65682071acd02f602a805707be012c24d80bc896f0b0469e449b89d20df43e3849b197e34f489682c11b2d126e1be84e90f8e18c431189010d3e1bac0208fff058257d420a871d197902f66958cad299647e44618c6f1acd012e02b9861017a12dc0258055168a01542a68631256a0e0c33b85b72e2a1cc412284130c0a62e424d8c9704625e1c20385b50fb51cc69358f648cef000432386310d561a4c1c186771be224b46494677a4d632549bc8d1e8b6f140c5118a41225a29bcb6b454d991a18c43558383044a38ac67d926b0a9902f602b98610179166620c82070db21ba48ba40bd896e248405e41ab88c2121495040bd896e0e0c02a97eb0c6202f4448912d040e06aa05ec0010c8e18c425b8055168a015c2cc82450b6e1cc405e912d0cee10241188469804e11a205ed6d72ff21a7c3498503275a35ec343939124b2296c15c81cb004e5c54159953f05a6045c0d9837b049a02f44004731926a32ca2dbc207196a32c4bc385b728f519de658942b144d16661c1863100aa49ac2cc8d810b42360a2ccc2071fc912de02b9861014d0fc62cc824a83ef5fac44940a787be029c98140c7877e01a2053c3df014e5184896927c814f18c434f80a70c625184103944a814f029c15c82b305a606c40e59274814f188c3688df30cee37da025c05730c2015c39880c709ee5f7494c81f70096029cb5683f10a5210e4b9b96d70a1e15f412694b687e3074431887ff0d3e2b0c6fd8c98814f58acbee8503014e5f7c44b86250b42239c1f696d6818f015cc30873103ee012c1ef80c7191e0b048968d04818f13dc02b804107be0b041f885291f2a10e4b9b8e9d077e143c3b5857d092a183c13497bb0982188c0008fbb018e299a1f8c2c109ee01041f886232b5a3eec15c8cbd1bbe365a1f8c8d3096e0fc2398c1f70096015c13e986114ba2284645838318de33b4935873094bb29741c1926b2dae140c4c98b6907da2b362d08d5294bb29746528d5716d216846a796592c6529764c98c6f134b22f44cbc5a1117d264e65389498b4232a213ec3df316107de02b881b1c8a015cc3080571036012c1ef8057129213d40fb96332fbe261465141f78c461b4437585290a06327c8968fb3286e34ec10f85911e3a45242a9827d04d207dc88a4985aace425c36149499202248631186eb080a53f484b9022920318c434f8c9f2bea34f2025c05730c2012a2a6d12d19f1012e02a805707be012c480892106fe13dc754804120661532490c8b31a5607441c18c6f1a6249ac6978227280924064488cad193a0b040e8929919622b1c65b82db0462526a025c05730c20f7c02a80571202012c49084f523b634acb198d2f048a08942098d33276e10243ed85b30fe9248602a892106fe13dc754854c926b44b46bc415182a2163a490c055121734d4484c5a11a65240664e881b885e480a025cce50582012a40cc5ff05a1205e1be8e4087bf00741ef48018b320aaa0fac02702223ce4bdd81f5017a01923ffc625225a345a3b2d12d1a9d)))) (q (q (ReplayFast.packedGroup 6 0x313461d95cf2fbe611a0fcc4f7117607e252ec5a7187122ee1c185a71872573c404d7df18f51996bef8c768a1f0f8c94c84f7008e58fcb31848505a61e4c28788011012199425786531176260e2d389569177523445d46658cca24a6b0d8bd08ccb13dc023966305c659bc1e986649177169c556450f89ee011cb31850f2c7d202627b83e30706202425788bb125226344bd95cf2fbe2722494c4f7070624042d389792b9e5f7c4e348bb89ee011cb3182d32c7e12141f19299070652344c1916b082a12f4231846711762b545ac8ae52b9e2c7c2018deb1c0a57da45dcf5d0dc21b2445d8deb1251260eb1f848509ee011cb3182d3291a4a641c183bf13062b5457295cf2fbe2c7a4c1c4ad1176385c494c5a7163a573c56948bb8b4e2b8a404c4f7008e598c17182dd25320f4c8b584410dbe14740e581e31682497a3b3c9290b4e249a332d16b088259520c7cebb2cde2b5477185a715a501360c7804d0b3731d42d38c728adf11dca9a404d831e0134288cbbd0b4e2eea1d9c3030b3614d2026c18f009a10541d98465094639b21d9c18f009a13dc2208303031e013422083a9076613dc17f851d03960254121cc4d03f3169c625404d809a0f4c27b8664809b13dc10283e3009a0f3c7f88ff50a69013602684f707a60ed2026d20325320f4c7fa804d056e0acc18382b903f22da44b18c7b18ee107ca8a8c7c83f30814a7c84dd1889013617f82050e6a090c175836f06e607e40264243840a0de41ba82f5009b090c28e844f088e01345b489630ece2212026c28310fe53e4026418f87c613fc02397292c7e598c24282d3031e12bc2b78511154a52344a7451189fe5ca4b1f8485008e598c1698653061612b43c98a4f082a44ac12685112c7e0ea420a83e31002299c25e846308ce503c7fa88bb12a1194e4ac948d155d15be1f1818f095e13fc023966305a658fc2429729189e26e42b784151eba1bac31a82250f3915be0c783e3095e15bc27f97292c7e1214023966305a6313c4dc83830772260c1e888090ca61ff47af8e8a93732c5ca4689c08ca713fc40487fd1372194c587498389fe011cb3182dd05c615bcab4837b0772063c1f184af189e0b4cb1f84852e524ccc12689831e2e56fc52e4983877e313c27f972907c612f4231846709060b2415a8307041e1aac3678f851a2a20264c1865315b915be0c783e3189e0814637916b087a110425e846309fe5ca42b798771012120a2b7c4ff008e598c17182d32c7e1214b9481fd0ade24b20fec1fd2cd60a1414b92c483fb57f40fe8377053e4b12637c18f189e0f5427f80472cc60b8c169963f090a5ca410283e30a2615be78b8a5a8a2724b42b795fd03fa0a7c1bb85128adf59ac14282970a27180c92e450f85fe143c1d485110ade40da288c3a909fe57f428985110ad23aea289d6550af5143e02384ff077231bc28785131d7615ac0e24c6f89fe47a43b581b509b6145a627d63f07c6200452783a9088212f423184ff008e598c17182dd2e520bfc241851d0396078c16482b5060e305e112862897b32ca42d08b2a96b32c94a4689ce9633207c7eb890e9627245c47f8fd71021063e0c78c15149e13fc023966305c60b74b1f97290752110495d82d3090a0bfc28e81e3270a29bc588c5a715f716846134a6f955a21e47eb8a0a94cf251c5ee8be104ae545a527c4ff008e40c20c7c4ff008e598c169963f090a5ca40c78a4f14ce61dc21e982514b5299e10283e3085a13fc0239663134b10f422082e3008e13fc49689a5056a45bc28f946f0c3257f2527c18f008e13fcb318793040a0f8c1dc83d513c2112c527868494b7296c2d38a5d962e23947eb8a7494b72c545398fd711c5229e56e88a71fae28f2527c2dd09fe55a486091e92412093415a82b909ba343c86e88dc93c3011c27f90008d0b0b8c02384ff125a111422589a5056a45bc92e946f0d0a57f24d2c2dd06264824301851f053e0a5c0e2492d89e614d475d418f89fe011c0c790309203169c4c5418f89fe011cb3182e305ba58fc8be9729075240d420a84410a3a072c0f1831324be0ae419f818f028e1a4c2518e189177225ca078c1b2a2a305a44bcbdd2a2a2f82400c04709fe5eb236fc5d1206a079c88d46c38b4e259a332c5972caa15f4b3485788ca70c2caf3454d8b422f7a1f6c1d530a10a2602598d884fb1bb4ae44259885e4002025d3730095088e1138f9281b3036414441f79626168458a404bb0a6015cc30804b199a618411141ad83ee096413e804b00ae06b42a686530cca0fb233fc44d06c919960e98057317e194a1f6c04116223a748218b1515ba2da42d083ec8ca7618449646438b422b422a6c1ad0d3a13ec02b882d0a9a26147b245cd9b6a16846d9454d8922118441684670d3a13ec6f09861192a00942519576835b06b41efcaf10b422bba0d6c3df0a9a074c025834f00aa2d141c18057034e00744c2937f044a3d6cc5c868d2ba26214326867f1bb20b4c0d6824d134a173474486528b9b089400e803d0b9a053c36f808b249603d405b91531e5a10fc26445cd946e5f54527454d80961f6a1efc89700ad09f612c83df00ae015413e837f008215345a28ee90b9a3c64038816f29d23bca2a6c05703ee0964400827d00820f7c2a685cd960e10e48ec8e9c8a9b0f7c02580570b9a074c02580570082) (q (ReplayFast.packedGroup 6 0x278420a869d30ee0b4c242865b1633274c58c465b87c613fc34e892d30ee196c31186eb0e3a3704aef8fee8cb7168431385a70c963fdc613865b11e912be22b804709fe598c16e82e30a760dfc2578e7f20863f1c279906922aa17fc76a5069808e13fcb3182dd05c60dec21692c69f8f3f1cc2e44af88ae13fc1f1837f095e566c834855b08ae13fc34e90f3a19a3b4486dd06521ab2cac2d18b26a19b274c852c9d50b462742834c4ff008e598c17182dd0b6e4cbc8aa925f06823b5692e8ed4895f115c02384ff2cc60b7417182d32c7e121434e90a5219a12bc7e3837b058e45547ed8fcd1dc2632413893251da23f5c42b44af88ae0dfc02384ff2cc612bc83490cd86fe115c02384ff2cc612bc85282dd05c643347e3837b058e45547ed885988ae43340238ee110b1411e4e9881e90b3115c02384ff2cc60b4cb1f84850d3a0f8cbef904720722c6c8588fd710b143361f1845709fe1a742ad90b1219a3b448328ad30ffa2ab2866c9d312f21ff44ab49d38b42169c4e9426786f6099cbe850b189fe1a744638ed1163542961bf8457008e13fcb3184af206e40cc834d04320d1421e2d08ae0a0eb16845225069a0d241cc5f0912d193141ce2d0906d8b4e349a834cd1b0b423462832c5a10b4e2ca2831c5a7150940e653c85a114ed40de16e82e31f8e4824b5e5033afbe40c67fb8dc92057168c6e24ff78b4e16846e34fef99ae169c66a44579e0e248422b81791177312c2a7c5a11891115e45d854f08ae3c1cba185231fed22ee22b8f0714ba153c7f7974290131684640454f9e0e14c419195c91d0a0d7c10b966d09464aac22b969d06822484c4c924f0a9e4884c1288ba88af3c1c27d855d1242202429b8ea308ae405e2d08c4a90135d0c4b28f07124213ec1bf8e7f04e65fe474283071f76400487597f105a60acc15c8feb25ca405c2d0880909e22eea80bcc4909e22ee2800cc391fff168461b427384e62a4a7fbcff51fdf3fbc8754ff5896a0c9477b8967a07617da4b2c9650b42259a7f7cfef0b42259c61c943f19013fbe61b8965287e31fa139c37f1f7609ccae44feb9d8231ea7ddc34f2b3229727dcc5a1110d3d7e27d842d1ebe0ed2328c2570ca13e7629686c29f331184a0d83b49f0712f46f04f5f879a4b027a7c5a7190d3cf62d185a119113cb615c91809e3b0c8495180771de23a1416381612a1d3c1e51d8c890b46321251dc5a714753c1603b922b1de13bce8fd82ea9de30c8477e950b1d093bbe81c98249dd308acbc64ed5885a45aa766d63d2e412a9e38e8407220a026482c4179892259d4b0490831dd605e222bcc4918fe115c63c453b954e1b7c29d4a5d896a0c949db93b88dbf13ac02386df1c3114ee55384eb09ee14ec5538921048613ac27b8a5c9d3f165c1814a5d879e42d44b1c2ff0ec1257652e8c3a8a772924bee94e72dae258c4ae8c45185653e462386310c464f9c20f871f0dd614ea4b1caa709d65b5cbee86232fbe1bac4b1969f18ed2d6e2029472954f140c0268e9f07c6292494c8b5b154e3b34bef8a9e9d9b0f8c5ad8aa7149213dc28197df1dd2251a553d7dd253213dc4a88eef154d2d6e7668ed5225a3b3476a97dd14924a6427b8ef116b62b0a778c04709ee4bb276ad7dd25322c6e58e85a116353b361f18a4909ee140c76a8ecd2fbe0d3c7f58ed12fba13dc5ad89689dab5f7476a88c69ddf140c774c34f1da23faa76ac50307c60d3c7f584f71da3011cb1f9663090a52ea766c0470c623aa611386930d5606347cc94109d3f140c02697dd14923aa4281804d149213dc94c97dd1d3e202476085a116d23122760c5a118f13a7e5498e9e9d532edcbef8bac9d3f30ccbef8c2a90132024625433389fe3c1a0bfc33302fd3a3e277974c8ffb13fc3fe41e385ea078a1e9c3d31fe93a2eae38ec0868b103c1a24e8985325e920b5c4d102d539e6180962e9cef5bac76646df8dbe173a720c01d26e138f627689609c6f149c1304601a76e1802715ced10569386627b9062816706d40594e1784d64332108c4ef0421381e27f928c9c0b3adcbe04ded86ee595a6f5d499161934ee29394cc994b0e0c73f4ca38706003a64ec01f2db5324e299954498fb00648da4c7589d64862637c18500951ebe00f87ae989f0064a0446c785ce1b1a5a0c37d2a312a9600c9744952f011c979879323150c0e27b8302937312b4736495b88ee033a480c98312b1166e480898c87672b8c0fcc5a715c9013602681f90766166a43ec2d1067a5932361cefd2cde0d7c7c644af89fe14b454b84e4876713fc023966305ba0b4cb1f917d2e520f8c24283b30a1e12bc4dc86c3291a169c4df46c38b4e2c52287c383064201dc9518ef902860cfc7c143b3999e169c66641f9809a0e0c28781f929960ecc93595c51866256c5d5887d0c4e192c32d43b383f2013428783e307661b0c2574a67895a48b2361c6230dd61b0c6448a3b8b42321a361cf5d28e610542008a3a87675c5c94c83b306425be495143b389ee3fc41f183b283f324841c181f924d6013428783e318563134622852d2a723b8c25786230dd6101ca3940db86424a8c77e80db0ccb3f0c0a141f9809a143c1f184f7070607e42578665189a30ec31195cf2d4631f2332c4ad11761b0c256922d070630d4ae786649177311c916895c83f3048427b838303f2) (ReplayFast.packedGroup 6 0x140c63781a71842413416d8dfb179603b40e5975704e60414002800909ee48042f04fbd883e509a535c17917b9140e1e9804d18de62cc1e984fb0d3a32940268c6f0a0629ac7de8aad0b424e027decc6f14d6069c27d869d04e618c434f904d179e2f1c5df82db20863dd4b0f4a6b89f61a746378a6b1e3b2ab42d08aaa94d70f8c1a786a7034e13ec34e827318de3c74242863114d641345e74f1d88c2119ca61450387a613ec34e8ca5009a31bc0d383e30a062924bee834f2ff21a9c7428f1d060e2f8454f82db2fe13c761f1834f0d4e5fe463781a71d0a0c1c78e8aad0b424efa78ec6232fe25a8c16d8c1a9e37168c4c64bdf97be168c5f14db79a3e168c69149d385723c6a1e9c3d3214a0f4c4e94c0f99325f7c66a4b1ba95233722f0c2db0c6252a434f88751eea303a1e9c3d3009a069c58d8db71e3a3c142f04f1d87c6156c78e90309f072c8ca168b148bc3178488a8ff69e3b188c3758f1d1b9e50b46de4f1d8b4612b48c48dca9b6f01341e98b1b1b6e3ef45884db7834e0f8c6db8f051f0641a48364f058d86137c7824db787c636dc78e84df0d863f6a78ec69d20c93c1634e8f051e3941b62d38aaea0d30b6c2d394a918453ef62d08fbd2a8e169c6dd4fdb9f0641926dbc2db0b4e18c4a54869f21ca36da737c4852c692c6e1e9804d20da2c6c8188b11163713ec6f49069163643e47ed8daf199a4cfc11386a326721a2c5398fb72006238a58dd06909f61a7473790fb163541a627d8de921e6168483450f389f61a741f190f2a0db41b4818906d162143ce83282db21e541b602683d320da13ec34e8e6f163643ec88ac5a31b7a551c67150fb87c63e742ad90f305a60acc15b82b9060e37dcaf381d31b7939be27d869d07c637445938db92a8e337c7ce90f30ab60b4c73795e69fb7551c7ed50f99b8a36e4ac88cdea0db0f4c02685a120d943ce27d8f9d0ab65234bf88485060e0ef415a82b700124ba2836c4fb0d3a0dfc83685370b6e0f9483290b183a6292a836c4f309ca14b4834c5a71b8e36ecac88ce087a729241e95053962240c66128ff78b4630a2589cff720d22c4a815c5a31a513fde69297df1b89196e2d0865b2fbe41b258dc5a316550f4e58d83d320613f6e2d18ce28bc3374466f8dcb04a2107cc4484af0bc218d47344fbd8b4e338258dcb1b2fbe3ba66948ed58b46349258dd7df20e52c4e2d18dc895a32aac2d18aae93cb325c2d18c9a934b255467085a119c525562d385a319bd21666e385a11b9120ee2d3902a8a77169c59245138b4e2b52257c41f0dd61c84829918888af169c64d44538b4e21ea0fbc5a71075078612b8fbc809b115c02384ff2cc60b74171869d009a07848359595038a4c1c0fb88030052114c98c41f783c2115c02384ff2cc60b8c026906b2b2a55441bf95990d3a3b840fb8b1b04e25a8c25785a12b6e279a257d5b713c907de22b81e1008e3b8427f966305c6013483595952aa20dfcacc8fbb05a658fc24281f70a2642c20fbd8731fae5eaa0f0c04d095e115c27f869d008e598c29d85231d7607dc42681e12fd1213616e82e31c0a5d6c1bd4453808e13fcb3182e30d3a5c540f297e883ef115c026853b09fe084c257869d03ee21641e5884d155a2c8c427845315a521362d08b2115562134568845384ae075c229485983ee115cb1f804709fe598c39a804d0a763a8c1bf8fbb07c62d1416984851da2632442c85a1103e255c1e497c890b3255440e8fd722625dcc48682b908ce5c54a43453b809a0dfc22b84ff1f760f8c5a284af008e1a74c4e81f721622164768853b30ee63244d285a112f22da44ab49a5808e13fc4aa897728063aa242cc3cb134a16845568b2310b22b4a4d2cb2115562b4442cc2272f1914ee27f8ed10a7616844bc881f269e255a29dc95512ee4d3c40e41f788ae013427f837f1f760f8c5a2869d0a7615dc76881f68a27115c27f8ed12fbe6322026c457008e13fcb3182e305a658fc242869d07c60dfc0268859134a43a42778a5b28e201f428980311945269622b84ff0d3a0f8c42c90f30ab5216602684af08ae011c27f966305a658fc242869d0a760f8c0fe84ef2e1651c428989e107525a5a289d0db0a26216446389a51fae22ba4d2d5a9118f168c5434859af522a0a289c5a10b4e248469341fdac7e011c27f966322fa0b7434e850f03fa61dc1ea89a522d507f602384ff2c7e598c8be82dd0a1e0b8c0fe916b13c2144a0fec43d088207f2026c45709fe1a7486d845709fe011cb3184af118e0b8c16e804d13a20f8c29a8ebb042213c442c98c91da21df252dcee10596422c7ed8337065127468e9923306f5231e22b84ff008e1a74b1f84852cc60b4c257804d22fa063c1f185351d7613c41088ee10a76296c76a8ee9118e2c4c4e893d1121d3ba67fb8ee920d3168c69493d1150d3ba66e58ee919bd3fde4908d1a9dab16844e9865b0b4e33847748dcc8cb7169c6e3418f864201dc9159233240901361f1845709fe1a74026855b21b6115c27f8ed12199013602684af08ae58fc02384ff2cc645f416e869d0a760f8c287892d30ee3bbc0c7865b060e0ad416883772f41063e1f1804709fe58fcb31917d05ba143c49689e1082a14d4171869d07962c6c0c79065155a5e3c591465b88ae12bc1f180470a7613fcb1f966322fa0b74287892d1dde))) (q (ReplayFast.packedGroup 6 0x208a04dc04d0136051c00d801f264903be07782b6828f5c2c5e5804704223b8209ec483025b12f423140f18422200a077d17d028d030e835970b0596136427797f905664aac0af8b1b23f65b4c94f8ed721960baa04dc04d193a61540268c9d26f64384819809b025a4e140d680c3254e0f5c90180ef090a1054220844315a20bfc28e84c92f6a0414892831b08c60adc25182d307d63a4c07840c3a6f63274870803b00220dfc0fd846508c2050409e82b5244626441ea9531018507ee64e937b21c201dc7208011090a1244568803b21c20dfc1ea9859058a030c082912508c6050415b82d301e219c48268f06835b013464e937b21c204b403b809b07c652cc0fe892c825b01341f18c9d01364dec8f98991025a004401d90e107aa12f4c2c8463058a54c406192cd0886480a096d0e107c601f40268011007613fcb3182e321c20f5425e916b08c6110c264806901aa496c0f2409b809a327401d937b21c240cc00883e3073e1754b8a9641148247cc2ad807d168e081429892ab2b9209ccc4c82c505a60bac27b853706920dccb3683631b5607ec8f184a3020a449423083d5090a01a405b809b2e8606b4281409b8cf20594920866d1d0e19ec372809b013a04b48c4841d065a0c3435d86b70aae1cec37f860d0f8945560239042a2a745241ab82eb06ea0ca28a5c88b002e2ef28a4c2b304920b441b883289157007c4555143992a008c51751339436008c623498b92ae00944c5512b9842169c6115125822e54c488ac2b32aa60ad2568c3b3004a2b42520c03b09fe598c75b82dd2fa2079498395649157290400a88aaa1f7004c41a48258026209287cd68108f659f485d815f06ea047282ac179009a004401d900307a241549494eef89fe011c77750f380362912872d0e5004a008c50550e597c200845224e69a7fe39a464049ed803a2eb2089c4912c7e044a42bc01f10ae00544f65045803e22c400a8a4693bb007c421801513b937fe6ff9044a16723ec4a3802111fd23ee012802311f5429600f801310fd41b62788eeb0036004c4055069803e006c47f506387a200ec026801122d6400c2219292a0670074c715007a00e20340128810a00f005c00c89469fef3fdc406802110153fde00b801511f53f7600e80131019208600988209fb7004c00f88ae9f7b007c4464f1f8026006c41c4503803e2a7a076c879002a282a066d4ad17c1013607685031d1a013406683ca82271244841804530721184b3a9299022539f62788eea8cb713ec34e404d81da140c07480cd009a069c73e8f1f0d4e196a78fc04d0a0639f4c4c80cd0cb7196c2d089790c4a273273ec0ed0a0603341bf84fb194a566c2788e7d0b42271cbef898a9cfb0334076850306fe13ecacd8ca509e22714bef898896370b2c01697ef05652a4e2d0893e8cb7272c31289768a07033486641678d3e1aaca3c40cd9526196c076804d034e033458d85231cfa1a9c7fa8503083e3c7c0b38a989e3f096c20f863129521c7c78f4b1b809a196c54980cd01da297458d8e8d1646626454c841f02cf059c5694b1b8cb6033454980ed009a3a34c4c8b1a9d1b1244b3a81790f4f1184b8584828a075f9456740cd9526196c076804d034e03a406685231fea1a9c28187a7083e096c70e8c0f8c4a2d823d3d7e519b5140e02681a701da196c07480cd0d4e2a4c2918ff52fba0f8c28180310f4e3a32281c9210a051a9e95595c906460b0c175835f249d03360748a930cb6013407698990d4e3ef460784f10062460477282b90e4a03327dec04d01da196c0748a9331321a9c16d8fdb09e200c4a7d918108ce3b9415c872529523b34bc28631209a2262353ca5d2e161a9c8454c0f981e18947de4fdbb1e23ef6318904d19a25f7c64a4e7d892239f40bc92c09cfb011424890833072118427797dd022700b45a3811301aa39f278fc5c70acd39f60d1958303492a4e32d80ed009a069c1bf84fb194a566c34e8fbb2ff22a4c74286a7860e13c435386310d5639a460746a78d4e2c6e318904d0c851a9e16d95a12fe25f2a32dc04d01da1a9c32d85bb16350336278803129f6119c311862b0dd6198c73e8a7f019a23ba766c5a114f93a3616d863129521a7c8268dfb0396555c44c81d519912c6e58d90d520ca2c6e58d86230dd637f473ed5f70802602a6fecdcf0b46372a392cf1f08921c9258dc2db2952169c2d08dcc8cb701340d380ed17961a9c3e989210cb60ecc2818d21083e096c31294a91c3a32641698efd16dd140e16d863129521a7c82690071bf6325412681cb0a4e140a589c5a71635196e32d8b1297975c2c165908b005a136cb3a82b306ae0bac1ba8edd23f600b416586c32a7d1a9e076804d0d4e18c48268bcb09e237be8398ee89797574c4d24aa992aa338a535c5a70b423382353c6a701d921d62d090628d4f0dfc27d959b206516eeb3a80311d99140e11c95212aad0f4e9a18fdd1bf909f60d190b3034903b602683d318de62cc281804d07a631bc1a791f301da09f455485bb14d509f607683d3069e47cc1f1804d0d4e31bc228839f083e059c13e8a9d2d6e392c25182d31bdd17867468e288b770f8c1a786a718de2aa4248869d008a392c2308e7d05a6119ca6c88750b760f545e583b7082a059a076c04d07c60f4c1a786a702ca189c7438fbd02fa19ac318869f01d2) (q (ReplayFast.packedGroup 6 0x18945d0495f8c4a373a39ecce316c2336c0b2825b0f7e177c2ee93e48d2f098c07286970e7a169c3128dc284c71494131469785b60394589465580ae0be433b84f70d3a24c400e865506925d2a33bc4f72b8e59ec22289628cab24c40728655069230e44af8c888cab24c432a85a72bb630ea32ac93109ee3b447054349884e293a17cc05701ca195433b802505f20d242998ea70d86324c4c883070632128c4d5869727ca3e0a34bc5330d8600945d08b9304b644047328697043e1a2ca8f9689050e0ae41bc912293572d3c9f28abe8c5f392c18596f08693015c33b82f90c5e26ac0128a410966571c231840108ce0e2c1a486d09483009452082512a8e56fc5c94a41804a039466d942d199926ae32a842d1e0d257e5a78c810f970c2caef462f85f219dc32a842d00ae1f2c3178dbd0cee0094aa347cb85f219542168c8885f319dc32a842d00ae0be44c885a71926128c7538319060e14cc361802501ca1f2c4af8b17285a2c924afc5330d861f2c9f282db172a5c74a6a82b9043e0acca8f82eb06f20a1a3e5cac127ca2d4217cc5a700ae10b432a867705f21f2caaf8677004a1954216805701ca320c5608491008a1a746f084611886119c0698ca307ea0edc11283bf1ffa1f3687b83888f97015c21686550cee169c317c02501ca333c66e942d18750be6aee82f88b7b18bca6042f981ca169c0748283004a333c66e8c3b03a64fe4b3282b905660ad41ab861705d63b1417c87cd0b7a1f2a33bc65500ae19dc00e895f13222b8c2998ea70d86324c18395e316dd257e00e8c991896551c689467792be1954216801d0cee07e44c8c0570a661b0c02280d31e29257e32a842d00ae007433b85331d4e1b0c649830709464f9486c467788ae169c62695471a291956216805709fe5ca432a80250cee257c76890d492bf0fbcc2d46778caa009427f97290cee4192496c04709fe598c16e8ea71c2e461233bc4ff1da2169c1f785a1174d19561f784ff2e5219545b78ae3003a3b4232ac4ff2e5207e427f83ef003a3b4486c442d9266015e0268057085a252c5ff882117aa13ec34e8aa10caa2ec434e8aa1069e156c1398bff17865304bfe869f090a52841de803b10e119561a7855b09f61952216c04d0cea013402b842d0cee1bb2412c92d19711bb66c586b78b46361a353d12d1af919de0268057085a19b62d386b6885b31bc216867718bd10b61a7855b085a13ec76884fb0d3a0c5e3988afe80af013418b805717f62f545ff8821009a1244b1f8bb125322fdc23084671296096c7b08871069e2d1c8f98a011c96008c3764057862e1244b1f804d00ae360c62d8c6f1005015e18b84912c7e013402b831709221a7426f963f009a4a64336834f0d86080435385a718be35d4aa38cb68d4f31846bb9547197119b618b84912c7e4a64026866d18be33fc6a38d748cdb0c5c2489635009a0c5c94c84912c7e19b4230846718de31643538c6f009a2204be78c5c8d4f2d1c3e94317809a0c5c1a786a70f8b1f1460048218b4e30023e2c5a717fd1a9e353804d1b060c5c3e286a7009a08044128820925b168c65a48258c4a32dc03b8ef0904301343e28c5f0d4f1f14026831704020d3c37c804d10060134410804d0b4e1a9a3e2c04709fe598c7e183170f8a011c02684ff2cc60b74100850f2bb632da3e2c7c5062d20862d38b009007169c6c247c5809a1cee2d3834f0d6f16846c44317809a156c18b8bfb12962ffc55086b717620b6c10094a88d6f13fc32ac2011da10c5e2ad804d0caa1adc18b805780ae1bfe4d585a3134d0c5e67f855b15fe00946c18c5f062e096ca1688cd1c3a4aa46ba46b78caa013435b80570df3169c4d546b78caa01343368025009a19e42d38d8516021a9ec788c608cf3013433bcc6f013519b661f8c6f0cb7169c6804655809a0e7c27f963f0caa26a4b3f8cff004a3b4232ac04d303e013427f963f090a011cb3182d30d7e0094a4687308bd3539c109832314c9152e12895be885b0394012801730aa228a069c003092260e423080d30066109c33b43efacf6571c75d83ef27c50ed62e88516875f152c8ca4201803e00745ea41fb954231bc55b41ad98be026e2d08c5c80af257c02b894a80ff55bc88d979f215d01360268011013601fc32d81ad09e25c2ca7d91812a8607ec7af90430e5200240a241fb813601fc27d8de907c619540d684f12ba607ec026801123020b1c74f8201085a0dfc272865b00fa003c1d78465076a17a4225857e84033b5c100913a875f10b427895d31d3a0ebc85a84470c1a560419483590afd183615b8e850f2660b20d6c3e3013601fc32a865b009a00440d6860d1045195601d90428c1b13ec775900308f6609437e8f1709b659f421e8447027215e43c982b683f7026c8aa807f809a004404d81fb0b7613c4b8591811dca0b1c392906d07ae3c7c281830d05b6183420f8e2904b61a7c32a86e9013e01fcafb460d803643ea281c4ff008e598caa882e32b291076353989887af006c410430d803620920fdc04d013629240fd88232c12418c37c41fb87c60134008809b035a3bac801847b304a1bf478b96751fba59f4200843d09463b8c09c89e107d20adc37186eb05a637640fd830d069356ec4aa430d8136609421e89e11e0d07ee8a595bb1c5233720d6c09b009a00440bc905521f2) (ReplayFast.packedGroup 6 0x2aec56798d513c5143e02680e528da10b409583af008a2f2c28782830c2224c428986310d56255418585a71cd1144e0b2914322660944289450f9b9e2c94641936b0b7a33721d7c12b085a0134a3680e5008a13fc023963f2cc61214169814701e25b545ac83af1632248a1d7d48d0b4e2c8a095c42d219a011421683af17960134a36812b0a663a9c64986c1060e128cb6a93e503fa143c27595388a1f128cb6a93e52e924f94090862727f619ec097883d1cc627620fece6313d104ae022842d075e2f2c026893128da0394141812b20ae04640fe89dd0c2a109a0fec50f12aa095cb6a95be8257011421683af17960134a36812b0b9e27740fe86158f96189456041fd959621040fe8ab08b9f04ac022842d075e2f2c01d8029084e2f6402b86a51bb25d0c6ef90e3058621222ddc11b2401143e0b290450a1e095c312877b307e222a287cc3b31e2338a095c165009a03941d78283085a18440228bcb126251b4095850f04ae144e35485dd0f7d143e4aa812ba6d6189c33d8de502560c1c15b82d329523c1a095c16527fe04ac0a78a34885b24cc02643af809a039402284ff008e0ebcb1f9663090a0b4c0a380f1085a2c643b3442d808a013407284ff125a03c4a3683af028e5b547688bd9084e015c35585a71fce279a213c51315a5107649f85a712810ee6026807b0a6612cc91c4333888a0eda0a2c04d2cf601e462195c709660114a4f8145084e11141dc846300063b1c13e4273807600a4786418788ee5dca086c3ef009b013433a8045009a04342dd8317008a043427885bb00620134775918129f60ae4a9884670e4a061c466978514c1061e026866d008a043427880310b7653ec8c095310e4a0b1c2818eeb009a0dfc74e841d0506098c5c091f302ca16846c0919b30461dea086c10d009a052e0a585a70d6d052e3368d8a82272c042d38afe821b0114089905709d613dc026837f073e4a647568ca5029609cc0c3810d15b22b1c00c862484e7052c022811309d613dc652837f1d5a0134139861519fd09ce16d842d0d3e18c400f86be8297044c02286df009a30fc02286df09d613dc652804d18b60dfc7568c2f04ae415c440801925322adc131970b17022854adb8e1d2dee1b4420a84851f31044e08983330a1d044e199814b0b9e044c0d380e90c5e13ec139462f8b9e03a408981a7083a01122e7c3330b9e052e026814b15fd173e1998113034e0114026837f01d233fc65b82510c2a13ec652959b2ff23a1418396f30b9e39aa30accb71b065bcc31285cf859618ba216ce2906da32ca199c04d0cda013419984fb0d3a1cc408981a7066613ec34e837f008a566c65297f91d0a0c1c139804d05b61684ad08cb4866710b408981a7008a01341bf814b04c62e048f9841d0e62059416d81a7050624bc12886150b9e16fc3de42639f76137c7fa414b9d1a0112089c04d0226317c131814b09f6044c022804d008e33fc199869d2cc62bfc81b82e31702296c768862f80462982131c14b02260114026852918be011c8b082628297044c0a5850f809a1bb20a5c113009a317c27f869d0295044e02681130a1e034c27d80450d3a01340239663206e1cc435f8b81003e3b42287c04d06fe044c27d80452b363a74bfc809b04c7011c0bcd57d1f8d044e216804d0226026c0a5c04520d601341bf84ff008e55f4b318eb72b323eec1bd903b13a25b4c5c095fd049a0a5c0a5801100523b444228ad915ee2be456383c904fd052e0d0819d055a2992089c04502261f4a022c04528da052c02689a902960134c0f414b808a51b40a5804d02f22ffa0fec1d527f505e60268e9902970114a36814b009a05e463786ec82f301340bc814a831745bcaaa417998de19b20a5c045009a51b40bc8e99029505e6022946d009a0e7c131817918be13fc023963f2e5261dcb31967f22fa233416e80171da2156c8218a490a1e07f43538cb682f30114a368263009a05e41a7855b18be51b427f8eef30ee062c57f426384c60134069867904c70134131842c8317062c768442d809a19b2131c4ff2e520d3c00e855b1da21cc20a5c04d17fd034e2d38c6080af0c2c9ff4045808a10b4866404580ae098c3298697008a034c25995c708c6324c2008467179e2f841c586cf2099034e02b82630ca61a5c02280d3029624c4556862f13222f3a317caad0c5e2cf20a5c0e5073e052c07f8b390a96637a0a5cea719260c1caf18b3c81ff18945e740d3808a015c329805504c630a2022c5a70ca6015c02a8263126201142598079192637840a58bd12ffe2aba022c26300ae194c02a80e518461a5c49898f1155e12440228de11322034c07f846119462f441fa96f3076e0f54928469784c61a5cc704931a3e63b242598de102f51a5e02b865304c6015434b465384c6194c5dd826300ae24cc329873d8b4e2ef2329c05704c624cc39e84ff008e58fcb31972907de121416986530b4e13fcb948aad1da22cf2329c653167d1cf607298e1075e1a5e2d382f88cef168460f42f9803e2f8a131c05705f213dc498869d0cee098c7538c93060e128c00e869730b64f9486a4697a0ca19569f28e0a84c7015c17c82630cee47cc07289310c2213dc34e8655034e0a0c00e86970e7a2c8c5958a9915a62c741858ddf044e0ae471a473dafca144a34bc0e50d2e1cf4128895f2b7e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1cc6518011093e2484410449f808a114c020807319460044c30849f0b4e35dc8588b00893f011403980411946004449043a98752127a069c09b008a618407380d300b628ea069c453008a6184039862f1de2156c288804508a6618406985a7008a61841bf80730f622884a098c8688a701140208073086a14cc8d386c308920d92073c09b008a61843b6809b01ce0114039804119460044c3081f91496169c0e98d1481cf011404d986101ce24b478340e7808a026cc30804101ce10e623283bd097a049e26f86c281cf039c022809b30c2049c02dc04500820dfc27f826d1c0e491c02d933324960a7ca8340e7808a026cc30862f0485026e022818901ce069c04d80450082173c6ff845308725cdc07283bf089a112c329850b0a9a1834360867e8a9b142c329804508a65cdc22583bf01ca10e407381a718de14a43b591c10c1e09341348e85062a1794120925d04fe1a5a285c09b008a114cb9b8f95090a0efc2e780e7034e142c2a686df0d5207e416d86688ca70114229809b2e6e112c07284390b9e37fc07381a700821c94329972d18de183435b87310d8300cc83e46b798de5c22338c2db1bf61a7c33894a30d53169c523465393f621ac5e38e511539173e07381a70136327422985cf0ca61aa458880452e6e112c21c81a70c1a11341df80e509f6010433f8071063602bc309824d218209fc360467f860e12f498084630162119c33f46a98136039c0228453034e173c3299737089610e430680e509f63274354972d2df61cc418d861321821ada398c44d008a12f498084630162119c525824d1ec22b2a2e7c0452e6e112c21c97151d3a14a4279876b2382183c1348e850482179492e454d834e142c64e8c6f14962a7a229c045008210bc22980750a273a2c222844920e2310c1b244538136327407387310a2615342298b110b42169c3368dcd04a64372229c54d08a6419416d822529aa169c2d08dba8a9b31bc2e745138a9a31bc28947318e4a1aa46378a6a8e4b115c6378bbe81cf1afc07346df8b4e22c235fc189008919fe12687cd041d039e073867f0a22039c04d854d029a173a33fc93301ce026c2a685cf8b422ff443b977b18210fbe8a9978281cf026c07395dd07dd127e02280410cfd0fbe2d088ad002e576a073c0e70b422f32073c04501ce5c444ae814d808a10d427f83ef2379039e49a80250b42248465a409b8136206c022409b8136173c073814d093e1aa42d0801f0a6e18944908bfb278216da354ce4112422f0a24fc14d004a31bc35485a7044a1b7cab3840508ce127c23182b909460ad4183949c8d5331bc012814d0b4e248465c414d829a01122e7c09b01ce1aa435f8b11003e011402082250d8210245b487f50b4e119c23186df00ea10d425985ce8dbf35dcb608b008d83089400f85a71b625b0458f46bf8d6e169c5e846b7803e1adc11885a7199e5b0456a46b78b4e335a354c93318de1a5c2d08bfd0d3b007cbef4697803e24845fc40e78136039c329c4570eda144e00e82250b4e2b94b608d1481cf31bc2a6409b808a206c02280e70136053603a85250a25026e317809b0c5e153c0a689850b7b16845dc414d8c5e3ffa073c04501ce18bc04d812bae223c1a093c5a71899039e022804106fe0f8c31780e70f6216f409384050ca65a8c33c864f0c6a02440a6812b1c62156c1a7950f1d0a0c1c106895c8257283c5b489f8824f0f8c34e855b069e090a073c3e30c5e0114020800500e2156c073937b0d2e5cdc1df869d080a0e1c36686cf0c9637943538679025638c48048127041a283a353cc3331722eda34ecc2b188a2eb450893990c9a62e234bd37b07c6156c20982450b3e153c20286532d46193c33c8e310fb228642c38a1a8cf308ac1188baa8ca730cc4c28bb681cf039c27d81448bdf007c09540e78c5e3b04783804500e200149db80e7028a137cb4e82b7060e0c7430b85ef09463d147ff40e7ae2a057c07391252a7d18be27f81448c2b56247ba45cf817e0d922dec011001d144e02284350865143e22180aa89ef011427b825888e3007c490442d805e43e21cdc21f0735107600f957687ab21fc7eb8a10877307ac72442739b1636f4bbd88f684b3010412c4145808a0f54838412b880a3852086d08f2731013665b889d2ef63332022c045009a51b4287812b085a0134a3680e5008a04340a28ea7192624b41dc86c1060e128c5e5893b152a2e844558654828b0434095804d28da0394022839f028a24ec5b28a95265209cc5e58b4b13e24134011863084e704ac02680e5008a13fc023963f2cc61214169814701e21fea086c12b085a09cc1dc987b083a0114026810d04e610b45e5812b28da0ee4360885708e2169ca6d427382560514546810d028a04ac216987b008a10b45e5812b009a51b4139885708e216f48754471975263c45a84273808a10b45e5812b009a51b413984710a2660f42dec5a7181d144e2d390f3004627d2238cb6316a24dac312410d825610b402284ff008e58fcb31810d090a0b4c0a380f130f611c42898fd70b4e2192289c5a713e911c6238886682570134a3680450256143e24883afacea1e9a095c04d025603941d7842d139e169c4e643af808a0ebc5e5812b009a51b4072850f1d4e324c3608307094622ac9f28e6313c5143e02283af179604ac02680e50a1e) (q (ReplayFast.packedGroup 6 0x3c14c30812c80b7016cb1f40e7809613dc073818909e200c4a7d824309f6460416385030572119c0229367029a05140978f1f03ee2afc5698b2b164651d454c41f783ee287cbc2888883ef1534bc28a330c4a29fa097c04b09ee039c0c4812f20c9062602584f1006253ec12184fb09be460402283cd2e4642d439484111fc20aea097c04b09ee039c278803129f6090c27d84df23020b1c2818045085e05340a283cd2e4642d424287290822112480e8f0705b604bc31894850d3e058c93881b2825f006c00981f681cf04bc0a68145008a0104025818900e20d3c2298485208610bc12c89e12f060c4c18d86030b020de4120828122d202d48ac846308ce039c55f8ad3155a2c5459198871639039e41182710a9a54d40738a3284e3287ca9a888883130514025818904e20fbc26c84fb2f064c0418e83150b020de4120828107520114020842f2e46603405a412f809651b4139873b04e605340a2804b104651b42ad818904e20fbc27d9783060e4c0418e83150c62189c2c086ab0cf60de412082810752128c19d812f22d22cdc106892e84e705340a280450082012c411818904e213ec139842d00e20d3cbc18313063616041bc828108a612141d880b502c60eb48324453ae460112216c273031209c427d814d028a012ca36855b07de31bcbc1830726020c7418a858106f2090414083a9094610b473189d6885b208c3138a4b0cf638bc26543a989f6137c26c804508ca0ec41d4901c84e70624139834f1e0d09ce0c4827307df05141f74273828a0624025946d0ab609c427d84df09b20534022978326020c7418a858106f209cc120828122d20cec23283b107535b8c05842739046189c318864b0d4e16842038679215509c6025824384b201120c4c0450096061e27f8258829b0514022804b028f3b94c034145808a0104025946d1f22400c37e8071085a12f2025c0450312012a09ec4ad2971026e2d188f680970114025845330c2026c376809b008a012cc30804100e6328c00889211dd1012e04d8045009605147ed8147027a061c0a68921119a35d457f8d870c8a29820c3cfdb19322b8c6898a45115e18940ea95411a4218ccb599736827b012c0a3813d029b07e41d492c0827b05340258147013601140a284c904e204f20a6c04b028a011404d8933093e13220a2c0450096026c01494e504863ba400f89210dd9034e4638a8280970114020804b00ea10d4289404b813605147ed814d0096034c376809b009605340a28fdb01a640c42e7804a829b012c04d8187029a153a0c3c1450096026c022804104e6061c27f963f2cc61214169856f14de26144668aff1fae29822b7cccd146622745698cdf179e11dc9824273828a012c04d804500823f6c2a7860d0c5e156c1398cb72bb62ffa139c56f04e6304cbbd88788c5f1834022804109fe598ca3581450d0a41c2139c273061612b4a4e460d808a010427f8a8b2cc515be27f8ccd113a337c5e783c9080a4fdc1a64145808a0dfc317856f00ea5c443d883ef18860512069cc6f01a515be04d804b0c5e153c2b7860d0b9e1bb2306d8e101a5173e01289208adf026c637985531c203fc610454f808a2eec61c8c85130a317cb888f3c8097026c5f0804b115e005caed8c988097026c6928be10c5e312c025902a8a9b227431288ee8993312c6398c5f2ef622220c3d0e5189631cc5dd8a1f157e3bb444440e794fe29cc8028a0a81a724845ff409b8d7e026a061d7130a363b141bd409b808a01041bf809b018601c472180e703f219b40228041018641f4008892101a5030e069809b028e030c96083a9030d030e2a680d30136051c00f80c3126613242a7884515ee277c8d28afc8a9f0b6c318869f0b4235cc7ba88ca8a9b034c022809b0052090ca72818788e219b2078d8611e0d030e35f809b008a030c13880e71e0d030e069809b01e2030c0a384c9030e4b0424283a90a9a2ada1d4c045008201d421a94e507520d9422492ae8a9b2854440856f18b9061eb1f8485030d132623880d2830f026c0228041028e13fcb3182d30b4241942d38a851fae23d2061c0f101a6011404d8933093e030c2388c5d18b228540c3888081e3026c07882431e0d034e022818901a50eb616d948483f312cca9240d3899207e404d814701a6121496040d381a6026c2648147075a153416d867103aa229a2a6c3ad2d55132604d80e701864b0404d80e701860eb40698485210e0b6c264450b86f20a02264d3251fae5aaa061c02d01850eb604d90730487011401493670186051426c91810586046c9608029008a010465183ad017e1322069c09b01a6142c121814d0cb5142e0228933093e30fa069c09b01a6142c703957d05c62742285c04501a6618412140d3808a026c06980e7048609c602084ff2afa598c7e2920905c65af2073c37f22e63a7413140d384e2026c06980e7028e169c02280411162291c62684ff2c7e40fcb3143d5895a0c2c7a240e7808a039c24f8ab318562d0c43f86230c6218ac31386eb0d56198c325850b188a13bcb858a11020e053c06580c908ce0ae423082b3090a0b4c1ea450b880e08acbc5449fa0d655f475b837b09fe3f12073c01101865b52069c09b01e2153a04dc09b08a6039c35f80d28873188c375871c81cf011402098610871034e04d8453008a0104c3080d301ce) (ReplayFast.packedGroup 6 0x189c20a864b06ca02dc045808d0456100485f8c1c81ff16f402e80330f7a5c443df85a701fe2cf443c8bbb2b7e0f1439c90a7049a105421a47bf955e21ec1e28727091e30a23dec39f0cd11c661e28f0a8cd312cc8d9462f88ca06ac231403380ba007c01943b780ea37e2019c0331d35081e19f814281b30e0c06c40ddaeaa05bc173951b25163c8a019c0330b7a037431791f3076e081c38c86250cd11c6610391f30ce2260a1dbc3b705ce3c8ca8d82492aba0b42103d1f312b2081c338c2e71e420adc24287188c5f01e462184b3246e5ca4232933d090a0c1c3958f6b1305037601985bd070601d4b888f7b01ba18bc2d3820681bb0e0c03a8f7b0f7a037206bc2b501ae050a019c05d006621c41e2913d0b7906ae2429866806701742de806700660b541db81aa8cd32cb44a1867117750ede02a852f09624654b368943090a185c1d4d0271ed506ae2de8067006606ac16ad72900860b9c7918c4323e6546c07e9251023e453403742078c4a2ef206ed71105ce144a019c38300ea37e401e97110f7a00cc03780dd040e1444129820f0d4a376434b82d305660adc12480d130d1081e2d384f68357189428840dd87062ef443d8ddf040e037436c81aa80df0b9c79182b704920b1473b832880bb16f40338bd500ba2a7c1db801100de42dc4a3825705aa2eb41d493530966407a16ad0b7128e109401c8f0d17c22cc416a97c280df01bc5ea43b797aa2a7c1db89472e222f7a1dbc42528162cc403c84b308ca12147b583072679017603387bf0b7a0e0c5f0805d175a01545f18669128e01d47bd83b713f90176b9482e718860adc183805d2e2246544a384851ed5017659882e7049200dc5f183290ce20d64a918f39128e017485b47cd890a4d023dfc5bd00ce01be5f085a717c65c4403747bd870612cc06cc0d908c51cae3958bbc8ef7123c6054677878a2032037c86d128e109412b806e80cf019c09d4435800a000cc0c80b4827719dc6104067ac3216f409d80670b3209ca033c5bd0ef610cc1be8f77027610d4033807d3146051a39dca09184a1cec555443386fa3c8c17392eb04923bac168837106f246747b78284827710d474d40678ef616f421a843300ce04ea38cc3071ed504ee8888419069e1ef4242846509460fac39e87191775019e01c837d1eee1064888802b314604ec77287bd090a119425183db07d6019c37180b71c9a62cc12b809e8f7b10646eb8e090dae3a1c6f298b304ae027c0428ffc82773c8c17382b7049204ec3d3d51b05a11e4600d92b48ef716f421a8e9b314610643bd848508ca128c1f586eb1046188a3bdcdd710461b5239ec41907d61b8c6ec96511cf61a5a2ebd6f30bae45bc3f447198dc61c643bd95bd0e791dee4a1895904a63d323b5c0150dbd1cee00d8f528e63058c2428f208e53006c84c415782ae1ca2395d35312b11ca6173816f2a3655fa392c42504ae3d62037c013017201ba36fce1f0e56429a360c01514191afe87e93968d6f004c15d46a98b0e15ba353c4251ea91a5e12981b28d0b13e4170804305ce1a140e4956f2cd60a1416882af86360aba342c03f05c20b9c0b7909e8cff5ec46034679884a429a338c4252f6519a6add87210ca710943c8464584a64b42317cbbb14162f3c1db8c208c1b282c7318b3c886b10d42ded48b31b1160621292f08adf1094926454f8a9e169c2d48c0c8a9f30a42d58c0a886b10d42a7854d15f5153e614854da1722582289d149056d140e231957908c907fe25d81fe89f760a41a2442d885a2eba229c4531d3512461e3849089ef30a41858b3c8997102c8d344c99d4e324c18397e688a7114c139449f8b422eea248d5ff0745114e02a843508a61684614445380aa309a21ac5a30b4e3092219c34f0f890b6e259807908160b6a217d8610f8910b602a83ef97e6168c5f743b79fce081a1d8d35928ea25121d7c50109c90eb62928075085610ca1d4cb31153e251c7f6842504b62efc7538c93060e128c727438f878644f2199c9590c0e255a16dc42b07f10aee1e3872685034cd45d942738b7a2eea138c25720dd096629894688487462420f825729c64ffa0fbc40904a208ac13f94190a0e39c2022c40509fe01120c4c225080a499a0a6c41f2ef105161e8803b00820eea097c6230c62000437586ab0c8e2a9a073cbb909de31e204ac14f12b5017e5e48c6f19ad016e374871c8097161c9654045812a4fdc0e586ab230e57f2020c0450082012c248812f00961244230804500820dfc02f80e700961244232805b0979017e025849108ca016c02f84bc825f10d41998ef480bf012c248804500820dfc399904f00be2e0a073c16f00e23dc4b87405b9266016c0978c6f01ce3a6a097c04b092224cc02d963f0359016e02d804b0922118423384650946107202dc04500961244416963f2cea1e9c02d412d9a263dd445740e7808a012c248882d075d016e45d8c6f126d012e073804530c204bc86a804501ce6184097804b09ee01040398ca30062053402d8f05028a5e0c98080110c621a7c12184df025a119c1c78f07085e0edc7be8485049a06bc265953510f24cec471412f808a039cc3090650096011402080e700e6328c01884f7029a016c7829861028a5e0c9808011085e3df412694411e0d04b6025946d09ee039c0a68045008201cc651803100b6))) (q (ReplayFast.packedGroup 6 0x13e480747fb8b4e236a3f6c5a90b56373a3dfca05046228b2360c075086e09ec36091e08f7b4eac1bd474788160fea39ec3c720251cae276923c8e470f0c1e288c48d8300fcb9c468189de47c42aa451180820f3e1e78bf0819b16f4020855d019a14445f845d785f60b42288c041079f16845f743a1829e38bc7d7943c86b7522c2eb4333808e13fc1e783ba857b0c847d0425b89fe0b9cb388ed3215d01fe02384ff05ce01fcb384201895a53f43408e2e81c712a491640dd806604ec06680e317ba0374c3091cf12a62fec0fdc01f080a38fa071c0cd027600cc06e95c930c2473c955895317f6038c098922081c714c4bad40dd819a44aa06ac1071faa4224bc240cd827600cc0fd8011019a080420c89f706660374ae4975725560b4c004937b193a40ccb8a80d506b60e8415e825b0396038c72343a1803e2eb21add75700123adc0f2920081bb07ec06e8333840204ec01998a308b60d6c0fd813b0402628c20c873d06650d6e0fd813b0402628c1f180cd00661dec3e691f30ab60cccafd84ad226e1b8c2428dd906b647dc16998b31c5214421adcff70cfe52ac076433380362832100c0cd03f604ec019835b014a57248e7855b05a60e844a582010666006c5508a0102ca11ecaa4916286b707ec06e8453027607ec019872b0f890cce09d87bd019b07ec008813b070600ccc30863d06660d6c36085a701991b06a638be286b70e0c008863d30c2628c1ad85a701d90d6e360887a866700cc09d838300221c8c22941fb827600cc1ad80a5239e156c19992b5239e61844a587bf17624d640fd4333827600cc1ad9861239e572416982e7066605f44a594a717611786242913686b71d1c1ad40d780e60e0c6fc8321254605bc0a180d72a850d6e22985e10f8a04ec0198c9322f63a9c25984a306b60c1c3ec984f0fda169c4ab93e515591fb64ac93e5155d1f66a84951b1c2d178601985e10f891f4e13686c31dfa4a8ca8384df05c6186492347bfb0c2473c1d083231f421efa3e6c07706424a8c911887c8997132c78b47bf97fe3d4c55047bd80661dec22947a7941a169c505477ba5d63bac79182e7056e3bf412491f50f4d1d1e95a813a8e7b168c39d472380e61c8a395c07b07063ddc26588228e3312b49e54705880a434a373d7970cc6025233fc86913f10cce20c83e323da0cca265c07b08f63e44b3984ca8bc31784215874685d30b8427c853300f60ba48bf9112827704ec33f45e19d7e09b4173951f2fae542209dc0330a9e04ecc3095c90f66473c1d0894d05a62d142f08aa302ca1dec8b145e185ce175a09dc54f00666184ae487b3239e0e841698b450bc2122c09d916302ca252a2f0d1cf0f662d14ae482d330c21b9c38285a906a22eec2f089568e0b252c5d8886117fd1b9e1918fa1263919de7c69261244d183603b8f768baf0a245d945998a6601ec1b78377050e464a1d8c4bb0e090e8620c842512950cce9a08f510832252a09dc4ab1c1d00ce019813a83eb106cc5640ffab76622436d987c810f1b6c37586d1074100ce019961880df39043e6406789f25ca2019c0670b7a00cc037808701fe10641f1834f0ab63d8c54f894704ae439c74386d72f862f8207fc06f010e00cc2de8067120203fc0fa85a731c24ad20facaaf1852123c081c4051fb103fe12b8419153e2f8c02e8be0810f00cc03785bd010e1664139834f23e619c4c59408d89f258ca043c39f00660f8c037843b083216f404382830c2203fc04682570b4e1fac2eb8bba81ff2ef439590210e7902364ab808d1285021e0378033083216f40338043010e5ca417384f9056e0c1c07f8c1507860adc18384190706624c1d180110dae003c6f2928327fe23ea07fcbe3112e251a043c39f07c610ec20c89f72e520b9c791861109f20adc92883e1060e525c2428f6b128e203419983c50fd901be01984190b7a019c03780870b322eb400f8712810f03fc75b86171ec610641f18a9f17c25efc24787130dae383c7048de50946101c5ed80870a4640a207fd2b501bb0be42d398e080df00cc20c83e30b7a019c01e80ff020601bc1d8834f0ab6166400f840521461b8437386470d9219f47a18bb503ea27e49cc8bb72a4a128c7178307056e0ad4ab682df103101be17380dd056e0924183806f1d6e0794a84824d080a3962037c3e300de4dec25e846308ce46fa081c5bd01fe00cc00f96ed078a040a1d8c5990a2103fe0338936811b1064129873d20423d62019c0331d3501762478f588067017400f80328117059421282571d220e9a019c05d0b7a0e0c045803300aa14bc258914d232a119c2428719128623e4a3d894f2bda2542019c08b0b7a0174019808d01fe19dc1d884250c1a502c3de848f16791ef612b84251eb22cf2306c6770f962a221d8c91312560ec4adf86231286093436d918d12ae4a044a740ff80f212cc1a78465090a1834480408d8066022c02e85bd01fe14bc2589195090a023438ccf6b060e259c15b40ff81fe19dc38c87bd084a502caf088528f7b5d4c4064719907e2a24489842500ae3da49934677967e2564b628aae81ff01e4259846308ca119c24280ff0c1b3dac1839705056d03fe38c880c811b19dc393408b806616f43de80ff070601d43d880352e220e7c04591b309462cec18585a70c19022e03a8aaf167e2834614814f1ea6) (q (ReplayFast.packedGroup 6 0x5aecc768764866713e4b948332863f123418f895892bb33943d9931f1689256698197f52f31255ea5d8b44842713fc1099898863f0c7c4ad4821927237ca18fd5db09fe3a8cc4c946109fe3a8cc4c94bf09fe3a8cc4c972910420c7c78c82b9028a44c4b7f4821af4e188c37585a52b8632d2246c48d01ca256a246c52f07022084af695af239e12346758c8b27d233b2246c4f90a5e56bc8e7972927624a34169848d12ba4c0a246cc8f16a61234561482192b2208497d895910424c0c4ab8959104225762d2895c90432084c588821075525762978ebb276225745b593e927b1257627f928d05a65ca402397f70b52095cbb28ae292b314bc4ac946d12b70eacc58495792ae256c8e796c692b720848e796ba92af14bc4ab895989e63aec97d4957a39e51b4b5d4953b05257e24a8c6d127f9253e2038e10929b106cb9f474788f60024b398746929732b46b28d671ac6251e212978e928b5f844b94943a56a270a4a0c4f91b42389c6c9471d88361c7222cc41b1cda11648fe493b884a1ee2306c37d0c1924e61188c0519790d36a77834c8c17177c2b340a1844a02822a1c5430802182a2a1c2270a8646e47df49358e7a26b2499c3c719ed24c6b3d8900925f0f1c6b8492b891e4d02121c17d1c9a18c435586230dd6090a3f8c41b28291c7e29585251b7d182eb2991028adf38f427d4293844e3ff4b5280a10d4601443f840a1884a095c8058ffc80af05f472686230db618c438f86ab084a095c02b8ffd0ade1604a7f94110ace02843058292835745340d5919492470f1436d86d1264e44fc89049139fd24472480c38109fa3b0a146c28d170d23ee26d8eea919f233c1e28d0091f323941e28d1491df106c7ae48c7895a38ba44bc9a7256a272a43ec6230db61c2443e46f1873e2c5442786f129fd21fe21294fe83930724856920b023d21f69a08d8290db14ccad748538b4e354a424c07b275d20b600b82312b251ff620487fc9043148cb0a47fd84ae012a1c8c05b09620e448a647ef86f20a1232ec025002e2282066c0cd140d14e600e893889cf39e410143418042005c41c40bf817e3b3a136c419002e1c4a12cc0cd17d9061e0b7814280b713f4652404d807e206c02d84ff2c4e096402681871d46511c13698d127ba0114b47426d80b6206c27f962704b201340c394471d4600fc6048cc1008a34220c3c81b009a016c12c84ff1d46139cbc4948b0b4a472c01f8044809b061c40d805b09fe589c12c803f009a09b41a08cbd1aca01146824341809a061c136881b00b651ac12c8341197e323c12c84ff2c4e32b42018025007e08c484e86930e2a06448e482b919762034702434184da01340c3881b00b613fcb1394470ffa4c0a136c04d00b651ac436404d809a016c40d82592d6a016c273826d007e061c0268045278d0136136805b030e139c40d84ff2c4e096401f865d1d6e598c16e804d2ad64794702837b08260ae4b8a834109024d843bf84030fde14e4781404d8cba016c27f881b04b2589c0c388210b52013464c482180b613fc40d803f2cc651ac43f84db206a386232ec05b04da061c27385a90ffa5e62273c81b00b613fcb1386b2830f061c02d426d80b651ac06697b08277009443e41019a82364c96a88d880b7016c13680731d02206a02dc10100b6225cc58881b09ce13f46f491af1f520b8c13d98d9039600fcb2e813b1a16364c6d283c32f92236413397151f9e29b415c84770cb904ee40d84e709fa5ca4a31848f1bd2636421185a102763642080c8970202518209dd2e71a11040644b98530275016e44b946100b6225c7d498d90396301400e904080b7225ca3088973162225c09d81011b42366c410805b1ad52086113873900223eca080c89702760404410848f0b4235a46cf8d99080e3822410c48f109220842d097f51b3259dc6c84821891e2124b028c050b42235c7c98d908203225c09d81010d1e2c1457a8b0700b7106402d98b88d1f3e84791830704130ae4c254101912e04ec424881b0412518c75b8fa11e460c5408085a12fea367c6cc88d7105a3642104c7390022212440d9605180a00bc4108fa11e460c1c18a82b905a221dc17d868f2a1237941268208904320845834849807e206c75b84f9101a21fcb9496631c0a14bc16982dd05720decb8a946310921684a2a97f51b3262549a44849980a5ac4411819110a61a4c424989514d1225e44b9242914f14a42bd968506d1139e27e97290a523ea48d78eb7101a164427381e31c0a17fc19e8552912f614ca45410185ce00fc9d5837b05fa124c080488b995e57bc44848819e464b6ca84435195fe0d44591487f807e13e4406884d2cc5150e113854290fb005c452487ba392449c8514877844a0642438ccbb05a64b24449486d819a301a434c4fd1bd11f4e19c929e827704ec5f3421980e609b401f87d310d221b426f84f91e4a08648c983192a1a0a841bd82dd233a5f340e0486d90d21f4c039826d007e3e1c92392f705c63a241bd8311056a0cf410a486980e609b417395091f0e55ec26f82fb270d2186a9480b090af16ac6c5485394b2230c57a8d6b020e123c7ea4659804a1962424c6d9312a5efc5364845a1321fb2420c5ab2a7520fe2d18da6907b350c2d485ab1ac120b61e1901290432c145818ac90e7a211a40dd6d1289d20662d38da2901b) (ReplayFast.packedGroup 6 0x577c6cb426b912632fc65e85e7197508761d8821d1ace50cc6d0421d884a3d4c149405d8202015c03f821d2f46015c080807f00ba087427d405d80fe015c080821d04d601e402e86f100863e4434281e080bb4c34212945704ae1efc02e829391b20a4c6cd47bf91b60a4c6ce426b80fe015c080821d0f7e09ac36381e183c2515a3dfcb8916ae216c1498b8684d705941358893197e10949ae476584d60ec665f892b198509aeb628d97291e368a10ec52f276256bc1358953043a0ec4aed896e876351941d88b8d10b62e2c5c2872b891e060a1d8c3b1091e3684b628cc284d714bcad7826b136226bc40a893512dd09ae29795af04d61bc47d08f23060e0ae449c8e351976224c65f842525a91bc65648b05160e0a4c423426b8c461b6c31883b10d56123c6d0826b19850ec69a0872711aa0f1c6c7410180ae01fc0808527038e0ec44d8899f136a106435389b70de20af47c6891d049a0172378d817136e267c4d88419136a0e7c21d8b45097e54bc89b87f3090a123ca578f2112390ec629386c306fa149c0e383b109da2d141a8c6a9161a0b9c79182b706320724a84888105f61a34349917f1bce1ba41a843b1864657b47d083b128c9071e8e784fa8203015c03f8101038e26c4bd186a7933e10641918fa1123a3d4c4da41c78d4e071c37882bd1bd51bc6a21841b1ea64c2a0e3cb450d4e071c35486c789f25ca46f546a98c461b6c37584e71ace5f0c6b544e7883623bc7bc8da8838f1a9c1d88b0d05ce4bac0e384df1e460adc0e488812a121a3434982fb1bce1ba4c078351a886001439641c985ce010c1a841c785ce010c0e4956f038e00bc27346a7864614c4ad78fa107622c14583884716062bd42f3c3c703ae45b21d8c613091e36846c9887f11b1040602b807f239e5cf429995af073e4c3c1d884150bce169c6cd82310201179e46d8d9d04624b521a8ce1705fa42b202bc05706a212bcaed9242895f00e497994df04de14b417181e506225fcc15a435180ae01fc1a884af0939141e17395d0895f12bc2d285a90e56361a257c49d2faa00ac01c8f0d2d6216a4257964516c22e845c9893b173512be12296b1007200ac2cf839f0c6218ac3498663095e1b1c07c97291e46220415c81b727e237cc08295130f7d12be3118721073e12642578b2315a62c743548b14895f18c4349848b26364d0466d8db5044a496428387de86a3015c015803906fa01fc77c84af168a0d44a7a83231f424fbc2d489cd1f12249a1a8c3512e0621021a8c6230dd60c8c7d085a910fa122c1a844af80fe015c1be802b00f6473c71694f529320fde35387ec80af12bc02b88692da213f42948ff10b520fda2a1c5431f21015e257807f00ae16a42f389cd213226a22f3c5e70e561d941be86f12bda215a378c72b0de223323b2c72b1b0635d443f88cc8e57106cb818f55168a42644228f9f16451bc66c182931af9179e66d9099196d092e8fe93411965015e257807f0b52015c40f89cd0de2179c4938953043a092a378c979138e1cf44df84f909d2498c125405780ae13e4274926309f613e427492630fda515c2d588f705263722135c257084a50441d18daf078e23aa02bc3f704d6179c4a993b1043a2a645698b2300ae213a2f3cf55263610541df960687ef16946dc8dc519be4c24479421d85ce103c29284ed1f420acc10e85e72a120fdc2208eb10aa912be03f84af0666073c2d4824b03fe0cccae286230db61cac3788fdf0b5636f2257c07f095e13e411d886d0b52092c27c823b08b2215a395c8f70fe22332257c07f095e1cac2d487ed0b5642646c546f189161bc2395c3231f4216a41cf86f109163d5498d887d24f60f1c40f4613a68247f4393892f119112be8e784fb0b5216ac47b8dbd105a372221cc3450693169c68643459d6e5c54b3182dd04cd01fe00e807e863f16a42d588f685d3010c7d241cf80f6073a03fc07f045d0b864e389bf269e207a125c5ab13a908ee751989880ff0c7c03f823b1a85087620798290e5507fe02182e725e5073e137852d043a0c64aeb92b91f1a07fc12586132a5501fe03f81cf04760c7c988883f198a011c27e86311d5221a46ce423b863e5b420e7c07f008e13f418f826f0a5a537c97981cb05c61e4c2bd83690622085c10f904081c70b9c17082e880ff01fc18f883c80ff01fc0e7831f10024c442d48d2119fe038c69441cf80fe0c7c11d96cf04d6073c6b58cc31b52368412b84af0c6a57520e7c26b103209aca2185a7083e3654662978f04ae3674276912911b6075c0e7426b8fda09c4a2b423b863e5b3c18f8345289d086e293804709fe0c8403b823b1f1a086cbb8826b28de0dec16e8efa868b01fc27f831f0b523eb42d58dcf1b16372420f843880ff0d2403f42e185c2051203fc31f00fe4c4418f807f2f29051670b82b680ff479427f83450eca081403f8145125a07864ae8d931b3636840f088d892bb4c3c2d38da311b607846ce407f89fe01fa496d1e5068a16a43f685ab27d237223b2c92d28ad01fe03f92eb1ff5123616e8e16863f0c7c246895a86675d5c0048332891b45544ac43339d6e14a4137832329be4bf4955431f891a0c7c199876519ca33b4673841f12ba09c4645476589f20b043b280470c623aa41388d168ecb1d94647877f0ecb0b04c4c433389f256bc75185310666)))) (q (q (ReplayFast.packedGroup 6 0x330a0f3c057004a01740b9809d03fe0636a2b852b09fa009403d8ebf04de575c95c97d1043e096c0e181cb22fe06340f386931c725a1c9a288d084b709bc03d92b91d7e14ac27e82dd06f6464448041ff89fa4ec4199972916ae188c56486db091e4ab495088712919027629580e509fa009464f807b1d7e09bc0ff82e92bae4ae488597d115d22dcc10f8307116a05949f28ff92092128c3498e87243a0ff470d841508020274028901882e705cc02e89b500ba4b8c0b9c05d069205cc12d842316160a4c6d044238d1e518a12dc1730692017402b825b1bd6515c09dc5332e7a04ea12dc025239e32fc564972909f24e7c65d4173869201742118d4100ba05cc102825b161505ce58581731985108e02e8349314a168427f972916110d2602e8057004a0d24211843908aa36842128da90917095c31195df0e42182a22ac02527623684b628b8c8873108c21c973d198510e66d08425004a330c5c6807b1d7e14cc3118e1d0db6248c126894111b2464cbe84423804a108c07b892b2619108e247892b1712523439382d307860f1446a92c91b1d0ec636d97c286930174a27805d00ae00949d88349239e330c1fb8da1171a0ec46a043f789fe35021a4c05d00ae0d242d093b1004a34fc6cf8b8b09fe0ec6023928d04ae0b4cbb243498b42473c660405d80ba5b4217dc5a50b563742050d5d913cd017602e805701420e04199924309fa39fc17d80250c4644b436d86d1069213f4b948b1d2bda2c548cb8b2686935b948e642fb804a188c89686db25f24732050c0e507550176050805d29e904ee02182e71d4e3c8c0e4813b05f6070202ec0a10fda0174212805701420d240129341214e12241e185ab0d8e36f21a4c02507ed028602e8057093a02841a480a1076216a43478b2287630094311912d0db64be42d283e524c613e4a794349884a0a4c0128f55093502868e780250692028466d8acf09125ca439384f907863322050d1cf004a0284b9484f90b524e7c66640a181422b4a1a4d1cf2f4e122c012934080bb017424e413b857a0b9c021807b1d7e07248bf81c080bb017409d417385ce59c402384ff057a0adc856920b1c2d038e42880e311c904ee2d28da680ff169c655405d80ae01741d584ff2e52126a02ed3b1004a01742d483ab0b4a2e940be84ff008e169494682d31f6a095c6e5405da39e4ec401280010d9216a46548b6109fe4a34169948d090a441c22a911e80af01fc02b817300ba26041a484fd1a160ec409d8659007210e21d8c4fd07625ca456d43b18762342a1a4c07f00ae01744c081731a160d2468584231a0e0ec456d82e70526572464743b1a86633d21a8c03906890ba6137852d1f19090e8fe934119f505ce02b807f00ba26042118d0b06924ec45b381731a0e13f41999729191e2b6c247821da91a0b4c0f0c63105661a4c15c887682e74ec45b391cf191e0a4cb628ada81431b542c0405daf12015e00e807f00ae017405084a482031fbc16840a182e621a40b9810103c2028410e94570d1e37aa11dc5a71ad90876a2b82432619028608081e102e6028411d84ed005608741498d6704d7106c36f421d89da087211dc02b06fa2b247168f9f00f902860b981e109da00ac05041e182e600ac1ed95b0836f089498a417382e60404a2784fd00720df42948eb730660b741338fcf057220820b9c10102e65ac401c802b0b3e25bc4d78227136260540db8507123906de4da839f01d2123c24c82450fbd05ce08096b1005605cc4a5841b036e08ec97586de836f07846d08cc327d2366a0b9c1012d6200ac01c8f0d036e05cc3b2823b05ce24e4a2b90ef1e4505ceb588101007200ac78681b70b3e24e4122817304765314791423b95922c145838947160506de5c48b57170a251c5c34173873e03a424c81651be60ae475e81730f6e1ed42479804820300ac01c837d095e3be4080852709da21245a281b72f4600e41be802b1df20d420dbc4ed06463e840db821d814251920f0c6230db6073ebe1848f0e12359a080d44f095e473c08081b78d4e26c2080c23b09b20c8c7d08531005602845828af52b920ad481e82b90462101c9a840a18c461b6c375872d1ace24ac6b5405d80ba21a403f805700ba028408097a300fe015c02e80a1020206dc05084fd28ae59846cd8b0b044e0ba20dbc07f00ae01740508101036e515c0e7912d1b35073ea199442836f01fc02b805d0142040429594572cc223646cd8da91b4a4c2411385fb1b264c5499c84e9171a29b403c8542820313f41be8e7f0a525ca47f8886902022c14564884726122c0a080c101225a234c6c68d9b0e564e3a080c89319864e2c3958cc0814309bc2968333039e3e345a297a303fe0ccc6f586230db61bac273944280bb015c03f810100ba0874bd1821d03c2515c98681b711b202e405041b784860e7c21d86c704ae10942d38b0d11b635b46ca804305ce2ccc0eb96630fc206dc3e74243884a13b43548b45125635ac36f80050485078629a81e1136220544b789af0e7a56bc4d641e18a6a56bc0f0421d894a0874a30944b04d65194149c257084a3e84183910f0e623daa135c257084a3a8c1cf843b01d25b1424c8b451dee3c640df82b90fc621dc24786931ff2236210ec21d12de44b44d7421d84d60874378426b9f425ca4791830709f20ae44a5826b269a) (q (ReplayFast.packedGroup 6 0xb9ca8d8145110101fe2d08d5e80bb01fc012805d124201120c4c4a308ca45f489740d585da118a03fc04500fe035407981890a0e01043478af0831301043bd8af081ab01fc0c48045008203540ff82e71e460adc15c83070b4e612c6554235a3e6079a0ffc0410475079e21982e72a36549c78b811e81ab0624022804103fe01140c4807f00821dec11d407f808a010403f8d5900ba01140c4807f01aa09c41a440f3808233c206ac04101e63bf436192a305a60ae4678860d11f622fc1a080d514a903ce1f180410ab6356400e804114ce358203fc0e90312011402080f303ce01fc104c5a71ab501fe138807e83cf01dc1908efd0d864a8c33280412a8623ec0ff40f3808a0624020805d07c610ec8f9855b02ca1844104841f0f8600740794189808a01741a791f30312079c11a804119e2086c57841e7808a0174020834f23e6062411a81e719da086c57641e7808a0d3c8f9805d0082062411a83fd0042005c0f3865d15ae28dc08882e72a4d079e2d081e687fb017402283e3069e47cc0c4823507fa3adc30b81290ab5079e0208aef086622f2094c257083e04a40f343fd80822b1410d8c8a846b3adc30b80412b924aac2f483230a620b9c42681bf09b22b5c10b8eeb046a609a0c4c3e3069e156c75b816503120ff40208d590c2e079a1fec04100ae32a20c4c3e3069e156c0b28eb70c2e06240f38209808216846ab41e7883e095c328910f09460c1c2f985f70a464eda0c4c057008260da079c62b0cde17142e380f280bb0114020805d03ce06241048213842634d2104c04107fa0824621972915e108261fe84550a0e01046b08af116fa3c8c185820887fb01041fe8c432e5208ea1fec3fd004a12bc21c804305ce0adc124830706520d64a9181cb205912be1fe807e8313079c0228041095e0622283c041195112be0f3805d008a010410980252bb6009403f804119263a9c19084a3060e4f945bf41e780ba01141a791f3095e150c28381e68a8701044848507870a139e02084b1246e453400491b305db0b9c1768482895f010425784591a6912be02084591211073eae492ab0bd20c8c29881bf039d1166074809d80821f4202ec0450082017404e8d3519e2011422a804108462bc222ac04102762bc204ec09d00ba01140208213008a01041fe81ff008a0104211823a887301045768af30f962a3a211c43305a90ff6020813b0477169c579409d80ba01141a791f30082015c04e8ce515ce086e21982e725d6546ca938eeb023d0276020854d1916007456b82250a0d0176022804100ba02740c4cd3501d2011411d834907ee00740c4821a87ef12cc1ddc04123650d26020828d9956097e2d18ca68477324c75384a3060e04f464984b3043701045be409d808a0174020809d0427169c69b409d81d20104334809c83ff169c679409d813a0074020807f031209c45bc4189808218c4355822527ce1e746ad407f808201fa04ecc931d4e14cc36184a3060e027409ec01d27c902760208b7e80bb01740208cf10a9a34d202ec04100ae2424020854d003a33b4c768c8a80af3adc30b95c90bd20c8c298884d037e40f410b82350c01011604e84a5013a04f40ff821b00ba027410981ff027a011402b8d6b1b4236a4585823b168a0af40c4423babf61b8c6f386c71c4e4c3a109c1ff027a0274109821b89fa0d22109c1ff027a011404e8da116160a4c17395c9198507fe04e944f027a027402b80250426576c0ff4213827a027402e80571ad6084c6d081898312330a109c04500ba015c01283230f6614c45a293c50c62093434992ab039f274c10b413d839e04f427e809d2e5251920e7c045091e015c01291fd00ba0274a22413d808a015c02e809d027a073c11d80250b4e1b1cc228d94839f04f4022809d039e517ca3182932891073e04e813d00ae0c8c7d085312b920ad4426903d0572097c2fc821725ae08d4582413d813a011402e81cf00ae009436a4045813a0a346a08213013a0a3402e8057043635ac02380451b522a5ca408415027a2d1210dc09d051a086c58583f7008e5c9a10dc28d013a017402b821b1ad6011c022c0451985086e02b805d013a0a341098d6b07ee009407480471b4236a420f8a67168a086c6cd84031c260efc1dd4213813a0a341098d4086935ca4585421380ae0274146821300ba011c0228d6a8427084c661428dacc2017404e9445051a0ff4199945e851b015c012805d013a5114146834907fb629402b804700890d2604e945e851b084c69e86230dd65a7a04ec09d0939084e1998212813b015c012809d08b20a3217dc4fd2e51027602b95dd0b52027417d833331750a362d4805d0d29079e69a84ff2e522bfa0c6cd8b066632da0b9c7b312ae572204ec5a9317616a41d5821305f5017602e84a500ae01740b9809d031a079ca27852b09fa0e0401286230c6244b4368870d0d26366caf68d931b4a0f0c9a2971f1f0a002453685b9068a23620f3c05700ba05cc04e818d289a13f4b949463276214ac27e8381004a123c14682b730660c1c004803903ce4f94a648f50851b123c9d884fd07020094169948d03ce00e41a2822513de4ce45c541e78ff21fdc2ea885b25421b640f395ed051a2e2a0f3c85b170a060c5c5418d82e6039402e8d4102e6017407298a4813b015c02e8173013a079c0c681ff8666) (ReplayFast.packedGroup 6 0x9409282e71e420adc12484852b1a1b4c3458145828a3a5c4404125a682121423284a32796044a071c04500ba01bc8f980a1168a015c0718427046a3c8464d85e11919038e022805d00de47cc050805721b61dec1738f231e420adc124848503921f6418c958d03ca1b4c64e868b1101015e0718057004a04946598acf0836019cc498cc880af038c02b8acf04363252071c0e3004a04940fe8f21090a092a0fed2b5158d04960128df5039d038e02b80e300860b9ca8d9527024a323417689f6824b4bac7758433023d038e5638ac331463d5c4ed40a1808a47cc037807f0142121479080e304862b3a071c06f00ba01148f980a1090a3c84230846700fe109409280251e120f0c1e284271d4e038c2d38b150476213a071cb170476038a092c06f008a47cc05084851e421194251846100fe109c7538307024a169c10e412595362b9423d81fc8143011402e806f23e601fc09280a1048609c666d85a719b9090e09d813d8a762c8a050c02523e601fcac686d30db61a2c36480a1084e0b9c44082b704923a5a050c383027601ec09e82430b4e213cadb80a084872144adb95d913d104f6020813d245d0496037812513ca04ec1d94125808a049410e842315a5087609d90d4824b169c092842315a9049609d906480ff48dc8a6854d00120bb404e406f80de0174022812500fe009410e834f048612142478465094609c49e58d8284e301142428465094601741a7802504e1090e0458243130a360a121c9850116200a10ec07f004a0494037805d008a2d1431196c50dd60874242848f08ca360c251960c843b009410e407f824a0174022807f069e090c242848f08ca128c6fe801d04e3123c91686ec848701bc092804500fe0d3c02e808b1bfa0074a1988028117563436b8de5044a3ff203fc12500de0174022807f090a123c2308465094609c46c18d21279611ec0108a7e80ff01740928b4500de01140458243069200841d88d8300fe106c185862c87630ec41feccfb1a460f7e2568e0c87633c5c7664349811621f48fe8802848701740378125168a022c022801d040a0e0c89691fd048635e40468613036f01f47bb412580de03a402e8045008204943348025036e12142478465232a128c1a48ba11f36373a1a4c4252d8a122c5d441b7804a081422c9341174605cea4682d305660adc12482b9060e0ca46fb93e506b2072c251952303860024a80412581d20114020866900de01740228125090a123c2309195069206dc0b98d20869346545b783b108f6626a0dbc01d2d89049622c8125174636dc0b9c4fb003a44b40db8dc2824b109412b958d0dae3a1c6f290e728220ec43928b9d0ade2dc2037c0e900ba01140b9806f024a0d3c1a483df19b63d8c65b43df86423bf4951807707be06243764349955203a41908efd254601dc1a483df890a118406d8fc32a86050a1a4c1891dfa0b4c7718d8319fe10943068eeb074e23343398a60824b0114020806f087605cc02e91f3168a049401286310d260d240e78cdb256a32da1a4c87d090a11942518348839f3adc30b81ce824b049466d8cb71932628c7ab8a32824b015c092848508ca128c00e83498c22059431193e50dd60c1c15a916f069223bc6c184250f8617643e043499b1648b46e74125803a21f203fcd8b1b9e34a4c518a8680df03a402280410cd205cc02e804500fe1214230846508ce128c03780250692336c5b084251c3a0494bdb824d113a463466643499d4e0c1c9f28ba1084a3c241e183c5172608ec432406f808a01fc24284650946118402e817300de0d245b08c9908f641ec51943499d4e0c1c00e834880ff011402e817300de01fc01283df2682336a1efcc931d4e128c1838349a7ca616a09ec467205d01fe022805d02e601bc03f834919b501fe6498ea709460c1c03f813d07632dbc27d8b9a80ff0ec403f94da876301fc5d4406fa39e46542a6806f19b505ce02e804502e603a40c6c48f02e9062677e81891c1905d60208e0d094646ca0b9c175031a017401281730cd9063602e804508b203a402086690b4e063211dd18d091a4b220c6c025091e06349a08cdc831b00946498ea709460c1c32a417582ea063411d865b047605d40c6805d008a0ec41ef84ed1dd6049c6598a27084a6282093c1271f590f7e2d38d7e8763011411d8611008205d40c6843b00ba123c8f98b4502ca0ec42768eeb0b4e3614531802126810ec6bb48d791afe181c3e1423b82ea063402e801d02e7123c0b9824a831b01742478045031a123c11d85a71a460d2600e9340847713ec2d38dc307620074311418da39e15347209341192905d602e8045031a19b4020843b0a6e03a41a78eb702ea2d1430b816504766264659423b891e10943e185c722c506360748045013a0fdc02e8e0b091e01fe00e938d21e2523202ec04500ba13f4b94804107be08ecaee823b00fe011402e85cf031908ee022805d00fe08ec0208cf110d20074020912d1aa508ee0c68041069208ec1f18cf119520ba478b855b14aa12b483d43499ac208ee1998ca8831b06342ea823b008234d211dc25b0a0d06360c6804103fe358203fc04500ba08ec2d3807e86833b1496e407f808201fa12dc4fd22f6096cc08423b808208ecaed8021002e168427e8041117a00e41a28a5284770cccc1b41ff89fa5ca404e4145804a))) (q (ReplayFast.packedGroup 6 0x13f40748ca503fe2ffc31189510b424eea074c20501d203743e2852b309e188c0be86db0cd6040427b93e509460eea080c4fd1ef24d5c20a82d3056e0924ac097330651021e07b80dd09fa0f8cc55801f0836188c70e97b70db6021c1268f79231a304a07bc01f069e03dc20d80dd01d213f408080392cc60b8c16e8267270a1cecad487a682030d3c07b841b0c46021e36d80871ef221e207bc0dd12621f1206ac04501a2302c24780d5166a007c393948d078a0f0c16988732592300a06ac04501a2302c24780d502062fd206ac04501a2302c07b945881a30114a4540a1808a16f202bc99d0b462662022c04500ae049402b90cd0142015c06884fd2e520f2a068c0450706015c05091f301aa081408080d10795040602291f30202139a06ac04500ae028408091f301aa060c0b9811281ab12c48e780d51229044e020896b12320b9cae440a180ae433402280a10252040402b811309fa04f48038351216504f602d8623225a63244a883e5027a023446f413d8b4204f2089c04500ae044c050812902020624012890313150626311912d031202340db895113424ad44dd41b792fe4ad44c341899286268a050c0450226040402b818301421bfc490859a814302841c18173066625a44bc896d091e4b9c4a2926b12e105ce75b861702e5060e02b903282e705cc193896c82e714c495595c9064617a415c81bf068d0286020899b12d625f44c780e301423adc19181cf0c2e54b434984a3228d05164c6838f138104f689689c68227015c86680e9013a0112080c057020213f4b9483cb0226015c86641138252011408088690226081402b834f03fe172c04582e1091e16844e289bd04462072094c04500ae04a209dc3790e0d0406022813b09da3bac02b8101025219d409e85a1139a3d5c487413b808a015c0898101025204ec09e85a1138e273411398a32672243a09ec9cb112e628c010890c8277268c00e912c8253010445b411380ae0114094811309fa5ca448a813386660ba412d80e2822704a402b8045008204ec21d813d022613b4775813312d625e448a897500ce0b9c7918433083225c412482b9101e57bc0eb85c90bae1f3a099c057008a1dec0998766827b015c022891b0ef625b209dc12900ae01142a6813b0846245209dc13b0ecd04a602b8045008204a443484ed1dd604f40a2896b12f225d447e84193141051602280570266433209ec045025215bc02b896d13521be4099c4ed1dd621a422d412980ae0114092812907c6044c02b80450082038c4b58979091e43340718979008225ac2e5808b12ee25c40c1880e8253044c02b8045025224c4174896c8253011402b8113025225b4071c33301c504a60898057008a0e448664125869e4332089c11300ae01140928129004204cc4ba98a311f904ce02b9899219904a602b8125008a4334c4c8326824b011402b8041133625acc4c80a08227015c080896d1352626437c410180ae01142a690cc8143169c4ce408b870606da037c5a11af5015ec29805680bb072c60b4057808a015c27e972900de0d3c174842700ae01bc1748045069e0174050805700de0ba40228931069e0174045810108363834251846308ce5de44f2410180ae01bc174804512620d3c412408b904a106c70684a30dfa255451a98a119c501be022805700de022c071c4fd2e52036e25e83ba8117022c037805709fa5ca412d8426811701bc02b805d008a022c5a28e6f01b6038c41291fd1c1a00942568c9a81c720948fe8e0d0042128c25686fd1469036e00e84fd04de0d04a468f5105a6105415b82490386485418c985e811701bc02b805d04b6022c050c48f1551022e02b806f04b600740b9915a80df011402b84fd2e520174199806f15a60ccc27e97290c8501be0ff833300de1214247846108ca32dc251841b2c9639b2037c4fd2e5205d40ff83331fc9015e02e804500ae0d3c050806f2e520b9c0718c43056e121418d808b05ce0adc18382492e52137c79192eb01b61c247ec86d30dae10043458de522de083c106824d043e089ca8488810ab2079400b88e681b7200c6c1406f8142011402b834f00de01741fb813d0116121423284a304ae044c72d8f4b0bbe171459540a1808a015c1a780db057a038c24280a104e1038e17382b708ca04fc79040a180ba563436b871b0da61a2c212804500ae0d3c03780a101b60af403380e313ca0094440824d0ace209470698930bba333a071c05d2b1a1b4c3458057008a0b9c15b831b1e46092415e92eb08663bac41181011101036e037805d008a015c1a780a101c61214213846100ee036c1908efd254601dc9118fc3040e0b42071c4270312044a050d679188614ccb94842680ff0d6470b832880af01148f9806f00ba015c03f8b4501c6028409240e380ba01fc5a28057040a01148f9806f0706038c09480d180860b9c791951b2a4e0924168807d01a1035602180d482532c8c2d08b2081c73adc30b8293003a04a418b407f80ae081402291f300de017403f80e3027a010c17382d51e46108c15b82492aba0ae4194937b06b204cca9140e3a3e6028633890da80af01148f9806f00ba02845a2805701c6049609e8f21090a04941fe80251e4212141738249056e019c0a2868d1c72379c4a887091ae104968f9877b03cd038e022805d00de47cc050805701c6) (q (ReplayFast.packedGroup 6 0x4b416582b305a6422c26d825904965bcc1168075051208ec34f86971b6616946c7424b89d632ec2d294ea825b099c1a3812d2e1613bc01681a705965c548459641056654fc183824b04de010445988b9111e1cd48288f4484975c2c199834705960acc169802d04b211c412543599fc612721a3c3332e1600b4165908b05663c6418382d3068e09641ac970b080a00b4165908b060e3c6427781a704de0d6c2d293d510c50d6e469889306a308ac9cb87af0d4509667ba82590d3d0d1e27584ef030a0d1c20283510b4a36b466593bd09563d121a3d3d31ac50cce0968135068206a60208e44825b099c1a3812d08e204b41a3970b09de069c125835b0b420ccc16597152c825fe446581a905650d6e096970b068e092c27781a705965c54b2097f905660b4c07f81a91199092e275802d030a4ea4657822b08120b2c125412d868e04d4b85835b21160c1c16582b309de5fe4b209715030a4e6c2758d11192e069c096939703521a9432088ac86b71684096d70b09de04d468d81352e1613bc27583472e2a5fe416582b32c820b4c8458307034e32640d4812d1bb64e5a1a3c359068e0d04b85835b080a4e721adc4eb09de06146c88dad0596007c9eb8f1927790d661a38d690b52361a1a3c3412e1613ac27781a70b4a16841a38d9b1b260b2cb8a908b08060acc78c831d05a618540d488d886a300b465d8d8d0596422c11587af060e1a8c10643498786434a1a3c5a5288d0d0609a97f52f3204d49814333878603fcc2685c925410c9e36786e905790c5e2388cb485f35c2c165966d026e0acc76e955a85db0944a7040ff803203fc7ba42e9803e441431a96a285c307540f342d58c1e241215ec01f080a426a158c1670db21ba48f34293803e0e3a144c075086e0ffa138d08b06465182137d08b063a0c8c1658f1905665c540d442678646422a131c41b219105960b2857084b7007cc2b8913276906a601681a92a7d09660ea83c9189d08d647982351b95092e00f87af0001090e8f881a084770064b434235803251da111c0191f79086e225851a826b069c09a8c6f04363bac2789717008211ec23086fd08a6027c25184d9090a23ec11180bf2dda0f3c11d85a1046a304211dc235182502fe23d846100820df43d883db017e125a11acfdf078e1b4c36b86db0c421b9472a8f491f45088e63780410115087612994b0843704d4637970d29160a22103c4f10832059c36c86e9074648a485141ff890a394a0fed1f1221906be0e581b1035e0b4c126836a826b206c73e8134839f13c401781a51cbe388a09ac1cf10363bac27681ff03fa13a426c847b08c623ec017837d040e3c5c9c287332cfa04e409a82b7056a0b4c3c982b908c6118424284a30082069c10d845304460efc21f844d0162112c12685790d42044c4378be907262faa10dc48500825dfc10d821d04460efc21f844d016209343508c3105b1088e1cb8401089210f41f48de301610876b96801d1dfd086e00e971d1189073e0fe881b08f611842428eeb09da118c25181ff0082081c04f814b219a383400e828d317a073a103c81b08f61184020802f06fa0f6c1cb84490562125a0fec81b11f607f440d971b034e3bac1f1845308f6118426c846303fe23ec01790bb0e8e3e4420583f5040e0e5c39a844b04920acc15b82b9060e56042bc984b2dce2554c1d8e66840f0f6c205839683ff206c7758ee3099507f6205845e83f714cc33b40a3814661b4aae41e78172477c75041cf98622654ac28c311f6e22e20e4c4f103e661920dbd4dd0afd06a60888ef2831b039465f41898a623cfa0c1c04108fd05fe30d817e81a721d40694175803a0be20b9c01f13d904f6abe89d082670dc473b412987020eda092c38304c5044e06e8bec820701345d94045830a0112026c04d010d028e00280a2820300943fa40f786fa3dba076c22b0d05027e04f98b281d30c94b0e40a5a20a39d4b53409f814a027c043835a814b153c04fc511013e0f8c0438452813f03a4076808708a603dc82980ed01ba02942e5841b0a5a021cae483232eae4aac9db8f3123e604c45a497830bea0014004922109465fcc6e98e0d07d6093424286e308c2583c726838d2696027a07bc0dd20a63cc475140e9810e03a422980e32c3103a65d580e9176103b602080ed01ee021c21640f7808203b407b8bc102022f940438baf17a65724169801f0d3a2fac08194a917d9040e0208be52eae1014ae492ab05e6002400282d3010e2ebc1c1926b03522fa430a8bef10de4f3c6d589ff022254c4817410181da01041f740ed926e414c04381fb01d903fe72a895081ef021c02083cf20a603a4076ce9b00aa09ca074c27301c7106c07f40a18a5659e2043c087008a62ca043c0a1008a0104043808b81ba0962043c045010e04ccb0c408789fa5ca40228f1d008a144404380450116414c1c88e9a8117038c10284fd2e52021c02283e30836022c0ba8713090a123cae580ec81c7011406ac34f20a5021e02298b3010e0282068d1411925021e04380450a21021e0688045010e2f5c06e84fd2e522f8406a8bd503fe1db206aca9f031a2f82043c045010e037427e97291e39021e02280dd01aa03a407b808701c614ac00f81ff04b62f3c597862302fa1b6c335810081c7038c5e140f781ba0d3c174892881d303dc043801f01ba) (ReplayFast.packedGroup 6 0x54d406580cf02da042415f86888727010445e416380965b540b1862500820e0c02585a31182295c6ad847728f6417c6aa926b1a99058e02083928253012cb6a812902c60e84ba988628743012cb6a97530b46219a0b1c12916da04a42d18b70825304a402596d502c60e841e7804b2ea620da1e7c3a100965b5431186250c62189c36d86ab0cf60f3c1ea975311e90f56001800506160f54950848508ca583c25186ac879f189c33d817d0cd618cc31886ab0c461b4436d862507060f7459488f51b9a4f848cf83cf1b8d0f76002830b07aa4a8424297e708c90f5618588c71cc64e5c46584a30e3e48e21d0c04b2daa012c1d097532dbd0e861c186230c4a44f44a883c50b4611dc47888e52b5251ec275926b076635fa0b1c04b071a290c0948005071a0e8402596d50c621aac693814f061644e4a488e61049a26240b196948743012cb6a86250c62189c33d904d0742290a1e5cf6d21250e864568d2715c2347c4c483a10616231c251926919f904a64d2812906710f26020828c825304a4c5443b79c162e92199ce0b314d04a61ee81a706660ae41db804b2daa0f2cb6a83e5079244f409483c5119623d41ea88e887cb18ac331913d078a0254b6f43ddaeda069c19982b900960f741c84333a30213ac19943dd80965b543158663071a349c712830b08ce425473143cfa4d636e4b2788e087970e0c311862b0c4a44f44a88663078a5b7c1e588ed012a2e8a1e5d26b0ffe238a1e4c631227a41341e2904686af356c2d18d5686670ad4159835706650ede025836a876714ac84243af875e279214dc269053602c21d8c24720ba06821d7d13d078a5bf21d1c2e51ba90cce194837506520b1c19943979222168c48640f38b4203ca1c9c5a319e50e4652385a314850e362d08ee886d70104ab9435b892e58d21a8c535075d0d1e47a85a711e5026e2d0809a86834334071814a86730104189c28d05ef357c2d38d5c851b16842d18d6084ff007c00d8a4284e3007c00d8a3684b300a40f996f51e1d094e11584072b4d092e6b58d9b14da4e645c6422388160e72107c029216d06362a4818c83ff00a40f994d100ca0bf408d41f5806a01c4055816f262d06760b891e0831b00a40f98f0f07ba46b479a806882e3100471841458da25c7a02cc6310d3e000431f8d41136a364c53681d5078e0aec9f08f7500b2121458582d3020a5582096c253025904de0029236825b08ac13f8fab00a24afa088c6631c4901861e1812c80af0dec001800502e2481476f909e8097422c16582b306ae0634025922b2e8209c47f9404b8496012c020813500ae5b3409a804b04965c2c02b818d21160b2c159835705a60c1c1c1802d13ca5bcc2cd95e50f625d5409b832902220cdc980819d039601840d8869b1bca083c12681fe80af0634125970b09de0b2c0258041028a007c14696f300ae5794baa964903ea3554bef8d3683eb168c69983d51aa105160c6824b21160b2c159835705a65c2c27584ef060e012c0168135030a07d41948339066e037c0ce81110396018498081b10d3e1a6c72a86cf1bca0964b79820f028a0934af281ff816210540ff9634828b088c2d1801f0289096612c85a3199e007c4a84259a76a4d94bba41f584960b2c159802d23f6063484583572e1613ac277830700960614baa967b06260dec0f5819d043e07d4b79820d0d561b3c11185a313824d944e44223938a4d944de41f5904a07d42d18ccf19ae44244bd41f5a76a5dd48848976831b092c84582cb05660d5c025802d031a48ac188953f05ee1cd41bd8ded2c690636125970b21160c1c0208135030a06340fa88a12f261afc64541f5831a012c125970b21160b2c1598357034e00b427591fb06660ca41698307026a06140fa929f0272119424289e50446168c45883ed1a29088e9cd9337115a4e5c6ed8f7483eb0634125970b2116012c16582b306ae069c01684eb23f60ccc194967b070604d439990cd02963ba40718456831b012c125970b21160b2c1598357034e00b427591fb06660ca41698041026a07d494f81390446063412c96e8831b06342d18d4c8447118c2338465090a584c00f8f0b078a23e42d188e083eb59ec15982d300820e0c09a873303ea088c4478259194107d60fa8223ade643320fac2232dce43340fa882486670ddc19b935a80cb06848d68f3500c90be627a85830afa4a7422780b085db1494b3c42899a7a23548cf8d96846f00b4165922b046e0a2475282cc842b08cc0d0829904290b3608e953e851300b41668e79034509c6016837504df045ca9f425b888e45bc8e3424b8096206a11dc9ad250226d2116cd3f11ae2c246d291351b2106360c294352e1505960c68c9e825b0f1444a40c7861612b4739404b834e5c2c26d812d009612c48ca82f9246d012e09691cf005a04b416582b327625c54a9f91fb04e200b4b8584ef09d604b416580c72de608ec1a0908b060e08b402585a5135e10241a8404b93322714072840905da012c4e540c7ae1604b401682cb05660b4c1a0824b04b25c04af2962d0476422c18e93b12e2a0614a9f91fb2d760414088837b00760594aa581eb018d059612d8b571592007c0b2423bae1604b484582cb047609bcb79822f2bca0a2419985a51bbe2352199cddf11d909c6af28129023909be921827084770d04016970b09d6))))) (q (q (q (ReplayFast.packedGroup 6 0x3261d284c91266228a029d6d503525724c3092ab05a60ae40298829147a23fc1e382e080a718c4315869f0cc606c4067814f074a121406491fd00a620420d4c3e32c6a12142d1810991621adc68a406b809601841c184eb0196058c035810901a6058c02596d5074a13242d188ce82130f8cb1a84852b52101470485a3150101ae030816300d604220b1c38309d6032cbab83232b922d24c4c8005249e1b14aab410980960e44079c4c90b463402065c52d210901ae03083cf00965b54bcb86230cc61b6c06784851ea247f46eb84150196168c03540cb87066184094898680d7263469182750a5a0be2030c06b00c22d7c5a9804b01962e041f985a316c5032e5af95a913d5018603580411326012c035936d00c2032c64b8a31074a04241e18cca8197032c025806b26da0184014816301e608040d48a2b075e289a100d36d07e6042451340f382c6012c035936d00c200a40798201035311dcbcb829328f6198c663809509de3cb2079c04b00d64db4030810901e5058e065804b00d632341f989e48197012c035936d00c2032c0b18a31080a04249ce8cca82c7032c025806b26da01840b181a9080a4f3c100c293145506a61c1812902123d8c51741638196012c0358405279e03ce2d18a348197204c035c04100d66204035806100520e0c02580cb16da09fc07982bd09d604a45cf83f305622e02079c06100d6032c025827f16da00a41c18185174e03cc5c090b7127a56ec3908951277a2e441d98b9f0ca62e92079c06100d6032c5b683e301c61014b1a893d090a00d47048b9f01e64e745c840f380520e0c27594d103e63c3c93582c7048e01941828702819701ac025877d019611c41f98b8081970ccc035c06100520104025806b04e2032c6778a5301e6357c49083f31a650416b51864f273103ce18582011a6642dca1489988197012c020806b00c260c4025804104e203cc23b802900825e5ca3d8663012a0ae48c084ef1599031e2d18a5680d7018402580cb018e01ac082816307e6297a0b1c04b080a058c9ce8a7082c700a41c1804b09d604a41588a7c820b012c13f83a50786042449083f31ae501ae03080cb018e012c13f824f00d60fcc67e406b809609fc52186270c960e941df8fe70d3e5e5c331814f018e06140719399273601aa063c04b04fe00a40828163150a031c52f90b70a962432063c04b04fe00a40828163150a0f8c202963528e6031c24286e3043e379c78792ad14e1058e01486231fce25443558921021236ec6b99491216e26f2084d4d103e63c3c15c8162820b349c521830b1fce398c82684ad131242dc67e40cb80c200a40658109020a06a4490804b07e60f562d08a60820b042408286251e65041603080cb0212012c08283f31e510416025810520e906be1bd91f107710416071814f2f2e3f9c1d286270cc61a7c1df864b273201ac27785a11a3501ae835802923020ae416198c9019200d4789810506f601ac764860f063a06ba084c01f02110f3e02590748213012c2d090f281970184014804b01960e3408481a9074f168c1498a748353061431193cf2f2e0a4c36d840108121014331867d012a033c15c8485056a46041d3830709b64ea420a91191c5d042602584eb29a207cc78782b9043e168c08483830c4a11c454083b314c505b62d18a4682c7087c084c14f2f2e0e943138663077e192ca7880c88197012c2d1936a80c3010402596d502c601845aa8b532ea62152030c16300965b5402080cb02c6042402596d5070605b40d4812900c106a6b6a81a911360f141d28a3082db058c02596d502da01861e7806122790f3eb6a8a23111a324415fd79707421ada0b6c1630212012cb6a838309d604a40d49753104e226437392b5057205b444841a994463254bcb8663256a033c64684852e224d044b4416382c606a40209880857b2e4428184b104a311c45c041a980965b5408481630efa5eac1e281a9090a4a8436986c907120e1c2338405229a2e020d4c465232a128c2f78b8082c7042402596d50082058c0d482510726294c7e886310dd61b4434f82bf0082352415e97351a665c444cc42bf8c4a01041c181291aad094608481630352012cb6a804104a260bc020818508ee1894315905f0cc60f3ca3d9277012a5f1c15f8d2c879f18ac331847700820e0c275812924ee025469882bf857205b2128c041132d058e084804b2daa058c1289753057d0ebe2588502874b18ac39383a18cc6121406742bf8706188c15f812912a2238215fc62511d909460b1810900965b544568a43070618ac331824f0252033c24286b71a21093e3128d1e82c7042402596d502c65d4c02596d90c4611dc312862b227a2544331824f28f6389493b88dd05721c8c277816c849f0e0c27581291c4a49dc15c88c902db04dc8c04163809641d408486dd00965b54311862b0db6198c0b180cf090a05b41d240cf829e118423284670946033c7d78e6282db0f1c2d08d1282c718941c18f33025313ac3e341098212456c084804b2daa010409480cb9916223c65380410096289431586630c621a7c7e886d1029e11dc8bc809501960ae40298f808253042402596d5075d042602081292c9204a402596d502c601046af804100960e4c529830b030a18ac73590930cc6093c128814f1cc608a473084a3094e1194231848508ce) (q (ReplayFast.packedGroup 6 0xc8403b818f1dfa488c764837b04660854a838031244a45f49604079864a12d4841933d02c2030a024c4ef035d00f619c8053007a13c40188049096601e42058399087e0fe2024c9a5007a012402980cb009613c4018816123020b0c208976f043e47c418d950f056e01c41698fe3219901260d38383008200f427880c700920d4401882ff23020b0c02980cb009605841ec8399088e14740f6837b01fe543a063c03d00a644441a04049807a13c417f804909ea03ca024c03d09e200c48c0805301960e0c0d383b100921ccc1a040498082125c1b98e8500820e0c23285eb027e05040bf8048818701c4077403d80a6012c0fc803d02220c5c64b403d807a0444061814b1ec637342d38dca8187349c67e8f3b1a3d00f6088838301860324acd80c7009609fc02980cb0706201c4028a4319fa344469280e3131205b445681d5078e44d457080d90e6600f40b7920709460584301915f2c1e0c1c35286e3090a120c10683eb07d2433c79384c3044208a420b810b05ad0326025805301960804063c4710295030e1c1926b00a6069c06180c9018d080613f8cfd1a32038c2038989040203647a3920684030eec0c4c4a31c4105fe218829a8223014c02581f9022105b601492568223012c1c680d32b52052a07fc0710681032627580cb056a0acc18d80ff05be03241bd82ff0e0503fe0f182eb229e0de412340cb858e497a064c19503da497c1bd40c789d64604061c2c700a6012cb0880c3089a10fc1b58f970681030e275838309ea139428a80c30ad615a42278ec901620d02029c053006213c40639181057253ec2338041009603240638041019616845be40cb8082031c029803109e2460415c94fb08ce012c030982e81932dec0308a52818f014c01884f123020b0c16394fb0706012c0d380c9018e032a064c0c900a600c4278804b01961754c018b8102da2d7c4f9811101c6006c2e58ba5127a2e4410080ff1732218c1158407078e1904c268e570c921c447ef841701223cbc243817e82db05b4029803109e2032cc0180c91702012c0c489eb0f222d720c4c053006213c4065980301922e0415898ae82db014c01884f10196600c0648b8102da08040b180e3152505b6065805309e2172c018980301922e04025816301c606242d089f5173624fc00d80ff10ca07541e3862302d906262d08b92822300c408840cb8192032c1db41638b422d82088cb5f040e2e7a079c59707b21452065c3330193014c01884f123020b0c16394fb0706012c0d380f30192031ebab83232b9261840b18009016647cc300818924ca0d8c22e80c72c1e3a12064c053006213c4079980323020ae4a7d84670096044406480cb1462081c0718a7d121a080407f8a77106e004c084424f802a5a4a088c053006213c4079980323020ae4a7d84670082012c0d381111d460634280820100c25e6c1ea80e308f90806291803109e246041618593082210c434081a99d1e37520c6c0312c6d044602980f3006213c4c01804b01960f54bcd80cb0096038c2d0890f01fe04420b6c70d0e2e14342d68f2e822329e441c8f1f0213101c11590d10d7e189c375864b306903fe01884f123020b0c163980702360e8c1bd83db1e2503ce02580d300a6032e01884f129f6119c8c082b900c103260308a5e80d713c40c680372b450186088979680a701841c1806b00a5031e014954d23020b0c1bd405380a60edc199805380c20e0c029806ba0d614c4bab83232b924aac00282c302c603fa029c04b0082014c1388061019201acb6680c714a611c42648d32818f010402580c70196132423b80412f2e51ec3318d2f012a0ae494840cb88ee530a064c05300c20f2406480410096294c26480411a660104202839321a21baca398d5e81930f240208cee80a701841c1804b00a6032483585312eae0c8cae492ab000a0b4c161827f02c602cc0c4836306f608cc10b824d2d31032602980610706012c06580c9005218f406980f304fe0e9426494bd078658d436d8d73279226f2079c27f1312349c52184c90e3233f2064c0cb00a6018402596d5019203cc025829314e103ce1d283c52ddd03260258a4300965b54064979702fa198c33e8de7019e121438481091bae231c1838d1f248a2622065c06100d6012c06980610992018402980cb00965b5407983a5078a232a079c06100a6032c02596d50c461b6c3759635090a1014950947311e9032e264804b2daa188c36d8cfd0c56198c1c184eb0196033c2428dd71a3d014e030838300a600a403580f320d614c419195c925560b0c07fc0b303120d8c1bd8233042e5374c4c40b3a1d2555c92794dd016503ce025806100a601ac07983a700c213240798477009601841c18053005218f403580ff279e51ec14984011ade48d48e340ffab520e5c202841b0b46432453a40f3809605b4030838300a600a431e804b01e60f8cb1a848501fe47f478d40ffa6d60f7c834406b808213aca6881632a9a0b1c161837b06320adc75382e506b5014e030804b2daa01ac02980ff0352473c391913c8353012c02996d503525d4cb6e41a980960184035805301fe5b541d284c90e4503fe0d495c930c24aac16982b90402101412780ff218a106c483424f880a20c4131880a840311dc33341a9ab520e9a029c06b00965b540308053019228e464984b102d9) (ReplayFast.packedGroup 6 0xae491d9243006213c41e985a90b4a12745d29269006a01842339230842f0504025923b03da050406181292486029c07283ab014e00c427883d3070216a430285a5093a36e403a969b1bf2126a0f6c04b0282006c91d4141814e030c278803102524ec401e804b0282066c0ea82b90446119c0ced45100c251520cdd46101ca012cc58945128aa00040cd83d30c8e08ac0ce84a4833736346cd824f11a5060e26098b128c21afca2a8d8d049e366a0a0c01b28a9029e06180a70a6248cc19189050306185c298923306460504bac82b50586066c239418386c657220a0c531064648cc48285752556085c161823302820dea053c0a72486029c084c03d28c1029e08480a709d6030c02581290306534407782c703da137c0e6821d0d6507fe275803503fd08862d2827e830704243598183044204220c1c0c3014e04240948183002200140188235009602f40f34235818600f402581a7040e1acc31282b12fed081e8358ef71e320c9490282c306c20baa0f5d08d056d060e08486b3014e030c094810909d6060c0f5863102ce16942d482351a3d07ae275804b115607ac0b34183814e04240618129040e060c064c0c90d71081e81284470605060e02580c30252060c10383aa8307060c91d4229802a18120f5c1eb247507c618382ad0795042606180a702125344163812909d603bc0f684df039a07c20f6c02909d607b412c41098186029c094803d009604240088031288e515413184c0821307c406180a701c641ac09481cd09be07b41bd83a3021107b627581ed03420a8c1da4109809600f40b680c31dee0b4c83580a70252073427581a71de63ae408441298252001c071906b04e208a41bd427189d607b42e8870283ef5174b4988a4814f00f4129803d014e092a0e6cef7064a4232053c0a70096073413881f7056316a42d2923b174a380c6e241f7856200a4278918303ed09c6053827103990ac6025827124760a6e2d485a50c0a50bc6dc427189e25e220e6c0a7007a012c13881cd0052012c01e84f10902030c77b8f1923060b4c0cd9303082610149be829b147e4a141158fe285370e2c3eb86d1045656ec4d74271807a012ca2a804b007a029c27884c1260606141388a3f08ee100ca11939284e3012c01e80a709e24c0ca2e818504e241849ca42718b4241846cd42639fa218943688d971b3e416c68340a7814e096e01e8253a4865182125c6b3288d07ae7e08604814f012c0f580a72475075601481a503463cdc15a40a78186029c78c801b03a907ae05381ea84530c740a041eb807a030c78c81ea83070054c6041418a520b52053c183014e490a074c40710f5029e0c186b3014e08840c140a781d2060c05386b3005200f40258141045248ea0a0c37f02821a640fbc5a90b4a12746dc8dc503ee3492114c5a9075616943948dca81d303a4921818281d3060c07486b30443012c10ec5a90b4a48ec5d297911b8903a606182c7058614a40c180a70096069c77b80e905a6183c1bd82eb077202f40fac21f06b1060e0c1803d28c207c601e81eb80960736a2a801b288e07342d08d99021a2e2a0e6c01b211e092a0c1c03d288e00f4a3081cd007a029c0c185a11b2236641298d9e8307030c77b82d305860b1c01e8183302639240e58d9b1d9636820c1c029009607ac1dc821f1dae3cd40fa8182839b030c77b82d3007a029c16182c70096069c29480e90c1e0dec17583b9017a087ca308fe309490426a9b81a0814f042405381cd03e20806025923a83e300540eac0010c8e16a42d28d8724862e949cc8dc4839b181408440a782120734a4a804b007a030c08481cd014e0b0c77b82d303aa087499041d59dee069c29480e90c1e0bac05e81f1247507360618109039a080411080131dee0b4c86b81d5297d088602580c31dee0b4c10e80130c4a51f210ec01521ae18940ea94f28403012c0618ef702120b0c0d3852901d2183c17580bd2486079c0fcc04b01e507c600a81e78c62413424e41cd821200f40f3970100960734419883104a620d20e6c01b0399079e0618ef70586012c0d3852901d2183c17580bd2dce00f40f38631209a5d8a0f3c04b0393006c9f58f1e825b51dca254109825a030c0e48e9d007a0ae402581f103ce04246b28a590c8a359a0f3ca29198232f465d8b57197e3f9c030858703aa1c2c2d78508821300f406181c91d3a07c4025810903f21014bbd96671b21042601e80c303923a740f8812d009605b408481e71709042601e810883cf2e1c1298b88821304240648d96825b04b40e44183843a0b62096c0c31dee0b4c74e803d009605b40f88183025a35a46b18a5903ce33d2096c1f9080a185465d8d8d025a363a0c1c3251dee3a74163908d09be060a0fccd031a0a341c1298c8e83e3224c46988c311a2094c46a4059a43e012ca2a801507a601620f3c47729b10726025803d02da1304a2398b1243e07541e381e700b305f43208058835f32b43128d6682db004c00d882e827f3b8c09f416189de149c11c8029034a096c8b8414187a21dca09fd54d031e48cc088c3211dfa488cb98410b870247ba07fc013105503ce2d48f1e81df0b0c8db40e389d60b0c0f881a281b340540be90930cc618cc1cd40c9806213c4a3b40c78392568a061c03d1035014e01884f12a8609f201ec04b00a6032c03c803d1dc6))) (q (ReplayFast.packedGroup 6 0x39402b80c900964df407185230c62189434f8d9f14d2363c58393cf028a10046d091eb298226c2072c0e52486012c07280592daa032407940e581ca016402596d50192030c053803d02124d844498a2919823f44368905f265632ec1608c9e8213012cb6a80a7018600f402586230c4a1b4446a8d9f14d24cac25b818281cb016402596d5019203943bf804b00b20324b6a810901cb016401e80e3191d03260038059007a03240b382530186029c27780ef0052012c072906b216e012418e82b705a60884318869f06da1272072c03d00964df401e80e5316205f46f386310d3e029c27783810766030c053805709de03bc014803d20d642dc024831d056e0b4c1b6823b1239059e02c803d12b10326064800700b2065406180a70a460e8c0a4906b0336100402596d509de0e041d980e5007a06640b3419b86f6165434041998c461b44b419019262634e20b3cd0b1a0607dc67340c980b2012c00380a709de0e041d9803d03ce001c05380c302ce03220cac04b014e13bc1c083b30335059e1b8831d056e103421485931d1d03260d380c9056a419c15b40c9800e016402596d50186029c277906b01920b0c15996d303e10326277837b23e216542068eb2800f001c12d405789de03bc1d1906b0091001e0038057007a030c05384ef01de148c8358049097259b202bc0c3014e001c02b84ef01de032c02483a31dee0b4c01480590096069c10380090442031ea9b85ba80af00f402c800700ae00a406180a709de03bc0658049034e148cb3684a3009605049be944b035e059c37494fd018d015e05380c309de16dc01e80ef019601241d181a70a463bdc1b1966d09460d7c169804b0282081c9be800900ae03240e594470362451c34f40c9805248fc98b405799ea339c6858adb1d2a3d4a003c00700b2029c061803d00ae0b040649243195a32fc6478893154a327a0b2c4192189032602c804b2daa001c07980c8821318947c740c980b2012cb6a8007007a0322071c03d0c4a341a063cd0719ea46244c04057818e015c92140c780b2012c01e805726c2075202bc0590096066c003803d00b2012cb6a8625030629a2003c0a700b2012c071800724d6066c06180a709de16dc003926b0006001401e804b00ae031c11681092d85031e83584ef0b6e0e8c063814985865ee2063c4ef06f647c42ca8eb3089210f408f8493307209a40574057807a029c06184ef0b6e001c935906b000a148c02581a71dee3c64192820705a60b7c0cc819500ae1654a8e8eb31f96100422481490556128c12681b30d3e1ba41f480c681c7030c053852309de059427a80e30b2241ac0fe831d0c1e4d7c15b416582ca01640ce419b833648ea0b2c059007a012c0b28cf51ad6230c6b48d63234a29620b2c03d014e13bc2db805900960426b6a94552606188c20286d1279e5a0c6c840c7818e34aa02cc0a709de00f4025803100b2103cb05405980b2490c084805980b25f54053405982ca016407981f900b1059602c8031025a029c27785b7075607e4318869f014e13bc01880c320d6148c35986df082a059415b82d321ae06cc0e5824d227647c430785f10a8e15fa0b2c523060e0c74735837b23e2093411e951d0bca15fa0a0c32520d6481c038820680b3029cbea8059009600f40b680c98c4a512a02cc0a72faa00f405384ef0b6e62c4018812d007a029c025816d06fa49ac0be80591ad6358c32088c280b300f405380c309de012c0b680310dbe5f9402c841507460324252412d858647ec15940c9818641ac053852306f647c411e8269227654742bf81cb0bca380486b4059807a029c1be926b09de16dc116803d014e13bc2db837d24d600c42d0805911b1031e6b58d691ac6454446140a78186029c8e780c724860424063c04b019248ec064814101e603240638216819300f40259455007a029c06380c9005204b485b8200825b008c98140c98192012c91d80c9018e050410e80f2819303240638141007a012ca2a803d0096517409684eb03d904b606180a70a5e54e401e804b28ba07b2064c1410192031c02596d501e716a42d286251b9503260a080c7007a012ca2e8164818f050405380c3007a069c27892630192031ca368500819304b40a0804b01e60322096c141007a012c0b6803109e204b20a2c0231a7a188c0a2421d80460054ac341ed8c4a060a0b2c0010c4a1b240b241839b1e367c683941d11a905961448d068283012c06180a7030600f42ae81290282490c0b28cbb14523304647971f00463fa20f3d361248607520c1c141030607b4025923b0052029c85b81e7042f008cbc441ed8306050401480a7007a012c0f69455216e008c100c631209a12920f6c03d2605060e0c184d90282030c09480a701ca14bc01e804b033a517426098b1243e188c0be86db0e1a376424841d5998632ec66088932c42323a0c1c25b0306012c91d81d50052060c053801b07a642dc24e41d58306030c0948141033b08040cdc5a90b4a0a6c69241838186029c0a093b1007a012c9be818303aa0ae40ce8a3f28aa069c115800125a2191ca288e31080210248f0901a8307012c0a0803d26fa029c06192630252039429793b10306066c183800521be587483582b5056e0d8c2ba85730ada0b0c0ca83fb06f61124155414183da050405380c309e24ec4025821703aa) (q (ReplayFast.packedGroup 6 0x345dc801d05ea06b4bcb86230c4e198c36d864b019e37c42428c790576375c7d68c7109ea31fa059c1b301662874015800d177200741be82f5035a010462a863d022a2592059c02b001a2ee400e837d05ea06b431e8965016613b463c840701ce319c020847b18aa11bc23040e789da4f5c63c40b39dd606ca006c00d24560b2c1338c870166073c17c40b3801a099c643922b169a0bd40d68c4916b6101437086c90166221c11b8c7d09d631c2059c00d24562d341338c8705ea06b46248b5b0dc21b240f7816118e231e49b28300801b061408880b3110e003418280e68167312417a81ad01662d343d98c8705f20bd40d6804118aa3e741e2870518fd02ce624840501660104b1c8c5481672874624802318ce285ca18400d8222287409f80ef169a053c05984e3001a0e0c9b78a1709021cfa059c02902220c1463c816104720c8c83595c91e1e02ca182ca1d1892008c17a81ad28f65f7c50b430398aa085602081b2822300c42788a1d230253ec15c82c708ce04440c7c0611699044601884f100ee0c840c7821502210bd66428f4f05ea53dc633430198aa010417cc5ab18cd0bd68e785ab190d0b962a68f06844b08949b142e188da451216fc22b239108ce1c1837d06fe08ca16dc3710a150b66637945685af17448bb42d5aafa0b8c98391d106f509861088260859f55f41738f2323460ada160c495077908be143822e857f46b48fd837a844300b42778e8323e208840d042bd802e44b2158c58518e90a6e77382b685334604abe82991e820774a848ab91c550a66abe81dd0072098416585ba85270a1c24e89b2850f09a4866427f863a0c54aca427180360f141d2407da46e12c41c2973b087e110c767952480b70e0c018800f00b6049403e426984d201044cd80410f1a09a613f827104d2021c09291f300960a241438674851341acb858211022d0a1e13f8287139a1e44487428784fe0494134808723e6012c2d0828680973adc83595952afa010c9758f231f425bac173950920ee468c025428784fe272c13480871d6e185c49297bf091e379c70784a3050e5c2c11f953c850f5504486427f84fe09a404385291d560a4c2bb427f84d2021c02d84f1319109c602088b704d206dc297813708b245342339195090a09c425895252dd6021a138c9172c26247a137c4e912c109a64b28263800e31bc04f426183ba533a121c6c1010d088e277957d0446090a12dc48f057508fe277970a840b13bc0d181a5047e565207ec2051859012e07e811f05fa012a0a4c3a3029247c212cc1f11cfd0886277822084a7474c919957d301106de01e9711010d04deb888eab010d00f609b803c822f55f401682cb059901160c280452e22013208ad797074247f2036c07b1d4e0c448bd842930421114224844700da04547728117036d04561888115036f540c0db424f8faa5cf425d4027804e1b0c1308375058a09ba0c8c191110508f61188c788477001c02a42358eaa1da43eb42338902126450b8ab50e8508b653f814f1741088e8f895950bfe45a20bcc3a31f423c8c19a959480173adc0bc800b2b490886aca91f1059d0876043803909b25f6cab5884c8433086404340af80e202ba063c007018e27ea10bcfa71fc23f320c8c5a9111105c611281910d221a4c233864d02e20e72109c3c71f2616fcb4640f3800e03cc5f04207818e515a102c007178231bc6554201800e30446378dba83fb001c02a881a83f3519c0fac5a5032907c627e81f5000e07c20fbc5a9188107d60fa80e50b7907d627e81f1836613f42d281ed8b4231a20f3cc570b4231520eac5a1143d06ce64285a918cd06c62bf844f015d06be1c187b0833b628c7ab8a1c833308c407441958b5232120c1cc6f0425059e63789e4828b053c3a0410db0a6031c00380410b79042e35586930f2d031e06195dd0186031c00381a7021311c422940c381860424003878f013d0426003809f18de4332079cc6f2d9d035618386be8187030c06a80e598de206a06ac0c3018f001ca45800731b1030e00380c300aa37bc06180c7000e0154b028205026a0b6c28982d31046026c0e898b6818f0f8c00381a708a5030e06180c7019331bc6f740c7800e24da061c007034e030c2ad80c9018e31bc229800718de04d406a80e50b42282408697d518310396003813518de0354505810d2faa306a06ac0e30b420352071c01b1415031e09a80c701a60084aed40d580362822064c0070186156c09a80c918de022c2e580d51046038c00385a117de28241278c1081c72fc450582bf1825035663780072dd9032604d97eb018f001c829409b81360d1a061c0c30a3204d400388232bb5030e00380d4814f00cc5e9409588361b6c37585b10e11016671886611c49012e180819e8093006c848403d89e2600a01dc52321e9001e0d380c3014e13bc2918007064648cc11c8d3b249e0adc94a835f05ea0a64a6e8286800f001c02c80c901ca00f492180c3014e015c02584ef01de00a4085906b216e012418e82b705a600ec0fa8f0e8077069c28082210076031a01ec0c3014e039402b84ef0052001c9d88059007a012c9be809526c22d5c5148ac900c20ae40d181cb1496330a04ac04b007a030c00393b101ca01649be80c901c603cca6882b90002189432f8d9f14d202545c440f3807a030c0038059014e) (ReplayFast.packedGroup 6 0x3360788007019a31bc069413d89fe010416040f1839a03c409e82e306320ada0e6c21901e1039e073812589d6077c27c83b508960b5a073c4eb01ce46a4225917681e307d4a33804103ce04940d680f1039e073445d41cf81f23c1a0e6c12508e206b2092c12504a60862073c1db09f2039a0dfc40918a106ce20286eb0da253f484b8f72835f00a414c414788f6051a063c39f018d067622882068337002c0e6402380460b820cac5210335063e088933281c70074071418984c6599209bc52f026d061eab8811082f7002c52e41618126027a0a6c0870f9902e61e280b9241d050e299856482830de41ba8247237504fe0038c6f01b904be58e8b05161e212c24486b680ab001c02a85331a863dfcace412580a601ec09294f71e790496bab85a50b4631aa081c10300822eba004c009008600fc0bd9204822300fc043400d8b4a003207fc263022102f62d08c5680f3006c07f400b80163a8c03c84fd1d6e049402680310445002e3d983250016422cb2080bd00165904192908b009a07e205ec10d18de58a205bc5a11871002e78c8ef705e6002c27782d1067a0cfc1b7812f009a120419280b70a8a02f4038818705d502f6131844f142e08d205bc523025e002c277804d1e323bdc17982d11bba0cf41b787b30a3e10f4175969d017a5aa405b400b8a463c6477b82f30016377496c91668017148c8358f191dee0bcc09f800b1d6e21348f895950342588c0df859d2dc60aaa09fc13f000e04bc9d881ad00a6285c119814104b225942d28c41029a319209fc12f000e3e7c0fc412f896a549203cc4ed025e3bac1a7906b00f104be75184ed06fa0964097802f027e58dc280413f825e13b41e68411220504be78c8ef705e6148c276837d04b25a742ff82d100621044b054127800e07d208cca1f0b4200da07cc0f9022b259409881d50019044600684cf03aa03e600680f9035a38f4a7b803d013e041e112933881f3259420d80f909e261fc04f40f992ca106c07c80110e2503e64b2801b04d5039e8d48516819f137c7e28531007e13c40188eb72cc65ca483596d3057d02b622480ac816f14a40f8857c81535c6404340a38b42014e0d98037801a31240518023143a00dc5dc80532e15028e02980a918fe028c06b8c708147010462a800d071e3122029c053008231540068c49006e2ee4275838f18e1014e006801f1891004e2028fd2801b00dc5dc800d186e0df401880a318f202dc5a681b300820b9462a81ad019e221c0098733129a2592009c0e7019e221c00981b3001a30dc17281ad016e2d340518c79006e2ee455e8e7d143a014c06c812f060e41e44b240e783660b940d680a318f2101c06788870026062206bd6d71e0d033e00681b305ca06b40208c55016e2d3488889650836028c63c8c37080e1c744a78fd90dc2121438790831e5e176c64340b7816e06b417281b2816f06cc01b8bb91cfa287427880a318f200c40068c37230253ec15c84670165028e01b8bb9006213c41be80a918fe148486181f11e0e39f450e918129f641ac15c846700f2063a01bc1f518ce028c01b8021004a28742678c4881470034aed8c36806f003461b8c79044e085462a81f518ce3c1c52e93b7169a00dc0d682e5229a312423398b4806f003461b80a918fe3c1c2948c85044e2da462485cb18e202dc55e80cf110e00ac01b80d701461bf42fa8a1d060e008431483db2ba2072c80640d7815231fc0068c3716d231242e584650147128c05140cf844e084a051c18501f20f6c05190a1143902de0068c3716d231246428227091e02dc7d988870042287437e80bf094638344b240b7801a0af461b40a9803206ca00bc017078a26140d6862f00ef12c47834019801a30dc00c8bb900ee577462440778082315400c8bb905ca06740d64019842a315405481ad00ee31247838019110e065463384b1016e259403a81af22ae520c50e8401082a008c9a340b79e0e02a40d6819518ce12c400c888700ee31242ae80b7157a01f4c3a40b7842a31540068c371e0e02a40d69323169a01dc62496c526aa008c183908b1439006610a8c551e0e02a40d68077189200644b280750366534c8ae4019842a315403b8c49078a006433c40a980ee31240548887016e059418140b780ee101462440a980ee3124202821518aa10640548035005201dc62483e70dc2191c1a48c7103e63c3c10f801f011e02dc03483bf0e0902a618180a9110e259420f80771892003461b801f080a431c933974718e102a603b8c49042a2a9462a4077860601dc443839f006213c4783855d001a30dcb868a1d032a319c01e9181024a53ec0d682b9169a119c0548c79016708ac2038058815300ec2a4850080ef06cc01884f11e0e00f477581ad143a10643b5400d81662d343d98c87060202cc5a687b3190e0c8403b8ee3001a0bd40d680cf1892039c15a8eeb0d86049c7ce9223143a1f34168860118fe035c40b8377067a0cfc20c8abd0232221ca838143020e0d9c05487850f0e17643c140e781662d343d982f9190d033e0598b4d0f66321c06782f88167085462a800d177202cc624802505ea06b40738c672e0625942d59861190d039e0598c49019f0bd40d6800d0b9e2ee2059c00d177202cc44381b3008231540678a1d099e11ecb8b823d08c2591c63840cf8166221c0d9804118aa)))) (q (q (ReplayFast.packedGroup 6 0xc1c02085930116612c00b84ed1dd6010401d85930116024c6378ea300ae020c04082f31d8a01b404480b7011b04440e040898126022400b84ed1dd6010401d859301163a8c02b808301020bcc15c922306f22584291806d050a0b6c07b808d04822d0419d8465090a222c053889504da3322053c5a12bde2272049c089002e13b477580410076164c0458c6f1d46015c041808105e60bf415c9223060e002c0368053011a021c08884470882113c22580f71e5600141b29497090a612c44d95ef1995022600b84ed1dd6010401d859301163a8c02b808301020ae4911830712c2002c5a2806d088e112c1ca84670112294c3488ca6811301b4020984b1291021606389f88107148c7e783150bfe0cf42f8972f0aa5020600b84ed1dd600ec02b804105a20dec15a808301023c8c24b4083802e3a8c232833b08221674aaa4081802e13b4775803b05a20acc15a805706f6148c17f9115082216742aa8551053e0cec1ae846508c603ec233808107b21472040c01709da2584005803b168a3a8c77580410a0205fc04f826301fe014c9398a1280af0dbc1b88eb707460b4488a403b8076063400b403b802e00ec0368031025a41ac2768ea30082140420885930732065421f81a88077005c01880571d45005e2918017047e00ecabe8eb72a4a47c4040833b1f420daa040c4ef22cd00ee00b823f0076007c003805303aa020420283f3035902069e68052807700ec00b823f06d500ee2918017007613bc040802d2a4a3e840a4833b22cd020601d8523002e0e0c86180579d6e088a01dc017000e00ec6238041187a312c11f9525094612c40d6841907d61b8c6f397bf1566015c85287128077005c00385230706430c27e88ba802f01b401d8017029a005c01d8108802f00ec0368c6f0102005c04e81ad00a616844c28c3880fb01b4800401780760204637805300da01042d08c571872261400b81ad00fa2222040c03b18de22ea034c0410179013e95a8c808077021c0888eb7009e185c17d84fd00760d141b5404f9d6e021cb88808d0a46002c02784d909fa02041bb8265010601a40e5957b037618640f282a705720adc7598553060e100421e833b0162118c9808467193a01b402080850112029c440869330961ba464a8c8d2146322a044c06d00821ac40198bf117de3b645f4408580da0104b5686b1006621ba041c44f05421124759406980163adc043808104ca54240bb91d506f20ddc02784fd09b25c44088808d0a465434002808300d2327405884150776110421e984109461554230836b043e119c16682b9010a5ab420e88c5008210741c788b2810b01040428089083a49fc970408980da010405392d51c8902160428add19d23d4c6894085883a49fc6964083887e2182040c04f09fa3adc291806d1c0a213412482b706f60b14a92833b048245a2027c111010e148c1c19833009e099413d884c809f0e0c291811130660b7427290bd2e523adc00580872e222d14049808d0baa14dc02081c5114e087442683e105160ddc14f82a7054a05dc1dd81ef0162057c21e836b3082147c08e80c506760d4c0408751010a1d8c027808302461d72027c7990f121e6c3bc874b01d6013c2504085811202143a2874f0eae1d643a6818105e20cac282984281030d4c3ca80810f161d4c3d5879f0f5213442af858a8103054c04087490eea1d7c0b5877083df05dc058815f087a1d6c3ee87770f5900ee75b84fd1f5209ec8d788a7194a00ec1c1926b03de0bec04383bb1f5209ec2f1818f258e0a7c153843d0a3d07be03681ef18de0434b0c41ef8082014c2d08c57177631cc4448c4b07860d320e7c06d039e3c1a0e8c06d039f04344d241c78526347c68c88ad084a0f1c7b38257192d03460688cfe836708ac20498570a820efc158415d82ba0d0c8d041a7959a354205ac50f0169060e132827706f5056609581ac829b2eb40868bbe828701040f340d1808233c495a8d20819313d493683f10af501b6036814301e2032403d406d80da034403d86230365050e0a185a301e204d4068807b00da0f8c00380410706056431181d3030600ac31e8287029a02545a28d4921da57a20c1c07b01e203440ac81d118de026a0a1c14301a203c403d8c6f00da01040c18dcd256a357a0c1c14301a203c403d8c6f00da01042d0828d256a373a0a1c0d101e201ec63795c50df608042d08dbc81a303c403d8c6f0042034409a80d281a301ec01280c901e101ee0788007013e6184829406d81e2001c0c181c700da027c30f80dc80db071c03d818301e2069c01281430a6608ec1c1809b0d8601b406687b11ef60a1c86d80d1315101b60e380f1047601ec0c181a7004a050c036809a834f03c40e3823b1bde04d406980210a66069c9378ea7060e01ec91c84a30d864cec0f741c781e2001c0e3842f013d071e0788c6f0295025e349869f012d060e0e3804101e2001c0c18be4838f03c411d804105ee03c411d83c8819b03c4003823b0a66033404f81f90115033607880cd0a6608ec0d381cf19263a9cb3c84a3060e37bc0e385a10b461a1c5d441c7838e398c70541c79cc62e920d3c1c7034d07e6020824e83df398cc4541df90a635520d3c0f1034e033464984a31d4e0c1c731823b3151069e29980f1000e069c0fd836f06ea553c2cc41cf83fa03c20e6c9b91689) (q (ReplayFast.packedGroup 6 0x59c6154081801601b40408c3303320562040c01d00da074c09a8c6f0b4628d47f3809680ff01b4198406f82f6012c04e401b8076006c00f800b00de2e3c1e1807f173a06ac128407f8016169c5cd406f82f600ec005883b0016216201dc01b003e102401d806f045602042d1807f0716445c36685890c96379482c8091220a4e5c7fe832d0ac20954187927f06aa1af2040c06f021a08ac01d84090036007c2d1807f0716445c366864b1bca41640489105272e0a3c196834b061e1aec357855704ba3ff404c90c9052101fe1158409003e16cc23a8477014a5a9c38a87170c9a18d40489397065a0d2c31d815480df00ec00d806d02c6002c0368a5d134901262d18cdc8077006c036803b16be012465a932300c733842d38cde809301242339276809300ec00d806d12aa01b467090a916bd00ee204801b003e08aca3d803b0122193438a96a7098a1aac882939706960cbc07686b50bf900ee00f803b2d4e18c438a403b8076615c90887370aae18e42049639003e0f0c024908f20b1012672e822b220a0a3c05d86311ffa1c5432b85408077007c2ed8e5d272d006e00f80630812408c01d808100c6102400d801f08a2119c230848500923e2c1c340498b421024115801f0782188c38b96a700de19343559397061201242c7406f9c62054404840638076020408680a300c611c4037406380c6020400d85a1001602746e3406f8102002c03740638086020401d801b0242007c005806d00ce0b9c12482b7011636c407d832900fe0f0c2e981331e72548ca108a7b00c6053c3d185c10f49022e173972909fa012c0f080dc8103020401d801b003e002c0458dc9045652247d9838f0e2a30a40d98dbc8117020401d801f00165224311838f0d561b440458daf026e11c46be408b803e51ecbef9105233e119c126914d1aea463446640818076007c005810d010206b44c28c7b177608ac08296a3143e18d47e4908a810300ec0868f07003e002cb889195229a09a4242846718f64d0411584092cee32040808c730252058201dc08100da4004053801f001601b4045803b198e0f0c0d5808e8077029c39784090116007c036803b011a5f7c6578b97158d00ee04580a7010204840368f230572012c01d8f010a724e8a025cfa1062a0e8cabe804b02f20dec8f982652a11022e05381370116023e005806d08e232c2045c0a7026e007c04685a10115023603697df196d022e09b806d2fbe32d2040c01b000e01b4238808117a208ec5e140818036017c204801f00da31bc1189213113e01242348a3480bf001c005806d00bd00ee06e82fb1755006e00d806d12a9006e00d800b1075006e185801f08a208ac20493970d561a8c31a864d0d9e1c3c929808f012238c49b2919f070e0e2cb53853f0a82131c1e084670bf60a54230846308f2121425186f50de61bbc31b855709ae590c2c6842102d2182426a400b8186043401d800b1e0e022c277970b0036031c04d8f1f010215bcba98dee810300ec00580c3021a3c1c04580c7013613bcb85801b1e3e034c075814b0102024c04682b921b650f495a822c803703ac2d3800b0b42373404584ef2e16034c01d801b01c64ad40a540e38016030c0868f070116031c04d85a70b4213bcb8580d300760bb42b78ba704e237ba045c0eb0016030c01d806d0066022c2b795dd1bdd022e075803b00da00cc07185a70016168400e80c31b9a0434783814b130a10646f784cf1ea6436c173808a81c703ac01d806d0066002c07e8def099e13ec06980e3029603fc2d192b51b9503fe00580c31ba237d49bc40fd81d600ec03680330016030c0868f07010e26141d6814a81d7002c061810d1e0e0e0c43480eb2b4a37bc360814b130a414a07dc37106ea0ca4911408d801601b41738f23011a092415b82fd065204cc08f408d801601b41738043049261a415b408b8222002c03682b304920adc289966301160c6c09d808c81ef16845a740ebab4a021a063c4ef035d03160368cda8187002c053c06d1349024e791800b01b50236005860322d1022e040808702220214038808306f6060c046808b0569023604080870222002c04681c509b2137c04980af05420aa48b840938016110421e818a811b02040438111011a020c0368eb106d20a94057800b087a45bc28f408d810a01c415b808b816a02268ac83ba810b020c79182e702ae05bca8882490f790206041800b09de55f406591f12b2a0dec04095092e52180c14e870081070c6c75a4081819613bcb85957d23e2565489d836a80af47c4aca81a08077002c19c401780da010412f80fc8017005cbea801709da3bac01d80571d46020c040800b06f23814911830700da021463780530b42570461c4085802e13b47518eeb0076015c041808100160de4702838500da01041c1808b24d60224042808d002a19fc061886a811b02241c2806d008205f404680c304e502365d58bc7179e19044354089870a01b402084510189002e00b84ed1d463bac01d8057010602049118379001611444b08b45070a148c03680410572022404680930482154c19d846308ce029c062cbc10186040a053c0610109024e0468c6f00a60ae40369391016d0236044801709da3a8c775803b00ae020c04082f31d8a148c036808d082248f2044c01709da3a8c775803b00ae020c04082b92446) (ReplayFast.packedGroup 6 0x13a41ec87610a2a0e64220844f015e10d2021c075085602b422f40378082003c00b82dd0042021c40684f900ce0b8c088802f0067136c4268312805f0bfc1bd800f00565df4017851506d6110422793852a0900be21f844d015e5412015c21b07690086092800e80370adc159801981520b0c8d54017805e005a007c041001e006c0868021003200cc01884f123020b1cb86801b001e01040158287006e0c4c12b8eb72b2a44ec10f8299041601e472e402b803200cc040802a8033010400787db0086006c08680450032006c086800f00d1011602480450396006c019800f001601b4020811118620c4c75b81b70c2e012c351870f2392101c485404b841a082c183824d2c3a137c0e240498016010400781a6808b002c020800f034e006c0868041001e00cc0218045017a0062022c041062606dc02285a117de597c699404597e2597c69a4043801e01046ab85a11ab100ce019801b001e002c0208043050e021c0228ce919d633b4678822b0b4e5e34679806f19c901160208033001e010c043801f008a0d5c00580411a9e01bcbef8d30808b007c02080330086021c00782870036002c022805102f601bc0258b77009250fc5754051801601040ef404584ae01043fe82e91a9634b42d3806f1a99010e019801b001e01040218ced1ab2082400f800b0082353cb88817b1a622de44c281050226294402582888087003c0208e45008600cc01f801b001e010402280492e220c4a024c00f0082242a022c00b00820c9c20286ab0e2a01146a682df1aa901164c2800b008201146a28beb00c65dec45c404582f610144c2801f008208acb5193972392193c1838be916ea4e648458a4c8087003c2ea83388067006c007802f80820434010cc5300d2006200dc06d0082264c007c05f001e021c024803300160104010826904ae109400d803109e239f40db843b042e00bc0bd8eb72afa5ddc8358ee523e6057430b959506f644ec1508297035e087c151876f0f761fa43f387eb0f921e843f287812d4a187428284d305de0144266885d021d00be0db808709e201b4021805a8037008401785a1001e017c043801b001601b468881c70072018a017c049001e09a421280330036002c68d8d1304561ee2010c05f001e021c00d80211cfa37ba010c01b1bde017c007806d010e00c400584f102820a6408f802100860b9ca93829b21fd008601884f123020ae4a7d846721b6026cbc280d2801f0114007805d2c0a052c02f8045001e00bc01580dd00924ad401080d280bb017c022800f00560174017c383005e3c4439c8f1680bb208c06e95db006500ae01f83832afa00c4278970d00c61ce47889181023e0b1c0c180db2a123ce4aca400f80be011401f8033001618040bd8eb70c2e020406e800f09b2136cbed8a65241a0874b4e82dd060e057c0c18e23038a208c02e400f80be01140bd808101ba00cc75b803f2b720b741738177001e00140158085011e099406080aa811f381442682b909be07141268e3b1c665752042ce890405003e02f8033008a020406e8eeb2b720b9c16e838329f6003c0dd84e5010a0b441bb81470405021615a85ed0775003e0228eeb00be00cc75b81b702f6020406e800b2b720b9c16e811b070600fc0078177168a01b41228601010a3f3c7028183018202c422082aa810b037415c969d09be071412693f1104613740b8903881033adc00586012afa00c4278906b019e46041bd95952d3a5aba022c01b008a3b542d3804580be0124019801b0102037400580451a3a05d48964045808a0074005912d256a33e2040c05f007e012400d80631dc2020404780850096349a047c00b003600cc02f808f2daa01240498091108622c47a9806f0832228a049cd2900de0342048c0d5056e0b4c6888a43231e2b82047d6d51a36343c454825b15bd020601f80631dc25b542d08def00de4ad467f4063aafa002c036802903ba098416782112fda019202fc08f0102017c00d800b00c600cc2d08f0702b2312c63d8e7d006213c48c08119057253ec233817b01662d3a047c08100be006c03180490066259412b84250b42312c783806d0506002c020803109e200f421d821723021fa492485ad0fcd020602f806301020236005808b8b4231ea040c05f010206b403185a10092017c06e819918e5020600d80330092017c09580dd001601b44b282571e0e02048ca8225090a3ff47b4958c8103259400581ad012a18d4a088c452e0e045203fc00700a5018e029805f821a00ca024c03300360124c2980dc80933d9401bc00b006213c473e94fb08ce00dc2d085a71b7e29f46e6918102f600f415c98af0166360201bc03109e253ec2338e7d001637046e58a7f0b46373c01e918102f6360c15c80b3174100ce036807f009200cc02f803719b2168466d4037800e01b403180b7006d018e2788031001601b44d2803d23020b1c75b95952276087c03185a119a603a465a4063801601b466a80e9196d017e00d806d192e01b42354049803601fc036804900be0614043800b0b4226940628cd52e22066465b405f801601b466c8cd3192e066465a81b713490126024803718de01b4031404980da0124040805f18562594783806d0116283c005806d020d022e2e181310359017e2d1826300da25ec0c4805f084a158a024cc3518de0122040c06d0102))) (q (q (ReplayFast.packedGroup 6 0x16a400180371106013427c84eb24c61fea01bc003216e00a402680a2806747740264019800608ec0869457000616a411d8075070200643d887fa805f0064a2b40218f62006200dc003009a00c439c40178042005c00d802f115e222409a810d00322272017cfb9021a000c2d48893114a04d400c401b8006005c0108037005e000c0108017006e043400d800300ea008400b83e30066114c01b85a900a900de00188d9111208ec18f40178006008403a83810f62006401c801718d204346614017802e00841f1803308a6581403a83810f624dec01b8019007200ec1e1803d143e30e423683890d9e042a01ec23b033900ee62b810d195100e600180a3021a08eca2b4037806e000c01c810d03ed00e600180192d1500de00180f3189500ce1078003000e0642017c5a911050086001804d0e7200a42608003009a00a4302401b8b52224a00bc0170006280c03a83810f620cc400cc61f0199005e001810d0032000c02680170e71006663985a918c5005e0148a02802309e400b400f80060134165826080176184131400984fa4a7a001c00b0012000c13180a680170434001c0030022000c005801b035a006400780530b422da4625400b8006014c005808b0006014c0079017001e000c00d818502e60064113800b00823c1c258914d232a119c242803302021b6c20081bf21025c9200cc00300f9003e0078019000613a406b40198032000c029802f0006405c0108003001203e42a681ac8067006c71c86351f6100be00d802500420e3c0108003001600ec63640218006050a00dc009013e001c001804103ce002404f80070006006c00580530b42312c01d8c7a8037002404f800700060104029801b035a168478380f918ad006e004809f0006001c01e8f068013006c004800700da58640048c6f014e006e086800980060024008c08d00a5002603680032002000c0298011093e000c0ac80031e0e00441f1801b168a000c0048053001e16842e58021111231cc0eb8f5a804300240018053002216841f1801b168a01b40058225017e101c0108a1f0b6616d402c401b8006006a010cf2f0e2e38e429e401b82f63c1a008c011006213c48c08011006213c400180530572006477594fb08ce04640bd806101ed00660018f068023000c0ac8003001600242388c448013000c02990170006014c0018041007602f2001c00f09fa5ca400c82e305ba006c00890370196000c01c811d004200bc1568008805f003c27e97290036004400c9037000606f416e8039023a008417180cb06f606e415a9181030e3b6c26d82a331ca5492010c04121160b2c06f813923650046007801b02f6021c088827b00e2008494e81b10036003c27e9729010e0e0c78883bb09460044050817b082a39b40a5402188625f6200dc00f09fa5ca400d824301b6003c00d808704f63ea4088801905c613f4b94817705ba002c1c18e7f00420d14b8a811d016a078c0af80052f8a0382010c00f0a520e0c27e8e7f0036021c13d801905ba5ca408d802109d24da41dd85eb056a0b441bb9807031d0086007838309fa39fc00d80871f52072c12181112e52002c279901103d2412c7028c9d082a0ae401083bb094637dc78e86231cda1b6c7bc8bfe804337dc288401b801e13f4b94801905ba006c15a80210057098408b802d0fa5008600d801905ba0b8c15a9575001e13f4b94836a8037003c27e97290596008400d89008043003c27e972905960e0c06d8e7f003713c41b54019801e13f4b9491af0566092404382c3002e3adc04182790386065c48080da802f46bc04384fd2b2a4b7c1bd400f801e006c15b82b3002e13e400c4017802e01b40e7813f00a602dc00b81cf027e002c7f58021002e073c09f81ad0056106400d82b7060e253a015c017039e04fc40480528043008411d81d0804300840078f0704de00aa010cf0700360adc1838017001e5c448ca8287090a3dac137802e80370084005803300da006c086801701ba31bc4f2803b1fdd006e00d8033006e00bc00b4037806e0f8c019801b002e3c1c0ac852f09624654143802b090a40ec1d44037802e008406e806d006e04346378825002e008406e803718de0434019806d13ca005c01b810d00da002c7b1803b19a100de0198017003600bc00d80331176006c0d680170042261406e4033802e008406e806d0066043463789a48067005c01080dd0036014c00784e91dd6002c036810703a9008600d800f09d65c2c003806d004201ac1868053002e3c1c2a681ad0b42013a010c01b0042001c00b800f035a13acb85800b00da00ac01788bb080a00cc0f98f0f0052087c9338965006a07fc03280f5258100ce0158017001610140b2803b110900be005806d186600ec615402b802e002c63b803b188d008600d800700ee003c275970b2a49006e007806700560ad404482e305ba0084043880d06f6497c702802f0036136c00780870222019c1dd8043097900ae015802f85ba0bfc0078021010e044403384f909d25ac4022402b85ba0b8c0078021010e20341bd82c9001e019c1b5401b85ba0bfc0078021010e203408882e300ce13e401581e9005d005e019800f002e13e400d4033801e005c27c804105ba0084043880d006e07a417f8033005500de007801705ba0084043811100ce13e417f803709d20116015977d001e) (ReplayFast.packedGroup 5 0x13401884f1002200260018029009a3a0c165800f0011004600181c8800b00cc01b803d000a004401d822f0056007400b800310364acc17382d3003e004c12593b10c4618ac368866f00820f1499580b900462c22020c0030c0a5eac46c9357108d004e00f80128077004401b804705ce04f2008c005007a00cc01b8011005b000c40d827f056d00660c982b28023039c001957d003207c40e182490021006601580032236005c00f822f0c461b4495982b7060e00ec2e683c32e3e008c6cf4005806600dcabe8005000600fc12482b71036060c13f81c0800b000c00c957d007e0b8c15682e7058e060caca837b1f52071426f881b211a066c01c80050182543200cc2e7003200b41b08041033e56540658176808313640018040805b000c00c802d09b201067e28e05103500b601f819f034a06d400280b4803355f400c82e323e10066757800300323c6440d4019805255f40c1803f1e6a41fc1238fc509b2068c00295290155003e110836f09de3a0c016800f05965bac00c402b80065bac165957d056a00ac192881a807b000c4ac403babbe009a01cd57d040a0b1c2778056806f00cc0938003006b001c0f6807e8067000c2de402f821a009e0138029800603c4072807a804f490c00194608033081400c82cc804b41ac7e2957d1d6e0dea010c1f50006519a00ec02904220a6200cc2e3055d005e001895a8017006400581f50032005c30240198016006400184c08033000ca33801780060134108802901de00d40ee800f059e46c498b818305aa0702005c003000e043400c800b05b22f12005c019002e000c039800b003a5b3c40b8020803b000c0058d4300060074005800728b6000c0058007004a1014365930f005e009c2d38da121461b843458033056a488c15c8e3710be366a019c0030b4e368420c800706420732013c003000e002c20286cb261e00bc0138da2805f470c296924504ea0cdca8180c8804f101401293a48043000cace401d8006002ca2140198b5204340038017003200740398020803b205c00e87b1004e5d5cbcc802f10ad007640b801d004e5d5c42b8003004e5d5c27184e1000e00bc5228d290d8612a4c55936f097e0512017c5ab02b62a1a013c00721ca043464c8cb7146611b4a61401d821a001c00e8021979e31bc0ce401d8b5600842d584e309c2001c00586c3004e30a400e8dc927ae62aa010c00b1b150066086889d00160c7a00bc017003200cc086823b00420c7c001823b021a01d41c087b1005d008600180750702330c01088d88067000c01b8c690066236201bc03709d6083c44484f924c60c7a01bc003009a07d200cc0170032)) (q (ReplayFast.packedGroup 3 0x34001803500030024001804d0596000c000804d1db600647e640098006013400e80270006000402682b7005a0c1c959913b043e424c114816c8003000c026837d001e00c4788803f0dee006c27882e3003a0b9c01c80090022005c00580010006009c026837d09e200c401c881b2566009412c801501b2137c30b83072c390006001802707ae04bc000849b04964acc32393991521004600180110099003e001804d001e0046aa881d903b60b8c1bd906b1035003e0078003003a0132007c017001e08bc001804d00620b8c01c84f106fa188c40d86db0dd641ac12c872d2b2a092c76d852f055a07aa007c2e70006) (ReplayFast.packedGroup 1 0x5e00840008003009900060c28027000600140008007021a0a02003c001000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41263 : (runProg 6 (evenMask 217) (s41263,get4 s41263 0) p41263).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1.H4 := by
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
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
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
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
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
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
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
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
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
  have Z1201 := (m.sepC 23 (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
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
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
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
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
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
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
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
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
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
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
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
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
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
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2478 := (m.upC 47 1 [45, 39] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2484 := (m.upC 47 1 [39, 63] (by decide))
  have Z2485 := (m.upC 47 1 [39, 15] (by decide))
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
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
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
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2904 := (m.upC 56 0 [58, 60, 48] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2910 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z6321 := (m.poolC false [12, 40] [15] 0 0 (by decide))
  have Z6323 := (m.poolC false [12, 40] [63] 0 0 (by decide))
  have Z6341 := (m.poolC false [12, 58] [15] 0 0 (by decide))
  have Z6343 := (m.poolC false [12, 58] [63] 0 0 (by decide))
  have Z6465 := (m.poolC false [20, 40] [15] 0 0 (by decide))
  have Z6467 := (m.poolC false [20, 40] [63] 0 0 (by decide))
  have Z6481 := (m.poolC false [20, 57] [15] 0 0 (by decide))
  have Z6557 := (m.poolC false [33, 57] [15] 0 0 (by decide))
  have Z6559 := (m.poolC false [33, 57] [63] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 58] [63] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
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
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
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
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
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
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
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
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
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
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 60] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 60] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 20, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 60] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 60] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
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
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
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
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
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
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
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
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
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
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [40, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 60] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 60] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 60] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 60] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 60] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 60] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 60] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 60] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h3 h5 h6 h9 h50 h57 h70 h73 h89 h104 h122 h123
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u5 := negOk (f:=f) (i:=5) (fun eq => h5 ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mp eq))
  have u6 := posOk (f:=f) (i:=6) ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mpr h6)
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u25 := (R u89 Z1254 89)
  have u32 := Z1625
  have u96 := Z1626
  have u40 := (R u104 Z2030 104)
  have u48 := Z2454
  have u112 := Z2455
  have u111 := (R u112 (R u104 Z2474 104) 112)
  have u110 := (R u112 (R u104 Z2478 104) 112)
  have u108 := (R u112 (R u104 Z2481 104) 112)
  have u128 := (R u112 (R u104 Z2484 104) 112)
  have u80 := (R u112 (R u104 Z2485 104) 112)
  have u49 := Z2488
  have u113 := Z2489
  have u51 := (R u57 (R u49 Z2496 49) 57)
  have u53 := (R u57 (R u49 Z2499 49) 57)
  have u33 := (R u57 (R u49 Z2502 49) 57)
  have u17 := (R u57 (R u49 Z2503 49) 57)
  have u121 := (R u57 Z2893 57)
  have u81 := (R u113 (R u89 (R u65 Z876 65) 89) 113)
  have good : Claims4 f s41263 := ⟨⟨⟨⟨⟨⟨(R (R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17) u33 33),Z6467,(R (R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17) u33 33),(R (R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17) u33 33)⟩,⟨Z1040,Z7207,Z1040,Z1040⟩,⟨Z1924,Z7545,Z1924,Z1924⟩,(R (R (R Z3205 u110 110) u122 122) u128 128)⟩,⟨⟨(R u6 Z261 6),Z6810,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z1196,Z7289,Z1196,Z1196⟩,⟨(R (R Z2187 u110 110) u122 122),(R Z7628 u123 123),(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,Z3449⟩,⟨⟨(R Z562 u73 73),Z7044,(R Z562 u73 73),(R Z562 u73 73)⟩,⟨(R u96 Z1456 96),Z7376,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R Z2626 u123 123),Z7747,(R Z2626 u123 123),(R Z2626 u123 123)⟩,Z3760⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z7130,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z7465 u122 122),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2838,(R Z7812 u122 122),Z2838,Z2838⟩,Z4971⟩⟩,⟨⟨⟨(R u1 Z43 1),Z6748,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u6 Z1098 6),Z7226,(R u6 Z1098 6),(R u6 Z1098 6)⟩,⟨Z1994,(R Z7562 u123 123),Z1994,Z1994⟩,Z3317⟩,⟨⟨(R (R Z326 u3 3) u5 5),Z6839,(R (R Z326 u3 3) u5 5),(R (R Z326 u3 3) u5 5)⟩,⟨(R u96 Z1241 96),Z7312,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u48 Z2261 48),Z7654,(R u48 Z2261 48),(R u48 Z2261 48)⟩,Z3506⟩,⟨⟨Z618,Z7063,Z618,Z618⟩,⟨(R u89 Z1509 89),(R Z7392 u122 122),(R u89 Z1509 89),(R u89 Z1509 89)⟩,⟨(R u113 Z2708 113),(R Z7764 u123 123),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3825⟩,⟨⟨(R Z932 u81 81),Z7146,(R Z932 u81 81),(R Z932 u81 81)⟩,⟨(R (R Z1787 u3 3) u33 33),(R Z7484 u123 123),(R (R Z1787 u3 3) u33 33),(R (R Z1787 u3 3) u33 33)⟩,⟨(R u57 (R u49 Z2895 49) 57),(R Z7828 u123 123),(R u57 (R u49 Z2895 49) 57),(R u57 (R u49 Z2895 49) 57)⟩,Z5107⟩⟩,⟨⟨⟨(R u65 Z127 65),Z6767,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1142 u70 70),Z7253,(R Z1142 u70 70),(R Z1142 u70 70)⟩,⟨(R u112 (R u104 Z2064 104) 112),Z7590,(R u112 (R u104 Z2064 104) 112),(R u112 (R u104 Z2064 104) 112)⟩,Z3352⟩,⟨⟨(R u104 Z389 104),Z6855,(R u104 Z389 104),(R u104 Z389 104)⟩,⟨(R Z1330 u25 25),Z7331,(R Z1330 u25 25),(R Z1330 u25 25)⟩,⟨(R u48 Z2352 48),(R Z7670 u122 122),(R u48 Z2352 48),(R u48 Z2352 48)⟩,Z3614⟩,⟨⟨Z664,Z7081,Z664,Z664⟩,⟨(R u96 Z1558 96),Z7411,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R (R Z2757 u50 50) u53 53),(R Z7780 u123 123),(R (R Z2757 u50 50) u53 53),(R (R Z2757 u50 50) u53 53)⟩,Z4172⟩,⟨⟨(R Z983 u81 81),Z7162,(R Z983 u81 81),(R Z983 u81 81)⟩,⟨Z1820,Z7503,Z1820,Z1820⟩,⟨(R u57 Z3003 57),(R Z7844 u123 123),(R u57 Z3003 57),(R u57 Z3003 57)⟩,Z5290⟩⟩,⟨⟨⟨Z184,Z6789,Z184,Z184⟩,⟨Z1177,(R Z7270 u123 123),Z1177,Z1177⟩,⟨(R (R Z2133 u73 73) u121 121),Z7611,(R (R Z2133 u73 73) u121 121),(R (R Z2133 u73 73) u121 121)⟩,Z3415⟩,⟨⟨(R Z507 u73 73),(R Z6871 u122 122),(R Z507 u73 73),(R Z507 u73 73)⟩,⟨Z1394,(R Z7359 u122 122),Z1394,Z1394⟩,⟨(R u113 Z2513 113),(R Z7686 u122 122),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3661⟩,⟨⟨(R (R (R Z723 u70 70) u80 80) u110 110),Z7100,(R (R (R Z723 u70 70) u80 80) u110 110),(R (R (R Z723 u70 70) u80 80) u110 110)⟩,⟨(R u96 Z1604 96),(R Z7432 u123 123),(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨Z2797,(R Z7796 u123 123),Z2797,Z2797⟩,Z4785⟩,⟨⟨Z1021,Z7182,Z1021,Z1021⟩,⟨(R Z1868 u108 108),(R Z7529 u123 123),(R Z1868 u108 108),(R Z1868 u108 108)⟩,(R u57 Z3124 57),Z5524⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z6623 u123 123),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R (R Z1064 u17 17) u53 53),(R Z7212 u122 122),(R (R Z1064 u17 17) u53 53),(R (R Z1064 u17 17) u53 53)⟩,⟨(R u6 Z1943 6),(R Z7549 u122 122),(R u6 Z1943 6),(R u6 Z1943 6)⟩,Z3225⟩,⟨⟨(R u6 Z267 6),(R Z6816 u123 123),(R u6 Z267 6),(R u6 Z267 6)⟩,⟨Z1200,Z7293,Z1200,Z1200⟩,⟨Z2203,(R Z7632 u123 123),Z2203,Z2203⟩,Z3462⟩,⟨⟨Z579,Z7048,Z579,Z579⟩,⟨Z1474,(R Z7380 u122 122),Z1474,Z1474⟩,⟨(R (R Z2650 u50 50) u51 51),(R Z7751 u122 122),(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩,Z3794⟩,⟨⟨Z895,(R Z7134 u122 122),Z895,Z895⟩,⟨(R (R Z1736 u33 33) u50 50),Z7470,(R (R Z1736 u33 33) u50 50),(R (R Z1736 u33 33) u50 50)⟩,⟨Z2844,(R Z7816 u122 122),Z2844,Z2844⟩,Z5058⟩⟩,⟨⟨⟨(R u65 Z64 65),Z6754,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u6 Z1103 6),Z7231,(R u6 Z1103 6),(R u6 Z1103 6)⟩,⟨(R u104 Z2006 104),(R Z7566 u123 123),(R u104 Z2006 104),(R u104 Z2006 104)⟩,Z3322⟩,⟨⟨Z346,Z6843,Z346,Z346⟩,⟨(R u96 Z1247 96),Z7316,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2312,(R Z7658 u123 123),Z2312,Z2312⟩,Z3522⟩,⟨⟨Z634,Z7067,Z634,Z634⟩,⟨Z1516,(R Z7396 u122 122),Z1516,Z1516⟩,⟨(R u113 Z2718 113),(R Z7768 u123 123),(R u113 Z2718 113),(R u113 Z2718 113)⟩,Z3861⟩,⟨⟨Z941,(R Z7150 u123 123),Z941,Z941⟩,⟨Z1796,(R Z7488 u123 123),Z1796,Z1796⟩,⟨(R u57 (R u49 Z2907 49) 57),(R Z7832 u123 123),(R u57 (R u49 Z2907 49) 57),(R u57 (R u49 Z2907 49) 57)⟩,Z5159⟩⟩,⟨⟨⟨Z139,Z6773,Z139,Z139⟩,⟨(R Z1146 u70 70),Z7257,(R Z1146 u70 70),(R Z1146 u70 70)⟩,⟨(R u112 (R u104 Z2071 104) 112),(R Z7594 u122 122),(R u112 (R u104 Z2071 104) 112),(R u112 (R u104 Z2071 104) 112)⟩,Z3373⟩,⟨⟨(R Z480 u9 9),Z6859,(R Z480 u9 9),(R Z480 u9 9)⟩,⟨(R u89 Z1339 89),Z7336,(R u89 Z1339 89),(R u89 Z1339 89)⟩,⟨(R u48 Z2362 48),Z7674,(R u48 Z2362 48),(R u48 Z2362 48)⟩,Z3632⟩,⟨⟨(R Z669 u73 73),Z7086,(R Z669 u73 73),(R Z669 u73 73)⟩,⟨Z1572,Z7418,Z1572,Z1572⟩,⟨Z2776,(R Z7784 u122 122),Z2776,Z2776⟩,Z4742⟩,⟨⟨(R Z988 u81 81),Z7166,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨Z1834,Z7507,Z1834,Z1834⟩,⟨(R u57 Z3015 57),(R Z7848 u123 123),(R u57 Z3015 57),(R u57 Z3015 57)⟩,Z5332⟩⟩,⟨⟨⟨Z190,Z6793,Z190,Z190⟩,⟨Z1184,Z7274,Z1184,Z1184⟩,⟨Z2138,(R Z7616 u123 123),Z2138,Z2138⟩,Z3422⟩,⟨⟨Z512,(R Z6875 u122 122),Z512,Z512⟩,⟨Z1403,Z7363,Z1403,Z1403⟩,⟨(R u113 Z2551 113),Z7735,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3668⟩,⟨⟨Z739,Z7108,Z739,Z739⟩,⟨(R u96 Z1608 96),Z7447,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨Z2816,(R Z7800 u122 122),Z2816,Z2816⟩,Z4806⟩,⟨⟨Z1025,Z7187,Z1025,Z1025⟩,⟨(R (R (R Z1896 u5 5) u33 33) u53 53),Z7533,(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R (R Z1896 u5 5) u33 33) u53 53)⟩,Z3145,Z5564⟩⟩⟩,⟨⟨⟨⟨Z35,Z6738,Z35,Z35⟩,⟨Z1070,Z7217,Z1070,Z1070⟩,⟨(R u104 Z1962 104),(R Z7554 u122 122),(R u104 Z1962 104),(R u104 Z1962 104)⟩,(R (R (R Z3258 u111 111) u123 123) u128 128)⟩,⟨⟨(R u6 (R Z272 u5 5) 6),Z6821,(R u6 (R Z272 u5 5) 6),(R u6 (R Z272 u5 5) 6)⟩,⟨(R u32 Z1210 32),Z7300,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z2230,Z7646,Z2230,Z2230⟩,Z3493⟩,⟨⟨Z593,Z7052,Z593,Z593⟩,⟨(R u89 Z1497 89),Z7384,(R u89 Z1497 89),(R u89 Z1497 89)⟩,⟨Z2667,(R Z7756 u122 122),Z2667,Z2667⟩,Z3811⟩,⟨⟨(R (R Z908 u17 17) u50 50),Z7138,(R (R Z908 u17 17) u50 50),(R (R Z908 u17 17) u50 50)⟩,⟨Z1755,(R Z7476 u122 122),Z1755,Z1755⟩,⟨Z2867,(R Z7820 u122 122),Z2867,Z2867⟩,Z5091⟩⟩,⟨⟨⟨(R u65 Z71 65),Z6758,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u6 Z1114 6),(R Z7235 u122 122),(R u6 Z1114 6),(R u6 Z1114 6)⟩,⟨(R u104 Z2013 104),Z7571,(R u104 Z2013 104),(R u104 Z2013 104)⟩,Z3326⟩,⟨⟨Z350,Z6847,Z350,Z350⟩,⟨(R (R u89 (R Z1302 u81 81) 89) u121 121),Z7320,(R (R u89 (R Z1302 u81 81) 89) u121 121),(R (R u89 (R Z1302 u81 81) 89) u121 121)⟩,⟨Z2338,Z7662,Z2338,Z2338⟩,Z3564⟩,⟨⟨(R (R Z644 u5 5) u9 9),Z7072,(R (R Z644 u5 5) u9 9),(R (R Z644 u5 5) u9 9)⟩,⟨(R u32 Z1532 32),Z7401,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u113 Z2725 113),Z7772,(R u113 Z2725 113),(R u113 Z2725 113)⟩,Z3874⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z7154,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨Z1808,Z7493,Z1808,Z1808⟩,⟨(R u57 Z2950 57),Z7836,(R u57 Z2950 57),(R u57 Z2950 57)⟩,Z5208⟩⟩,⟨⟨⟨Z160,Z6778,Z160,Z160⟩,⟨Z1160,Z7261,Z1160,Z1160⟩,⟨Z2083,Z7600,Z2083,Z2083⟩,Z3384⟩,⟨⟨Z499,Z6863,Z499,Z499⟩,⟨(R Z1359 u122 122),(R Z7340 u122 122),(R Z1359 u122 122),(R Z1359 u122 122)⟩,⟨(R u48 Z2408 48),Z7678,(R u48 Z2408 48),(R u48 Z2408 48)⟩,Z3641⟩,⟨⟨(R u6 Z679 6),Z7090,(R u6 Z679 6),(R u6 Z679 6)⟩,⟨(R u32 Z1578 32),Z7422,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨Z2781,(R Z7788 u122 122),Z2781,Z2781⟩,Z4758⟩,⟨⟨Z992,(R (R Z7170 u122 122) u123 123),Z992,Z992⟩,⟨Z1848,Z7511,Z1848,Z1848⟩,⟨(R (R (R (R Z3101 u108 108) u122 122) u123 123) u128 128),(R (R Z7852 u122 122) u123 123),(R (R (R (R Z3101 u108 108) u122 122) u123 123) u128 128),(R (R (R (R Z3101 u108 108) u122 122) u123 123) u128 128)⟩,Z5422⟩⟩,⟨⟨⟨(R u65 Z231 65),Z6798,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1188,(R Z7280 u122 122),Z1188,Z1188⟩,⟨Z2150,(R Z7620 u122 122),Z2150,Z2150⟩,Z3428⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z6880,(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨(R u32 Z1432 32),(R Z7368 u123 123),(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u113 Z2558 113),(R Z7739 u123 123),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3710⟩,⟨⟨Z762,Z7112,Z762,Z762⟩,⟨(R u96 Z1644 96),Z7452,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2828,Z7804,Z2828,Z2828⟩,Z4850⟩,⟨⟨Z1030,Z7198,Z1030,Z1030⟩,⟨Z1901,(R Z7537 u123 123),Z1901,Z1901⟩,(R Z3153 u121 121),Z5800⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z6743,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1091 u81 81),Z7221,(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨Z1989,(R Z7558 u122 122),Z1989,Z1989⟩,(R u48 (R u32 Z3274 32) 48)⟩,⟨⟨Z310,Z6825,Z310,Z310⟩,⟨(R u96 Z1232 96),(R Z7305 u123 123),(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R (R Z2241 u111 111) u123 123),(R Z7650 u123 123),(R (R Z2241 u111 111) u123 123),(R (R Z2241 u111 111) u123 123)⟩,Z3500⟩,⟨⟨(R (R Z613 u80 80) u108 108),Z7059,(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,⟨(R u89 Z1503 89),Z7388,(R u89 Z1503 89),(R u89 Z1503 89)⟩,⟨Z2677,(R Z7760 u122 122),Z2677,Z2677⟩,Z3820⟩,⟨⟨Z926,(R Z7142 u122 122),Z926,Z926⟩,⟨Z1761,(R Z7480 u122 122),Z1761,Z1761⟩,⟨Z2873,(R Z7824 u122 122),Z2873,Z2873⟩,Z5096⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z6762 u123 123),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1128,Z7249,Z1128,Z1128⟩,⟨Z2022,(R Z7576 u123 123),Z2022,Z2022⟩,Z3335⟩,⟨⟨(R u6 Z354 6),Z6851,(R u6 Z354 6),(R u6 Z354 6)⟩,⟨Z1307,Z7325,Z1307,Z1307⟩,⟨(R (R Z2343 u110 110) u111 111),Z7666,(R (R Z2343 u110 110) u111 111),(R (R Z2343 u110 110) u111 111)⟩,Z3593⟩,⟨⟨Z654,Z7077,Z654,Z654⟩,⟨(R u96 Z1548 96),Z7407,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2749,Z7776,Z2749,Z2749⟩,Z3881⟩,⟨⟨Z970,Z7158,Z970,Z970⟩,⟨Z1814,(R Z7498 u122 122),Z1814,Z1814⟩,⟨Z2962,(R (R Z7840 u122 122) u123 123),Z2962,Z2962⟩,Z5224⟩⟩,⟨⟨⟨(R Z165 u3 3),Z6785,(R Z165 u3 3),(R Z165 u3 3)⟩,⟨Z1165,Z7265,Z1165,Z1165⟩,⟨(R u57 Z2095 57),Z7606,(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3395⟩,⟨⟨Z503,(R Z6867 u123 123),Z503,Z503⟩,⟨Z1378,Z7354,Z1378,Z1378⟩,⟨(R u113 Z2506 113),(R Z7682 u122 122),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3649⟩,⟨⟨(R (R Z718 u70 70) u80 80),Z7094,(R (R Z718 u70 70) u80 80),(R (R Z718 u70 70) u80 80)⟩,⟨(R u96 Z1600 96),Z7428,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨Z2785,(R Z7792 u123 123),Z2785,Z2785⟩,Z4765⟩,⟨⟨Z1016,Z7175,Z1016,Z1016⟩,⟨(R u104 Z1856 104),Z7525,(R u104 Z1856 104),(R u104 Z1856 104)⟩,Z3109,Z5477⟩⟩,⟨⟨⟨(R u65 Z238 65),(R Z6804 u123 123),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1192,(R Z7285 u123 123),Z1192,Z1192⟩,⟨Z2159,(R Z7624 u122 122),Z2159,Z2159⟩,Z3443⟩,⟨⟨Z556,Z7038,Z556,Z556⟩,⟨(R u96 Z1446 96),Z7372,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u113 Z2605 113),Z7743,(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3756⟩,⟨⟨(R (R Z774 u80 80) u111 111),(R Z7116 u123 123),(R (R Z774 u80 80) u111 111),(R (R Z774 u80 80) u111 111)⟩,⟨(R u96 Z1652 96),Z7457,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨Z2834,Z7808,Z2834,Z2834⟩,Z4906⟩,⟨⟨Z1036,Z7202,Z1036,Z1036⟩,⟨Z1919,Z7541,Z1919,Z1919⟩,Z3158,Z6323⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z6481 u122 122),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1041,Z7209,Z1041,Z1041⟩,⟨Z1930,Z7546,Z1930,Z1930⟩,(R (R (R Z3207 u110 110) u122 122) u128 128)⟩,⟨⟨(R u6 Z262 6),Z6811,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z1197,(R (R Z7290 u122 122) u123 123),Z1197,Z1197⟩,⟨(R (R (R Z2188 u108 108) u110 110) u122 122),Z7629,(R (R (R Z2188 u108 108) u110 110) u122 122),(R (R (R Z2188 u108 108) u110 110) u122 122)⟩,Z3451⟩,⟨⟨(R Z564 u73 73),Z7045,(R Z564 u73 73),(R Z564 u73 73)⟩,⟨(R u96 Z1457 96),Z7377,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2628,Z7748,Z2628,Z2628⟩,Z3763⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z7131,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z7466 u123 123),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2839,(R Z7813 u123 123),Z2839,Z2839⟩,Z5004⟩⟩,⟨⟨⟨(R u1 Z44 1),Z6750,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1100,Z7228,Z1100,Z1100⟩,⟨Z1995,Z7563,Z1995,Z1995⟩,Z3319⟩,⟨⟨Z328,Z6840,Z328,Z328⟩,⟨(R u96 Z1242 96),Z7313,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2295,Z7655,Z2295,Z2295⟩,Z3517⟩,⟨⟨Z621,Z7064,Z621,Z621⟩,⟨(R u89 Z1510 89),(R Z7393 u123 123),(R u89 Z1510 89),(R u89 Z1510 89)⟩,⟨(R u113 Z2712 113),Z7765,(R u113 Z2712 113),(R u113 Z2712 113)⟩,Z3829⟩,⟨⟨(R Z933 u81 81),Z7147,(R Z933 u81 81),(R Z933 u81 81)⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),Z7485,(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨(R u57 (R u49 Z2898 49) 57),Z7829,(R u57 (R u49 Z2898 49) 57),(R u57 (R u49 Z2898 49) 57)⟩,Z5128⟩⟩,⟨⟨⟨(R u65 Z128 65),Z6769,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1143,(R Z7254 u122 122),Z1143,Z1143⟩,⟨(R u112 (R u104 Z2065 104) 112),Z7591,(R u112 (R u104 Z2065 104) 112),(R u112 (R u104 Z2065 104) 112)⟩,Z3357⟩,⟨⟨(R u104 Z398 104),Z6856,(R u104 Z398 104),(R u104 Z398 104)⟩,⟨(R u89 Z1335 89),Z7333,(R u89 Z1335 89),(R u89 Z1335 89)⟩,⟨(R u48 Z2359 48),(R Z7671 u123 123),(R u48 Z2359 48),(R u48 Z2359 48)⟩,Z3615⟩,⟨⟨(R Z665 u73 73),Z7082,(R Z665 u73 73),(R Z665 u73 73)⟩,⟨(R u96 Z1559 96),Z7413,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R (R Z2759 u50 50) u53 53),Z7781,(R (R Z2759 u50 50) u53 53),(R (R Z2759 u50 50) u53 53)⟩,Z4652⟩,⟨⟨(R Z984 u81 81),Z7163,(R Z984 u81 81),(R Z984 u81 81)⟩,⟨Z1821,Z7504,Z1821,Z1821⟩,⟨Z3009,Z7845,Z3009,Z3009⟩,Z5291⟩⟩,⟨⟨⟨Z187,(R Z6790 u122 122),Z187,Z187⟩,⟨Z1178,Z7271,Z1178,Z1178⟩,⟨(R (R Z2134 u73 73) u121 121),Z7612,(R (R Z2134 u73 73) u121 121),(R (R Z2134 u73 73) u121 121)⟩,Z3417⟩,⟨⟨(R Z508 u73 73),(R Z6872 u123 123),(R Z508 u73 73),(R Z508 u73 73)⟩,⟨(R u89 Z1397 89),(R Z7360 u123 123),(R u89 Z1397 89),(R u89 Z1397 89)⟩,⟨(R u113 Z2516 113),(R Z7687 u123 123),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3663⟩,⟨⟨Z724,Z7102,Z724,Z724⟩,⟨(R u96 Z1605 96),Z7433,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R (R Z2810 u51 51) u53 53),Z7797,(R (R Z2810 u51 51) u53 53),(R (R Z2810 u51 51) u53 53)⟩,Z4802⟩,⟨⟨Z1022,Z7184,Z1022,Z1022⟩,⟨Z1871,Z7530,Z1871,Z1871⟩,Z3134,Z5560⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z6731,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R (R Z1065 u5 5) u17 17) u53 53),(R Z7213 u123 123),(R (R (R Z1065 u5 5) u17 17) u53 53),(R (R (R Z1065 u5 5) u17 17) u53 53)⟩,⟨(R u104 Z1951 104),(R Z7550 u123 123),(R u104 Z1951 104),(R u104 Z1951 104)⟩,Z3234⟩,⟨⟨(R u6 (R Z268 u5 5) 6),Z6817,(R u6 (R Z268 u5 5) 6),(R u6 (R Z268 u5 5) 6)⟩,⟨Z1201,Z7295,Z1201,Z1201⟩,⟨Z2204,Z7643,Z2204,Z2204⟩,Z3488⟩,⟨⟨Z580,Z7049,Z580,Z580⟩,⟨Z1486,(R Z7381 u123 123),Z1486,Z1486⟩,⟨(R (R Z2651 u50 50) u51 51),(R Z7752 u123 123),(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,Z3799⟩,⟨⟨(R Z904 u17 17),(R Z7135 u123 123),(R Z904 u17 17),(R Z904 u17 17)⟩,⟨(R (R Z1737 u33 33) u50 50),(R Z7471 u122 122),(R (R Z1737 u33 33) u50 50),(R (R Z1737 u33 33) u50 50)⟩,⟨(R Z2864 u40 40),(R Z7817 u123 123),(R Z2864 u40 40),(R Z2864 u40 40)⟩,Z5064⟩⟩,⟨⟨⟨(R u65 Z65 65),Z6755,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u6 Z1105 6),Z7232,(R u6 Z1105 6),(R u6 Z1105 6)⟩,⟨(R u104 Z2007 104),Z7568,(R u104 Z2007 104),(R u104 Z2007 104)⟩,Z3323⟩,⟨⟨Z347,Z6844,Z347,Z347⟩,⟨Z1250,(R Z7317 u122 122),Z1250,Z1250⟩,⟨Z2313,Z7659,Z2313,Z2313⟩,Z3524⟩,⟨⟨(R (R Z639 u5 5) u9 9),Z7068,(R (R Z639 u5 5) u9 9),(R (R Z639 u5 5) u9 9)⟩,⟨(R u32 Z1521 32),(R Z7397 u123 123),(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u113 Z2719 113),Z7769,(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3866⟩,⟨⟨(R (R Z957 u3 3) u17 17),Z7151,(R (R Z957 u3 3) u17 17),(R (R Z957 u3 3) u17 17)⟩,⟨Z1797,Z7489,Z1797,Z1797⟩,⟨(R u57 (R u49 Z2910 49) 57),Z7833,(R u57 (R u49 Z2910 49) 57),(R u57 (R u49 Z2910 49) 57)⟩,Z5161⟩⟩,⟨⟨⟨Z141,Z6774,Z141,Z141⟩,⟨(R Z1147 u70 70),Z7258,(R Z1147 u70 70),(R Z1147 u70 70)⟩,⟨(R u112 (R u104 Z2073 104) 112),(R Z7595 u123 123),(R u112 (R u104 Z2073 104) 112),(R u112 (R u104 Z2073 104) 112)⟩,Z3375⟩,⟨⟨(R Z481 u9 9),(R Z6860 u122 122),(R Z481 u9 9),(R Z481 u9 9)⟩,⟨(R u89 Z1341 89),Z7337,(R u89 Z1341 89),(R u89 Z1341 89)⟩,⟨(R u48 Z2363 48),(R Z7675 u122 122),(R u48 Z2363 48),(R u48 Z2363 48)⟩,Z3633⟩,⟨⟨(R Z670 u73 73),Z7087,(R Z670 u73 73),(R Z670 u73 73)⟩,⟨(R u32 Z1574 32),Z7419,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨Z2777,(R Z7785 u123 123),Z2777,Z2777⟩,Z4753⟩,⟨⟨Z989,(R Z7167 u122 122),Z989,Z989⟩,⟨(R Z1843 u40 40),Z7508,(R Z1843 u40 40),(R Z1843 u40 40)⟩,⟨Z3018,(R (R Z7849 u122 122) u123 123),Z3018,Z3018⟩,Z5337⟩⟩,⟨⟨⟨Z191,Z6794,Z191,Z191⟩,⟨Z1185,(R Z7275 u122 122),Z1185,Z1185⟩,⟨Z2144,Z7617,Z2144,Z2144⟩,Z3424⟩,⟨⟨Z519,(R Z6876 u123 123),Z519,Z519⟩,⟨(R Z1411 u123 123),Z7365,(R Z1411 u123 123),(R Z1411 u123 123)⟩,⟨(R u113 Z2552 113),Z7736,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3670⟩,⟨⟨Z747,Z7109,Z747,Z747⟩,⟨Z1624,Z7449,Z1624,Z1624⟩,⟨Z2817,(R Z7801 u123 123),Z2817,Z2817⟩,Z4812⟩,⟨⟨Z1027,Z7190,Z1027,Z1027⟩,⟨(R (R (R Z1897 u5 5) u33 33) u53 53),Z7534,(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R (R Z1897 u5 5) u33 33) u53 53)⟩,Z3147,Z5565⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z6740,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z1082,Z7218,Z1082,Z1082⟩,⟨(R (R Z1975 u70 70) u110 110),(R Z7555 u123 123),(R (R Z1975 u70 70) u110 110),(R (R Z1975 u70 70) u110 110)⟩,(R (R (R Z3260 u111 111) u123 123) u128 128)⟩,⟨⟨Z300,Z6822,Z300,Z300⟩,⟨(R u32 Z1216 32),Z7302,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R (R (R Z2236 u108 108) u111 111) u123 123),Z7647,(R (R (R Z2236 u108 108) u111 111) u123 123),(R (R (R Z2236 u108 108) u111 111) u123 123)⟩,Z3495⟩,⟨⟨Z594,Z7054,Z594,Z594⟩,⟨(R u89 Z1498 89),(R Z7385 u122 122),(R u89 Z1498 89),(R u89 Z1498 89)⟩,⟨Z2673,(R Z7757 u123 123),Z2673,Z2673⟩,Z3813⟩,⟨⟨Z920,Z7139,Z920,Z920⟩,⟨Z1756,(R Z7477 u123 123),Z1756,Z1756⟩,⟨(R u104 Z2869 104),(R Z7821 u123 123),(R u104 Z2869 104),(R u104 Z2869 104)⟩,Z5092⟩⟩,⟨⟨⟨(R Z87 u70 70),Z6759,(R Z87 u70 70),(R Z87 u70 70)⟩,⟨Z1122,(R Z7236 u123 123),Z1122,Z1122⟩,⟨Z2015,Z7573,Z2015,Z2015⟩,Z3327⟩,⟨⟨Z351,Z6848,Z351,Z351⟩,⟨(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121),Z7322,(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121)⟩,⟨Z2339,Z7663,Z2339,Z2339⟩,Z3568⟩,⟨⟨Z646,Z7073,Z646,Z646⟩,⟨(R u32 Z1535 32),Z7402,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u113 Z2726 113),(R Z7773 u122 122),(R u113 Z2726 113),(R u113 Z2726 113)⟩,Z3875⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),(R Z7155 u122 122),(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨Z1809,Z7494,Z1809,Z1809⟩,⟨(R u57 Z2952 57),(R Z7837 u122 122),(R u57 Z2952 57),(R u57 Z2952 57)⟩,Z5213⟩⟩,⟨⟨⟨Z161,Z6779,Z161,Z161⟩,⟨Z1161,(R Z7262 u122 122),Z1161,Z1161⟩,⟨Z2084,Z7601,Z2084,Z2084⟩,Z3385⟩,⟨⟨Z500,Z6864,Z500,Z500⟩,⟨Z1360,(R Z7341 u123 123),Z1360,Z1360⟩,⟨(R u48 Z2411 48),(R Z7679 u122 122),(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z3642⟩,⟨⟨(R u6 Z680 6),Z7091,(R u6 Z680 6),(R u6 Z680 6)⟩,⟨(R u32 Z1581 32),Z7424,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨Z2782,(R Z7789 u123 123),Z2782,Z2782⟩,Z4759⟩,⟨⟨Z993,(R Z7171 u122 122),Z993,Z993⟩,⟨(R u104 Z1850 104),Z7522,(R u104 Z1850 104),(R u104 Z1850 104)⟩,(R (R (R Z3103 u108 108) u123 123) u128 128),Z5426⟩⟩,⟨⟨⟨(R u65 Z232 65),Z6799,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1189,(R Z7281 u123 123),Z1189,Z1189⟩,⟨Z2151,(R Z7621 u123 123),Z2151,Z2151⟩,Z3430⟩,⟨⟨(R (R Z538 u3 3) u9 9),(R (R Z6881 u122 122) u123 123),(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨(R u96 Z1440 96),Z7369,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R Z2574 u122 122),Z7740,(R Z2574 u122 122),(R Z2574 u122 122)⟩,Z3712⟩,⟨⟨(R Z771 u80 80),Z7113,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u96 Z1645 96),Z7454,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨Z2830,(R Z7805 u122 122),Z2830,Z2830⟩,Z4869⟩,⟨⟨Z1031,(R Z7199 u122 122),Z1031,Z1031⟩,⟨Z1906,Z7538,Z1906,Z1906⟩,(R Z3154 u121 121),Z5831⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z6744,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨(R Z1093 u81 81),Z7223,(R Z1093 u81 81),(R Z1093 u81 81)⟩,⟨Z1990,(R Z7559 u123 123),Z1990,Z1990⟩,(R u48 (R u32 Z3280 32) 48)⟩,⟨⟨(R (R Z321 u3 3) u5 5),(R Z6826 u122 122),(R (R Z321 u3 3) u5 5),(R (R Z321 u3 3) u5 5)⟩,⟨(R u96 Z1235 96),Z7306,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u48 Z2247 48),Z7651,(R u48 Z2247 48),(R u48 Z2247 48)⟩,Z3501⟩,⟨⟨(R (R Z614 u80 80) u108 108),Z7060,(R (R Z614 u80 80) u108 108),(R (R Z614 u80 80) u108 108)⟩,⟨(R u89 Z1504 89),(R Z7389 u122 122),(R u89 Z1504 89),(R u89 Z1504 89)⟩,⟨Z2678,(R Z7761 u123 123),Z2678,Z2678⟩,Z3821⟩,⟨⟨Z927,(R Z7143 u123 123),Z927,Z927⟩,⟨Z1762,(R Z7481 u123 123),Z1762,Z1762⟩,⟨(R u104 Z2878 104),(R Z7825 u123 123),(R u104 Z2878 104),(R u104 Z2878 104)⟩,Z5099⟩⟩,⟨⟨⟨(R u65 Z118 65),Z6763,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1130,Z7250,Z1130,Z1130⟩,⟨(R Z2029 u111 111),Z7577,(R Z2029 u111 111),(R Z2029 u111 111)⟩,Z3337⟩,⟨⟨(R Z378 u40 40),Z6852,(R Z378 u40 40),(R Z378 u40 40)⟩,⟨Z1325,Z7328,Z1325,Z1325⟩,⟨(R (R Z2344 u110 110) u111 111),Z7667,(R (R Z2344 u110 110) u111 111),(R (R Z2344 u110 110) u111 111)⟩,Z3594⟩,⟨⟨Z658,Z7078,Z658,Z658⟩,⟨(R u96 Z1549 96),(R Z7408 u122 122),(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2750,Z7777,Z2750,Z2750⟩,Z3882⟩,⟨⟨Z971,Z7159,Z971,Z971⟩,⟨Z1815,(R Z7499 u123 123),Z1815,Z1815⟩,⟨Z2965,(R Z7841 u122 122),Z2965,Z2965⟩,Z5227⟩⟩,⟨⟨⟨Z179,Z6786,Z179,Z179⟩,⟨Z1167,Z7267,Z1167,Z1167⟩,⟨(R (R Z2105 u9 9) u33 33),Z7608,(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,Z3397⟩,⟨⟨Z504,Z6868,Z504,Z504⟩,⟨Z1380,Z7355,Z1380,Z1380⟩,⟨(R u113 Z2507 113),(R Z7683 u123 123),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3651⟩,⟨⟨(R (R (R Z719 u70 70) u80 80) u110 110),Z7095,(R (R (R Z719 u70 70) u80 80) u110 110),(R (R (R Z719 u70 70) u80 80) u110 110)⟩,⟨(R u96 Z1601 96),Z7429,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨Z2786,Z7793,Z2786,Z2786⟩,Z4767⟩,⟨⟨Z1017,Z7176,Z1017,Z1017⟩,⟨(R u104 Z1857 104),Z7526,(R u104 Z1857 104),(R u104 Z1857 104)⟩,(R u57 Z3112 57),Z5479⟩⟩,⟨⟨⟨(R u65 Z239 65),Z6805,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1193,Z7286,Z1193,Z1193⟩,⟨Z2171,(R Z7625 u123 123),Z2171,Z2171⟩,Z3445⟩,⟨⟨Z557,Z7039,Z557,Z557⟩,⟨(R u96 Z1450 96),Z7373,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u113 Z2613 113),Z7744,(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3757⟩,⟨⟨(R (R Z775 u80 80) u111 111),Z7117,(R (R Z775 u80 80) u111 111),(R (R Z775 u80 80) u111 111)⟩,⟨(R (R u96 (R Z1658 u80 80) 96) u128 128),(R Z7458 u122 122),(R (R u96 (R Z1658 u80 80) 96) u128 128),(R (R u96 (R Z1658 u80 80) 96) u128 128)⟩,⟨Z2835,(R Z7809 u122 122),Z2835,Z2835⟩,Z4923⟩,⟨⟨Z1037,Z7203,Z1037,Z1037⟩,⟨Z1920,Z7542,Z1920,Z1920⟩,Z3163,(R Z6341 u123 123)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R Z6557 u122 122),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1042,Z7210,Z1042,Z1042⟩,⟨(R u6 Z1931 6),Z7547,(R u6 Z1931 6),(R u6 Z1931 6)⟩,(R (R (R Z3210 u110 110) u122 122) u128 128)⟩,⟨⟨(R u6 Z263 6),Z6813,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z1198,(R Z7291 u122 122),Z1198,Z1198⟩,⟨Z2189,(R (R Z7630 u122 122) u123 123),Z2189,Z2189⟩,Z3456⟩,⟨⟨Z565,Z7046,Z565,Z565⟩,⟨(R u96 Z1458 96),Z7378,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2645,Z7749,Z2645,Z2645⟩,Z3764⟩,⟨⟨Z883,Z7132,Z883,Z883⟩,⟨Z1712,Z7468,Z1712,Z1712⟩,⟨Z2840,Z7814,Z2840,Z2840⟩,Z5034⟩⟩,⟨⟨⟨(R u1 Z45 1),Z6751,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u6 Z1101 6),Z7229,(R u6 Z1101 6),(R u6 Z1101 6)⟩,⟨Z1996,(R (R Z7564 u122 122) u123 123),Z1996,Z1996⟩,Z3320⟩,⟨⟨Z343,Z6841,Z343,Z343⟩,⟨(R u96 Z1244 96),Z7314,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2310,Z7656,Z2310,Z2310⟩,Z3519⟩,⟨⟨Z622,(R Z7065 u122 122),Z622,Z622⟩,⟨(R u89 Z1511 89),Z7394,(R u89 Z1511 89),(R u89 Z1511 89)⟩,⟨(R u113 Z2713 113),(R (R Z7766 u122 122) u123 123),(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3830⟩,⟨⟨(R Z934 u81 81),Z7148,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R Z7486 u122 122) u123 123),(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨(R u57 (R u49 Z2901 49) 57),(R (R Z7830 u122 122) u123 123),(R u57 (R u49 Z2901 49) 57),(R u57 (R u49 Z2901 49) 57)⟩,Z5154⟩⟩,⟨⟨⟨(R u65 Z129 65),Z6771,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z1144 u70 70),(R Z7255 u123 123),(R Z1144 u70 70),(R Z1144 u70 70)⟩,⟨(R u112 (R u104 Z2067 104) 112),Z7592,(R u112 (R u104 Z2067 104) 112),(R u112 (R u104 Z2067 104) 112)⟩,Z3359⟩,⟨⟨Z459,Z6857,Z459,Z459⟩,⟨(R u89 Z1336 89),Z7334,(R u89 Z1336 89),(R u89 Z1336 89)⟩,⟨(R u48 Z2360 48),Z7672,(R u48 Z2360 48),(R u48 Z2360 48)⟩,Z3617⟩,⟨⟨(R Z666 u73 73),Z7083,(R Z666 u73 73),(R Z666 u73 73)⟩,⟨(R u96 Z1560 96),Z7414,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨Z2772,Z7782,Z2772,Z2772⟩,Z4733⟩,⟨⟨(R Z985 u81 81),(R Z7164 u122 122),(R Z985 u81 81),(R Z985 u81 81)⟩,⟨Z1822,Z7505,Z1822,Z1822⟩,⟨(R u57 Z3011 57),(R (R Z7846 u122 122) u123 123),(R u57 Z3011 57),(R u57 Z3011 57)⟩,Z5309⟩⟩,⟨⟨⟨Z188,(R Z6791 u123 123),Z188,Z188⟩,⟨Z1180,Z7272,Z1180,Z1180⟩,⟨(R (R Z2135 u73 73) u121 121),Z7614,(R (R Z2135 u73 73) u121 121),(R (R Z2135 u73 73) u121 121)⟩,Z3418⟩,⟨⟨(R Z509 u73 73),Z6873,(R Z509 u73 73),(R Z509 u73 73)⟩,⟨(R u89 Z1398 89),Z7361,(R u89 Z1398 89),(R u89 Z1398 89)⟩,⟨(R (R u113 (R Z2521 u81 81) 113) u121 121),Z7733,(R (R u113 (R Z2521 u81 81) 113) u121 121),(R (R u113 (R Z2521 u81 81) 113) u121 121)⟩,Z3665⟩,⟨⟨Z735,(R Z7104 u122 122),Z735,Z735⟩,⟨(R u96 Z1606 96),Z7444,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R Z2812 u51 51),Z7798,(R Z2812 u51 51),(R Z2812 u51 51)⟩,Z4803⟩,⟨⟨Z1023,(R Z7185 u122 122),Z1023,Z1023⟩,⟨(R (R Z1893 u5 5) u33 33),Z7531,(R (R Z1893 u5 5) u33 33),(R (R Z1893 u5 5) u33 33)⟩,Z3135,Z5562⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z6734,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R (R Z1067 u5 5) u17 17) u53 53),Z7214,(R (R (R Z1067 u5 5) u17 17) u53 53),(R (R (R Z1067 u5 5) u17 17) u53 53)⟩,⟨(R u104 Z1953 104),Z7551,(R u104 Z1953 104),(R u104 Z1953 104)⟩,Z3235⟩,⟨⟨(R u6 (R Z269 u5 5) 6),Z6819,(R u6 (R Z269 u5 5) 6),(R u6 (R Z269 u5 5) 6)⟩,⟨(R u32 Z1206 32),Z7297,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z2205,Z7644,Z2205,Z2205⟩,Z3489⟩,⟨⟨Z590,(R Z7050 u122 122),Z590,Z590⟩,⟨(R Z1488 u25 25),Z7382,(R Z1488 u25 25),(R Z1488 u25 25)⟩,⟨(R (R Z2652 u50 50) u51 51),Z7753,(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,Z3800⟩,⟨⟨(R (R Z906 u17 17) u50 50),Z7136,(R (R Z906 u17 17) u50 50),(R (R Z906 u17 17) u50 50)⟩,⟨Z1752,(R Z7472 u123 123),Z1752,Z1752⟩,⟨(R Z2865 u40 40),Z7818,(R Z2865 u40 40),(R Z2865 u40 40)⟩,Z5085⟩⟩,⟨⟨⟨(R u65 Z69 65),Z6756,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u6 Z1112 6),Z7233,(R u6 Z1112 6),(R u6 Z1112 6)⟩,⟨(R u104 Z2009 104),Z7569,(R u104 Z2009 104),(R u104 Z2009 104)⟩,Z3324⟩,⟨⟨Z348,(R Z6845 u122 122),Z348,Z348⟩,⟨(R u89 Z1281 89),(R Z7318 u123 123),(R u89 Z1281 89),(R u89 Z1281 89)⟩,⟨Z2315,Z7660,Z2315,Z2315⟩,Z3525⟩,⟨⟨(R (R Z640 u5 5) u9 9),Z7069,(R (R Z640 u5 5) u9 9),(R (R Z640 u5 5) u9 9)⟩,⟨(R u32 Z1522 32),Z7398,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u113 Z2720 113),Z7770,(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3868⟩,⟨⟨(R (R Z958 u17 17) u51 51),Z7152,(R (R Z958 u17 17) u51 51),(R (R Z958 u17 17) u51 51)⟩,⟨Z1799,Z7491,Z1799,Z1799⟩,⟨(R u57 Z2947 57),(R Z7834 u122 122),(R u57 Z2947 57),(R u57 Z2947 57)⟩,Z5164⟩⟩,⟨⟨⟨Z158,(R Z6776 u122 122),Z158,Z158⟩,⟨Z1148,Z7259,Z1148,Z1148⟩,⟨(R u112 (R u104 Z2074 104) 112),Z7596,(R u112 (R u104 Z2074 104) 112),(R u112 (R u104 Z2074 104) 112)⟩,Z3378⟩,⟨⟨(R Z483 u9 9),(R Z6861 u123 123),(R Z483 u9 9),(R Z483 u9 9)⟩,⟨Z1347,Z7338,Z1347,Z1347⟩,⟨(R u48 Z2364 48),(R Z7676 u123 123),(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3635⟩,⟨⟨Z671,Z7088,Z671,Z671⟩,⟨(R u32 Z1575 32),(R Z7420 u122 122),(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨Z2778,Z7786,Z2778,Z2778⟩,Z4754⟩,⟨⟨Z990,(R Z7168 u123 123),Z990,Z990⟩,⟨(R u104 Z1845 104),(R Z7509 u122 122),(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨Z3054,(R Z7850 u122 122),Z3054,Z3054⟩,Z5339⟩⟩,⟨⟨⟨Z192,Z6796,Z192,Z192⟩,⟨Z1186,(R Z7276 u123 123),Z1186,Z1186⟩,⟨Z2145,Z7618,Z2145,Z2145⟩,Z3425⟩,⟨⟨(R (R Z533 u3 3) u9 9),(R Z6878 u122 122),(R (R Z533 u3 3) u9 9),(R (R Z533 u3 3) u9 9)⟩,⟨(R u32 Z1424 32),Z7366,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R u113 Z2554 113),Z7737,(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3703⟩,⟨⟨Z749,Z7110,Z749,Z749⟩,⟨(R u32 Z1642 32),(R Z7450 u122 122),(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨Z2818,Z7802,Z2818,Z2818⟩,Z4816⟩,⟨⟨Z1028,Z7192,Z1028,Z1028⟩,⟨Z1899,Z7535,Z1899,Z1899⟩,Z3151,Z5767⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z6741,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1089 u81 81),Z7219,(R Z1089 u81 81),(R Z1089 u81 81)⟩,⟨Z1977,Z7556,Z1977,Z1977⟩,(R (R Z3261 u111 111) u128 128)⟩,⟨⟨Z308,Z6823,Z308,Z308⟩,⟨(R u32 Z1221 32),Z7303,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R (R (R Z2238 u108 108) u111 111) u123 123),Z7648,(R (R (R Z2238 u108 108) u111 111) u123 123),(R (R (R Z2238 u108 108) u111 111) u123 123)⟩,Z3496⟩,⟨⟨Z599,Z7056,Z599,Z599⟩,⟨(R u89 Z1499 89),(R Z7386 u123 123),(R u89 Z1499 89),(R u89 Z1499 89)⟩,⟨Z2675,Z7758,Z2675,Z2675⟩,Z3816⟩,⟨⟨Z923,Z7140,Z923,Z923⟩,⟨Z1759,Z7478,Z1759,Z1759⟩,⟨Z2870,Z7822,Z2870,Z2870⟩,Z5093⟩⟩,⟨⟨⟨(R u65 Z115 65),Z6760,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1125,Z7237,Z1125,Z1125⟩,⟨Z2016,Z7574,Z2016,Z2016⟩,Z3328⟩,⟨⟨Z352,Z6849,Z352,Z352⟩,⟨(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121),Z7323,(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121)⟩,⟨Z2340,(R Z7664 u122 122),Z2340,Z2340⟩,Z3589⟩,⟨⟨Z648,Z7075,Z648,Z648⟩,⟨(R u96 Z1546 96),Z7404,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2731,(R Z7774 u123 123),Z2731,Z2731⟩,Z3876⟩,⟨⟨Z967,(R Z7156 u123 123),Z967,Z967⟩,⟨Z1812,Z7495,Z1812,Z1812⟩,⟨(R u57 Z2953 57),(R Z7838 u123 123),(R u57 Z2953 57),(R u57 Z2953 57)⟩,Z5216⟩⟩,⟨⟨⟨(R Z163 u3 3),Z6781,(R Z163 u3 3),(R Z163 u3 3)⟩,⟨Z1163,(R Z7263 u123 123),Z1163,Z1163⟩,⟨(R u57 Z2086 57),(R Z7602 u122 122),(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3388⟩,⟨⟨Z501,Z6865,Z501,Z501⟩,⟨Z1368,Z7342,Z1368,Z1368⟩,⟨Z2427,(R Z7680 u123 123),Z2427,Z2427⟩,Z3644⟩,⟨⟨Z694,(R Z7092 u122 122),Z694,Z694⟩,⟨(R u32 Z1582 32),Z7425,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨Z2783,Z7790,Z2783,Z2783⟩,Z4761⟩,⟨⟨Z999,(R Z7172 u123 123),Z999,Z999⟩,⟨(R u104 Z1851 104),Z7523,(R u104 Z1851 104),(R u104 Z1851 104)⟩,Z3105,Z5455⟩⟩,⟨⟨⟨(R u65 Z233 65),Z6802,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1190,Z7282,Z1190,Z1190⟩,⟨Z2153,Z7622,Z2153,Z2153⟩,Z3434⟩,⟨⟨Z548,(R Z6882 u122 122),Z548,Z548⟩,⟨(R u96 Z1444 96),Z7370,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u113 Z2602 113),Z7741,(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3715⟩,⟨⟨(R (R Z772 u80 80) u111 111),Z7114,(R (R Z772 u80 80) u111 111),(R (R Z772 u80 80) u111 111)⟩,⟨(R u96 Z1648 96),Z7455,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨Z2831,(R Z7806 u123 123),Z2831,Z2831⟩,Z4870⟩,⟨⟨Z1034,(R Z7200 u123 123),Z1034,Z1034⟩,⟨Z1912,Z7539,Z1912,Z1912⟩,(R Z3156 u121 121),Z5869⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R Z6745 u122 122),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨(R Z1094 u81 81),(R Z7224 u122 122),(R Z1094 u81 81),(R Z1094 u81 81)⟩,⟨Z1992,Z7560,Z1992,Z1992⟩,(R u48 (R u32 Z3283 32) 48)⟩,⟨⟨(R (R Z322 u3 3) u5 5),(R Z6827 u123 123),(R (R Z322 u3 3) u5 5),(R (R Z322 u3 3) u5 5)⟩,⟨(R u96 Z1236 96),Z7308,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u48 Z2253 48),Z7652,(R u48 Z2253 48),(R u48 Z2253 48)⟩,Z3503⟩,⟨⟨(R (R Z616 u80 80) u108 108),Z7061,(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,⟨(R u89 Z1505 89),(R Z7390 u123 123),(R u89 Z1505 89),(R u89 Z1505 89)⟩,⟨Z2679,Z7762,Z2679,Z2679⟩,Z3823⟩,⟨⟨(R Z930 u81 81),Z7144,(R Z930 u81 81),(R Z930 u81 81)⟩,⟨Z1763,Z7482,Z1763,Z1763⟩,⟨(R u104 Z2882 104),Z7826,(R u104 Z2882 104),(R u104 Z2882 104)⟩,Z5101⟩⟩,⟨⟨⟨(R u65 Z125 65),Z6764,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1134,Z7251,Z1134,Z1134⟩,⟨(R u112 (R u104 Z2058 104) 112),Z7588,(R u112 (R u104 Z2058 104) 112),(R u112 (R u104 Z2058 104) 112)⟩,Z3339⟩,⟨⟨Z385,(R Z6853 u122 122),Z385,Z385⟩,⟨Z1327,(R Z7329 u122 122),Z1327,Z1327⟩,⟨(R (R Z2345 u110 110) u111 111),Z7668,(R (R Z2345 u110 110) u111 111),(R (R Z2345 u110 110) u111 111)⟩,Z3595⟩,⟨⟨Z659,(R Z7079 u122 122),Z659,Z659⟩,⟨(R u96 Z1556 96),(R Z7409 u123 123),(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R (R Z2755 u50 50) u53 53),Z7778,(R (R Z2755 u50 50) u53 53),(R (R Z2755 u50 50) u53 53)⟩,Z3884⟩,⟨⟨Z979,(R Z7160 u122 122),Z979,Z979⟩,⟨Z1817,Z7500,Z1817,Z1817⟩,⟨(R u57 Z3000 57),(R Z7842 u123 123),(R u57 Z3000 57),(R u57 Z3000 57)⟩,Z5232⟩⟩,⟨⟨⟨Z181,Z6787,Z181,Z181⟩,⟨Z1173,Z7268,Z1173,Z1173⟩,⟨Z2110,(R Z7609 u122 122),Z2110,Z2110⟩,Z3399⟩,⟨⟨Z505,Z6869,Z505,Z505⟩,⟨(R u89 Z1388 89),Z7356,(R u89 Z1388 89),(R u89 Z1388 89)⟩,⟨(R u113 Z2509 113),Z7684,(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3656⟩,⟨⟨(R (R Z720 u80 80) u110 110),Z7097,(R (R Z720 u80 80) u110 110),(R (R Z720 u80 80) u110 110)⟩,⟨(R u96 Z1602 96),Z7430,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨Z2787,(R (R Z7794 u122 122) u123 123),Z2787,Z2787⟩,Z4769⟩,⟨⟨Z1018,Z7178,Z1018,Z1018⟩,⟨Z1860,Z7527,Z1860,Z1860⟩,(R u57 Z3117 57),Z5480⟩⟩,⟨⟨⟨(R Z244 u70 70),Z6806,(R Z244 u70 70),(R Z244 u70 70)⟩,⟨Z1194,(R Z7287 u122 122),Z1194,Z1194⟩,⟨(R (R (R Z2183 u108 108) u110 110) u122 122),Z7626,(R (R (R Z2183 u108 108) u110 110) u122 122),(R (R (R Z2183 u108 108) u110 110) u122 122)⟩,Z3446⟩,⟨⟨(R Z559 u73 73),Z7041,(R Z559 u73 73),(R Z559 u73 73)⟩,⟨(R u96 Z1451 96),(R Z7374 u122 122),(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u113 Z2614 113),(R Z7745 u122 122),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3758⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z7128,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z7459 u123 123),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2836,(R Z7810 u123 123),Z2836,Z2836⟩,Z4938⟩,⟨⟨Z1038,Z7205,Z1038,Z1038⟩,⟨Z1922,(R Z7543 u122 122),Z1922,Z1922⟩,Z3181,(R Z6343 u123 123)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),(R Z6559 u122 122),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R Z1063 u5 5) u17 17),Z7211,(R (R Z1063 u5 5) u17 17),(R (R Z1063 u5 5) u17 17)⟩,⟨(R u6 Z1934 6),Z7548,(R u6 Z1934 6),(R u6 Z1934 6)⟩,Z3222⟩,⟨⟨(R u6 Z266 6),(R Z6815 u122 122),(R u6 Z266 6),(R u6 Z266 6)⟩,⟨Z1199,(R Z7292 u123 123),Z1199,Z1199⟩,⟨Z2197,(R Z7631 u122 122),Z2197,Z2197⟩,Z3460⟩,⟨⟨Z567,Z7047,Z567,Z567⟩,⟨Z1466,Z7379,Z1466,Z1466⟩,⟨Z2647,Z7750,Z2647,Z2647⟩,Z3793⟩,⟨⟨Z894,Z7133,Z894,Z894⟩,⟨(R (R Z1735 u33 33) u50 50),Z7469,(R (R Z1735 u33 33) u50 50),(R (R Z1735 u33 33) u50 50)⟩,⟨Z2841,(R (R Z7815 u122 122) u123 123),Z2841,Z2841⟩,Z5035⟩⟩,⟨⟨⟨(R u65 Z63 65),Z6752,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1102,Z7230,Z1102,Z1102⟩,⟨(R u104 Z2004 104),(R Z7565 u122 122),(R u104 Z2004 104),(R u104 Z2004 104)⟩,Z3321⟩,⟨⟨Z344,Z6842,Z344,Z344⟩,⟨(R u96 Z1245 96),Z7315,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2311,(R Z7657 u122 122),Z2311,Z2311⟩,Z3521⟩,⟨⟨Z628,(R Z7066 u123 123),Z628,Z628⟩,⟨Z1512,(R (R Z7395 u122 122) u123 123),Z1512,Z1512⟩,⟨(R u113 Z2714 113),(R Z7767 u122 122),(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3854⟩,⟨⟨Z936,(R Z7149 u122 122),Z936,Z936⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),(R Z7487 u122 122),(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨(R u57 (R u49 Z2904 49) 57),(R Z7831 u122 122),(R u57 (R u49 Z2904 49) 57),(R u57 (R u49 Z2904 49) 57)⟩,Z5158⟩⟩,⟨⟨⟨(R u65 Z130 65),Z6772,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1145 u70 70),Z7256,(R Z1145 u70 70),(R Z1145 u70 70)⟩,⟨(R u112 (R u104 Z2070 104) 112),Z7593,(R u112 (R u104 Z2070 104) 112),(R u112 (R u104 Z2070 104) 112)⟩,Z3372⟩,⟨⟨Z475,Z6858,Z475,Z475⟩,⟨(R u89 Z1338 89),Z7335,(R u89 Z1338 89),(R u89 Z1338 89)⟩,⟨(R u48 Z2361 48),Z7673,(R u48 Z2361 48),(R u48 Z2361 48)⟩,Z3619⟩,⟨⟨(R Z667 u73 73),Z7085,(R Z667 u73 73),(R Z667 u73 73)⟩,⟨(R u96 Z1561 96),Z7416,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨Z2775,Z7783,Z2775,Z2775⟩,Z4737⟩,⟨⟨(R Z986 u81 81),(R Z7165 u123 123),(R Z986 u81 81),(R Z986 u81 81)⟩,⟨Z1828,Z7506,Z1828,Z1828⟩,⟨(R u57 Z3012 57),(R Z7847 u122 122),(R u57 Z3012 57),(R u57 Z3012 57)⟩,Z5330⟩⟩,⟨⟨⟨Z189,Z6792,Z189,Z189⟩,⟨Z1181,Z7273,Z1181,Z1181⟩,⟨Z2136,(R Z7615 u122 122),Z2136,Z2136⟩,Z3420⟩,⟨⟨(R Z510 u73 73),Z6874,(R Z510 u73 73),(R Z510 u73 73)⟩,⟨(R u89 Z1400 89),Z7362,(R u89 Z1400 89),(R u89 Z1400 89)⟩,⟨(R u113 Z2549 113),Z7734,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3666⟩,⟨⟨Z738,(R Z7105 u123 123),Z738,Z738⟩,⟨(R u96 Z1607 96),Z7446,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R (R Z2813 u51 51) u53 53),Z7799,(R (R Z2813 u51 51) u53 53),(R (R Z2813 u51 51) u53 53)⟩,Z4804⟩,⟨⟨Z1024,(R Z7186 u123 123),Z1024,Z1024⟩,⟨(R (R (R Z1894 u5 5) u33 33) u53 53),Z7532,(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R (R Z1894 u5 5) u33 33) u53 53)⟩,Z3141,Z5563⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u73 73) u81 81),Z6736,(R (R (R u65 Z34 65) u73 73) u81 81),(R (R (R u65 Z34 65) u73 73) u81 81)⟩,⟨(R (R (R Z1068 u5 5) u17 17) u53 53),Z7215,(R (R (R Z1068 u5 5) u17 17) u53 53),(R (R (R Z1068 u5 5) u17 17) u53 53)⟩,⟨Z1956,Z7553,Z1956,Z1956⟩,Z3252⟩,⟨⟨(R u6 (R Z270 u5 5) 6),Z6820,(R u6 (R Z270 u5 5) 6),(R u6 (R Z270 u5 5) 6)⟩,⟨(R u32 Z1209 32),Z7298,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z2209,Z7645,Z2209,Z2209⟩,Z3491⟩,⟨⟨Z591,(R Z7051 u123 123),Z591,Z591⟩,⟨(R Z1489 u25 25),Z7383,(R Z1489 u25 25),(R Z1489 u25 25)⟩,⟨Z2666,Z7754,Z2666,Z2666⟩,Z3810⟩,⟨⟨(R (R Z907 u17 17) u50 50),Z7137,(R (R Z907 u17 17) u50 50),(R (R Z907 u17 17) u50 50)⟩,⟨Z1753,Z7474,Z1753,Z1753⟩,⟨(R Z2866 u40 40),Z7819,(R Z2866 u40 40),(R Z2866 u40 40)⟩,Z5088⟩⟩,⟨⟨⟨(R u65 Z70 65),Z6757,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1113,Z7234,Z1113,Z1113⟩,⟨(R u104 Z2010 104),Z7570,(R u104 Z2010 104),(R u104 Z2010 104)⟩,Z3325⟩,⟨⟨Z349,(R Z6846 u123 123),Z349,Z349⟩,⟨(R u89 (R (R Z1301 u73 73) u81 81) 89),Z7319,(R u89 (R (R Z1301 u73 73) u81 81) 89),(R u89 (R (R Z1301 u73 73) u81 81) 89)⟩,⟨Z2318,Z7661,Z2318,Z2318⟩,Z3540⟩,⟨⟨(R (R Z643 u5 5) u9 9),Z7070,(R (R Z643 u5 5) u9 9),(R (R Z643 u5 5) u9 9)⟩,⟨(R u32 Z1523 32),Z7399,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u113 Z2724 113),Z7771,(R u113 Z2724 113),(R u113 Z2724 113)⟩,Z3873⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z7153,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨Z1800,Z7492,Z1800,Z1800⟩,⟨(R u57 Z2949 57),(R Z7835 u123 123),(R u57 Z2949 57),(R u57 Z2949 57)⟩,Z5176⟩⟩,⟨⟨⟨Z159,(R Z6777 u123 123),Z159,Z159⟩,⟨Z1159,Z7260,Z1159,Z1159⟩,⟨(R u112 (R u104 Z2076 104) 112),Z7598,(R u112 (R u104 Z2076 104) 112),(R u112 (R u104 Z2076 104) 112)⟩,Z3380⟩,⟨⟨(R Z484 u9 9),Z6862,(R Z484 u9 9),(R Z484 u9 9)⟩,⟨Z1350,Z7339,Z1350,Z1350⟩,⟨(R u48 Z2403 48),Z7677,(R u48 Z2403 48),(R u48 Z2403 48)⟩,Z3639⟩,⟨⟨(R u6 Z676 6),Z7089,(R u6 Z676 6),(R u6 Z676 6)⟩,⟨(R u32 Z1576 32),(R Z7421 u123 123),(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨Z2780,Z7787,Z2780,Z2780⟩,Z4757⟩,⟨⟨Z991,Z7169,Z991,Z991⟩,⟨Z1847,(R Z7510 u123 123),Z1847,Z1847⟩,⟨(R (R (R (R Z3099 u108 108) u122 122) u123 123) u128 128),(R Z7851 u123 123),(R (R (R (R Z3099 u108 108) u122 122) u123 123) u128 128),(R (R (R (R Z3099 u108 108) u122 122) u123 123) u128 128)⟩,Z5355⟩⟩,⟨⟨⟨Z193,Z6797,Z193,Z193⟩,⟨Z1187,Z7278,Z1187,Z1187⟩,⟨Z2146,Z7619,Z2146,Z2146⟩,Z3427⟩,⟨⟨(R (R Z534 u3 3) u9 9),(R Z6879 u123 123),(R (R Z534 u3 3) u9 9),(R (R Z534 u3 3) u9 9)⟩,⟨(R u32 Z1431 32),(R Z7367 u122 122),(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u113 Z2555 113),(R Z7738 u122 122),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3708⟩,⟨⟨Z761,Z7111,Z761,Z761⟩,⟨(R u96 Z1643 96),(R Z7451 u123 123),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2823,Z7803,Z2823,Z2823⟩,Z4818⟩,⟨⟨Z1029,Z7195,Z1029,Z1029⟩,⟨Z1900,(R Z7536 u122 122),Z1900,Z1900⟩,(R Z3152 u121 121),Z5798⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z6742,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1090 u81 81),Z7220,(R Z1090 u81 81),(R Z1090 u81 81)⟩,⟨Z1988,Z7557,Z1988,Z1988⟩,(R (R (R Z3262 u111 111) u123 123) u128 128)⟩,⟨⟨Z309,Z6824,Z309,Z309⟩,⟨(R u96 Z1229 96),(R Z7304 u122 122),(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R (R (R Z2240 u108 108) u111 111) u123 123),(R Z7649 u122 122),(R (R (R Z2240 u108 108) u111 111) u123 123),(R (R (R Z2240 u108 108) u111 111) u123 123)⟩,Z3498⟩,⟨⟨Z605,Z7058,Z605,Z605⟩,⟨Z1500,Z7387,Z1500,Z1500⟩,⟨Z2676,Z7759,Z2676,Z2676⟩,Z3817⟩,⟨⟨Z924,Z7141,Z924,Z924⟩,⟨Z1760,Z7479,Z1760,Z1760⟩,⟨(R u104 Z2872 104),Z7823,(R u104 Z2872 104),(R u104 Z2872 104)⟩,Z5095⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z6761 u122 122),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1126,Z7248,Z1126,Z1126⟩,⟨Z2019,(R Z7575 u122 122),Z2019,Z2019⟩,Z3331⟩,⟨⟨Z353,Z6850,Z353,Z353⟩,⟨(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121),Z7324,(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121)⟩,⟨Z2341,(R Z7665 u123 123),Z2341,Z2341⟩,Z3591⟩,⟨⟨Z652,Z7076,Z652,Z652⟩,⟨(R u96 Z1547 96),Z7406,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2734,Z7775,Z2734,Z2734⟩,Z3877⟩,⟨⟨Z969,Z7157,Z969,Z969⟩,⟨Z1813,Z7496,Z1813,Z1813⟩,⟨(R u57 Z2956 57),Z7839,(R u57 Z2956 57),(R u57 Z2956 57)⟩,Z5218⟩⟩,⟨⟨⟨(R Z164 u3 3),Z6783,(R Z164 u3 3),(R Z164 u3 3)⟩,⟨Z1164,Z7264,Z1164,Z1164⟩,⟨(R u57 Z2089 57),(R Z7603 u123 123),(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3394⟩,⟨⟨Z502,(R Z6866 u122 122),Z502,Z502⟩,⟨Z1369,Z7353,Z1369,Z1369⟩,⟨(R u48 (R Z2471 u40 40) 48),Z7681,(R u48 (R Z2471 u40 40) 48),(R u48 (R Z2471 u40 40) 48)⟩,Z3645⟩,⟨⟨Z703,(R Z7093 u123 123),Z703,Z703⟩,⟨(R u96 Z1599 96),Z7427,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨Z2784,(R Z7791 u122 122),Z2784,Z2784⟩,Z4764⟩,⟨⟨Z1005,Z7174,Z1005,Z1005⟩,⟨Z1854,Z7524,Z1854,Z1854⟩,Z3108,Z5474⟩⟩,⟨⟨⟨(R u65 Z237 65),(R Z6803 u122 122),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1191,(R Z7284 u122 122),Z1191,Z1191⟩,⟨Z2156,Z7623,Z2156,Z2156⟩,Z3439⟩,⟨⟨Z555,(R Z6883 u123 123),Z555,Z555⟩,⟨(R u96 Z1445 96),Z7371,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u113 Z2604 113),Z7742,(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3733⟩,⟨⟨(R (R Z773 u80 80) u111 111),(R Z7115 u122 122),(R (R Z773 u80 80) u111 111),(R (R Z773 u80 80) u111 111)⟩,⟨(R u96 Z1649 96),Z7456,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2833,Z7807,Z2833,Z2833⟩,Z4875⟩,⟨⟨Z1035,Z7201,Z1035,Z1035⟩,⟨Z1918,Z7540,Z1918,Z1918⟩,(R Z3157 u121 121),Z6321⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R Z6746 u123 123),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z1095,(R Z7225 u123 123),Z1095,Z1095⟩,⟨Z1993,(R Z7561 u122 122),Z1993,Z1993⟩,(R u48 (R u32 Z3284 32) 48)⟩,⟨⟨(R (R Z323 u3 3) u5 5),Z6828,(R (R Z323 u3 3) u5 5),(R (R Z323 u3 3) u5 5)⟩,⟨(R u96 Z1238 96),Z7310,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u48 Z2260 48),Z7653,(R u48 Z2260 48),(R u48 Z2260 48)⟩,Z3505⟩,⟨⟨(R (R Z617 u80 80) u108 108),Z7062,(R (R Z617 u80 80) u108 108),(R (R Z617 u80 80) u108 108)⟩,⟨Z1507,Z7391,Z1507,Z1507⟩,⟨Z2680,(R Z7763 u122 122),Z2680,Z2680⟩,Z3824⟩,⟨⟨(R Z931 u81 81),Z7145,(R Z931 u81 81),(R Z931 u81 81)⟩,⟨Z1765,(R Z7483 u122 122),Z1765,Z1765⟩,⟨(R Z2888 u128 128),(R Z7827 u122 122),(R Z2888 u128 128),(R Z2888 u128 128)⟩,Z5106⟩⟩,⟨⟨⟨(R u65 Z126 65),Z6765,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1139,Z7252,Z1139,Z1139⟩,⟨(R u112 (R u104 Z2061 104) 112),Z7589,(R u112 (R u104 Z2061 104) 112),(R u112 (R u104 Z2061 104) 112)⟩,Z3351⟩,⟨⟨(R u104 Z386 104),(R Z6854 u123 123),(R u104 Z386 104),(R u104 Z386 104)⟩,⟨(R Z1329 u25 25),(R Z7330 u123 123),(R Z1329 u25 25),(R Z1329 u25 25)⟩,⟨(R Z2347 u111 111),Z7669,(R Z2347 u111 111),(R Z2347 u111 111)⟩,Z3613⟩,⟨⟨Z660,(R Z7080 u123 123),Z660,Z660⟩,⟨(R u96 Z1557 96),Z7410,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R (R Z2756 u50 50) u53 53),(R Z7779 u122 122),(R (R Z2756 u50 50) u53 53),(R (R Z2756 u50 50) u53 53)⟩,Z4164⟩,⟨⟨Z980,(R Z7161 u123 123),Z980,Z980⟩,⟨Z1818,Z7502,Z1818,Z1818⟩,⟨(R u57 Z3002 57),(R Z7843 u122 122),(R u57 Z3002 57),(R u57 Z3002 57)⟩,Z5234⟩⟩,⟨⟨⟨Z182,Z6788,Z182,Z182⟩,⟨Z1175,(R Z7269 u122 122),Z1175,Z1175⟩,⟨(R Z2130 u121 121),(R Z7610 u123 123),(R Z2130 u121 121),(R Z2130 u121 121)⟩,Z3412⟩,⟨⟨(R Z506 u73 73),Z6870,(R Z506 u73 73),(R Z506 u73 73)⟩,⟨(R u89 Z1389 89),Z7357,(R u89 Z1389 89),(R u89 Z1389 89)⟩,⟨(R u113 Z2511 113),(R (R Z7685 u122 122) u123 123),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3660⟩,⟨⟨(R (R (R Z721 u70 70) u80 80) u110 110),Z7099,(R (R (R Z721 u70 70) u80 80) u110 110),(R (R (R Z721 u70 70) u80 80) u110 110)⟩,⟨(R u96 Z1603 96),(R Z7431 u122 122),(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨Z2796,(R Z7795 u122 122),Z2796,Z2796⟩,Z4775⟩,⟨⟨Z1019,Z7180,Z1019,Z1019⟩,⟨(R u104 Z1863 104),(R Z7528 u122 122),(R u104 Z1863 104),(R u104 Z1863 104)⟩,(R u57 Z3118 57),Z5495⟩⟩,⟨⟨⟨(R u6 Z260 6),Z6808,(R u6 Z260 6),(R u6 Z260 6)⟩,⟨Z1195,(R Z7288 u123 123),Z1195,Z1195⟩,⟨(R (R (R Z2185 u108 108) u110 110) u122 122),(R Z7627 u122 122),(R (R (R Z2185 u108 108) u110 110) u122 122),(R (R (R Z2185 u108 108) u110 110) u122 122)⟩,Z3447⟩,⟨⟨(R Z560 u73 73),Z7043,(R Z560 u73 73),(R Z560 u73 73)⟩,⟨(R u96 Z1452 96),(R Z7375 u123 123),(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u113 Z2617 113),(R Z7746 u123 123),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3759⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z7129,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z7460,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2837,Z7811,Z2837,Z2837⟩,Z4969⟩,⟨⟨Z1039,Z7206,Z1039,Z1039⟩,⟨Z1923,(R Z7544 u123 123),Z1923,Z1923⟩,Z3193,Z6465⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41263 ok41263)
