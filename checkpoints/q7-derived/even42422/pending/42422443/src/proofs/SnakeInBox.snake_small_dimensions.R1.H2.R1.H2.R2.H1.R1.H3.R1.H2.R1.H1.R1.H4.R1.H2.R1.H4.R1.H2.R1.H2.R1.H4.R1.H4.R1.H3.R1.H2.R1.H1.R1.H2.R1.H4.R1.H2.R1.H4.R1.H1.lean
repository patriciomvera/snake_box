import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H4_R1
import Mathlib
namespace Q7.Orbit033355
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
def fstPort (b : Bool) : Nat := if b then 0 else 62
def sndPort (b : Bool) : Nat := if b then 48 else 14
def common (b : Bool) : List Nat := if b then [16,32] else [30,46]
def exclL (b : Bool) : List Nat := if b then [1,2,4,8] else [54,58,60,63]
def exclR (b : Bool) : List Nat := if b then [49,50,52,56] else [6,10,12,15]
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
    (degree : ∀ p ∈ [0,62,14,48], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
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
end Q7.Orbit033355
namespace Q7.Orbit033355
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

end Q7.Orbit033355
namespace Cert033355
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
end Cert033355
namespace Cert033355
open Q7.Orbit033355
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,62,14,48]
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
  if b then [7,11,13,19,21,22,25,26,28,31,35,37,38,41,42,44,47,55,59,61]
  else [3,5,9,17,18,20,23,24,27,29,33,34,36,39,40,43,45,51,53,57]
def which (s t x : Nat) := if x = 16 ∨ x = 30 then s else t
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
end Cert033355
namespace Q7.Orbit033355
open Cert033355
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
end Q7.Orbit033355
namespace Q7.Orbit033355
open Cert033355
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
end Q7.Orbit033355
namespace Q7.Orbit033355
open Cert033355
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 62 14 48 = [0,3,3,3,5,5] := by decide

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
end Q7.Orbit033355
namespace Q7.Orbit033355
open Cert033355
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,62,14,48]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit033355
open Q7.Orbit033355 Cert033355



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
private def s33647 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3375425) (lf 76970512121868) (lf 57349)) (node (lf 15100813469) (lf 1117012567442522202) (lf 990902975675990090) (lf 15100813469)) (node (lf 47834057990151) (lf 123157785346106) (lf 47834057990151) (lf 47834057990151)) (node (lf 138554573168868) (lf 1099000914557960212) (lf 138554573168868) (lf 138554573168868))) (node (node (lf 2885902347) (lf 3309929) (lf 1098959680724041748) (lf 2885902347)) (node (lf 10994736874783047434250) (lf 1117009265485086736) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 102158438020456222074355730) (lf 1080980470479323182) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 139104664461525) (lf 909820589593149482) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 14161240211) (lf 963859940656201752) (lf 9002812839971183280166) (lf 14161240211)) (node (lf 16443187365) (lf 1134990677303197720) (lf 16443187365) (lf 16443187365)) (node (lf 68725987057741) (lf 1008926169741606988) (lf 68725987057741) (lf 68725987057741)) (node (lf 139105067180253) (lf 103361072848956) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 14698373275) (lf 16913031292) (lf 945857082321043512) (lf 14698373275)) (node (lf 33539064487979) (lf 9298275991627431346204) (lf 33539064487979) (lf 33539064487979)) (node (lf 7852597349) (lf 1004393985764278284) (lf 7852597349) (lf 7852597349)) (node (lf 3293443) (lf 120959097700444) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1204359) (lf 3293511) (lf 8117513225325939146764) (lf 1204359)) (node (lf 1315073083908046852) (lf 7084234350616960499728) (lf 1315073083908046852) (lf 1315073083908046852)) (node (lf 129207314800843) (lf 15033172044) (lf 129207314800843) (lf 129207314800843)) (node (lf 62129856946281) (lf 909832139095752740) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 9887580933094851559428) (lf 3252619) (lf 9002758795676143108132) (lf 9887580933094851559428)) (node (lf 131403384971431) (lf 9150287705672744402968) (lf 131403384971431) (lf 131403384971431)) (node (lf 134155184283858) (lf 954876382914658358) (lf 134155184283858) (lf 134155184283858)) (node (lf 16577781975) (lf 1004406082942500914) (lf 16577781975) (lf 16577781975))) (node (node (lf 86321931657349) (lf 963877533110681628) (lf 1062940778772856870) (lf 86321931657349)) (node (lf 93696104730989123407757334) (lf 9298140881439586730008) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1135030266232520916) (lf 8265123242996786741326) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 1056863) (lf 115454224400447) (lf 1056863) (lf 1056863))) (node (node (lf 103914386186381) (lf 963877534855512118) (lf 1098979471933636664) (lf 103914386186381)) (node (lf 35738222026781) (lf 783718699239850024) (lf 35738222026781) (lf 35738222026781)) (node (lf 7047274535) (lf 122604942311436) (lf 7047274535) (lf 7047274535)) (node (lf 3424537) (lf 6051198665889813790732) (lf 3424537) (lf 3424537)))) (node (node (node (lf 1351813) (lf 3293523) (lf 747678908983590932) (lf 1351813)) (node (lf 88859811084653856798556166) (lf 102264245534736) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 59928551661581) (lf 131955757547606) (lf 59928551661581) (lf 59928551661581)) (node (lf 8255332403) (lf 1099000915631702052) (lf 8255332403) (lf 8255332403))) (node (node (lf 5301723147) (lf 3506559) (lf 828752498369429540) (lf 5301723147)) (node (lf 7583834129) (lf 117657945423896) (lf 7583834129) (lf 7583834129)) (node (lf 135254830145686) (lf 981890277923455040) (lf 135254830145686) (lf 135254830145686)) (node (lf 136905708437688) (lf 860290895269298232) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 10268893319) (lf 11677319203) (lf 909820590197129258) (lf 10268893319)) (node (lf 35737953558569) (lf 123155772080156) (lf 35737953558569) (lf 35737953558569)) (node (lf 12987084341976450695200) (lf 1135043459767304312) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 2023647) (lf 115461539381318) (lf 2023647) (lf 2023647))) (node (node (lf 270363) (lf 14227701795) (lf 8707773033276978577468) (lf 270363)) (node (lf 1135012671898730652) (lf 963886879764824104) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 7449960523) (lf 1062972117002059788) (lf 7449960523) (lf 7449960523)) (node (lf 3162407) (lf 8117306059743079727116) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1384583) (lf 3408225) (lf 7453313349478921994260) (lf 1384583)) (node (lf 3825541159) (lf 8855220860888101011472) (lf 3825541159) (lf 3825541159)) (node (lf 1695889) (lf 8264961095818015064110) (lf 1695889) (lf 1695889)) (node (lf 1675407239156768882) (lf 91266445205542) (lf 1675407239156768882) (lf 1675407239156768882))) (node (node (lf 1187981) (lf 1080971122617221136) (lf 945846087204782116) (lf 1187981)) (node (lf 133603213598867) (lf 8264961083723387158552) (lf 133603213598867) (lf 133603213598867)) (node (lf 138003542139091) (lf 9150593972437638709312) (lf 138003542139091) (lf 138003542139091)) (node (lf 16846119099) (lf 1062954527768805432) (lf 16846119099) (lf 16846119099))) (node (node (lf 10805780629) (lf 1736899) (lf 97863514751026) (lf 10805780629)) (node (lf 136902151184567) (lf 1008892084881031196) (lf 136902151184567) (lf 136902151184567)) (node (lf 1990885) (lf 9298276029010826690656) (lf 1990885) (lf 1990885)) (node (lf 17249050873) (lf 111057654505546) (lf 17249050873) (lf 17249050873))) (node (node (lf 1826959) (lf 1135020368882270286) (lf 1062960569982206020) (lf 1826959)) (node (lf 1153027620231151800) (lf 131953073193006) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 68726792478797) (lf 1004406080929234964) (lf 68726792478797) (lf 68726792478797)) (node (lf 3227955) (lf 801717704183922700) (lf 3227955) (lf 3227955))))) (node (node (node (node (lf 548869) (lf 3522881) (lf 76972793823244) (lf 548869)) (node (lf 15100813457) (lf 1117015865977405536) (lf 9003074068540780544074) (lf 15100813457)) (node (lf 12027736550504384708614) (lf 12885524544) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 7584210991) (lf 1004396186398179364) (lf 7584210991) (lf 7584210991))) (node (node (lf 11476770955) (lf 3342701) (lf 8707854076080038838292) (lf 11476770955)) (node (lf 129205167022219) (lf 9150548910053085855760) (lf 129205167022219) (lf 129205167022219)) (node (lf 133605361361107) (lf 9150548926545760272430) (lf 133605361361107) (lf 133605361361107)) (node (lf 9298276040563618513108) (lf 990896932791222314) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 15944596496403) (lf 1008913529116033048) (lf 7453313359374526644262) (lf 15944596496403)) (node (lf 16443220117) (lf 9150512885654113337368) (lf 16443220117) (lf 16443220117)) (node (lf 12839492374438441861196) (lf 1080987063388209228) (lf 12839492374438441861196) (lf 12839492374438441861196)) (node (lf 141304224653501) (lf 1062952873400721468) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 33537051025421) (lf 927848737299611694) (lf 1098979471933341752) (lf 33537051025421)) (node (lf 94905178124558541550600218) (lf 105564391079976) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 7315693637) (lf 801717705861644300) (lf 7315693637) (lf 7315693637)) (node (lf 3326221) (lf 1062972122370768988) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1597579) (lf 3244363) (lf 1062926485121990668) (lf 1597579)) (node (lf 1315106069256880132) (lf 9150269686876188377104) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 981897982089117834) (lf 14228766798) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 8657969261) (lf 1004418176631062564) (lf 8657969261) (lf 8657969261))) (node (node (lf 9887797112474035109892) (lf 3187075) (lf 801730898189238308) (lf 9887797112474035109892)) (node (lf 1071961176664260750) (lf 7084306412609045069848) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 134155184283796) (lf 9150566945342316298294) (lf 134155184283796) (lf 134155184283796)) (node (lf 2039929) (lf 105015306403890) (lf 2039929) (lf 2039929))) (node (node (lf 14295441557) (lf 1116999920441557020) (lf 8707854085975643488294) (lf 14295441557)) (node (lf 135802102669491) (lf 9150666008041444212760) (lf 135802102669491) (lf 135802102669491)) (node (lf 1135028616763703452) (lf 9298276019115222040654) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 909407) (lf 120952655151172) (lf 909407) (lf 909407))) (node (node (lf 121506840682645) (lf 107214866579514) (lf 945859281344299068) (lf 121506840682645)) (node (lf 1423205656265465914) (lf 7084369471799921393704) (lf 1423205656265465914) (lf 1423205656265465914)) (node (lf 135255904018598) (lf 1004413776973873164) (lf 135255904018598) (lf 135255904018598)) (node (lf 3522845) (lf 7453151215494289850380) (lf 3522845) (lf 3522845)))) (node (node (node (lf 2617368583) (lf 3342681) (lf 765693305077186580) (lf 2617368583)) (node (lf 127005875314855) (lf 14228258832) (lf 127005875314855) (lf 127005875314855)) (node (lf 12249124504285601103884) (lf 131956025983066) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 16443662547) (lf 1004400584578973734) (lf 16443662547) (lf 16443662547))) (node (node (lf 11745239183) (lf 878294295977984016) (lf 7453331372673524531236) (lf 11745239183)) (node (lf 1466419) (lf 136349643374616) (lf 1466419) (lf 1466419)) (node (lf 8120967193) (lf 9150512907644345892928) (lf 8120967193) (lf 8120967193)) (node (lf 8389615707) (lf 105015709057080) (lf 8389615707) (lf 8389615707))) (node (node (lf 14429642899) (lf 12215148598) (lf 828760192669122610) (lf 14429642899)) (node (lf 66524279136297) (lf 6862972507520915324956) (lf 66524279136297) (lf 66524279136297)) (node (lf 843877) (lf 9298140915524447191126) (lf 843877) (lf 843877)) (node (lf 9445859000902036996286) (lf 122610311200838) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 1319067) (lf 119859854393420) (lf 8707854098070271393852) (lf 1319067)) (node (lf 516151) (lf 8043744278822639026216) (lf 516151) (lf 516151)) (node (lf 16846266603) (lf 860277698713649172) (lf 16846266603) (lf 16846266603)) (node (lf 3424553) (lf 6789149493632830849036) (lf 3424553) (lf 3424553)))) (node (node (node (lf 1384581) (lf 3514795) (lf 9002839851673342902292) (lf 1384581)) (node (lf 7046766629) (lf 864770298393133072) (lf 7046766629) (lf 7046766629)) (node (lf 1974497) (lf 954865387261345838) (lf 1974497) (lf 1974497)) (node (lf 139104933028083) (lf 1098983323579875366) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 3422724115) (lf 878294296514854936) (lf 7748542328248197529636) (lf 3422724115)) (node (lf 12416606357) (lf 954868684319883288) (lf 12416606357) (lf 12416606357)) (node (lf 9224371956933029675210) (lf 963883575726948428) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 68727732084797) (lf 1099000916973879352) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 1269787) (lf 14631329882) (lf 909824988243640370) (lf 1269787)) (node (lf 12953526441) (lf 8265069172313467502620) (lf 12953526441) (lf 12953526441)) (node (lf 1990887) (lf 122606955520042) (lf 1990887) (lf 1990887)) (node (lf 17249018097) (lf 1062972121162809418) (lf 17249018097) (lf 17249018097))) (node (node (lf 2214830097) (lf 131955624009840) (lf 1098993765584617540) (lf 2214830097)) (node (lf 1597507) (lf 12214435894) (lf 1597507) (lf 1597507)) (node (lf 13429788193594314408036) (lf 81370236370964) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3359031) (lf 828739301948194828) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 155659) (lf 3227973) (lf 990868890010042380) (lf 155659)) (node (lf 319523) (lf 1117024662070427760) (lf 319523) (lf 319523)) (node (lf 58829174317131) (lf 119859653066816) (lf 58829174317131) (lf 58829174317131)) (node (lf 16175194343) (lf 828752497765449764) (lf 16175194343) (lf 16175194343))) (node (node (lf 11476885643) (lf 3482023) (lf 6567788577942053109796) (lf 11476885643)) (node (lf 1053944578863022218) (lf 9150666003643397701648) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 8043744303020015894674) (lf 9150593962542034059310) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 7986798647) (lf 1062954526829281322) (lf 7986798647) (lf 7986798647))) (node (node (lf 1243008891927830546) (lf 1135014318682636312) (lf 846767993974652966) (lf 1243008891927830546)) (node (lf 1098981675520901268) (lf 1008922874964869144) (lf 1098981675520901268) (lf 1098981675520901268)) (node (lf 123709890977949) (lf 1135043453861691468) (lf 123709890977949) (lf 123709890977949)) (node (lf 139104127525053) (lf 1098983325056270396) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 51131384569877) (lf 1008913530592428078) (lf 8117477220718175928376) (lf 51131384569877)) (node (lf 138001394393259) (lf 117659019165736) (lf 138001394393259) (lf 138001394393259)) (node (lf 6778560549) (lf 1004403881369075724) (lf 6778560549) (lf 6778560549)) (node (lf 3457297) (lf 129749620686943) (lf 3457297) (lf 3457297)))) (node (node (node (lf 1409392645) (lf 3359055) (lf 6789140490831622602772) (lf 1409392645)) (node (lf 1026913085091496068) (lf 7084306408210998558736) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 51132458688581) (lf 136353267253326) (lf 51132458688581) (lf 51132458688581)) (node (lf 17248952557) (lf 105014367158308) (lf 17248952557) (lf 17248952557))) (node (node (lf 79174300680324) (lf 3416479) (lf 801730900605157412) (lf 79174300680324)) (node (lf 3154452497) (lf 9150341748868272947224) (lf 3154452497) (lf 3154452497)) (node (lf 5839151127) (lf 8265069188806141919290) (lf 5839151127) (lf 5839151127)) (node (lf 66528306077753) (lf 1004418177570586674) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 7822122132367603810436) (lf 783718705078321192) (lf 828755794488393770) (lf 7822122132367603810436)) (node (lf 135801968418983) (lf 9150341751067296202780) (lf 135801968418983) (lf 135801968418983)) (node (lf 778331) (lf 1117010369560117334) (lf 778331) (lf 778331)) (node (lf 2105583) (lf 14966128708) (lf 2105583) (lf 2105583))) (node (node (lf 121508719730837) (lf 1116999922454822970) (lf 1098981670956597308) (lf 121508719730837)) (node (lf 139101174472891) (lf 864783492532666408) (lf 139101174472891) (lf 139101174472891)) (node (lf 108807751488355205487820840) (lf 990896930777956364) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3490079) (lf 6125057699778824273932) (lf 3490079) (lf 3490079)))) (node (node (node (lf 1171591) (lf 3473755) (lf 6789203541226405904404) (lf 1171591)) (node (lf 8486322024707362447522) (lf 131951059927056) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 12322920488879339946054) (lf 136354475212896) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 16846315731) (lf 860290894061338662) (lf 16846315731) (lf 16846315731))) (node (node (lf 11745222791) (lf 878301992559493136) (lf 9002857874867945439268) (lf 11745222791)) (node (lf 11289920813158002606098) (lf 783709903146827800) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 1794139) (lf 1117009268706312256) (lf 1794139) (lf 1794139)) (node (lf 16980599027) (lf 945860937456959544) (lf 16980599027) (lf 16980599027))) (node (node (lf 7896026202252887867526) (lf 12886237248) (lf 9002839868166017318962) (lf 7896026202252887867526)) (node (lf 66524816023577) (lf 9150422815860589019164) (lf 66524816023577) (lf 66524816023577)) (node (lf 942183) (lf 9150666042126304673878) (lf 942183) (lf 942183)) (node (lf 8658067553) (lf 129749620613190) (lf 8658067553) (lf 8658067553))) (node (node (lf 1826977) (lf 136352529055820) (lf 111055641034820) (lf 1826977)) (node (lf 1564855) (lf 100067235512366) (lf 1564855) (lf 1564855)) (node (lf 16040943787) (lf 1004393986301149204) (lf 16040943787) (lf 16040943787)) (node (lf 3260715) (lf 747674510937079820) (lf 3260715) (lf 3260715)))) (node (node (node (lf 1384601) (lf 3228003) (lf 8707709960891962720276) (lf 1384601)) (node (lf 101716168335525) (lf 8855301925681393827856) (lf 101716168335525) (lf 101716168335525)) (node (lf 131956429406352) (lf 7896071250339426730030) (lf 131956429406352) (lf 131956429406352)) (node (lf 16980549875) (lf 1004400584847409194) (lf 16980549875) (lf 16980549875))) (node (node (lf 82814444134824463330082835) (lf 878301993096364056) (lf 8707809048879858073636) (lf 82814444134824463330082835)) (node (lf 16443220147) (lf 8855301930079440338968) (lf 16443220147) (lf 16443220147)) (node (lf 9224371956382669815962) (lf 119860995244108) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 68727329235005) (lf 103358791147580) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 10537361555) (lf 16107462768) (lf 7453331383668640809016) (lf 10537361555)) (node (lf 16711622825) (lf 8043744272225569259548) (lf 16711622825) (lf 16711622825)) (node (lf 1925315) (lf 14966128703) (lf 1925315) (lf 1925315)) (node (lf 17248952513) (lf 115455701016658) (lf 17248952513) (lf 17248952513))) (node (node (lf 4362346521) (lf 1008923975214694486) (lf 134148204068932) (lf 4362346521)) (node (lf 680003) (lf 131953610063926) (lf 680003) (lf 680003)) (node (lf 13429788193594314358860) (lf 945837291984273428) (lf 13429788193594314358860) (lf 13429788193594314358860)) (node (lf 3359035) (lf 8707691942095406694412) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 1204357) (lf 3162439) (lf 8117477196528920117260) (lf 1204357)) (node (lf 1368227) (lf 5756068777307456864272) (lf 1368227) (lf 1368227)) (node (lf 99739700883462732043010058) (lf 138551351017536) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16040911023) (lf 122606552907812) (lf 16040911023) (lf 16040911023))) (node (node (lf 1155085) (lf 3228021) (lf 747687702794911780) (lf 1155085)) (node (lf 25841409253391) (lf 954848893110288408) (lf 25841409253391) (lf 25841409253391)) (node (lf 134705007206611) (lf 954868686333149238) (lf 134705007206611) (lf 134705007206611)) (node (lf 16712130775) (lf 1099000916034355242) (lf 16712130775) (lf 16712130775))) (node (node (lf 86321931657363) (lf 878301993364799516) (lf 8707709970787567370278) (lf 86321931657363)) (node (lf 1499191) (lf 8855401009271242670104) (lf 1499191) (lf 1499191)) (node (lf 139103322218709) (lf 8043744299713359953998) (lf 139103322218709) (lf 139103322218709)) (node (lf 9445872513899808129212) (lf 14965850180) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 85837127663781805736280076) (lf 1135014320159031342) (lf 990893080071340088) (lf 85837127663781805736280076)) (node (lf 9224227824150620029082) (lf 136350717116456) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 134156258156708) (lf 105012756250636) (lf 134156258156708) (lf 134156258156708)) (node (lf 3178773) (lf 134155384815720) (lf 3178773) (lf 3178773)))) (node (node (node (lf 4630683653) (lf 3539279) (lf 738671709728833556) (lf 4630683653)) (node (lf 30239724199943) (lf 8855193839290336739344) (lf 30239724199943) (lf 30239724199943)) (node (lf 51132458688525) (lf 16107864176) (lf 51132458688525) (lf 51132458688525)) (node (lf 7852679251) (lf 1062939679261450276) (lf 7852679251) (lf 7852679251))) (node (node (lf 1171471) (lf 3383707) (lf 828752495953510436) (lf 1171471)) (node (lf 7583686673) (lf 105563317338136) (lf 7583686673) (lf 7583686673)) (node (lf 135804116164759) (lf 9298140900131284402234) (lf 135804116164759) (lf 135804116164759)) (node (lf 113643749955258445950943288) (lf 1062954527366152242) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 3691192343) (lf 116561320149032) (lf 846770192997908522) (lf 3691192343)) (node (lf 9076653869361651925142) (lf 105563585773596) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1827035) (lf 1080987070099226720) (lf 1827035) (lf 1827035)) (node (lf 2056431) (lf 134153237332036) (lf 2056431) (lf 2056431))) (node (node (lf 8117414157133615939732) (lf 1080971125838446656) (lf 1098981670956613692) (lf 8117414157133615939732)) (node (lf 12953559197) (lf 963862685006004264) (lf 12953559197) (lf 12953559197)) (node (lf 7449976939) (lf 76972794044428) (lf 7449976939) (lf 7449976939)) (node (lf 3227941) (lf 738667309266403340) (lf 3227941) (lf 3227941)))) (node (node (node (lf 11208417415) (lf 3244381) (lf 9002812830075578630164) (lf 11208417415)) (node (lf 1384489) (lf 783705505100316688) (lf 1384489) (lf 1384489)) (node (lf 13893197967) (lf 138555109113976) (lf 13893197967) (lf 13893197967)) (node (lf 2007157) (lf 1004413778718703654) (lf 2007157) (lf 2007157))) (node (node (lf 1187857) (lf 116561319952400) (lf 90166933356580) (lf 1187857)) (node (lf 16308953267) (lf 9150368770466037219352) (lf 16308953267) (lf 16308953267)) (node (lf 104575551798932480008470554) (lf 8855401031261475225664) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 16846315739) (lf 101162049593400) (lf 16846315739) (lf 16846315739))) (node (node (lf 3825410069) (lf 622659) (lf 8707709977384637136946) (lf 3825410069)) (node (lf 12416639129) (lf 927827290380402716) (lf 12416639129) (lf 12416639129)) (node (lf 942115) (lf 9298239996915272777818) (lf 942115) (lf 942115)) (node (lf 8658034753) (lf 1004418179181199434) (lf 8658034753) (lf 8658034753))) (node (node (lf 1826971) (lf 963883583041880142) (lf 134148203790404) (lf 1826971)) (node (lf 96718788228421268288241696) (lf 14228504622) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 9224444023324234301610) (lf 860288693830090772) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3244337) (lf 765688909446594572) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1812045835) (lf 3178857) (lf 945837291111743508) (lf 1812045835)) (node (lf 101166412513444) (lf 7896134284241535614992) (lf 101166412513444) (lf 101166412513444)) (node (lf 12470512453668972421186) (lf 9298023799943902789678) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 16980582645) (lf 105014769516586) (lf 16980582645) (lf 16980582645))) (node (node (lf 14161191059) (lf 89620398833688) (lf 1098968476817358884) (lf 14161191059)) (node (lf 12685090981) (lf 963853888912982040) (lf 12685090981) (lf 12685090981)) (node (lf 53332555816989) (lf 981902372551442508) (lf 53332555816989) (lf 53332555816989)) (node (lf 114852675792889672121417788) (lf 945860937725395004) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 12550627475) (lf 16644333688) (lf 8707709980683172020280) (lf 12550627475)) (node (lf 136902151184537) (lf 9150566931048665137180) (lf 136902151184537) (lf 136902151184537)) (node (lf 1597603) (lf 860277698176778252) (lf 1597603) (lf 1597603)) (node (lf 3219847) (lf 1098993765584617535) (lf 3219847) (lf 3219847))) (node (node (lf 6510092321) (lf 1117010368419266646) (lf 129749620686918) (lf 6510092321)) (node (lf 1459208065340948484) (lf 12482871354) (lf 1459208065340948484) (lf 1459208065340948484)) (node (lf 1135039063399416036) (lf 81370840555540) (lf 1135039063399416036) (lf 1135039063399416036)) (node (lf 3522875) (lf 7748479264659274694668) (lf 3522875) (lf 3522875)))))) (node (node (node (node (node (lf 90117) (lf 3408193) (lf 909804095509397516) (lf 90117)) (node (lf 12953329817) (lf 1135026965952036954) (lf 8707854105766852788298) (lf 12953329817)) (node (lf 12027736550504854511682) (lf 131953878499386) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 1957999) (lf 860278799299035172) (lf 1957999) (lf 1957999))) (node (node (lf 5033517067) (lf 3342697) (lf 909808495569223700) (lf 5033517067)) (node (lf 10994736881380117200906) (lf 8043744265628499492880) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 120410953392339) (lf 1117009267498352686) (lf 120410953392339) (lf 120410953392339)) (node (lf 16980549861) (lf 1004413778987139114) (lf 16980549861) (lf 16980549861))) (node (node (lf 14161436819) (lf 963877532842246168) (lf 6936804525309719674918) (lf 14161436819)) (node (lf 16443187349) (lf 954876380901392408) (lf 16443187349) (lf 16443187349)) (node (lf 53332555702301) (lf 1080983764853276748) (lf 53332555702301) (lf 53332555702301)) (node (lf 139105067180221) (lf 105015977771068) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 8043618171440365453450) (lf 878301994572759086) (lf 990893079265837112) (lf 8043618171440365453450)) (node (lf 32439015923739) (lf 95668786282536) (lf 32439015923739) (lf 32439015923739)) (node (lf 7047258181) (lf 860280996711710732) (lf 7047258181) (lf 7047258181)) (node (lf 3326211) (lf 120953259155548) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1597575) (lf 3342663) (lf 8707809035685718540300) (lf 1597575)) (node (lf 1315106069458231330) (lf 684626313297985552) (lf 1315106069458231330) (lf 1315106069458231330)) (node (lf 120410416439435) (lf 16107044940) (lf 120410416439435) (lf 120410416439435)) (node (lf 7584211049) (lf 909817291058266148) (lf 7584211049) (lf 7584211049))) (node (node (lf 81000833945388945089052676) (lf 3408249) (lf 8707628904894762926116) (lf 81000833945388945089052676)) (node (lf 131403384938639) (lf 9297861658262689251352) (lf 131403384938639) (lf 131403384938639)) (node (lf 120960574963860) (lf 1117009268035223606) (lf 120960574963860) (lf 120960574963860)) (node (lf 16577781943) (lf 105015306387506) (lf 16577781943) (lf 16577781943))) (node (node (lf 10537345173) (lf 981891931620196380) (lf 1098969576328691750) (lf 10537345173)) (node (lf 93696104730988573316399126) (lf 8855446045267516456984) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1008927827197329564) (lf 8855419053356566134862) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 1007735) (lf 115461539381316) (lf 1007735) (lf 1007735))) (node (node (lf 121506572230797) (lf 1008913531129298998) (lf 9003074058645175894072) (lf 121506572230797)) (node (lf 68723839311931) (lf 954858789788827688) (lf 68723839311931) (lf 68723839311931)) (node (lf 6912794663) (lf 909804095509356556) (lf 6912794663) (lf 6912794663)) (node (lf 3375389) (lf 6789068428839538032652) (lf 3375389) (lf 3375389)))) (node (node (node (lf 10000375941) (lf 3342675) (lf 8707610881700160389140) (lf 10000375941)) (node (lf 100617059377319) (lf 105562780467216) (lf 100617059377319) (lf 100617059377319)) (node (lf 59929625468941) (lf 136353804124246) (lf 59929625468941) (lf 59929625468941)) (node (lf 7718199347) (lf 860280998456541222) (lf 7718199347) (lf 7718199347))) (node (node (lf 5301723143) (lf 3539327) (lf 8707691955289546227748) (lf 5301723143)) (node (lf 1369129474180055056) (lf 119856968712216) (lf 1369129474180055056) (lf 1369129474180055056)) (node (lf 8120967255) (lf 1080969471202000960) (lf 8120967255) (lf 8120967255)) (node (lf 140754200477880) (lf 846777891391242296) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 12282175639) (lf 11678277678) (lf 1062942977796407338) (lf 12282175639)) (node (lf 35737953558553) (lf 131951865233436) (lf 35737953558553) (lf 35737953558553)) (node (lf 17248821469) (lf 8265123247394833252438) (lf 17248821469) (lf 17248821469)) (node (lf 2023615) (lf 115455096930374) (lf 2023615) (lf 2023615))) (node (node (lf 221207) (lf 14228676684) (lf 9002920938456868274236) (lf 221207)) (node (lf 1564735) (lf 1008922876038610984) (lf 1564735) (lf 1564735)) (node (lf 8255266891) (lf 1098983321835044876) (lf 8255266891) (lf 8255266891)) (node (lf 3211559) (lf 738667311682322444) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1187973) (lf 3440993) (lf 8117396136133673811988) (lf 1187973)) (node (lf 7046766631) (lf 9150368766067990708240) (lf 7046766631) (lf 7046766631)) (node (lf 16175079631) (lf 9150404811357684154414) (lf 16175079631) (lf 16175079631)) (node (lf 1675405039932162148) (lf 122606687420454) (lf 1675405039932162148) (lf 1675405039932162148))) (node (node (lf 10805715085) (lf 1116999919636250640) (lf 90166933372964) (lf 10805715085)) (node (lf 8929061901273685835922) (lf 9150404799263056248856) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 121510733439131) (lf 9150666030031676768320) (lf 121510733439131) (lf 121510733439131)) (node (lf 9298289549712696230074) (lf 1062972119954849848) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 12416393365) (lf 14362632278) (lf 1098976173398458418) (lf 12416393365)) (node (lf 101717107875993) (lf 1116978477548535836) (lf 101717107875993) (lf 101717107875993)) (node (lf 1876163) (lf 9298276037806919712880) (lf 1876163) (lf 1876163)) (node (lf 17249050865) (lf 122609103339594) (lf 17249050865) (lf 17249050865))) (node (node (lf 8191210140627507527822) (lf 117661972848726) (lf 1098989367538040900) (lf 8191210140627507527822)) (node (lf 9445602264933595545760) (lf 136351119769646) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 62129722662989) (lf 105013293121556) (lf 62129722662989) (lf 62129722662989)) (node (lf 3277107) (lf 9002812825677532119052) (lf 3277107) (lf 3277107))))) (node (node (node (node (lf 90119) (lf 3547567) (lf 1062926485121695756) (lf 90119)) (node (lf 15101075617) (lf 1135030264486920288) (lf 1062970465587101788) (lf 15101075617)) (node (lf 98531217821735768159698950) (lf 113262583201856) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7449927727) (lf 860285396368900132) (lf 7449927727) (lf 7449927727))) (node (node (lf 13624254603) (lf 3285391) (lf 1062930883168501780) (lf 13624254603)) (node (lf 837765199679471754) (lf 8265123208911926280208) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 120410819158163) (lf 8265123225404600696878) (lf 120410819158163) (lf 120410819158163)) (node (lf 2023543) (lf 1004423674591936554) (lf 2023543) (lf 2023543))) (node (node (lf 15944596496389) (lf 1080971123154092056) (lf 828753597881057318) (lf 15944596496389)) (node (lf 16443023509) (lf 9298086838244058185752) (lf 16443023509) (lf 16443023509)) (node (lf 12839366271999406604316) (lf 1117015860944044108) (lf 12839366271999406604316) (lf 12839366271999406604316)) (node (lf 139104664527069) (lf 1062954528037240892) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 33537319477269) (lf 116561320198190) (lf 990893079265853496) (lf 33537319477269)) (node (lf 103916399648939) (lf 11274911784) (lf 103916399648939) (lf 103916399648939)) (node (lf 7315693605) (lf 1004400582834143244) (lf 7315693605) (lf 7315693605)) (node (lf 3375377) (lf 1098999263142862940) (lf 3375377) (lf 3375377)))) (node (node (node (lf 1335443) (lf 3260747) (lf 9003074034455920082956) (lf 1335443)) (node (lf 11342749829) (lf 85771570872336) (lf 11342749829) (lf 11342749829)) (node (lf 1053955576127045770) (lf 119860592590926) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 8657969257) (lf 990896932388569124) (lf 8657969257) (lf 8657969257))) (node (node (lf 9887797112474236461060) (lf 3219847) (lf 801730898323456036) (lf 9887797112474236461060)) (node (lf 1071961176664227982) (lf 954855490180153368) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1761367) (lf 954868686601584698) (lf 1761367) (lf 1761367)) (node (lf 66528440393833) (lf 122607492448306) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 10537312389) (lf 1135014318951071772) (lf 1062940778773151782) (lf 10537312389)) (node (lf 101717107859607) (lf 9298275989428408090648) (lf 101717107859607) (lf 101717107859607)) (node (lf 1135030266232471708) (lf 981902380738756694) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 115457138689183988937637950) (lf 122610311200836) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 121506840682637) (lf 116561320296506) (lf 990895278289092668) (lf 121506840682637)) (node (lf 1423205656064114716) (lf 8264961092519480180776) (lf 1423205656064114716) (lf 1423205656064114716)) (node (lf 66528037642343) (lf 945860934504169484) (lf 66528037642343) (lf 66528037642343)) (node (lf 3359007) (lf 8117234002149041668108) (lf 3359007) (lf 3359007)))) (node (node (node (lf 4764852231) (lf 3359067) (lf 7453250299084138692628) (lf 4764852231)) (node (lf 100617059360903) (lf 117657408552976) (lf 100617059360903) (lf 100617059360903)) (node (lf 1695823) (lf 136354072559706) (lf 1695823) (lf 1695823)) (node (lf 16443662515) (lf 828753595129593894) (lf 16443662515) (lf 16443662515))) (node (node (lf 13892722831) (lf 10939924496) (lf 8117414159328276348964) (lf 13892722831)) (node (lf 32439284424723) (lf 138548666662936) (lf 32439284424723) (lf 32439284424723)) (node (lf 189124053827670) (lf 963886881375436864) (lf 189124053827670) (lf 189124053827670)) (node (lf 8389615675) (lf 101161445670968) (lf 8389615675) (lf 8389615675))) (node (node (lf 12282159239) (lf 13087719478) (lf 7453313365971596410930) (lf 12282159239)) (node (lf 66524279136281) (lf 7084333436405832597532) (lf 66524279136281) (lf 66524279136281)) (node (lf 876645) (lf 8855446079352376918102) (lf 876645) (lf 876645)) (node (lf 2105473) (lf 6980100166) (lf 2105473) (lf 2105473))) (node (node (lf 1319063) (lf 123156241842252) (lf 1062952873401057340) (lf 1319063)) (node (lf 516143) (lf 8265105207707556298792) (lf 516143) (lf 516143)) (node (lf 15906726091) (lf 738671709124853780) (lf 15906726091) (lf 15906726091)) (node (lf 3162411) (lf 6936723446222775697420) (lf 3162411) (lf 3162411)))) (node (node (node (lf 11342651537) (lf 3539297) (lf 846758098504220692) (lf 11342651537)) (node (lf 57728185999397) (lf 954868683783012368) (lf 57728185999397) (lf 57728185999397)) (node (lf 1843345) (lf 9297996778346138517550) (lf 1843345) (lf 1843345)) (node (lf 136905641320661) (lf 1098969576328912934) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 5570207763) (lf 10939990040) (lf 909817291662245924) (lf 5570207763)) (node (lf 16443187379) (lf 7896071238244798824472) (lf 16443187379) (lf 16443187379)) (node (lf 8191345281055680184474) (lf 981897974504865868) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 70926889558125) (lf 105015977476156) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 3959660571) (lf 15033720928) (lf 9002920932959310135346) (lf 3959660571)) (node (lf 12953526425) (lf 9150512887853136592924) (lf 12953526425) (lf 12953526425)) (node (lf 1892547) (lf 12818571332) (lf 1892547) (lf 1892547)) (node (lf 17249018081) (lf 1098989367538212938) (lf 17249018081) (lf 17249018081))) (node (node (lf 4362346525) (lf 136353670520952) (lf 120953259130948) (lf 4362346525)) (node (lf 565315) (lf 14228570166) (lf 565315) (lf 565315)) (node (lf 13429734148749317144652) (lf 122605479182356) (lf 13429734148749317144652) (lf 13429734148749317144652)) (node (lf 3424567) (lf 7453313345080875483148) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3260741) (lf 76972793839628) (lf 77978150488493595035746308)) (node (lf 352291) (lf 1135039060579942512) (lf 352291) (lf 352291)) (node (lf 58829979623499) (lf 123158187999296) (lf 58829979623499) (lf 58829979623499)) (node (lf 16175194319) (lf 860290893927120932) (lf 16175194319) (lf 16175194319))) (node (node (lf 13624369291) (lf 3506545) (lf 6789149506826970382372) (lf 13624369291)) (node (lf 8633913991695749628042) (lf 85772107743256) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 8929188018558074372242) (lf 9150666020136072118318) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 7986667575) (lf 1062972119015325738) (lf 7986667575) (lf 7986667575))) (node (node (lf 1243006692703223812) (lf 878294296783290396) (lf 7453331373773036159014) (lf 1243006692703223812)) (node (lf 1098979476094877844) (lf 1117009266021957656) (lf 1098979476094877844) (lf 1098979476094877844)) (node (lf 139103053766869) (lf 963886882314960974) (lf 139103053766869) (lf 139103053766869)) (node (lf 9445872513900345131228) (lf 1099000917242314812) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 51131384569869) (lf 1080971124630487086) (lf 909828286778523704) (lf 51131384569869)) (node (lf 138001260109995) (lf 119858042454056) (lf 138001260109995) (lf 138001260109995)) (node (lf 16443613413) (lf 860290892316508172) (lf 16443613413) (lf 16443613413)) (node (lf 3490065) (lf 129757338239080) (lf 3490065) (lf 3490065)))) (node (node (node (lf 2483134469) (lf 3408207) (lf 738671707312914452) (lf 2483134469)) (node (lf 1368103) (lf 756683907336044560) (lf 1368103) (lf 1368103)) (node (lf 59928551710789) (lf 138552290541646) (lf 59928551710789) (lf 59928551710789)) (node (lf 140753663541484) (lf 90166933577764) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 85771571798154) (lf 3506557) (lf 8707664933691781955620) (lf 85771571798154)) (node (lf 7583686697) (lf 95667712540696) (lf 7583686697) (lf 7583686697)) (node (lf 7986667591) (lf 1135023666813173818) (lf 7986667591) (lf 7986667591)) (node (lf 8121131065) (lf 1004423675128807474) (lf 8121131065) (lf 8121131065))) (node (node (lf 1237015) (lf 878301994170105896) (lf 7453313361573549899818) (lf 1237015)) (node (lf 135801968418967) (lf 95667980976156) (lf 135801968418967) (lf 135801968418967)) (node (lf 778327) (lf 1135024768069632086) (lf 778327) (lf 778327)) (node (lf 2105567) (lf 129755190755396) (lf 2105567) (lf 2105567))) (node (node (lf 121508719730829) (lf 116561118781504) (lf 909830483788480572) (lf 121508719730829)) (node (lf 12685107357) (lf 954868685393625128) (lf 12685107357) (lf 12685107357)) (node (lf 13282160193960349040680) (lf 990868890211549196) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3522847) (lf 6567779557548658819084) (lf 3522847) (lf 3522847)))) (node (node (node (lf 1237127) (lf 3490139) (lf 801722102096216084) (lf 1237127)) (node (lf 8486285992611741450374) (lf 136349106503696) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 12322920488879339945998) (lf 138553498501216) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 16846315699) (lf 105014501081126) (lf 16846315699) (lf 16846315699))) (node (node (lf 13892706439) (lf 878307490117713936) (lf 90164651655204) (lf 13892706439)) (node (lf 11289920815357025861650) (lf 7895990173451506008088) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 51133398278219) (lf 1135023667215827008) (lf 51133398278219) (lf 51133398278219)) (node (lf 16980599019) (lf 1004418177973239864) (lf 16980599019) (lf 16980599019))) (node (node (lf 1253401) (lf 13087801408) (lf 846774591044419634) (lf 1253401)) (node (lf 66524279021593) (lf 9297996768450533867548) (lf 66524279021593) (lf 66524279021593)) (node (lf 942187) (lf 8855446081551400173658) (lf 942187) (lf 942187)) (node (lf 8658067521) (lf 129757338239046) (lf 8658067521) (lf 8658067521))) (node (node (lf 1269911) (lf 138546787221539) (lf 115454224416836) (lf 1269911)) (node (lf 1564847) (lf 102266258800686) (lf 1564847) (lf 1564847)) (node (lf 16846250187) (lf 860280997248581652) (lf 16846250187) (lf 16846250187)) (node (lf 3309867) (lf 8707610877302113878028) (lf 3309867) (lf 3309867)))) (node (node (node (lf 756688309946728580) (lf 3260771) (lf 9002857866071852417044) (lf 756688309946728580)) (node (lf 11342766245) (lf 9150449830861283524624) (lf 11342766245) (lf 11342766245)) (node (lf 1728595) (lf 8265006131814288850990) (lf 1728595) (lf 1728595)) (node (lf 16443662549) (lf 860288695306485802) (lf 16443662549) (lf 16443662549))) (node (node (lf 10134659219) (lf 878304192119652376) (lf 9002956954059747770404) (lf 10134659219)) (node (lf 12013838485) (lf 9150449835259330035736) (lf 12013838485) (lf 12013838485)) (node (lf 1810525) (lf 123159530176588) (lf 1810525) (lf 1810525)) (node (lf 68726792364093) (lf 122608163536956) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 10537361547) (lf 16107044931) (lf 7748479288848530505784) (lf 10537361547)) (node (lf 16711622809) (lf 8265105201110486532124) (lf 16711622809) (lf 16711622809)) (node (lf 1925283) (lf 860268902083624972) (lf 1925283) (lf 1925283)) (node (lf 17248821441) (lf 122609640210514) (lf 17248821441) (lf 17248821441))) (node (node (lf 6509830169) (lf 1008923977362178134) (lf 1099008059235991620) (lf 6509830169)) (node (lf 1663171) (lf 136351656640566) (lf 1663171) (lf 1663171)) (node (lf 139104396091627) (lf 1004418175557320724) (lf 139104396091627) (lf 139104396091627)) (node (lf 3391803) (lf 9002839847275296391180) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 1335429) (lf 3211591) (lf 909804097522712588) (lf 1335429)) (node (lf 1400995) (lf 83572547584016) (lf 1400995) (lf 1400995)) (node (lf 99740291179273090748661770) (lf 1736780) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16040714415) (lf 105014366879780) (lf 16040714415) (lf 16040714415))) (node (node (lf 15944059559947) (lf 3277173) (lf 7453232293481722200100) (lf 15944059559947)) (node (lf 61026049810471) (lf 7895909108658213191704) (lf 61026049810471) (lf 61026049810471)) (node (lf 121510330785941) (lf 9150449851752004452406) (lf 121510330785941) (lf 121510330785941)) (node (lf 16712130743) (lf 860288695843356722) (lf 16712130743) (lf 16712130743))) (node (node (lf 10268876947) (lf 107212853313564) (lf 91264163282982) (lf 10268876947)) (node (lf 31339772796967) (lf 9298122867041077215256) (lf 31339772796967) (lf 31339772796967)) (node (lf 123709890928797) (lf 8265105228598277226574) (lf 123709890928797) (lf 123709890928797)) (node (lf 9335178535360133824700) (lf 111063492804676) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 85837127663781805736230924) (lf 878307492667850806) (lf 8707854095871248138296) (lf 85837127663781805736230924)) (node (lf 9224227824150619963546) (lf 138549740404776) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1892455) (lf 76972189843468) (lf 1892455) (lf 1892455)) (node (lf 3277077) (lf 1099008064269221996) (lf 3277077) (lf 3277077)))) (node (node (node (lf 4630814725) (lf 3162451) (lf 8707601874500905631764) (lf 4630814725)) (node (lf 56628540203047) (lf 9150341744470226436112) (lf 56628540203047) (lf 56628540203047)) (node (lf 59928551710733) (lf 16644735096) (lf 59928551710733) (lf 59928551710733)) (node (lf 7852679219) (lf 1062972118612672548) (lf 7852679219) (lf 7852679219))) (node (node (lf 1140973575) (lf 3408255) (lf 828752496087728164) (lf 1140973575)) (node (lf 4362412049) (lf 10201169944) (lf 4362412049) (lf 4362412049)) (node (lf 135254830145746) (lf 9298167921729048674362) (lf 135254830145746) (lf 135254830145746)) (node (lf 140754200477940) (lf 1062947375842844722) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 5838675991) (lf 963877533915988008) (lf 846770195413827626) (lf 5838675991)) (node (lf 9076653869361651826838) (lf 10469605404) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1827031) (lf 1117015867118256224) (lf 1827031) (lf 1827031)) (node (lf 2056415) (lf 134148203995204) (lf 2056415) (lf 2056415))) (node (node (lf 8117414157133615939724) (lf 1116998271643877440) (lf 7748542341442337062972) (lf 8117414157133615939724)) (node (lf 16980123837) (lf 1080956277062467624) (lf 16980123837) (lf 16980123837)) (node (lf 8255283307) (lf 122604942589964) (lf 8255283307) (lf 8255283307)) (node (lf 3260709) (lf 738667309400621068) (lf 3260709) (lf 3260709)))) (node (node (node (lf 1187975) (lf 3277149) (lf 6936804515414115024916) (lf 1187975)) (node (lf 2751782949) (lf 954858788178214928) (lf 2751782949) (lf 2751782949)) (node (lf 1071978770998050958) (lf 7084369475098456277038) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 68727597867123) (lf 1004418176765280294) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 1140973581) (lf 963877532305375248) (lf 1062939679261229092) (lf 1140973581)) (node (lf 12550824083) (lf 7084369463003828371480) (lf 12550824083) (lf 12550824083)) (node (lf 104576584825608357357961242) (lf 9150548936441364922432) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16846315707) (lf 105015709335608) (lf 16846315707) (lf 16846315707))) (node (node (lf 10330428900450345598996) (lf 1597516) (lf 97861233049650) (lf 10330428900450345598996)) (node (lf 16711622839) (lf 116558702149660) (lf 16711622839) (lf 16711622839)) (node (lf 106994141370981130044981282) (lf 9298276025712291807322) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 8657969249) (lf 990902975072010314) (lf 8657969249) (lf 8657969249))) (node (node (lf 1237135) (lf 1008919579315667022) (lf 945866977925742660) (lf 1237135)) (node (lf 106115557171361) (lf 117659421818926) (lf 106115557171361) (lf 106115557171361)) (node (lf 1941613) (lf 828743701672427540) (lf 1941613) (lf 1941613)) (node (lf 3326257) (lf 6789203536828359393292) (lf 3326257) (lf 3326257)))) (node (node (node (lf 2885787659) (lf 3211625) (lf 990873288056537108) (lf 2885787659)) (node (lf 1400875) (lf 8265069165716397735952) (lf 1400875) (lf 1400875)) (node (lf 12470404365078690807826) (lf 1008901980485681198) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 136905641205973) (lf 93464864260138) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 12013723795) (lf 107212584878104) (lf 6789203551122010554406) (lf 12013723795)) (node (lf 12685090965) (lf 981868287690899480) (lf 12685090965) (lf 12685090965)) (node (lf 68725718605901) (lf 1008923970718318668) (lf 68725718605901) (lf 68725718605901)) (node (lf 114852565098911132447113276) (lf 1004418178241675324) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 14698111123) (lf 16643981379) (lf 9002857885863061717048) (lf 14698111123)) (node (lf 136901614182553) (lf 9298140883638609985564) (lf 136901614182553) (lf 136901614182553)) (node (lf 8929278100447367282850) (lf 738667311078342668) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3227907) (lf 1098993770618060882) (lf 3227907) (lf 3227907))) (node (node (lf 10805813401) (lf 1135024766928781398) (lf 1099008059235991622) (lf 10805813401)) (node (lf 11953940561512599404548) (lf 113262180548666) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 131957302051044) (lf 122605479460884) (lf 131957302051044) (lf 131957302051044)) (node (lf 3178813) (lf 846753702739410956) (lf 3178813) (lf 3178813)))))) (node (node (node (node (node (lf 155653) (lf 3440961) (lf 945832893065232396) (lf 155653)) (node (lf 15100813465) (lf 1080987068958376032) (lf 1062960569982451786) (lf 15100813465)) (node (lf 12027664488512300269574) (lf 136351925076026) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 7584211047) (lf 1004393987374891044) (lf 7584211047) (lf 7584211047))) (node (node (lf 9597722763) (lf 3178861) (lf 8707773011286746021908) (lf 9597722763)) (node (lf 102816082649227) (lf 8265105194513416765456) (lf 102816082649227) (lf 102816082649227)) (node (lf 133605092925651) (lf 8265105211006091182126) (lf 133605092925651) (lf 133605092925651)) (node (lf 16980549845) (lf 945860936517435434) (lf 16980549845) (lf 16980549845))) (node (node (lf 7748434236364146507923) (lf 981891931351760920) (lf 828753595465138214) (lf 7748434236364146507923)) (node (lf 12684927125) (lf 7896134288639582126104) (lf 12684927125) (lf 12684927125)) (node (lf 68725987057693) (lf 1117012562409111628) (lf 68725987057693) (lf 68725987057693)) (node (lf 141304224719085) (lf 103361073111100) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 1286173) (lf 878307492130979886) (lf 101162049634360) (lf 1286173)) (node (lf 67623924949035) (lf 100066832859176) (lf 67623924949035) (lf 67623924949035)) (node (lf 7047258149) (lf 765688908842614796) (lf 7047258149) (lf 7047258149)) (node (lf 3244301) (lf 122610311299164) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1204363) (lf 3162443) (lf 990868890815528972) (lf 1204363)) (node (lf 10773348921001831055364) (lf 7895891089861657165840) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 129207314768011) (lf 16643981388) (lf 129207314768011) (lf 129207314768011)) (node (lf 70926084186217) (lf 1004413778584485924) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 9887797105876965343236) (lf 3424633) (lf 9002776810074652622884) (lf 9887797105876965343236)) (node (lf 855780147877691534) (lf 92369177608216) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 134154714497172) (lf 1135023666544738358) (lf 134154714497172) (lf 134154714497172)) (node (lf 16577650871) (lf 97862910771250) (lf 16577650871) (lf 16577650871))) (node (node (lf 117108525703317) (lf 1008913529384468508) (lf 909818391173873702) (lf 117108525703317)) (node (lf 101717107957927) (lf 9150593950447406153752) (lf 101717107957927) (lf 101717107957927)) (node (lf 9298167940976811344028) (lf 9298140911126400680014) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 1007727) (lf 122609640030276) (lf 1007727) (lf 1007727))) (node (node (lf 121508719730843) (lf 1080971125167358006) (lf 103358791188540) (lf 121508719730843)) (node (lf 68723570860061) (lf 8855220874082240544808) (lf 68723570860061) (lf 68723570860061)) (node (lf 16040911015) (lf 909832137485139980) (lf 16040911015) (lf 16040911015)) (node (lf 3391773) (lf 6936642381429482881036) (lf 3391773) (lf 3391773)))) (node (node (node (lf 11074117765) (lf 3178841) (lf 9002758786880050085908) (lf 11074117765)) (node (lf 96218610196615) (lf 9664299024) (lf 96218610196615) (lf 96218610196615)) (node (lf 12249052438445024641036) (lf 138552827412566) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 16577896691) (lf 1004396186532397094) (lf 16577896691) (lf 16577896691))) (node (node (lf 5301985295) (lf 878285499884830736) (lf 9002839860469435924516) (lf 5301985295)) (node (lf 1369155863667130408) (lf 123155503644696) (lf 1369155863667130408) (lf 1369155863667130408)) (node (lf 6510272537) (lf 954876383585747008) (lf 6510272537) (lf 6510272537)) (node (lf 140754200461496) (lf 105015709040696) (lf 140754200461496) (lf 140754200461496))) (node (node (lf 14429659287) (lf 11677491246) (lf 6936804531906789441586) (lf 14429659287)) (node (lf 66524816023607) (lf 136349911810076) (lf 66524816023607) (lf 66524816023607)) (node (lf 15101304993) (lf 8855419057754612645974) (lf 15101304993) (lf 15101304993)) (node (lf 1958111) (lf 122609640030278) (lf 1958111) (lf 1958111))) (node (node (lf 221199) (lf 117653516156963) (lf 8117513251714218213436) (lf 221199)) (node (lf 532543) (lf 1080980470076669992) (lf 532543) (lf 532543)) (node (lf 7181262891) (lf 1098955282677751820) (lf 7181262891) (lf 7181262891)) (node (lf 3227943) (lf 8707601870102859120652) (lf 3227943) (lf 3227943)))) (node (node (node (lf 11342651525) (lf 3473761) (lf 828743702276407316) (lf 11342651525)) (node (lf 57728185999399) (lf 954863186224791568) (lf 57728185999399) (lf 57728185999399)) (node (lf 15101190289) (lf 9297978763947629002798) (lf 15101190289) (lf 15101190289)) (node (lf 1675407238955417700) (lf 1062954526560845862) (lf 1675407238955417700) (lf 1675407238955417700))) (node (node (lf 1319057) (lf 1135014318145765392) (lf 1062939679261245476) (lf 1319057)) (node (lf 12685090995) (lf 9297978751853001097240) (lf 12685090995) (lf 12685090995)) (node (lf 138003407855819) (lf 9298276011418640646208) (lf 138003407855819) (lf 138003407855819)) (node (lf 2072701) (lf 1098983324787834936) (lf 2072701) (lf 2072701))) (node (node (lf 12416458905) (lf 14362894422) (lf 909824986230341682) (lf 12416458905)) (node (lf 136901614297257) (lf 1134992876326453276) (lf 136901614297257) (lf 136901614297257)) (node (lf 1876131) (lf 122605479125012) (lf 1876131) (lf 1876131)) (node (lf 17249050849) (lf 1062960575552520266) (lf 17249050849) (lf 17249050849))) (node (node (lf 1318945) (lf 119860996104282) (lf 115455700910148) (lf 1318945)) (node (lf 1153027620231151776) (lf 138550143057966) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 68727060930637) (lf 81370236354580) (lf 68727060930637) (lf 68727060930637)) (node (lf 3309875) (lf 6936804511016068513804) (lf 3309875) (lf 3309875))))) (node (node (node (node (lf 155655) (lf 3178821) (lf 1098955282677530636) (lf 155655)) (node (lf 8265006124671490523280) (lf 1117024657037197347) (lf 1099008059235991656) (lf 8265006124671490523280)) (node (lf 1663051) (lf 14228652096) (lf 1663051) (lf 1663051)) (node (lf 7449731119) (lf 1004400584444756004) (lf 7449731119) (lf 7449731119))) (node (node (lf 11476787339) (lf 3408241) (lf 1098959680724336660) (lf 11476787339)) (node (lf 1053944579064422562) (lf 8855446040869469945872) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 133605361377491) (lf 9298140893534214635566) (lf 133605361377491) (lf 133605361377491)) (node (lf 8121147479) (lf 105014769811498) (lf 8121147479) (lf 8121147479))) (node (node (lf 10182728842672787832836) (lf 1116982327987077144) (lf 8707691956389057855526) (lf 10182728842672787832836)) (node (lf 846777896962130068) (lf 963886878691082264) (lf 846777896962130068) (lf 846777896962130068)) (node (lf 123709890978005) (lf 1135030259721961548) (lf 123709890978005) (lf 123709890978005)) (node (lf 139104664527037) (lf 1062952873400983612) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 33537050976269) (lf 963877534318641198) (lf 101162049650744) (lf 33537050976269)) (node (lf 138001394393267) (lf 113260972589096) (lf 138001394393267) (lf 138001394393267)) (node (lf 7852564549) (lf 860288693293219852) (lf 7852564549) (lf 7852564549)) (node (lf 3408145) (lf 1099000919389798492) (lf 3408145) (lf 3408145)))) (node (node (node (lf 1597587) (lf 3342667) (lf 6125057704176870785044) (lf 1597587)) (node (lf 15369314469) (lf 92368640737296) (lf 15369314469) (lf 15369314469)) (node (lf 1053962173196812426) (lf 123159127523406) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 13577380161132323242088) (lf 990882084351082532) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 702640716170477700) (lf 3375485) (lf 7453286336677250744356) (lf 702640716170477700)) (node (lf 8781505959233624260750) (lf 7895963151853741735960) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 5839151175) (lf 8855301948771138011194) (lf 5839151175) (lf 5839151175)) (node (lf 8121147497) (lf 909824987639660594) (lf 8121147497) (lf 8121147497))) (node (node (lf 14295474325) (lf 11275624488) (lf 1098969576328986662) (lf 14295474325)) (node (lf 135802102669479) (lf 92369446043676) (lf 135802102669479) (lf 135802102669479)) (node (lf 1826911) (lf 1008923978503028822) (lf 1826911) (lf 1826911)) (node (lf 2105595) (lf 12818645060) (lf 2105595) (lf 2105595))) (node (node (lf 103914386137229) (lf 963877535123947578) (lf 103361072889916) (lf 103914386137229)) (node (lf 1423205656265465884) (lf 9150404808059149271080) (lf 1423205656265465884) (lf 1423205656265465884)) (node (lf 66528037642281) (lf 945832893937762316) (lf 66528037642281) (lf 66528037642281)) (node (lf 3408159) (lf 8707529812508821061644) (lf 3408159) (lf 3408159)))) (node (node (node (lf 4764917767) (lf 3391835) (lf 8117333085738890510356) (lf 4764917767)) (node (lf 127005875364007) (lf 119856431841296) (lf 127005875364007) (lf 127005875364007)) (node (lf 61028197556295) (lf 138553095848026) (lf 61028197556295) (lf 61028197556295)) (node (lf 16577880275) (lf 860288695038050342) (lf 16577880275) (lf 16577880275))) (node (node (lf 11745222795) (lf 13087408144) (lf 846766896878944292) (lf 11745222795)) (node (lf 63225878470707) (lf 6715398552731947221016) (lf 63225878470707) (lf 63225878470707)) (node (lf 189122443132952) (lf 1008922877649223744) (lf 189122443132952) (lf 189122443132952)) (node (lf 8255332443) (lf 122607895101496) (lf 8255332443) (lf 8255332443))) (node (node (lf 14429642887) (lf 12483584058) (lf 7748461271151486107698) (lf 14429642887)) (node (lf 35737953443865) (lf 954863187030097948) (lf 35737953443865) (lf 35737953443865)) (node (lf 942181) (lf 9150593984532266614870) (lf 942181) (lf 942181)) (node (lf 8658067577) (lf 14966128710) (lf 8658067577) (lf 8658067577))) (node (node (lf 1319055) (lf 123158389325900) (lf 1098981670956892220) (lf 1319055)) (node (lf 1581247) (lf 9150548923247225389096) (lf 1581247) (lf 1581247)) (node (lf 15906726059) (lf 1004392886789505044) (lf 15906726059) (lf 15906726059)) (node (lf 3195179) (lf 747674508521160716) (lf 3195179) (lf 3195179)))) (node (node (node (lf 1253521) (lf 3162467) (lf 7748479269057321205780) (lf 1253521)) (node (lf 7046897705) (lf 7896071233846752313360) (lf 7046897705) (lf 7046897705)) (node (lf 1974417) (lf 864786791067549742) (lf 1974417) (lf 1974417)) (node (lf 16712114419) (lf 1099000915765919782) (lf 16712114419) (lf 16712114419))) (node (node (lf 5570256915) (lf 13087473688) (lf 8707773020082839044132) (lf 5570256915)) (node (lf 12685041829) (lf 8043645190834743672856) (lf 12685041829) (lf 12685041829)) (node (lf 9224371956933029675162) (lf 1008919572671742028) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 68727329366109) (lf 103360468910140) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 6107144219) (lf 15033983072) (lf 1062947375842918450) (lf 6107144219)) (node (lf 16711688377) (lf 1008922875233304604) (lf 16711688377) (lf 16711688377)) (node (lf 1892515) (lf 122609103093823) (lf 1892515) (lf 1892515)) (node (lf 17249018049) (lf 1099000918181838922) (lf 17249018049) (lf 17249018049))) (node (node (lf 6509830173) (lf 138552693776508) (lf 1062970465587003460) (lf 6509830173)) (node (lf 581699) (lf 117659958689846) (lf 581699) (lf 581699)) (node (lf 13429788193594314408012) (lf 909808494965243924) (lf 13429788193594314408012) (lf 13429788193594314408012)) (node (lf 3506487) (lf 8117396131735627300876) (lf 3506487) (lf 3506487))))) (node (node (node (node (lf 1106053) (lf 3293509) (lf 1062926485121712140) (lf 1106053)) (node (lf 417827) (lf 1135043453861691459) (lf 417827) (lf 417827)) (node (lf 58829979639883) (lf 131954281152576) (lf 58829979639883) (lf 58829979639883)) (node (lf 16175194287) (lf 105014366863396) (lf 16175194287) (lf 16175194287))) (node (node (lf 13624500363) (lf 3178869) (lf 6936723459416915230756) (lf 13624500363)) (node (lf 1433647) (lf 6862891440528599253016) (lf 1433647) (lf 1433647)) (node (lf 8929206032956583854226) (lf 954865387798216758) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 16712130803) (lf 1098983323848310826) (lf 16712130803) (lf 16712130803))) (node (node (lf 1243008891726479364) (lf 10940022812) (lf 8117414160427787976742) (lf 1243008891726479364)) (node (lf 1098981675118133396) (lf 1135023664531472408) (lf 1098981675118133396) (lf 1098981675118133396)) (node (lf 121510733455517) (lf 1008922878588747854) (lf 121510733455517) (lf 121510733455517)) (node (lf 9445872513900345131196) (lf 12818366532) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 85837127537679366701088780) (lf 1116988376039227438) (lf 8707773031077955321912) (lf 85837127537679366701088780)) (node (lf 7010609527555859234970) (lf 123156577386536) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 15906676901) (lf 846753702135431180) (lf 15906676901) (lf 15906676901)) (node (lf 3522833) (lf 134153237332072) (lf 3522833) (lf 3522833)))) (node (node (node (lf 4630618117) (lf 3457359) (lf 738671707447132180) (lf 4630618117)) (node (lf 30239724216359) (lf 954855489643282448) (lf 30239724216359) (lf 30239724216359)) (node (lf 42336231399437) (lf 14363033686) (lf 42336231399437) (lf 42336231399437)) (node (lf 1990771) (lf 122606553202724) (lf 1990771) (lf 1990771))) (node (node (lf 85771370446980) (lf 3539325) (lf 9002812838871671652388) (lf 85771370446980)) (node (lf 4362461201) (lf 100065759117336) (lf 4362461201) (lf 4362461201)) (node (lf 5839052823) (lf 8265123232001670463546) (lf 5839052823) (lf 5839052823)) (node (lf 8658034793) (lf 105015306682418) (lf 8658034793) (lf 8658034793))) (node (node (lf 1677910035) (lf 864783498371137576) (lf 8117396148228301717546) (lf 1677910035)) (node (lf 7010591510958326464662) (lf 100066027552796) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 778319) (lf 1008926177526284378) (lf 778319) (lf 778319)) (node (lf 2105535) (lf 129749620613188) (lf 2105535) (lf 2105535))) (node (node (lf 6936696433977169445004) (lf 1008911880586788928) (lf 990895278289109052) (lf 6936696433977169445004)) (node (lf 16980091067) (lf 8855301938875533361192) (lf 16980091067) (lf 16980091067)) (node (lf 13282196222757368004648) (lf 1004423672578670604) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3178789) (lf 6789140486433576091660) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1368199) (lf 3539291) (lf 801722102230433812) (lf 1368199)) (node (lf 8486322021408760414342) (lf 138548129792016) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 12322920488879339913230) (lf 136355548954736) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 16309182643) (lf 122606687125542) (lf 16309182643) (lf 16309182643))) (node (node (lf 13892968591) (lf 107212048007184) (lf 909817289648930852) (lf 13892968591)) (node (lf 12550856883) (lf 8264925054926368129048) (lf 12550856883) (lf 12550856883)) (node (lf 67626072694859) (lf 8043744292016778559552) (lf 67626072694859) (lf 67626072694859)) (node (lf 16980599003) (lf 990896933730746424) (lf 16980599003) (lf 16980599003))) (node (node (lf 1677910037) (lf 622627) (lf 8117414167024857743410) (lf 1677910037)) (node (lf 12953526455) (lf 954868684588318748) (lf 12953526455) (lf 12953526455)) (node (lf 876611) (lf 9150593986731289870426) (lf 876611) (lf 876611)) (node (lf 8658034801) (lf 134148203995206) (lf 8658034801) (lf 8658034801))) (node (node (lf 1269903) (lf 138551552344140) (lf 6979895364) (lf 1269903)) (node (lf 1581121) (lf 105564793733166) (lf 1581121) (lf 1581121)) (node (lf 16846250155) (lf 1004396185324437524) (lf 16846250155) (lf 16846250155)) (node (lf 3326251) (lf 9002758782482003574796) (lf 3326251) (lf 3326251)))) (node (node (node (lf 1138699) (lf 3309923) (lf 81368558632980) (lf 1138699)) (node (lf 12416524455) (lf 963849490866470928) (lf 12416524455) (lf 12416524455)) (node (lf 63228026216531) (lf 8855301942174068244526) (lf 63228026216531) (lf 63228026216531)) (node (lf 139104933028069) (lf 860290894329774122) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 10403094675) (lf 864780748853870616) (lf 8707854084876131860516) (lf 10403094675)) (node (lf 16443138213) (lf 9298023787849274884120) (lf 16443138213) (lf 16443138213)) (node (lf 53332555817037) (lf 136353669906508) (lf 53332555817037) (lf 53332555817037)) (node (lf 114852675792889672658419804) (lf 909830485197799484) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 12550643867) (lf 16107724912) (lf 8117414170323392626744) (lf 12550643867)) (node (lf 106115288604825) (lf 9298122869240100470812) (lf 106115288604825) (lf 106115288604825)) (node (lf 1990851) (lf 666609717040283660) (lf 1990851) (lf 1990851)) (node (lf 3162371) (lf 1062964968028889170) (lf 3162371) (lf 3162371))) (node (node (lf 4362346513) (lf 1080981571400237142) (lf 111057654333510) (lf 4362346513)) (node (lf 1728707) (lf 138550679928886) (lf 1728707) (lf 1728707)) (node (lf 139104396091621) (lf 990873288258060308) (lf 139104396091621) (lf 139104396091621)) (node (lf 3440955) (lf 846753700323491852) (lf 3440955) (lf 3440955))))) (node (node (node (node (lf 1597573) (lf 3227975) (lf 8707773006888699510796) (lf 1597573)) (node (lf 1466531) (lf 6420151563962208682000) (lf 1466531) (lf 1466531)) (node (lf 99740291233316286277107722) (lf 14362001484) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 8855513644349823500462) (lf 90166329393188) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 42332338626565) (lf 3309941) (lf 747687705076613156) (lf 42332338626565)) (node (lf 91277957943849737030778894) (lf 8043483061248158040088) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 134704470319253) (lf 9298023804341949300790) (lf 134704470319253) (lf 134704470319253)) (node (lf 16577880279) (lf 1004403883919212594) (lf 16577880279) (lf 16577880279))) (node (node (lf 10537312403) (lf 927848736091652124) (lf 909818389160558630) (lf 10537312403)) (node (lf 30239992635415) (lf 8265123213309972791320) (lf 30239992635415) (lf 30239992635415)) (node (lf 139103322218653) (lf 8855401038958056620110) (lf 139103322218653) (lf 139103322218653)) (node (lf 9445872510601273245884) (lf 111057050353732) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 86322065875085) (lf 107214598144054) (lf 9003002001051137835064) (lf 86322065875085)) (node (lf 9224227823600260169882) (lf 6862972514117985091624) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 7986815079) (lf 122604942295052) (lf 7986815079) (lf 7986815079)) (node (lf 3293461) (lf 1099008059235991647) (lf 3293461) (lf 3293461)))) (node (node (node (lf 1155205) (lf 3195219) (lf 9002749779680795328532) (lf 1155205)) (node (lf 56628540137479) (lf 95667175669776) (lf 56628540137479) (lf 56628540137479)) (node (lf 59929625468997) (lf 16913170556) (lf 59929625468997) (lf 59929625468997)) (node (lf 7986896979) (lf 1098983323445657636) (lf 7986896979) (lf 7986896979))) (node (node (lf 3154255887) (lf 3441023) (lf 7453313358275015016484) (lf 3154255887)) (node (lf 7583834153) (lf 113259898847256) (lf 7583834153) (lf 7583834153)) (node (lf 122060220809366) (lf 9298276008120105762874) (lf 122060220809366) (lf 122060220809366)) (node (lf 1153058410315284664) (lf 1062972119552196658) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 5838921751) (lf 1080956280485314600) (lf 8707709972986590625834) (lf 5838921751)) (node (lf 9076653868811560468630) (lf 14228357148) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1827023) (lf 1135030265627770976) (lf 1827023) (lf 1827023)) (node (lf 2056383) (lf 134155384815684) (lf 2056383) (lf 2056383))) (node (node (lf 8117414155484147122316) (lf 1116999922857476160) (lf 8117477222917199183932) (lf 8117414155484147122316)) (node (lf 139101174472861) (lf 7896134297435675148328) (lf 139101174472861) (lf 139101174472861)) (node (lf 7315742795) (lf 1062954524816015372) (lf 7315742795) (lf 7315742795)) (node (lf 3309861) (lf 7453223273088327909388) (lf 3309861) (lf 3309861)))) (node (node (node (lf 11342651527) (lf 3318163) (lf 828743699860488212) (lf 11342651527)) (node (lf 31338833174565) (lf 7895990169053459496976) (lf 31338833174565) (lf 31338833174565)) (node (lf 1843407) (lf 819750794793762862) (lf 1843407) (lf 1843407)) (node (lf 13724936103172250681444) (lf 1004423674323501094) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 1224996691971784716) (lf 981891930814890000) (lf 1098968476817063972) (lf 1224996691971784716)) (node (lf 16308986035) (lf 954863186761662488) (lf 16308986035) (lf 16308986035)) (node (lf 104576584825608357357895706) (lf 9150566950839874437184) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16846250203) (lf 101162049855544) (lf 16846250203) (lf 16846250203))) (node (node (lf 10268893333) (lf 13825761358) (lf 909824986230325298) (lf 10268893333)) (node (lf 106115288719529) (lf 963856087936237596) (lf 106115288719529) (lf 106115288719529)) (node (lf 1892581) (lf 9150666047623862812768) (lf 1892581) (lf 1892581)) (node (lf 8657969217) (lf 1004423676739420234) (lf 8657969217) (lf 8657969217))) (node (node (lf 1564823) (lf 1080977173353726030) (lf 990902974870536260) (lf 1564823)) (node (lf 141300197728441) (lf 119858445107246) (lf 141300197728441) (lf 141300197728441)) (node (lf 68727060930667) (lf 1004403881905946644) (lf 68727060930667) (lf 68727060930667)) (node (lf 3162419) (lf 6936777489418304241676) (lf 3162419) (lf 3162419)))) (node (node (node (lf 5033271307) (lf 3228009) (lf 81370840334356) (lf 5033271307)) (node (lf 32438747488267) (lf 963886878154211344) (lf 32438747488267) (lf 32438747488267)) (node (lf 12470512451469747699730) (lf 1080959575597350958) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 16712114405) (lf 122606955561002) (lf 16712114405) (lf 16712114405))) (node (node (lf 14161207443) (lf 927848735823216664) (lf 801732000116785190) (lf 14161207443)) (node (lf 16443220153) (lf 1008889885857775640) (lf 16443220153) (lf 16443220153)) (node (lf 51133398229021) (lf 1117010363385823308) (lf 51133398229021) (lf 51133398229021)) (node (lf 114852675792886373586534460) (lf 990896933999181884) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 12550627467) (lf 16644595832) (lf 101159767932984) (lf 12550627467)) (node (lf 9150449853405433495704) (lf 9150593952646429409308) (lf 9150449853405433495704) (lf 9150449853405433495704)) (node (lf 1876069) (lf 1004392886252634124) (lf 1876069) (lf 1876069)) (node (lf 3260675) (lf 1098993765584724050) (lf 3260675) (lf 3260675))) (node (node (lf 10805813393) (lf 1008926176385433690) (lf 945866979402203210) (lf 10805813393)) (node (lf 1459221259480481796) (lf 14228602938) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 138554573168874) (lf 1062930883168428052) (lf 138554573168874) (lf 138554573168874)) (node (lf 3277117) (lf 8707709956493916209164) (lf 3277117) (lf 3277117)))))) (node (node (node (node (node (lf 286725) (lf 3506497) (lf 990868890010025996) (lf 286725)) (node (lf 12953329809) (lf 1117015863829921888) (lf 1098989367538286666) (lf 12953329809)) (node (lf 12027736546106338197510) (lf 138550948364346) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 7584211023) (lf 860280998322323492) (lf 7584211023) (lf 7584211023))) (node (node (lf 10403029131) (lf 3244397) (lf 9002920916466635718676) (lf 10403029131)) (node (lf 129205167055019) (lf 8855401004873196158992) (lf 129205167055019) (lf 129205167055019)) (node (lf 118211795902611) (lf 8855401021365870575662) (lf 118211795902611) (lf 118211795902611)) (node (lf 16443547861) (lf 1004418177033715754) (lf 16443547861) (lf 16443547861))) (node (node (lf 1220629) (lf 1008895936929988632) (lf 828753595599355942) (lf 1220629)) (node (lf 16443220133) (lf 8265069170114444247064) (lf 16443220133) (lf 16443220133)) (node (lf 68725718491165) (lf 1135026961187029068) (lf 68725718491165) (lf 68725718491165)) (node (lf 141304224653533) (lf 122608163815484) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 15944730714125) (lf 107214061273134) (lf 1062950674377506872) (lf 15944730714125)) (node (lf 94905178124558541550665754) (lf 102265856147496) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 7852630117) (lf 860285394758287372) (lf 7852630117) (lf 7852630117)) (node (lf 3293453) (lf 1062970465587028060) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1335435) (lf 3195211) (lf 8707854071681992327180) (lf 1335435)) (node (lf 10773348921001831055364) (lf 8855121781696298680336) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 1053962173398212802) (lf 16912449612) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 7584194665) (lf 945860936114782244) (lf 7584194665) (lf 7584194665))) (node (node (lf 9887797112474236461066) (lf 3449251) (lf 6789203550022498926628) (lf 9887797112474236461066)) (node (lf 1071961176664260774) (lf 6715371531134182948888) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 1098999269653364884) (lf 8265123229802647207990) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 9150697582724241866934) (lf 122607492431922) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 10268876933) (lf 1080971123422527516) (lf 8707773021182350671910) (lf 10268876933)) (node (lf 101717107957911) (lf 9298167903037351002136) (lf 101717107957911) (lf 101717107957911)) (node (lf 1135030266232520860) (lf 9150593980134220103758) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 1007711) (lf 120959097602116) (lf 1007711) (lf 1007711))) (node (node (lf 88521223348365) (lf 1116999922186387510) (lf 909830483788464188) (lf 88521223348365)) (node (lf 68723839311901) (lf 9150368779262130241576) (lf 68723839311901) (lf 68723839311901)) (node (lf 16577781927) (lf 909804096918732812) (lf 16577781927) (lf 16577781927)) (node (lf 3490077) (lf 666609715228344332) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1105927) (lf 3277145) (lf 6789167512429386874900) (lf 1105927)) (node (lf 127005338443943) (lf 113259361976336) (lf 127005338443943) (lf 127005338443943)) (node (lf 12249124504285601153036) (lf 123159932829786) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 16846332147) (lf 860285396503117862) (lf 16846332147) (lf 16846332147))) (node (node (lf 9731956875) (lf 878287698908119056) (lf 846766894463025188) (lf 9731956875)) (node (lf 1369155862459121680) (lf 131951596797976) (lf 1369155862459121680) (lf 1369155862459121680)) (node (lf 8120885273) (lf 7896134310629814681664) (lf 8120885273) (lf 8120885273)) (node (lf 2056315) (lf 122607895085112) (lf 2056315) (lf 2056315))) (node (node (lf 12282159251) (lf 13087653934) (lf 828760192534904882) (lf 12282159251)) (node (lf 31339772715033) (lf 138548935098396) (lf 31339772715033) (lf 31339772715033)) (node (lf 1153045214564941984) (lf 9150566962934502342742) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 1958079) (lf 120952655151174) (lf 1958079) (lf 1958079))) (node (node (lf 86441664369572614215221262) (lf 117660831105100) (lf 9002956967253887303740) (lf 86441664369572614215221262)) (node (lf 516155) (lf 1117009267095699496) (lf 516155) (lf 516155)) (node (lf 16040960235) (lf 1099000914021089292) (lf 16040960235) (lf 16040960235)) (node (lf 3309863) (lf 9002749775282748817420) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1253509) (lf 3490145) (lf 8707691946493453205524) (lf 1253509)) (node (lf 3825541157) (lf 9150404794865009737744) (lf 3825541157) (lf 3825541157)) (node (lf 16174932113) (lf 7084387489496965791790) (lf 16174932113) (lf 16174932113)) (node (lf 1675407239156768868) (lf 1062972118746890278) (lf 1675407239156768868) (lf 1675407239156768868))) (node (node (lf 1204243) (lf 878287699444989976) (lf 1098968476817080356) (lf 1204243)) (node (lf 12416606373) (lf 8043618169236979400728) (lf 12416606373) (lf 12416606373)) (node (lf 120410684874907) (lf 116562057609292) (lf 120410684874907) (lf 120410684874907)) (node (lf 68727732084845) (lf 1098979471933562936) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 828750302635278484) (lf 14631067738) (lf 1098976173398474802) (lf 828750302635278484)) (node (lf 136901614297241) (lf 7896134290838605381660) (lf 136901614297241) (lf 136901614297241)) (node (lf 1925351) (lf 122606687084582) (lf 1925351) (lf 1925351)) (node (lf 17249050817) (lf 1062960569982378058) (lf 17249050817) (lf 17249050817))) (node (node (lf 2214830105) (lf 123159530987616) (lf 1062964968028782660) (lf 2214830105)) (node (lf 1153027620231119008) (lf 105565330604086) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 110016824881924623630630988) (lf 122605479165972) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (node (lf 3326259) (lf 828739301813977100) (lf 3326259) (lf 3326259))))) (node (node (node (node (lf 286727) (lf 3195205) (lf 909804095509413900) (lf 286727)) (node (lf 303139) (lf 1117024659922944112) (lf 303139) (lf 303139)) (node (lf 50033081294923) (lf 117660629778496) (lf 50033081294923) (lf 50033081294923)) (node (lf 16175194347) (lf 860288694903832612) (lf 16175194347) (lf 16175194347))) (node (node (lf 13624270987) (lf 3457393) (lf 9003074038853966594068) (lf 13624270987)) (node (lf 1053937981793255562) (lf 9150593946049359642640) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 8929206034056162730178) (lf 8855446057362144362542) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 8121147447) (lf 122606955855914) (lf 8121147447) (lf 8121147447))) (node (node (lf 10182728842672787832836) (lf 1116999920173121560) (lf 9002839861568947552294) (lf 10182728842672787832836)) (node (lf 1098981675520901284) (lf 981901277200597016) (lf 1098981675520901284) (lf 1098981675520901284)) (node (lf 139103322218715) (lf 1135039055815114828) (lf 139103322218715) (lf 139103322218715)) (node (lf 139104664395965) (lf 1062972120223285308) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 51129237020685) (lf 981891932828155950) (lf 1098979471933358136) (lf 51129237020685)) (node (lf 103916399583387) (lf 14228455464) (lf 103916399583387) (lf 103916399583387)) (node (lf 7852564517) (lf 828739303625916428) (lf 7852564517) (lf 7852564517)) (node (lf 3440913) (lf 129755190755432) (lf 3440913) (lf 3440913)))) (node (node (node (lf 7158066364012550996100) (lf 3391821) (lf 6567779561946705330196) (lf 7158066364012550996100)) (node (lf 15369281669) (lf 6420223621556246741008) (lf 15369281669) (lf 15369281669)) (node (lf 8634058124478159274122) (lf 131955220676686) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16175194349) (lf 1004423674189283364) (lf 16175194349) (lf 16175194349))) (node (node (lf 702640716170477700) (lf 3391869) (lf 7748434241857140441124) (lf 702640716170477700)) (node (lf 4362461225) (lf 8264898033328603856920) (lf 4362461225) (lf 4362461225)) (node (lf 7986667603) (lf 9150449853951027707962) (lf 7986667603) (lf 7986667603)) (node (lf 8121131113) (lf 1004413779524010034) (lf 8121131113) (lf 8121131113))) (node (node (lf 14295408773) (lf 13087604776) (lf 9003074048749571244070) (lf 14295408773)) (node (lf 100617327796375) (lf 8264898035527627112476) (lf 100617327796375) (lf 100617327796375)) (node (lf 794719) (lf 1080981572541087830) (lf 794719) (lf 794719)) (node (lf 2105591) (lf 6980100164) (lf 2105591) (lf 2105591))) (node (node (lf 121506572181645) (lf 1008913531397734458) (lf 1062952873400762428) (lf 121506572181645)) (node (lf 12953559227) (lf 8264979106917989695528) (lf 12953559227) (lf 12953559227)) (node (lf 13282196226605860044900) (lf 1004418175020449804) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3440927) (lf 9002677717688710758412) (lf 3440927) (lf 3440927)))) (node (node (node (lf 4765048839) (lf 3440987) (lf 9002776801278559600660) (lf 4765048839)) (node (lf 6715398561535624495238) (lf 123154966773776) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 43435743043599) (lf 131956428636256) (lf 43435743043599) (lf 43435743043599)) (node (lf 16577880243) (lf 828753597277077542) (lf 16577880243) (lf 16577880243))) (node (node (lf 13892706443) (lf 878297594512916496) (lf 8707709969688055742500) (lf 13892706443)) (node (lf 11289668611578869858322) (lf 7084333434206809341976) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 189124053745688) (lf 1080980471687282752) (lf 189124053745688) (lf 189124053745688)) (node (lf 8255135803) (lf 1004413779926663224) (lf 8255135803) (lf 8255135803))) (node (node (lf 14429905047) (lf 13087752250) (lf 828760194950823986) (lf 14429905047)) (node (lf 66524816023593) (lf 954865386053386268) (lf 66524816023593) (lf 66524816023593)) (node (lf 876647) (lf 9298167937122211463254) (lf 876647) (lf 876647)) (node (lf 8658067569) (lf 129755190755398) (lf 8658067569) (lf 8658067569))) (node (node (lf 1564833) (lf 131954482479180) (lf 9003074060844199149628) (lf 1564833)) (node (lf 1564859) (lf 9150593959243499175976) (lf 1564859) (lf 1564859)) (node (lf 16040943819) (lf 860278798225293332) (lf 16040943819) (lf 16040943819)) (node (lf 3244331) (lf 8117315066942334484492) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1384593) (lf 3195235) (lf 846758100785922068) (lf 1384593)) (node (lf 10920940896786378440740) (lf 8265006115321614434320) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 16175079569) (lf 954868685796278318) (lf 16175079569) (lf 16175079569)) (node (lf 139104664576213) (lf 860285396771553322) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 5570453523) (lf 878297595049787416) (lf 9002920925262728740900) (lf 5570453523)) (node (lf 12685041813) (lf 8265006119719660945432) (lf 12685041813) (lf 12685041813)) (node (lf 9224371956933029609626) (lf 117661971955788) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 68727329366077) (lf 122608163520572) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 6107389979) (lf 16107044899) (lf 846777889579302968) (lf 6107389979)) (node (lf 12416524441) (lf 1135023664799907868) (lf 12416524441) (lf 12416524441)) (node (lf 1990891) (lf 122609640030271) (lf 1990891) (lf 1990891)) (node (lf 17248952545) (lf 1004423677276291154) (lf 17248952545) (lf 17248952545))) (node (node (lf 2214797329) (lf 981902379597906006) (lf 129749620686916) (lf 2214797329)) (node (lf 614467) (lf 123157516910646) (lf 614467) (lf 614467)) (node (lf 13429788191944845590604) (lf 1004413777510744084) (lf 13429788191944845590604) (lf 13429788191944845590604)) (node (lf 3522871) (lf 828739304229896204) (lf 3522871) (lf 3522871))))) (node (node (node (node (lf 1138821) (lf 3342661) (lf 7748542315054057996300) (lf 1138821)) (node (lf 1351843) (lf 1135043458626453624) (lf 1351843) (lf 1351843)) (node (lf 99740291233317385855918146) (lf 136352327729216) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 16040943791) (lf 90166329376804) (lf 16040943791) (lf 16040943791))) (node (node (lf 7453250302387237781643) (lf 3195253) (lf 747687702660694052) (lf 7453250302387237781643)) (node (lf 3154468903) (lf 702645109854011416) (lf 3154468903) (lf 3154468903)) (node (lf 8929206034056095482002) (lf 9150422830154240180278) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16712130791) (lf 1098971775352168490) (lf 16712130791) (lf 16712130791))) (node (node (lf 1243008891927830532) (lf 13087506460) (lf 846767996390572070) (lf 1243008891927830532)) (node (lf 1098981675520786580) (lf 8043744270026546003992) (lf 1098981675520786580) (lf 1098981675520786580)) (node (lf 139103053766813) (lf 1117009269645836366) (lf 139103053766813) (lf 139103053766813)) (node (lf 9445872513900345000124) (lf 6375915588) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 85837127663781805736280084) (lf 1116999921649516590) (lf 8117513249515194957880) (lf 85837127663781805736280084)) (node (lf 9224227824150620029098) (lf 131952670539816) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 16443547813) (lf 1004406080392364044) (lf 16443547813) (lf 16443547813)) (node (lf 3391763) (lf 134148204068959) (lf 3391763) (lf 3391763)))) (node (node (node (lf 2483200005) (lf 3490127) (lf 7748371182666264117268) (lf 2483200005)) (node (lf 56628540153895) (lf 8264898028930557345808) (lf 56628540153895) (lf 56628540153895)) (node (lf 59929625469003) (lf 15034122336) (lf 59929625469003) (lf 59929625469003)) (node (lf 8255348851) (lf 1062954526426628132) (lf 8255348851) (lf 8255348851))) (node (node (lf 85771571798148) (lf 3359103) (lf 6936804524210208047140) (lf 85771571798148)) (node (lf 7583834159) (lf 102264782405656) (lf 7583834159) (lf 7583834159)) (node (lf 7986667543) (lf 9150566947541339553850) (lf 7986667543) (lf 7986667543)) (node (lf 8121032761) (lf 122607492726834) (lf 8121032761) (lf 8121032761))) (node (node (lf 1677910023) (lf 107213658619944) (lf 828755796904312874) (lf 1677910023)) (node (lf 9076653869361651925158) (lf 102265050841116) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1843423) (lf 1117012568583372890) (lf 1843423) (lf 1843423)) (node (lf 2056439) (lf 129757338239044) (lf 2056439) (lf 2056439))) (node (node (lf 8117288054694580748428) (lf 1080969474624847936) (lf 1062952873400778812) (lf 8117288054694580748428)) (node (lf 139100906021021) (lf 9150449844055423057960) (lf 139100906021021) (lf 139100906021021)) (node (lf 1925227) (lf 105012756545548) (lf 1925227) (lf 1925227)) (node (lf 3195173) (lf 6936714439023520940044) (lf 3195173) (lf 3195173)))) (node (node (node (lf 11208351879) (lf 3178845) (lf 7748434233061047418900) (lf 11208351879)) (node (lf 8486322024707295297670) (lf 7084333429808762830864) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 16040714443) (lf 138554572243056) (lf 16040714443) (lf 16040714443)) (node (lf 9224480056519836713138) (lf 122606687141926) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 7600842263877932630150) (lf 927848735286345744) (lf 945846087204765732) (lf 7600842263877932630150)) (node (lf 12282388627) (lf 8855220865286147522584) (lf 12282388627) (lf 12282388627)) (node (lf 50033349713947) (lf 8265105220901695832128) (lf 50033349713947) (lf 50033349713947)) (node (lf 16980598971) (lf 1004423675531460664) (lf 16980598971) (lf 16980598971))) (node (node (lf 2214797333) (lf 1335372) (lf 846774593460338738) (lf 2214797333)) (node (lf 12416639145) (lf 9150449837458353291292) (lf 12416639145) (lf 12416639145)) (node (lf 876579) (lf 9298167939321234718810) (lf 876579) (lf 876579)) (node (lf 8658034785) (lf 134155384815686) (lf 8658034785) (lf 8658034785))) (node (node (lf 1564827) (lf 116562058567758) (lf 129749620408388) (lf 1564827)) (node (lf 4362575929) (lf 11677564974) (lf 4362575929) (lf 4362575929)) (node (lf 15772246187) (lf 1004400583371014164) (lf 15772246187) (lf 15772246187)) (node (lf 3359023) (lf 6789167508031340363788) (lf 3359023) (lf 3359023)))) (node (node (node (lf 1006739467) (lf 3342691) (lf 909808493555908628) (lf 1006739467)) (node (lf 12416524453) (lf 1080943082922934288) (lf 12416524453) (lf 12416524453)) (node (lf 50033618214931) (lf 9150449847353957941294) (lf 50033618214931) (lf 50033618214931)) (node (lf 139104933028053) (lf 1004406082405629994) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 12013707411) (lf 878307490654584856) (lf 1062939679261524004) (lf 12013707411)) (node (lf 16443138197) (lf 116558433714200) (lf 16443138197) (lf 16443138197)) (node (lf 68725987057755) (lf 138552693194828) (lf 68725987057755) (lf 68725987057755)) (node (lf 114852675792889672658288700) (lf 1004413780195098684) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 14698127515) (lf 16643981347) (lf 846777891995222072) (lf 14698127515)) (node (lf 136902151184553) (lf 8265123215508996046876) (lf 136902151184553) (lf 136902151184553)) (node (lf 1990819) (lf 1004384090159480844) (lf 1990819) (lf 1990819)) (node (lf 3187075) (lf 1062972121699680338) (lf 3187075) (lf 3187075))) (node (node (lf 6509830161) (lf 1117010366271782998) (lf 1062960569982206022) (lf 6509830161)) (node (lf 1459221259950268482) (lf 105565599039546) (lf 1459221259950268482) (lf 1459221259950268482)) (node (lf 1135039063399416036) (lf 1004423673115541524) (lf 1135039063399416036) (lf 1135039063399416036)) (node (lf 3506491) (lf 846753700457709580) (lf 3506491) (lf 3506491))))) (node (node (node (node (lf 1138823) (lf 3260743) (lf 9002920912068589207564) (lf 1138823)) (node (lf 1351717) (lf 6715299469142098378768) (lf 1351717) (lf 1351717)) (node (lf 99740291233317385788735498) (lf 14630469708) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1974385) (lf 122606552924196) (lf 1974385) (lf 1974385))) (node (node (lf 42333143965709) (lf 3342709) (lf 8707610890496253411364) (lf 42333143965709)) (node (lf 96218744414351) (lf 8264843990133075312664) (lf 96218744414351) (lf 96218744414351)) (node (lf 134705007206549) (lf 963870381587398710) (lf 134705007206549) (lf 134705007206549)) (node (lf 16577880247) (lf 860290894866645042) (lf 16577880247) (lf 16577880247))) (node (node (lf 14295408787) (lf 116561320050716) (lf 91266444984358) (lf 14295408787)) (node (lf 93696104730989123407855638) (lf 9150566928849641881624) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 139103053717661) (lf 9150548944137946316878) (lf 139103053717661) (lf 139103053717661)) (node (lf 1056891) (lf 122609103093828) (lf 1056891) (lf 1056891))) (node (node (lf 121506572230805) (lf 116561320263734) (lf 1062950674377801784) (lf 121506572230805)) (node (lf 1548349) (lf 7084333443002902364200) (lf 1548349) (lf 1548349)) (node (lf 7047274567) (lf 76972189859852) (lf 7047274567) (lf 7047274567)) (node (lf 3326229) (lf 1099008066416705644) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1220741) (lf 3277139) (lf 6789149498030877360148) (lf 1220741)) (node (lf 88859811120685952419553314) (lf 100065222246416) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 51132458639373) (lf 123159664394326) (lf 51132458639373) (lf 51132458639373)) (node (lf 7986896947) (lf 1098968476817285156) (lf 7986896947) (lf 7986896947))) (node (node (lf 5301739535) (lf 3473791) (lf 8117396144929766834212) (lf 5301739535)) (node (lf 7583637521) (lf 14228324376) (lf 7583637521) (lf 7583637521)) (node (lf 1108007568553951382) (lf 963875879145537600) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 1153058410315284664) (lf 1099000916571226162) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 10268893331) (lf 1116999921246863400) (lf 93465468239914) (lf 10268893331)) (node (lf 1515577) (lf 117658213859356) (lf 1515577) (lf 1515577)) (node (lf 1843297) (lf 1117024663211278448) (lf 1843297) (lf 1843297)) (node (lf 2023663) (lf 122609103093830) (lf 2023663) (lf 2023663))) (node (node (lf 8117414157133615890572) (lf 113262784528460) (lf 909830485801779260) (lf 8117414157133615890572)) (node (lf 16980091037) (lf 8265069178910537269288) (lf 16980091037) (lf 16980091037)) (node (lf 7315742763) (lf 1062926485121916940) (lf 7315742763) (lf 7315742763)) (node (lf 3326245) (lf 7748371178268217606156) (lf 3326245) (lf 3326245)))) (node (node (node (lf 1253511) (lf 3375457) (lf 828743699994705940) (lf 1253511)) (node (lf 57727112241189) (lf 8264925050528321617936) (lf 57727112241189) (lf 57727112241189)) (node (lf 1974479) (lf 954863188238057518) (lf 1974479) (lf 1974479)) (node (lf 13724936103172250681444) (lf 105014501376038) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 1187983) (lf 1008913528579162128) (lf 909817289648947236) (lf 1187983)) (node (lf 16308920467) (lf 8043600154838469885976) (lf 16308920467) (lf 16308920467)) (node (lf 121510733439179) (lf 8855446067257749012544) (lf 121510733439179) (lf 121510733439179)) (node (lf 16846250171) (lf 122607895380024) (lf 16846250171) (lf 16846250171))) (node (node (lf 12416393367) (lf 13826023502) (lf 945853783786160178) (lf 12416393367)) (node (lf 106115288719513) (lf 981870486714155036) (lf 106115288719513) (lf 106115288719513)) (node (lf 1925349) (lf 9298240000213807661152) (lf 1925349) (lf 1925349)) (node (lf 8657838145) (lf 111063493050442) (lf 8657838145) (lf 8657838145))) (node (node (lf 1826967) (lf 1117005970372755534) (lf 111057654333508) (lf 1826967)) (node (lf 869299194305118368) (lf 123156980039726) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 62129722712141) (lf 860290892853379092) (lf 62129722712141) (lf 62129722712141)) (node (lf 3195187) (lf 801717704049704972) (lf 3195187) (lf 3195187)))) (node (node (node (lf 2885804043) (lf 3260777) (lf 1062930883168206868) (lf 2885804043)) (node (lf 10994736881380318601250) (lf 1080980468466057232) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 12470512453668770955282) (lf 1008922876441264174) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 16712114389) (lf 122606955577386) (lf 16712114389) (lf 16712114389))) (node (node (lf 12013756563) (lf 116561320017944) (lf 8707664934791293583398) (lf 12013756563)) (node (lf 12416491669) (lf 1116976278525280280) (lf 12416491669) (lf 12416491669)) (node (lf 68725718605853) (lf 1135024762163740748) (lf 68725718605853) (lf 68725718605853)) (node (lf 139105067245805) (lf 1004423675799896124) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 14698111115) (lf 16912769148) (lf 909828284765208632) (lf 14698111115)) (node (lf 1531963) (lf 9298167905236374257692) (lf 1531963) (lf 1531963)) (node (lf 7315726437) (lf 860278797688422412) (lf 7315726437) (lf 7315726437)) (node (lf 3285391) (lf 1099000918718709842) (lf 3285391) (lf 3285391))) (node (node (lf 12953329821) (lf 1080983770423492698) (lf 8707809069770579001418) (lf 12953329821)) (node (lf 11953940561512599404548) (lf 119859250413626) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 138554371817700) (lf 1062972117538930708) (lf 138554371817700) (lf 138554371817700)) (node (lf 3350935) (lf 9002857861673805905932) (lf 3350935) (lf 3350935)))))))
set_option maxRecDepth 524288 in
private def p33647 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x125e1fa849689230fd4248424f8432093a260c53b098112fe29d84be866b0f4419a433987a20ce2171c21d05c50a4e10d829288570fcc215442d87e610b224ac3f5092912ee29d84ba897b14ec25e43e1879a0f821f1c3cd07c50f7e1e683de8a8f14dc2a344f18a7213c2276c53909d913ae29c84ea89df14e4277436786ce4c42976c59525114b561fa92d4a57f086c95f45798af24bb294fc1ff253d490629d9240a4930f44924533585a24a4408a48a7912a198a3d0c863114e1e82154c24f04aa169415447ad8f5a071a999c03907f94cc608a932fa54e0ff23e4c8a70f914cb60a292f68fd7229c3f5532ba646198a994c6150c654c9e331932587fa4c8e40a889ca64303a4971531f83fe0f9298ec79d11394c6e2f985f50af54c660bf923285471d2415181e2a62f087436b86d105c54c5606880cd005d0ff61f583fca62700742b180b6a6230f4434d814306714c3e28c8546a61b1b5428b871689270fd4249530b87a6032491a5309828a4bd2983c21700824b5c2ae80b6a60b05ac0cb40c782fe031c0f1530383da21ac0cb87a990161ea2980c6d7072d2ea6308860f0af52aa61e881430669229645388a4954f4c045d48aa9068a2a9a5d4c35106962ea2980c35306920d3c56d52ff80aa00fc039501f8866110480f52fd8e5e1cdc38952e387d600e408992a707f9124e32a8492975b2eb497152fb87ea129297cd2ef16894bd629d92f4a5ef14ec96b92f58d421302979c20502cd124e0818492a5e326f41d089b0a5df305c1d08c04a5db15ac0118254a5d714dc10287650a8d0e661e78398a5d3010402a8072a5cf08142a352e58b7e01ec2ad828110ee1f563ff87d4975b4b941a6834317594b965db834719354b8e5718ab106822bca970c0f909294b7e00e802300e54b7696992d6a5b7008403952d985c600bc142817d07354b5e02a8254a5ab14e429d848ea5a7169c2d2874885a3085416852d1857231da967c3f501f2124a966c6d707314b2e3b383e2a5930fd424952c78b2a02da962c3cd04060eec1f1439b879e0e6a961c3cf0dae0e6a960c17503754afe2eb809505210aae1e982aaa57b0f340ff83dea577160c2da52b9854e4ade30c86170af5409e109807b05050f9e3b983e69a1f343c95b90070866409a95bcd0f256e10c480552b7886e343e80e9019087a400a684c7370e5a1b0a681cd031a1e13dc68452b58e9e1bda959c145097d47b621c843523d94ac601a92aca55f084c0418282a55b16241ff52ab888216242df83eb042601ec01a828302c20ffa40ac85d10291e7642e879ca5530d4c33152a7902e1e7e3ff879ea54b159c2b486e2a5470f343b9820b07c54a863b9820b07c9223645788b111194a7e1de929d8ece0f9294dc75307b14a66297875b0a814a5e10383e4a52b161c37785eea527162c2df821300f6495c14092290f694a463ee8798a51f020c14047dd91521f72946cc210bca314a52bc2b3057a295a945c103092d0c7e1e4831ea513011405b5287811610a2942c17702e610a23ebc8b90fad06562978541032a4a0e43087a591621e92369c6d30da215ea118c4f9183d02de10b8230816702cc00b80b684a708641295281811610aa93fc3cd0eda0d841f3527d879a0f9a93dc16d09b949e6045842ca4ef201c433c86910cd49d602180f3005d49ce367816f070d49c629b851b0a8d06fe10583e6837b06f40e481bea4b7156c92d85eea4df03a408a42278b0a089a936c5a3009e1022935c0e1015d49a610787b5044d499e23984a08d8b1b5c3a446c18d8a1cbc3605265910e1ee2931c6ed088617ba930c7771019497e0d980b6a4bb09a4112525b910a22a443652598dda199292bc20f006608a292ac5bd0bd5494e0c28114a4a3083c114524f8b7e17aa3cdc1fb02cd1dfe409877f0f360452926c0e101610fee1fd85ef24972044443c8a1110d1f2e377866482c305843e552498d4a053c19c4825904a0586454880c82bb05840ae81e2a48f163401c83fea48b03ac08a52438b1e08a2920c6a5029e12fa91fc115247b1eec91dc88b0f3548e60e3884d11621eb291bc1cd03960aac39f833aa46b185415552338daa13b2917c089015917c61f9922e8bdb17c42a585eca46316f421b85eea45f175c04a842aa0b30c1c17690588dbf1b7c1cb522b800e001491540f381ea03cc0f1522d87a60aa238ec53d0c36116a38dc71b0e5a1c72915c63b05a1208642e8820903322a441247778eee2062914c8a90f95209e40d8826a44f001c00185bf050148960a281e2907f1dfc41f48ab8012000443dc59f080d1de63bc887a8fc71dfc3f1481b8ef2206a3efc6af0b691f0e3e188ab0fbd488e45587c2a44316548f742a587a60a923e6c7c311561f323e0c8a90f81487e3f087cf91421f3a90ec5a10b691e46432860191221e420a6c149029a00ba2fec6010abe17f20a5c14b028e00ba09fc141027e00ba1f2c3cd07c9486e36a817709d933f667e9183086a464267ec439087e45fa57fcaff1a16131467e5219a4324654220917ea43310ec21a9186a42f1604358865c93730864011856b04ad264e0e681d5037508961078224930b1cd439681750731234e4c989b911a60ae44c24993a42e264c15a88e0a42f0adc16088cea42b1cd4399921380ae01640f15211856e0b0453143f987d60fe2907c1f907b1) (ReplayFast.packedGroup 6 0x7b49c053df8d921be29eed3c5032d4f6e9ed8b7d0a0e342a9edc5050a022d8a939c7f124e54f660a784c0a7af0afc5cc47ef8fde22da9aec75126b94f5698a82aaa7a70fd41f984eaa7a3120c0a853cf81aa0aaa9e6c175037120e63d58838996f1b2c3648cb6a7970d7493e93c98e5e1cc49e053c7916a06629e2c7a70fed4d8e0b586cb26c606629e1c77910d94f0612182ab03b60cea9dfc48324814cee06a933aa77b02949ddc789102d1f4e3c087d2a77316d49dbc779101d4ed601f8051005d4ece0288072a7631ffc0b686c9038e12c426d53af82ee14440dd53ad81f600ba9d5c84d10c14ea69b983fca74f0154017534b8ee24a5a09bc765269504d609b813505a21f8c3be53a182d64e829d2c17102e600ba9d1c14509814e861d28388a53b081c94e539f909a20ca961c17525854e7639787370e314e6e3c48888a7331a743a45397881e4e5630684528c9f193c3a4539383fe4e463b883e4a71f16d49c6c7790f6d4e2e31d87b2a7131cc415553878daa143c38c538582d60e840cc538383d24e041d2860aa70314143a88540a6ff1ce41cd537d82d60e263658388a6f7173414652258a7648929bcc89b10054dde0908119005d4cb63ad932d266d4dd615282ab0c2e0a429b9c7bf102d4dc6367840f09b94dbe0a5833aa6db1b84278536b84060dd493e527b89e213bc241852a8c171b2c0b583c70a0a1d440f6852f10be21843f887a511360e241c3819703321be437b927b00f616fc31d80e9013e17ac44292290fba1ecc14082d10d22182c438536982860ce2302c7dd0f660b44348860510e14d9e02180ae85c31b6c0bc82e107394d562f2874f0a0e05b4364840f0df24d5426e53658f4a1eb29b1c6f9116b1ea445a536182de1b3c1c4535f80aa094a9aed32d0a814d6e0bb84eea6b307149abc60708a54d563ff88b2a69307b49a4535383f604940db5351871209ec916534f83da15029a6c0c924594d2e28e933ea6934cdc9418198a4ef49dc2a05347803e0a429a2c14302cd4d0e04580b4a68306649418540a67f08042a347958f2a215299ec61524594cee30d922ca67320fc409532d8df2226c43043e7879a0f9a987c8150f5d014e0ff927c80a3014402981e2a5ef080c93e52e5838e21d296ec01f00e54b662c69326a5731b2445852b1819a0a92956c039264d4a6e30a82a6a51f1fe4435527b8dee161c37c526f843a4b62151c3d30545498e10992e487f70fac1fd42a984320aa292cc2192659490e1e992b8a46f086496e419583da0652907c21925ed47b62c39258a0b3163c3e54bad8b0e498a553c537261d031e29c80c694af10ec8f648c388824ac2460caa7175922fe15f8a56917b0f1494d48bb87d64ab245cc5c5251d22c6298927a915f073c91b41bf8ede06fa43dc3ed10f522a601b92429143163c9284227841e089a448c03924dd21a62c2925c90bb0c1482c42cf842a0b3a110c20f044109fe109827e8507084c141428184260a0220fc3ef083d1506297854088070fb4201440987da1022190c3c9064108fe108823e84830844120441b87de106a191c3c906450a761e5829c8447083c11142d3842a0b4a429c3c5241d0f661e283d8901700e41fc43f787d60fda1ffc3eb07fd11f61f8847c880b0fb4202440787da101a205c3ed081511e61f8847889030fc4240447b87e211ea26cc53109b1137629884dc88a714d422947ab90161eaa404c80b10111fe640587f88fdf202c3f7479590161e520e3c869038d1e9e43487a6906f21a441b47ff90d2214a3c9c8690f25004e3ff80128fb71ffc3ed47bf8ffe1efa3c4c7ff0f111f9e3ff87e68f0321743c0478790ba1e1a420c85d1081223e448888e906b224441a40f1916203c244dc8b1115d2136458884c905f22c441747f391621fca438c8b910e11e0e45c8782909722e44254831917220c23f8c8b90fe11fa645c87e89117222c44d485b9116216a423c88b108d1ff644587fc90b3228442c4829914220a23ecc8a10fb11e1645087848f6722a43d9477591521dd241dc8a910751cae45f872a916f230c395487791761caa43ac8c10e5521ce45e872a90e322dc395455b90e6156a437c8710ab521b6437855a8f6721b42ad47b190ee156a3d7c8750ab5071e3d881c68f571ecc0e347978f5e071a3c1c7ab038d03c63cb80f080271e0c00947818f02004a3bec77d00251dee3bd80128eeb1dd40094229841e161c1144387878e0e1a1c4c3c70711136e29884da88a314d422844558a6a115220cc3ef083110761f7841c882f0fbc20b447f87e211fa98cc53926314c1e1399306a6030f3c98052338a7248ca974c27325d14b2e1e692ca87cf082c1f352e78a6e4b9a96bc21925ad4ace29d92b2a59b0f3c96652e187ea4b82962c36b25894cde0fb9298a55f1714957528587e64a12943c3f3250d4a2e32a928aa4f30fcc93c524787d6491a988c58b24ad49c61009270a4e70f1c939528187e64a02936c3ed24d948d61e992348dbf0f3c36f521b8a2e486a153c3d3054d0ab61e982ac88b714f422d428b84360a2a147c21b051d0a3610d828c89d314e4274442f87e610ba214c3f30851109e1f98426866f0f4419b433b87a20cea19ec3d10679123e1fa848e873b0f3c1ce4397879e0e5a1cac3cf0729095610c825484a3086412842578432095a148c21b0521)) (q (ReplayFast.packedGroup 6 0x35fc728944f1c9a073c0eb83cd28ae373c0da818d07ae2ce2a2bce69289e393439a87431cbe1af435883cf079a4be4a2a8123159151561e883cd28a7305c1a18bf2a89f0be418082e705fe39447348e471b9e513c6bf8e53031a18ec07483eb11221e6491d87dd10260b4c46183811cca5144721544f84ee513aa28c3cf07a64deaa27c3011cd20be4728873d0e8e1cd49768e5f0c66399438a86270dde315aa26c63b01d2512c16887e50fba1e7444a811306a2198aa25c3450686512a954c63b01d2513416887e50fba1e7444a92a9022551361a383492897044c98e8662a893189c2f5544787023942a22c07b0151510e3c287b8a8830224145543f831e0452a1ec62704461ee43db88870ef217ac2a785b0a87700dca1cc113247a0892a1bc7350e861b0aa1ac59f257550ce32180ef08f950c639a87430d7d50be9288663285b222c3dd542b8c76198aa14c64925c1509e0ee81cf02cd509639a87430d75508e0948166a8430f441e9941f80aa093aa0ec3c70d9621c2a0dc7e91001506601d83f726e60892a0bc21b04320a9aa0ac77126d5504e3b486328c9f194c32754118d961be2a07c0370441503604f81e90331502e10281450a8e1cbc26054098b9a17da9cac0c52729156e41f855aa80f1cbc39f86328383219c3ff854103821372a02c20307bd50063b586bea7ff146c9fec76b267d4fee0b586cb070d4fe63a884f70a814856398921505554fd6349813d06414efe103912986ee44a29d6c3a518054d8e2828198a4eb141c84451dd8d960f1c3a78b2f17562efc9be868f0fe614d48ee52038b220ff28eec60710ed468e1b691298eda49f2844c3a526c541ee27b8d049f57052c01782d70671031e07080c69a8305342604bed8112086c93a4b7d8d1e0d2c35c4b31a51a313a063c06f018d2cae5f8815b869604e43478320818f4fcc598876d0ee21dcc0ad80c718a201b42fe8ac5189e2e541a9928d0b5a467a2bcc579233e1acc90645798d5e1adc8d140c782b62cc43b880c90e620aac02a87730e661cb410393f527e60f341ee836b06aa15e496b855d0ace118403185f70be22cac0f18b7d018e1e8461b40c7818e35025bec21b050a4eb41cc40c7818e149c8948c209657086c048940505212c6e2638d2c954713dc5514aa18d924d7254dc13902762fb254ac17103691d2e6878a5723ba1104901410189922bfa07ec10101fa078a1c4c48b0a4d056e0648b310e621dcc3b8876d0e5a1cbc3a5820727ea4fcc1e6815b1f560ee41d783dd00da4afc1cf80c90556015413d8b7d20f6422427983890fee219c2a081ed03e62a849df84c315350e2683d93f915760e249df8b1a871307040f68a9507122a8a58dcb1b27f62c642618b2896372cac2618b1aa7f717949ae86cb156d4fe683d93bf0992482e2628c42a113086c27484ef07ea122c0e98091005e0ce401f82f1095141ee293907b09924ffa5bdc5010a0613d45bd507b8bfa422455d907b15961794563507ba416466c1368aa496fb4afc02a92d70ace031c29393ff099242245be4fab82b603245988731055601543b987710eda1ccc396872f040e4fd49f983cd07be0dac1aa92d70ace3eac9fd907b0f424fe49fe507b8a4e41ea9fdc0c70302078c1cc80fb02a24f4624184ba818f4afc14880250122031c9e884f0a0f7032415585790bfa015483d92bf09924fea7d5c0c905564b5c2b38fab09e65004844d0890a02141454b50899602140c551507b84360a14a02839905d20bac2544fab81920aac96b85670af217f402a821b20f60a149fc940507320bac8448fab020e12a2a02c17900c600ba9fcc1750f414226293818103c60e6407d82e905d6054424184a49f57018c7d5811f005d41ee95f8291004a02440f181510976120c3d0852716fb17f455d8acb16fa2b1a7d5cfab211241ec2208aba8f4304b40da415b96624fcc064873105561dcc399874b040e4fd41e693f907724af419f836b06aa4b5c2b3940109e614840bb81b503c6041c0998abf03e615043d0815aa80306ec96093fd82e60a429fcc20701924fd49fc84610be14fe659887730ee21db49f9940127fa0dac9fc53fda7e62cc43b9852b0ee201b49fe5403a6d2050c1778166a80314ac9ffc5fd27f74fec61253fd8bfa4ff42648af6a7fb343c52b921927ee1adc90053f78a02140c5b74b31840e03249fa93f3079a0f9493e839f07720ebc17e82fb05f20dac1aa836d257e2cc415592d70aba159c236846b0bf24fdc2958d4127f233d49fdcc55168a140c5be8c58a7f3132455f53f78952129429384e10a724b4a6a0c52b27ed2cc695f821b01921cfc3a2861b0c2a0a842e8861926ea007c01280290122078c23581510bfa166425d857b090a12342958b311a824fde67991299682314c2838b7d189d35062fe8c39187a1324549850515ee2df668785e514ae480a598c5fd16fa31542958d4127b632dc9fb935d2252482c87a81ed04be2cc29fbc5e518492df66938d5d1ac235545be93551a154fd691682a50e62186493e836906aa4b5a9f9c3bb25394fc60ba83b303694fbe0ba839aa7db2cac27b8b1e855b090c15653eb81124fa29dcd3b907fd4fa62e6828ea5870edc96153e7827a1a4c0e387ed063d092e068824b055502b601e80aca7cb120c25f53cf8c364f3a9f1c7730a8d4f862ea8290a703) (ReplayFast.packedGroup 6 0x96430f85b2a8fb178470a8f411c6226e42258e1b0d5e52427a7c3d107a609447a7856902a651f2a48c3d3079a50d466882af190522ae2f08e151e8238c44dc844b1c3622ac7158ea91c1e524471e86b1294250d2455c9b91c3622ac6608e3d07fa204c44594951c1e0ba417d8e0b1c2618ec3788664a92b0f441e686b1286a33441a08ca299830c0c7078e1b28420964a5148ab9c36167ca108ea904b2383ca1a8cc10d62384c1848e3c8897386c718887911021ddc40a94951c560ff41fb8035115610c46bc844b1c4252a62e592809983386c39e81d707a20f4c1e68001006a10246bc84ab00aa095c1eb856929564b3c71084f11c4e10c42698cc0a92b38c444088152666372443c94951c7a52462c99490a92b1ddc70d859f0e7a075c1e883d307fa0fdc00080351156015475484091af2095c70784ab0ad252ac35892cf1c4213c42078d36a9230f441e9870b0d1215a4a4e53a98b261c2c34449b99c36167c1f583d107a64ea412c80551d52095c707855d0ace524443c88810eee20541fe83f7000200d46bc94ab1c4210c471589b9007237224dcc3d107a6015412b8569137208641e7803f023e00bc1718e0b042a022470385c50f6618ec24f8e3ca923167ca1a85b30d62187c71e86850bed51f61e783d125c650de07380e905c6382a9d4d47d1e9e382c0a98129264237227a7c3d1079a23041be8e0e9e8350dc754c27528411786a4885e11e5a38547998f150b3e508413a82591d8a189c3588223271a16c22f0d4910bc23aa47a08e1b292a3d3a7a0cea91e8238dc01d942104ea096477082250d623e063db877928693d067548eb90cb21d1c39a874307a60f34a1082750c66383c35e86270d62324c671806f056a2a4275cd4a129353aa61648f808bc352442f08e311d6a00eca3e8259275117861f58eb91c363aa47a7820f0076391ca3e8f4104b218e411287b50f7a1eec40a888b11761994a4f85e10f653ae675c947d04b252a4a4d8e36a95351f412c8e470b3e0fac1e783d107a6526c713863900aa095c2b3856905c6009407b82931b92381c01c82130b7e4c3c1fe547d879e0f441e9824f04a20084a3e549b80764ea69d48224a923526ca5780551d720f441e9824f04ae09642cd94911c2a52a4799549187a20f4c127825929665244a588e1aa96738dca58c03b29274ea41135491879e0f441e982570ad20b8c07b859b049e0964a498dc900720ff4a48880ea92700eca4982269d730f441e98ea31d52382c75c803b00aa093c12c822704b2524aa57cf2d28c638c2a4dc2c929363cb47c0cf811c6152b60448292a957159c2cd92810896101a7c0c03b1f1e0f441e989b9043207740eb942100aa096412b8567044a1ef440a83ff087a11042198f811b6e3d7c01e808b01c249e401780af09be06bc08254a580f60292a4dd49b293e5294799942104b252a631394a7a91a088aa52c03b292a3d3ca10827504b23b8411387b70ef2528e35b9434a92b5254a50c2592841525601d9495293f0f441e9859b293b015412b549b87a20f4c70a8e1b1c7a38dca1080550b3e096412b86270ad216cc43c887d110e526c710843324a9526e1f582152932381c2df87b30bd6190c71383d107a610f42208e2b1af2126426f808b092a10b4010856704ad524e2cf9492a9330f3c1e994978bae02541495495844a524e3db94918ef2523e31385b2a91b4e342d9548b8b7e1ecaa44d47f19f6040457c5487a8fe2be4a42c4c919f5520e16082b918d949a63ba9268a90329a452c82b714ed51fe2558aff0986131c57e547d8ad20b8aa3dc4c91a8551ce2c09472a8f320fc40f538f8b0a336e9c782269913322415b8cdaa8ef13146aa4a8f803e02c2544c4c709922a12514ca891452131454754758a6a03140e354738c76509aa38c6430f653e56a3886b70d663e52a38cedb0d5e3b92a37c427085251b62b3801f04ad51ae2e59278a8d3007c0575343807616441ff88170f7e494272fc043035e4d0a6bfcd7f1cbd519e3de8787015151962c29463807651869d492509ca720541fe4e038b3e100a6bfcd7f1c061614729803b24a21ef440a8d7f1c0600ec2c283fca8bf137c93c545d8f7a516e3ce944ea8b318d4169545783660f02a27c1590225509e3578662a457061437283c09cd30e945fb4e6587a20f4c1e68c5b06962b3a728c6490d113936263847c9c8f0f3c1e88e43820619541714dcfa88602926bfcd7f28aa390ca278e4d079e1cd41e88743079a397c7328dcf06160bcc1828e690d7a391c72886b125f20e0464b8123195e0d0c5644e65a89e3934a138e65060e0f5c7284e65a84e397ca278e4d0e6a1d0c73486bd0b021ac4732944f1c9a0f4c1eb8e5105da391c31d944d0cc622543ee922b288f0d0c5648be300d60ad45294e659cd235fca278e4d0e7a1cd49768e531cca00e4a268e4705da394438a86ef18b1509e083942728ae35fca2a8e43289e39341e7873507a21d0c1e68bf717ce0d2c60b86bd05ea0c1ca238e46a84f513ca135457879a2ae2a2ac3cf07a651026bfcd7f060e39a4a278e4d07a2515ca2c8e5f0d622fcca2a8341159201c45cc5459860e39a4a278e4d079a305c3588e5ea8af35fc183944f286135fe6bf944f1c9a0f3c0e781d707a20f3472894570616373c0da818d166a2cdc59c834507464be433c8b46a8af))) (q (q (ReplayFast.packedGroup 6 0x227e705844b063635e41e783d1079a26e46e4889f02a6299464c8c9506a2328c56d83090cf2384c1d18ca495b7382c225831b00860cfc71e830f0c76198c0d6889502621f7407382d094cb382c4dc8dc908960c6c19f87350e86299471e86bf0d660f341e88c9b07a6318c6bc80e1056a299a532c44b06361274713864301de0b443f2884108fa12b470d489f9b92112c18d8d7907a20f4c1e680e1113e317c53282b51931227e094889e943f0f3c1e883cd143d2b361e783d1079a127450fcc9915ba325418481231c260e845a649b99c1635e4070844b0636041c19f81dd039e05640b3889f87a20f4c1e68adb159a0ad450f44a7847e154416842c39e2a51742538e151af20b0c71e82f705d60bc46e48e0f1c263deca2a8e07113e112c1e783d3079a0a5c1eb8c6718de2d2c1d2868518f1227e6e480391133061499842c39e2a391c253945d1af2385416189b91b920f3c1e882e301ce389c31c88990cc600e444f881307f9227e01c923b107e3934089489980724c92161ce471c4e18e42b794ad1c0e226471b82c3113e199444a883b08fe134493c8e21010617146c9489f8ade158437285fe8587226471b8e4700223ae46e482e905de383c709856f295a381c71386390586399433142c3913e1f6c44a8043295a381c225873d03ae364c2e28e21011651ac27681af015e036413082c29b2748a4a568e071b26112a44cc56f295a381c7238e270c72112c2df889900223ae46e482ef1c261bbc33288952452364e14b8280913315bca568e070b7e391c71386391b5637241778e130dde19946ec88991082221c23f8d93252936ae2b78e471c4e18e46d5889d0cca1b946ef4dab8c7236aa6efc3cf079a1bbc3768e1328ae38aa6ecc3eb089608443d785a31c3536ae420881508fe491c6c9c4d1086649e471044a7894e0bcca2e8e4705da0b9c7488d931d8a37647688ec100724c943e54d939d220bb425382f505e651747238d931b323baca2a94bd1cf1364e6c98d731bbe5154a5e8dd29b271cd42ed873d0e2a36ac77080eb00723a146c94ee1879a51547708e750dde0f5c60c4ee181d618e401c844b07a60f3414b8ee128962f52770c3d107a62f42742c7cb28b622726d5cdab1df25154a5e8e849d230b9c17682f51b863c447729455297a3a52253c2f51e2a3e6ca5d84a71b7a0b9c77082ed1e165154a5e8e90894f517425394cf05ce3632a68c7c10481533e1768d9328a252f46c154478d7a1ac497c44a7a8a2196472383cf0e6a1d0c1e682f305da0b9c2538dd31d0a39cc73a8039288e491435e8e8d0d624bbaa23c6390f3a227433186b11d19129e32c844b079e0f4c1e694471d820a5c5ec8bd517a6129c1d183a117ca147c5995447a5da52f422582970cb21cd41e8874307a60f3435e8f030d6231dca238c62a9773ccca288e7905da0b9c77594bd1d89517678a844b07a60f34a2e858d0b0e385479982ed05ce51447758ec5297639e2a2ecf1528ba1624a678f9b88960f4c1e68e3d1f360bb417394511e223b94a5d8e94a99f160c17a8e30a8bb385417a8f389e2b112c78a85910b1e3ce417582f71d8a378c12e80371ef65174a074f15a9963c52929d253299152fea5f8224a99b009400c80b0a99752fca4d54c98032009405754c787fe531692585eaa0b34164a168228a9870ff499c847ca98351741124f7b81ce3deaa5fc25b08953c5678a8f2c8f9718e43e542c3852e0f5c16154bd88960f4c1e694bb852e0f5c5ea54b984b60892732c44b07a60f341eb82971cca04a463754ad879e0f4ca5654b38d62198a78acf15292700ec225825f29253c56225825f044636643da87bb0f6e1f0444587791e2a3ccc3138f330896168412f821f04661d1c39a83cd0b6252cc79c82f105d63bac762863304f20f5c5da4f15a96a39e422585a104be0a5c120804f1e2952de14b8e78a96b0f3c1e985cd295952ce7238f230d6218e476282e520b23baa5d6c5bf175952be269841ca95700941715265844649942f55231815213fc91854999b0652646d254a38c4e16c2a50c59f0b652b3e15c82c1159d527e354837ca93b0d0c51f4f7b81d60f3c1e88e4705c6192c7bd4eb981d203ac7058e471c4d35fe03d807d1cf2526478d444b9afe3ae4225416182c20ffaa4ac34b28fb0d445f3546d8ace17faa1bc3cf07a20f4c146946d05153ae613994208897112c2f0c5e10b0a160c70a45e19e5a1644718444b9afe112c2f08eb91e593d3e3f587969d532e0c15a8b888fbf1de495d45e19afe112c75487df0bc2112c01d94a1044a1edc3bc83d107a6527c02a82570aba159c7a785b28fbf35fca5082230f6e1de478a859f0fbd3d3e30f85fa9d5335fc22594a11d523d0644187bf04453aa67548f150b3e16cc6bf85e11e72164c30f85fb07a20f4c2b3949c9d5335fca4d844a998315742b385fa93730f3c1e888ab81ee0b8a225c5e11c2a38c47a089b9089622ac3bb880d266637247548cc11c793aa6a108e1b04b21abca1a48ab8bc238547a08e311372112c70d859f1156372401c9333102e1e7ca3e8f4f04b216cca1b8e3d292a3aa4707549185820ae463754378c3e38ac6e483cf07a20f4c2c9805504ae159c2b485f70e1a384c0c89437022951f62f08e151e8238c44dc844b1c36167c1e883d328fa38f42c9870b0d1215a42b782510bee) (ReplayFast.packedGroup 6 0xc2c6be42398ab236ec2c18dc70d5e38dc993803b1c0e35f411c8d969c6f14ec29c86350c7236bc715c0f9092d08e62c1823905e636446c5826d0c76374c3318e27911621fa2accdbb0b0635dc01c83fd102e204c40787bf11161de47138dc70d5e374c1368d9128e6362c17394271afa15644544e279b7635dc01c858307fa203c3bc88170f7e38ac6e9826d1c4d38ae6bb80390b060ff440b87bf0d6e389e6c88301053635f270dc53b0a72386a710c64925a9386e07c849084730bfc18082e71aee371c6c580390c7603a41fe880d102e204c3ee879f0471384e1fa928a9c1709a46be4e07807600e46be83051aed378e29c853d1bbf172c2134dd98a6e14e438885209ba750d46d04dc9886210fc6d44dc3984e308427b8c1e9b7b1b840c0839a9b6315241fe4dab8b7a364e2c494c68c83190436582d29b0f080c1bc927c9b07086410b82789af30ed49664aa3953a2a8c54f4d738ed21b0a362c7630d890d8e1b1833a9ad70fdc9db85b29977160c65cc6b704ca16d2652c581284d328e0278240993701f421c94ae993311f464bc00d0811317e23984f318bd32562c7946724a131e623485fc98d31abc2654c678daa13a262fc4e909a610e46784c078b9a17fa5cec5cd0bf52d4e38885fe969b063491f92509693172c2154add95ee13246794adb8d5e16ba566c5d7085926e629081770a55227e290852b02ee13c23f1c5bf204d1f8619282548fb3167c2da47c38f3e044a3aec44107fd18fe34187148bc3024c04a839a894f00dc1c080e905061f4491487e30f6a0b4c2a69250858f090416387d90f890f0e99c83fe8757488c3db42cf89be4b8213fc03b240508e644582d311220e9433240818102227c03f4081810201fc161844b1d4636646f182cf06363b1413f80e908960bf479c863b04b608e213fcea30896378c167831b1d8a03a401b8eeb075652fc2a5854d0b163ccca5a8e790702503c16982350fc21f3c13f43ab9dd63a8c6f180e9006e1ed43de87b710761e743bc8115022606440a98f2707560c5412c80e908961264791864308fa131c2f0921d1e590eae1e883cd06fa19fc18a42cf8896096c01b80e908960eac1e1408181020b3a1e1c3c30f6a08942a6854905a21f0c11f43c38f821f7425343aba8aa52da167cd99059e0f4c5ec42cfa8aa0b2e4dc8e78847300dc2c782cb04490206040807f0586112c0ee81cf07a208e46c38d73059e363418d816702b22b72167c2cf05fa370a167c2c31b0e03a42c8803b059e112a18ec4331b7909f63c188008473515411c8dd328aa39bc07485910076112c13e8e7305fa3a54167c63b29720b2e1e783cd0f7a1eec3ce888b022a48ac332427d88960f4418d8bea847308e475a8591292508e6167844b079e0f4c5fe8bd9059609f42c8803b07d6084411a823924d10b3e1e88bea852703bc14942cd8b220a6e01d925085331644a3142938c8611fa040c07f0102227c775423ba8ea21d2040c07f0586112c0408d991b0e35cc01d859101d249443da87bd0f761ee43db87bf0fba1e7440a87fd110e1de418a823b05a6154431a82931b7a0a643548db704be4aea14cc59327521a246d886e503220eaa149d2290536526421983fe847703a408a83812932360c07483eb07a20f4c1e68191074a0e846d882931b7a1c2c64e8c79059a08ea149c4330b7a17ba11dc44b04220f3c1e9823b04721ec43ba85b700ea0a4a040c07f0586227c6f180371d46112c186831501020a64799858b297e1ed43db92290ef20a6c73c94ad0abe15bc344825b0d523cb42d094a28537112c1c085bf052e09fa14cd4b50b2639e41c080e908960f3c1e9825b052e503c5ce87b506e21f74a2c86888103378c22583cf039e075c1e986e501023ccca5a870b1cf23c9c0dc838103220a5c5a44081806e35ac2c594bf0f6a1eec3dc92290fba1ff444380811cf252b42db85e90317189c796408181d2112c1e183810b7e09fc14182d307520eac16785e905360a64040863f0c821d740c5831d25c9299600882d293730a5c225489f8b22532a03fc2c31c2a35e444f807f1371287e65c8cbb09f22d4a4dcce0b1372372450f94551c0d287e70783031c7a18ec2c68e130e7a0f3c39a8381143e00140778e2714ca199444e881507fe2b340d7812d0e2e32ca566ce130702383c181873d079e1cd40e78acd093638ac38b854716a6140c65d4acd88960f3c1e9829718d129961e783cd0de238ac0d7849b169e0e9c6554a1f870218ec16987e50fc21f7442087cf112a199437786f11c6e38ac9578e2128d6134426f847f1c4d26e67098e0b020e0c544dc8185007203a408a879924761f7440994551c0e0e04169854d07f926e670994551c0e0e041e783cd17fa2cdc5fb868511330e9c603407f8586385444f8e0f1c160f3c1e682fb05fa372471e80e9007218ec44c889d0f3a04540c2807f078122662c68039079e0f3433286e511320f0203fce3d0c76163401c86e5264a1992024c21100fe0124009489f9c16112c18d8d790e7a075c44f854d0b12163471b8e3d1372299456d8dc9159a287c713849f01de38ac27682d128d61f9471088411697134c23f4adb81d200e4089929105a12996225831b07a20f34a3e49b9a96a381c1e783cd13720e04709870d07820c240c28dc901d200e499a49b9879e0f4464b867f1929)) (q (ReplayFast.packedGroup 6 0x101e02785a3080d19061378e211ee614dc29d8641153a34b2320c10d0a6e14ec29c84c51a56190469984f70a423e12570c1f307e203ac0aa8afd0f5621ac9fc4641821a131429d84c91a6219e4137c5370a7614e47cc86411e62382c2c68f63086210d47c28dbb04de148c2908185035e1b946fd803915be3dcc1fa928b25aa3adc31a8d9695bf18e456f924484df3cc43208e0b1ec610d46dd84311f0a038471b8f3104de3e642c6810d1ae214ec29685391bf6129497d803908e64a2c1fe8eb7101a205c40987dd111601223fcc4c91a3d04060a985370a7604023bec83f0ef9190632087f88203040467d4641821a14dc29d86408ff304340a987330a6e14ec3a086bb15fd19062639484809318ec3cf858d07d6224407486650cc6079c0b6864105a60b4427f84db074a04e442788550fd61fe43d5815b00924df2137c10d0e6614dc29d87410a721aec13794771a8d09be29b853b0a72131ca3d410d9e6204345708b251ec609bc29d853916f237ec01c8e0707ea4a2c24c8eb71f0a03a42188d489c0f2a747b94b7996f22b82086cae1021a04a47cc8f310b1a14ec29c8dfb1c0e0fd494593211d6d381e2528ae09bb31574a364ae18a7614e45708f731c3612447108dfb01ce3e64798858d25c5365e29b85390a42148c79886e5030a1634332931d112135260898cd5a476204c1fc4c9f8e1614dc29c849f0a412f2621a83fe96f304a40864b758a6e07440ec85390a4637640da4b278a6e14e45bb84c316f10a6e9b9829a964b2b84590cf73161f14ec29c853d0852109c012856f092d1f0e3e1881696170c1438c4b018a6e14e42934af78e661d043614af58a7214f404a85d7085d2b861378a9d895a3d3254cc44f089a4b92387c8131015043638786e5021a09bc29b85390a42149c0c28a9d1532127c24c8f311bf63dcc01c880b01d61ae254ec539021a14dc38786e50a4209bc5878de31ec62a7433f85370a722a7c2078ae0953f14dc29e8af4953b09bc39985370e8214f454f470f953a3e4c5858af7153a09bc39d87330a6e2c0438787150cee51fa387c10d160209bc3878a9895ef2a745878af6962b0efc38a4b0f9f262c2e7988b079c1610cc7b14afd8182030c3ba4a9d8a7214f46f18f63153a2c84585840f16012a766f18f63021a1c2c13787330a6e1d0429e8a9d153f1aec54f840f15eb2c1c2618b08953f14dc29c8b1d04de1ccc3a086bb153d2a761378a998e6614dc3a086bb28fd04360868f850a6e14e454c8aa3153a07440ec8af5060606e257ac10d05fa2a72086c10d1bf63e647c285370a722a645518a9d025a0bec78386f1162904367cc8f850a6e14e454c8aa3030a2a740e881d9020e06e417282f907723adc71a80e90c7600dc2c7810d0f3248ec3ce87dd0f76227416882250cc60c6412c949e95db14ec29c8e1295cf10fc1ff4ae1963a2a7e2618b1e95332a747c2873b0e6607440ec8a9f15c21c5c18181b915312b8637282e50e1a0bec17c8eb71f3237ec71a80e90c76163c01b811315bf4c743324a9f8e761ccc38c82fd0e252a767c2873315be2b8439d8717077e2a7c29c8ae7153a140c57d4ae789f213d454b4a9f8a6e14e454f8b1d09fa2bf2572c33906760b64124857a95c33e1429b8ae115ca2c9c27d8afc95cb13dc27a8b0095c33e1429b8539163a2c842808afa95bf3e1429b853915be2a64551caa315c22c742828b2095c313e427f8b26953314dc29c8685161e2c4427c8a9895bf3b7c7c2873b03be1ccc0e881d90e8214e456f8f0707c606ec0dc812d05ee386c19c83991ee62b8438c946b1ec6134c5874ae18a722b845768ae707462c8256fc1df0e8214e41df82f107720ce45708adf15da0d1458f867f161d2b8629b853915ca2bbc5708345162219fc5924ae589ee2bd45728b15068a19fc9f6426f9e6214f429d826f160a14e458b8af9081e22a67058f628ab314ec29c85371a8614f468d8cfb250e1562137c8a903be074413794228f9310e40c78b5c8f1f1e3c29d85390f9122a64548f30944b13d467748a991523d8c29d8e0b19dd22a629c853b1a5614f468988a5881e33ba3e4cd4909f22dd23c7c53b0a7213dc2828b708d734a9c087426f9b2e11b429b853b0a7214f41378d1b1a8633ec2078f631c163cc2137ca251c0e14f4399853b03a214e41378ce91a3213d47c2807100ce2ef47988e0b1ec610d46dd925f07ca133e15d8cc684df14e429d8a25179233e470380bf03ee07440ec816300e237ec5dc8f311e9a202c406881710261ddc3df884724da133c3ab826f0f1e218c06e8541013213cc27c81b716b909be4e2833f0f92229413782bb115232fc35c835f0d1e327a5e4ce070e6614ec0e8853900e2019c7988e0b1ec6103c21a8431179236ec7c2925f07ca0aec66a4e37835e02ca705c5390a7a4a1c6f18dbb08823e4a703c53d0a7614e453a8a791506103c7b192871bc636ec7c984411e61365e29b853d08e201b4512c53b0e8a1ccc5128d971631289629d8e07155a0afc15982bd144a2b4c0638aea9c0f1d143998e071b2f18cc29e853b160a14e458b8de31b2d381e29d874503c22c6413a82ab15a60adc1b48aea9b2f2be42acc40f1ec508e66dd85590472365c35b83031b21374e14b82409b2f156411c8e071b76160c6e98881102a365c1fe4e079b760c2c7054d978076) (q (ReplayFast.packedGroup 6 0x2a7e35786b71dd120e641c8452953b154c2a78c98914f167c78c440787de1dfc077877c85370a6c0dd810d0e661d0435d84071e3e3cf43578a9d1caa229c72a81df0a6e14ec3a085391a6e351c6aa8a01094213149458b1f1d4e0cf40b18ca906363b1a453c5a104221abc2c083ef09a63c9470d8b01153e18d44534a9d9e7a1abc2c083ef0a7614e478c859f153a134c79283f52516386c5808ea7153e18d410a88a78f66229a54ec1df0a6e14ec3a085391a6e351c6aa8a01094213149458b01163e15a40b1807106724b5a203c74103761ccc35d829b021a101c3578a9c95c3097c1134a9d960e2a72203c10d080e167c7ab4407821a00d42c18ae7101a20647b68ae10eee0fac3a087330d7614ec29c8a9d0d6e3ba45908b010ac23d5c1fa928b0ade3afc10a87b30b7a3e7c2038e6d02c609d497f846d0bf5101e29b853924da101c26184c7082a058c58e4b218a6e14ec29c84a11efe134c69a84c31a552c1e2c185510b3e3d5c01a932b15cd2a7621f80350b060fac29d8539153a3db4573880d10322b8458383f52516386c75f82150f66341454fc5370a7614f420a8d271a3e13e42628b6b024a2a7a583c53909423dfc2698d36960314ec29c8e2a95c314ec29c85530c6a326c7158f7e953b00d42c185370a722b9c409888b08ee128469b8d3b09ee199a23bc5830a7614e407c84970c6a198a14dc1bb021a14ec29c8f8d0b0211dc795829b1ede0fd49458eb30c761abc993429b8376499c14d48a981b2187c238429b853611de01a8f2a85373e3470d8f6f021a16047ae807d08363cac21a853b0a7214f46778cf119ce0ffc23b84150536203220dc20f042a38bc1798eb284df167c7a441bb821a09bc45481bb153a3caa14dc81907de0a6c20d4a9d886a00d408685831c423dbc03e83ef0a7614e429e8cef19e2339c4e083ff08ee203414dc77508023d220ddc8a90e762a742c18c5f0872388404c829b03763dda54ec4391c4214e479284d3183d06ee29b81d103b214e46788cf309ee13e467b81bb16b522a67ae8f1f087e306a0ddc70d037509be04c810d03a207641378df71bde06dc21c88a91b9a1614019882b0f7a20541ff8de6915319fc18383011bc237740c986b7168920ae2c292568eff134c14946418ef216ba14dc443006a0ffc4068817102220643c488870efd09be086849d04de3dbc7ae8f2b0b0600d421a83ff101a20ec17b8eb301de190c23e84ad1e9109be086849d04de0a6c3208f591e3e160c01a843f07fe203441d82f71d5e03bc321847d095a3cfa320c5c50c823c94269882a8c83171421c8583006a0ffc406881710321efc64d830b10d238a214dce7d1d063a1c7458583006a134c5e4880d10760a4c17b8e7084df1274137864105363c9478f8f2b09a616f4415cc9b105620fc14982f71d4d0a6e08688a905360c2c717429b87d60a6c46148a987d6230c4088887102e1e244068819088200d4086857f0efe0c2c712826928311dfe03e85bd083a01f49184641821a3da47c48f771e6e10d42698583006a0ffc406883b05260bdc75e426f893a0434137830b1c3238bc7148e250b0600d4573855989a6203441d829305ee3832137c593021a09bc24e80990a7607440ec8539037615647928f1f1e563bbc269819316e219fc593455980661614a30429b8b0a0a6a137c70d180d0436798810d1c6a16442ac8dbb006a5182086c26f021a2a743208dfb02b20c0476f46418efe3cc42ac8dbb006a1904137810d093a127c7b98f8511520fe44068817102620ec3c4885b0152142c00884c508f52a761378a9d061637ea54ec5591b7609bc0c683071e0d1dfe2ac8dbb0c8209bc0868ae11f0a127c6fd81591dbe1dfc0c682fd1e0d1dfe320826f15c23e1424f8dfb09323dcc0758f310ab236ec01a8a9d086a1dfc1fc4ae19e6215646dd80350c822a7421a83f9102e1e7c137853b0a72134c7b983f52516127475b8dfb01d250fa54ecf63164215646dd8f6315ea3a3c03d82131e6200d41f5864104de04346b8852d153a3e1424f8dfb02ae05540758de31f26110445d880d102e1dd43c4807b006a4aac05480a502de1b3c45880bb24712a762ac8dbb1e6200d445483f9102e1e7c3c48a9d1bf622a42ac8dbb15ea3a3c03d8f31006a09bc054819306123c1a54ec5591b763cc401a818f2489271629c853d250d1566798864104de14e429e8a9d1f0a127c24c8dfb1ee600e40758b01030a4a1c7b18b070ab23d3440587990229202e3bb883b08fa11ec2a8840f080515663208a9d1f0a2c0458385590a7a14e49438f630a3e3cc4137849f1bf600e424c8f73021a35c429d852d101633e467f89c519d2203426b8ae0960f190454e8f8504de12647034b01953a3e14798864104de04340a985371a663e4c5808677160e51fc0804b01953a2c047c24d338a6e14e43858526953b3cc4454880b102e1efc7058a9d1c6a00ec6994e0b821a22a440588170f3e13cc79886410a7614e46fd84a3007205641fa928b1dbe3adc0748e0b1e0e064408a4e0b85fa09ba6cbc553083934ce79885910c8209bc086815303be1ccc0e8874106120bdc181867f044a3b7c1f1833904b2230254ec30b04dd202e798826f07f2202c54e48a99e6210c44544b79964a14dc29d8d31098a34ea592c5370a762c6e2648b1a953b00ec6fd830b1c69) (ReplayFast.packedGroup 6 0x1ac42aac61f0b6e4f0c2d840a586160c1439d87330e2e149421885950bfe173405245259bc60c14086873b0e6614dc3a085391eba3bdc18582ff0e2e3db435e8ecf0de21ac46b084f51ab51356700810d0e761ccc0e881d90e820bb417381b91bc20e6c6ee83e3288d104e39d87330a6e07440ec8539073e1bc41c081b90e2e287a149ce210cfe1adc97c40a5860a076439d839b021a1ccc3a08e7d1e563bbc18582f305fe3cf435e87171d4e3b1c37883810d6232f2003c0071bc6001c052810d08260a4c57a8dd50b7e01ec2bf84d51bcd0fee24c8e20852706ec0528dcd0826001c57a8dd50b7e0434593857f07e614ec29c83fb1be64a2c6eb8de707d6230c955880d07020a4a1fdc0a51bee0fc42098443037602946e6800715ea37542df810d164e15fc6f3803511860fec40686f30527179c6f040a5882606ec0038af5021a029470485251c5e38642d58e41006a110c2df807b0afe14dc29c83fb07fe203440b883b0f120bdc0548e0d09fe14141498d35093a38a2292caf51c1216fc03d857f1c32135601a841188821552052c10d082615fc0038af50a7214f426a8af90822029473e88a71e4a084c2df83f110da498c40d82950852109c00f85671e3212b49368e5504e6094a052c10d000e104c26a8411014a2bd41858e990afe00d422083ff1026222c57a85370a721abc32e86ef0dca39dc0d88526814b0434209857f006a110400384d507fe204444388170f12203491483eb082213cc399852d0e8214e4109807b0b7e0c2c29287e3014a0feca2285eb0f661aec1e3837f196e05ac1d281e90c4218942ce81970f5222da208caf90aa6104450686390c860c2c1798ebe941b15fc01a844115ea3a1c03d855587f61b94506441195f2104479244d5821a2bd42aa8a151cfa00d474584430afe0ffc409888b09aa2c041858e9896031bb432e44d58c6a2c04743830b0c72135250ac10d15ea285431a8b01175a0c2c26ac4d51f1928562aa810d0afe1cec399874106161c4c35d8a1518be2c1c1374a158b7e084c2bf88a71e563cf422186ed142a496a62fc3eb0b7e084c62f4bad8b7e084c2bf8bad07d616ac1378f6f0c72317e98788c2975b16fc109857f1e4a229c79583f108861bb431c925a8aab043435785548b570fac5d6924b118515562aa830b1f1915560868af506161352292c5bf042615fc1f583ff101a20443d988870b5617aa26ac4430afe3cf474c803507fe16fc40888872891104e08684130b063cda209c10d000e37fc5878f7715ea3a4c26a85390a7a109c2db8f37006a104c40683fc8827084c20944d58b3e3d4a209c3f10f66190c31c8ebd05ee3e7a208c6430c723a9c17b8f3c8377001c6f187450e6618cc08682690a6e14ec29e847100de01b4004cb95172213145524007821a06ec26a8007041e1614019800910561ef440a83fd1e3e3cdc21d85bd00fa2be4292849f18bd0026086882b0f76222c3de8815001200cc2c28af90a6e14e464f85230a420614372841117923d647b686390cc9104641587b50066161410785390a7a3c7c79288a71e7a0fbc03e86390f663254209841118550026086849f0066161400483fd08eb205c3df882a801300cc2c288a71e7a09a43578cda800f06ec26a8555006a001c6b28c98800f04343a287330c6600d457c8f371e4a15fc01a80090006001c29d8f1f114e16f421d86272892221440c87b3083a18e423a8f3d093e34ba685c3051e1d155639985550cb2135408681d10e82342c6b284351c4a0c141f28ef705fe3b3c35e8d1e9acb1ccc0e88e19060a0f941828eef0cb20434399874105fe1af47638d1f87ae1ac460b4d0b8e6604342aa86590e821abc35d8c248aab13540dd87450e6607442aa8633193e3db47208f3d19520c1421a83e518120bfc1eb8ee8941b14dc29c8527030a19061ff93bb015115560dd84d50aaa19045068c9f1ed932a67208c9b860a3c4a506cc99086a283264ccc9f1e792836086858300fa14dc29e847101b24ef41ff46419c760c2c7cf455589aa06ec08687450e66176c31985550c82127c7b68c991e7919063138c388aab0434506857f0a9e15542de8f1f0c4e230c3578641101d28360dd84d5021a15fc57c8a0d1eb23c7c1f88627088253144614a0d8e82196439981bb09aa1aec3a285db0c66043457c83ef087632642bf8f25114e18e435794490c4e221450687b2993310ec3138daa98bf0fbc3da87bd102a2f247928f3d114e18e43d945258a6e14e43de87b90f0e221c05485ef030a1b942924c1f860a1c525bac5850b06160470c830b1e792dae2e6829095f3126c70d48a98b8a1eca356c59f1c3d13560dd8def09aa37aa2f3c2ed060e375c7008215271513566f38035021a160c21a83ff1022221c40b878900fa026429b85390a7a1354291852116ea06143728dff014616f445485e689ab379c01a810d0b0610d41ff880d0eee01f45938d650a6e14ec29685390a7a2dac35486af0d5a1ad470084991be612b467c840919d233ec08084d709aa012c026844d15f221d403681c703ee29d25b5cde7006a04342c183ff101e1de440b8789164e14dc29e85af0c3e2c8623880d901490a6e31385e6837702640e881d903760a6c6fb8def036e2c82593c59f1bd52c8621c8e01021a1ccc29b87410d761abc5908b6309f2342a590c5391a09))))) (q (q (q (ReplayFast.packedGroup 6 0x21d24e9ce550b06104472c81bb0a7614e45068d8113a6397421883f71026222c50a8e5b095a134c6954a158a7614e450a4a0d9caa160c0dd84111cb214ec29c800700622f2421a88131116283472d8a1587ea4a2c7108e4928e639b2506c4ad19dd274e72a85830d5a14dc29c853d01c211c4291861f030a06bc20d803907fa205c407879f0ef216bc4538b2507f6043c0758e5a8823274c6f18e670afe10422adc55b08f9104657a8e451bc6399c2df89c51b0201ec0038031082239524e9c9c51b02001c72e8af51c8a39542c1803907fa271440b8d810f1210fc0c79444916f00f46ce48a78d5e39b2437c59707e1202e13980b68f6314dc0e881d90a720c1c34281b91545104e1db8716837706ec2098e1e8377395c0dd855d07e309cc02080b683771ec47558aed10163d1476681bb1c3e029417a8f570d623c6431c8583255906ee3d88eab10163b341358585041e2bb47a283f10d5a22dc73f81bb1b42271479f85c5114e106c17b8f570c721ecc3da822283771ec4755880b1d9a09ac2c28aed1e8a06ec019886e916f1ec4755880b1d9a09ac2c288a7000e106c6d08f19007608943de881507fe2bd479f84311e9206bc454c03d011249aa453c7b11d562bb47a2880b1d9a00dc135858510df08943de879d0fcf03aca2747b19cae01543a281e103be1d0416487b11d9a0ce412a825704b209cc70f922d0b0a1f9c7ab886f01d200dca60486f9cae09cc70f858504b20b2410a86ad000e106c6d0859d1e8a190c184808915ea3cfc1f7873b03b20e6411187b50f6616dc14847e79cae09cc32c8313061e041c0038da1011206b403780ac8f63395c32f87e70826387c1808f570b02395c31d87b10fba2254a1344138b0a104c78c486da71a08923f3ce5704ea001c20d85251b411ec618c83251d5603a416847a980720ff440687dd01d20b440ad92e28d5b167c3d48f57114e1f9c3d880a50d59202e72b827500aa1f823d8c6af0a9215443d847e78d5e15242a892ac8f531ea4453830128ca1ab23f1c6770a4d1f7e0d785228f53167c76687a9014a1ab413585492962229a3d8c03b264d1ea62cf8ecd0d6e1d0439986c303be14ec0e88539020e05640b3890f0f5203ac0748f4525163aaa3d4c59f1d9a05642a492e3114d1bce15593ea8cbf09d496b46258ade15842ff45ab84260a5c45c455988360294003810d0a7216742d58e291afa51ac64f8e251c3238bc2c184310ab20fda310c80b0bcf1ddc64b45ab8b56106c1818af68b57106c2ce85e71e4a179c2d5841b000e36747638f190a7251ac78f810d193e3cac269853b0a721adc2568d468bcf155408685b18b0a526a2d5c3030835167624e8e1a8aab09a4086452582c6038497f44d58f7e21a220dc10d014a37342c28de7082700ec1fe88170f7e4972052c29b021a02941498413083637fc6f3858307f637cc59385390a7a4a1c6f785bd07e2165c17a83011bae377410a864301de1ec43f382d125120c6c1398dd08837379c2c183fb1be60fc42cb8b2725da1c2c17a82590bfa17fc6eb861f0b6e085432193c30b65104e14d82930826106c6ff827725d9106e2ed829b0a7a0a4c29c8e01250e37bc209810d0e661d0435d86af05f2106a209c10d05360a4c05287330e821af47008ddd0d6214dc29d85390a7a4a1c6f784131bfe106c0d980b31bce10cc0368afe883737fc700873b0e6614e429e8de10e2a1bbc6948d5b081e3442209ce011bba1ac42c08b27008a4bb412c841303660c445768df30c72106c2fe861f0cc6389c2d8441b8b022c9c372865f112e1f7c6f344138e761ccc29b81d103b214e429380b50e2202246f083e307364be214dc293008a029410f810d0e6614dc0e881d90e8214e457c81af0536378c1828d3305e60bfc29380b516ea1af46bc83e30dca022454f92f919523bec73b8ef70c72199c1f882130b8a22543d9859f1de50a6e0528293035e1cec39985370a72148c293849f183d0a4e003823984723672137c2130afe522a052c73b0e6602941378b0b04de0294149830b05363e7c7c686f319350a6e14d86ed0de2342a14dcf890dde0c1477f429384de02943a287330c6604343a0830b05fe1af414986271f3e3b8c3588c5885270a6c29b85391ab20a4c6af429b9f123e3476b86270d62358a149c4f51a0509be0528007021a1cec399853b0a7214f46bb8b271bfe37dc2bf826f1c021c4c37692871bde0fbc2de843713a6275468384d31be64a2c6eb863b10de221c14d426f814a001c6bb8df71bfe14f429c92871bde10dc39d87330a6e0c1c38c8dc2814b001c086873b0e6607440ec8539014a35dc6fb804528d637bc13782f5060e0c046eb8399037237846ee83e3016a0a4c0448df31baa134c1c08bfe84df001c05285391aee51ac6f783ef25da09640228df7021a2c9c2ca87330e8238042c0826f05da0be46eb8ddd0d7a085431d86b108260efc2fe85550bfd104e358858107de2c9c29b80b527b6022490b8dd511522252137c007014a38046bb80451bee1cec0e881d90372378405a80891baa0e6c26a84131bad02961858733060a1cec38b826f014a14dc29c8dc284df029408687330e820c2c17f8f8d0d7a3b5c3588c24814b0c142ca810d0e761ccc29283ef014a36d4137841b25da0c2c17982ff04b21c5c7c68eb31dae17f42ff85810c76) (ReplayFast.packedGroup 6 0x2ffea109236943f287c4654bad806608925bac03517912dc62c193328d8b0f3c3624b5d8b4232ea573c03515cd2d2e1e59474964f034490a4b25818a4e5a590c16f26e128962c88a2496171dc493e436382860d8a583c3a527f52c0610093ae95ff1d9455348c387d6230a45cc213117106fe1e681be90a71d7c429429b820e0a6a57bc49d28512a8e3b392c4953b14e490d4a89809a398a512c03b07fd287e158892c9433254450ac2af125928363138b96940f01ec2df828093ef16341fe49d38d4a4f62481c50526592406347831e916f0224042922c81c7009400c80e3035602ba453c73f0e72195c5d448a583a6072c0db442f8b9e10ba43dc5a1048121be225825f04ba3b6a405c901120615ea3e4c1eb03ea07c450c47b18d52521a3c7c9f7098a281a366c6cd087a10cc8de46cda35610dc8d346b584164f8a31ec0890521188e39887390e2518863b086ba8b3b1db46c3455b89ea4cda292c67f0d81135e0b481d526a111de0f68196889b07ac9c244158582293a208c63b05a109ae29d85390a0613e467c41578a6e14ec29c8b5d16e213d45b940a381d62d2a007c0a3001e106c2ce80a5000e11dc2c181bb02ae362c6d78d7d0c8603bc256803b2985055e051800f083616740dd8559014a11dc2c1804d07da1ab44e28411041e00ec1fe880d102e203c41d87bf0ef21054226815704d63b4c7678e9d1dc616f4a3841578b3a1ab495d81570d6e127c7698ecf1d3a1dfc76b444d84b2089220ac2750a4910461f68e0d1c5238ec7128215095a190c07785bd0ab5102641d847c8147003c17b841a801f11dc2c1803907fa205c3df800f01462bb417a840901d638a4113826b05d63b4a204c58325c5028e00784770b064b8c07380a301d603a475841578d5a14dc29d92bb02ab2f042618bc2814714ec29c80798c92125a007c04d08ee160c01c83fd101e1de429d8539001e192424b801900f2054c02a85830d5a01cc12c92bb0b661324263840880f311dc29d858300720ff440787790d5a14dc03c85af0992131c2368d4a80f3038406c804d037611dc00783fb0a72192429d84970032055c0aa81590b0600e41fe88170f7e1e2440687770c4e188c11c882b00f22c3c2088593101600e4717844d1b92028a208cee3060238ea03cc52d001601ec03b807900fa21ec208883915ea35a2208c52d00f201f46b68838801f11dc0dd858300720ff4407877902b2003c26384ad286a3b4c1808410801f135c0a9804d00aa11dc0dd858300720ff440787791026211c40b87bf101a1ddc35685370a7614e429e8403001e350c26584091a9616cc236825919f64ba4039840f002e00f42148da910563892204c7330a6e14ec0e885ad179609d4037927d151204061608cd6801f160c01c83fd101e1de40ab880d0eee1ab4201840900961884006800f099216bc303875b0a82217c43088311136114c30f8107094620ec1f6853b0a7218f4070810119f211ec21a8dae8203196429b853b03a2076429c8415081e1ecc36681010cee33fc29392b5073e06d231ec5370a7a11c2310c5830d5a14dc29d8539164a34ac69685af0eb6181c2a0885f1062229422944d788ee06ec2c1803907fa203c3bc8813108e041c399853b0e8214e427984a3164a2de4a1a86c30602135c2658a251a55135e0dd84ad082111de26b810703be14ec0e885390c7a3c941fd8e210c92125c79584771c320c040b38ec702b21ec223bc0e700323cac2c280370c421614026805502a60564763827500e603846ce8269031e11da31ec4d7009a03ac4378e190b0a00dc35a8b4d1dde18f40ac82fd1d8d1ad626b804d10de386445b8d9d009a0154070863d02a6056403982751d8d18f601b858501d61886134943889af06ec3a287330a7614e4003841b0ab236742ce8f371e4a12b426b849f1e56271478f84d30c66189c6a244d79e6e1d14399853b0c66189c6974477806e48fc112444d9afa063c717441184d238a2026c1bb0d5a14ec29c84111cb239542c189d3009a0fd49458e49089a0ff440b88130f3e1e244458477083651cc73683fb0c92397424b84310032135c07480210c7a360403e818f0146043c06c86208c7b14e4026853b07ea4a2c72489d3037639542c1844d07fa204c445841108ee106ca398e6d0c92125c01080e90d5a39641fd84d70032397421880e125c618862c18153098e01cc12c93b889af39741fe88170f3e20343bb8409001a135c31092531b01188629b853b03a2076404c818f036e043c5b9878f099219dc62144d79cba14ec0e881d901c236040db87c888ef127473688a708ed113601c803b014a3812026ce550b0606ec3568e5b095a013441e883f1036204c204800180020ff2026c1bb1cb612b42088e590c42360400380eb08fa11ec31e86cd09ae06ec2088e590d5a39542c1800700622f24406877708061134204804b009a203c3bc88170f1210d403e8d670a6e14f459085370a7633ec356852d0c3e11b42d78a750d6a07dc9724621837612b472a85830822396435685370a7a0384506843308e2399c30f8621101a21e41fe85af007215644534a0d837603842568e550b06104472c8d6707da1ab429b853b0a5a14f41fb880d101e1ddc40c87790812100c54e800f00160134025844d0f66107431e86cd09ae11c453a8cfb0c3e07dc2d781c70d6a)) (q (ReplayFast.packedGroup 6 0xb9c1aa8bff19520e649a382a4846f0bfc83791ad0e620f9410381c903ca4c7c950857d0c0618a41c185e50dda1b9c923880d1026222c34885dd2276342c88b82110fba46b417f906f07d63c14780855f0afa1ce4173835522ae0e6431d80e90c0a0a343d9866308220b4c42f861b046e15048ee469185fe41bc7828f0105ce036c8ab438397360afc52a40db81d218ec2df82130c5200e41f585e50dda1b9c923880d102e1f7430287b30f3e1044169885f0f461a4444881130706150443a81390332071c06d8a4e9abf305460c8d038bca30221c2c3252396340c1c2873107c2467c1eb873f0e621af42bc8c169a07165c87b4385864a0e1411690f6997703241524385864a472c1c290f6993f132462a488f8992294a217c865111e18b21c2c7390e621c541c28c57196e0b9c1cc81c902ea0f945a183a718290e166ad92210e721cc415e82b3057e0e14173842f07ca32ec66d442f97aa290c30d80c9054a03848148c090be210d490243859ab61cc46858d712286327c66d8bf7070245b2192c325070a189c39883e1182a10bc2cb8d5f216e359c13c80550aba1ce439886831a06315c65b8257074e0a849f78b429acf165c39883e1182a357c85b87390e8a2e5c131909317fe340e2af87310d0632dc16a8d029abf165c1368b9704f219f462a834506a22b1c5f8806b04861f3e52886ab856a2f82217c6270e620f8460a87390c061cfc38a86bd18ae315421783d7196e1bbc1d390c5168608b49f78b971a16098c887442f8c4e10bc5cb822d21a21ac485b442f8ea60f14313826d05763b0c8bd8a510d561b9c0368871158e20040f888bc870b1cc419283e10e7e0e1486790c307ae1b0c35b8c16870b08b439f87310b2e1af439c871507c20e1421787cf1abe15e45cc4d5f84c609b488647cf8e72158c685839b02fa05e402093a6885f32dc21785ad057a305a217cb8917360e8c5c34385a39e45e4358826d17310c9619283850c4e157c611822d0b3210bc3418d688ef71dec86a843b1f711dee22084331f7910be863844108663edc6b290c8870b0c941c28d5e880f02240584385845a436c86785610abe1ce41b483030d0e1a0c175903b216600e41c28d03085e0e5c1cc909f21da02440c0817502f2351424a852921ca3f1487890f5009e01f4203438581d2085401c83eb0abe09d484f838521da4394027877b1f8a10d46138bf9074630223bdcd450c7a01d4851877b0f9e16aa6afc325045a1662315d2a108e117868f99209086a40aa1c2c55f0aba115c95f861d256210aa05ac39b27de05f405a4325870a18ac3138b9704c6308c2af8d5f064a157c34187311ace32dc84b84330bc2426a192c7390e8a1cc438a8c57196e1bbc85083251a05357e2af855d212a4d7c30d90c7088210cc7db9281219118ae1c2862b219e1ce439882631abe427a6d5c0891a89361e0ba8d8185d60e62315c7390e6218fc3154d4581c234ce01e80b08bc31ce422b85e1085518ae1c290cf0e721cc45cd8d330c562e1c1cc82eb070a16623d4c1fd03690e1639c87310b2e1c541c286270f52356c6118c57196e098c3778d71224611046a28fd48f530e1439c87310b2e1c543d44d7d8082347e044924c8f53189c2af8c23172e315c13187a9222210cc22091131aca3f2a3d4c97318460bfc6858d71193e300c1e386cb0b2e15f42ae87a9236244e48a9863b26be347c8d282951fea167c93147a98b2e157c2be8603086611046be86eb1a3e3e946ca87a91fb9347e39c87450e62347a6becfff2386359622b92809ac305d46b143858e721cc42cb87150abe0e146ad82631ac2308c65b8d71224235147e9843505ce10bc8934d618e721cc42cb8715070a356c13182ff0b5a3584897904305ce43fc89080390c764b626b0c7390e62165c38a8d5b057a16b439f8d7119b61aec60b4d5b8e721cc45cd862b170e358c699cb9b0c562e1c0e4817507ca34ca315c3a3074a2e2498f8b2c870b0bfc2cb857d0aba46bc8e7907100720ff440687dd1ab62e5c8d7855d0b2e473c17f9071007215f41fe880d0fba356c3e0855f0c560e1488c8d65052a0ae430e846114590e1617f90710b2e473c8d78f0d1e1215f430182331a1635c489e8c9f170e45641c287a98c7600e496c86ab0fde1ea26afcd5f1ac219d438a4d778c7603a41694d718abe0b9c6814d5b85fe41c439c87450e62098c6ad91189ad31ce43988cb718ae0da41758c1507320e9c0ba8b429acf1cc465b82eb1a05359643d804f236d342e2af855d1a15358e17383989ac3157c2ae805526be1f841508d032166428c1c08c030b5a30126afc55f0aba1cc402a935f0fc20a8468190b3214632dc66d8381057a2fda6adc05517fe1f8418c91591ab303a42084d458e7201141738397073202240ba926a9a672e6c59683a7171134a615d8c149a3f2ffc070835925d132de62b8c03196e0e8c98f8c14885f1ce42f0839707320a3c0c0861b085d342e1508253003e0a3a681c739072e0e641508cff81220a3a192c32517fd33e6150828c99b70f9498f8cb7057e081c5158a41074a295265dc1c9073132de5a193ad18ad32a60b28072993f15842ae83250fc200841714407842a101a64dc58b24c9326629993e6992f1604a594bc980722f225a6c033169932562198daa954313dc5504c5f83da4d8a60fc3592805) (ReplayFast.packedGroup 6 0x21ea6fbc08b016137be86d8fc5086a43b26e8c1810739370e0668dee9b031d640f88df68bbb1ce43988d80870b103c80e40a78c4e423a025c0a7073e012c2ee83851b8601bc038827914a22b1c6e88c1507ce313c3c08c9e9ba307bc15a8be104862fc41a1878118aa1d646e88b2a9c8b0bc42cc4dc38e622e5c7228d8714a21e046e18c549c8b2e5c60a82bb14a21e047224e5b8e621cfc3614e59893212ea72bc3af07760ee41aa8c0318ae2d0c5f883c702d61b2c3a68e558d1e04e49724e4580da31547228ac69c9b031c230861c9c930054a344e45899238f62358c4e9c772b1471ac4c3158138ae52782bf1729389e2648e21898e30fa70dcac924163142705cb8f1c130afc5244e059c0a0acc15f8a3c9c0f2acc1598aa484831f3412048218f8e20849364e05945a0ae45c147e58876114a2eec04b014e1cc41c285dd075e0eec1dc83e724fa361c10187e49a172acc2648bde8fcb1f9468586270b320c2434390391b93056455f4d0b873e342c481ca1b156e2b2c54989031589342e2cc83091a15240e36589028bbb0e140258dc90bb937fe681806b15720adc559485390a6305a6fdc2b717ad37de0ad8dd1a8360f626e4c78104f21f9403780711a06359c6f082432929342e0ac903a99f31acc87c4afd868a2ad24b7cd6700d62b22429c2b717c51f968618627218117761c286910f0217743e2c06d1c011e06398873f0cfa1afa341c0c7149d0e16053804b070917766b886910bba0af4264865b88d62e522eec691071f13242358c12870b0bf42cc40db871e0a42025c0a70b2e036c02587310e7e0be435e83e724fa1a0c62a404b81b637441c280a700963052226c4c9189d012e2cb839f0e621cfc11682f9060a0bb45cb86bd055e31545f087591b92186c8d0918520ca453c6178c3900960f6442981eb189e49c45a1404b807232544b789730c06201c41b87a701d218ec01c845308a2012c0608afd0f021e6440688950fca045446191ed089a0b4a06dcdd1070a029c68587c50e6249f410181cb03ca361c1f385970e7e1af41cf822d060a0bb41d783bb1bba0ce41c180db1bee0b4650d82bf1549036e2f285dd0abe15f430191a1230a41948a780db0cb60fac01c9247042a03a467c8291101a442c03a87dd0f661dd411e82d09bef0d2c1a98b8481b73b648d08edd230a41948a780db226d1f1668583851ba2029c6fb85970e7e1cc435e822d05da35c407087c51bfe38049b48dfb06920d145c447c5a30a1f147f74e01954a0af455c4dff86a20d4c5c44dfb97ce0af45c24df7845a1a426f9c075085537be04482a49bd71aec6b34de195720b0450d4ddda7ae294a6ebcdd7056e0af45c14dd797120acc5ea4dd1870a029c3138d0b045a3742595c23304862caa6e8c5970e7e1cc435e8c55172e370c5288dd11bab01b45634dd18b2e1cfc39886bd18aa2e5c1368dc314a2361c60a875904c60e7c0f883d9100a1fac0ad8bf105da49246e6c4c71881370e39882bb182a0f9c93e8683989e080c2648ac6870b165c05387310e7e0e1417c86bd233e370c62a86831b930d3c1a98c1525ee2b1a6e1c2f90b2e1cfc39886bd241a48842be822d233e1cc46e18d87060a0bb4845916d00724aa4a268b889b871cc439f869124fa072c101919f060a0bb4845916d067200e49548b8517320d2c5524dbb94920b046064385870a342c2cb873f0e621af42bc8c549b03146438943858b2e1cc439f8d0b0d7a0e146c38597045a36026c3c20724f936062bc8d71982e0af45cc43858b2e08b41c24d698c3611c26b3cc171acb0b0452943858e7e1cc435e838517321a441f3927d172a080c2648aa49ac7294c6afc2b917c5342e17c80a69a07340c15c82b71485340e5ea82c1147932de0d980b28f0b3064302c2c114a90e1615f85ad14a50c96398873f0d75029e3988325070a029c1f086050f0a305486683d721811e168668731014e0f8439c90c107ae1e1431f8c188f0b43041eb873107c2340a1b1c24306c5181639883e10e721cfc2cb87150d7a181460a8c5718aa1e141eb86ef23411e168bb834f0d0708b45cb46058e620f84302822d1a1518162f2822d1121029e39c8731014e165c86686050f0a30541f2931f03922d0c3418d8127591e162cb90cd0f0a1a0e3418c568f0b1ce439886e5074e32dc6c38b428c0b029c3c28d5f0b2e436434186051f85357e05387850b2e43642af8d6521d610cc3418c269ab70afc51547c5888222423c2cd5f06d2357c12c8597219a179413a909d21c6013c2d18d631f861f1406c878518111f162d1804f0bca356c5218785856e0e9c12080030f0a1f126b1c0e11ac3356c5224d5f8bca1cc439f889125420f9410181cb040e130400482bf1436293c2628a4a845f316456580ab8992314a053c22f0b31000e0558003014d356e1608c089a172e6c1c182bd252e3062348c69114860af45164cdb943632a62648a4e9123302415e8b8a8d230afc1608b88845f1ce43988715045a08ba302c441184d08be17f855f0e721cc41178d5f0c0a356c15e8c57196e0e9c6b08b428c5305d41cc4605a35a41bc01c8605172e325415791bf17c2186c9408ffb0882308a302c2bd046f2e6c2f28b8a845f1ce439883e5039208bc6ad8d6319b508be39883e5040e07340e4855f0e721d148e68237172e29441588be1045e))) (q (q (ReplayFast.packedGroup 6 0x1cc40258d87018e0da4703404b99460e3c02585db0e620b441b483e107ce0e7c1d783bb0772240a651c04b0bfa0e3c73192a11946012a731ce63189e398c0258593071e3b4464f4e638096164c1c78ed11cc61cc475c8e651d093b66628834b17dd3a166ee8e8517293b46398873f1d7b0db435e4eb99cc60e3c02587311d7239961b48e649d7313246ee4e99a6061502742c2bf195128de0f981ef146d2f362628bcc9ccb0f841dd85fc9cc7012c1c78dd5a7e617f2651c7110d6920864108ca2975b0f2434987ef27e90e3e1c78bad0d2237545d6869108d6012c2c987310e7e1aec1c78e45993e313a6b8c1c909d92eb61c7804b0b261cc439f8071158e1aec62a84c9098e313c6208e4518710e3e02585930e621cfc5d68d71071e2eb4348806d1c020af473184c91729398e5d6846b0d2137ae28c84a8871f2eb4348804b0b261cc439f806d1c020e3c6b8c6bb1ae12eb602585930e621cfc0378deb1cc60b040378bad00961cfc0388de1098e292c6dd8e459c8a17f2731c04b0b261cc439f86bb00de359c0388de100962eb439f85fd098e303c6dd8e4595fe072c2604df3829212525d6c04b0b261cc439f806f175a105435d80711bc2375e2648d66975b01c46f087310e7e304c2648dea9657090c1ab827892e704e448048bb89de13a40bd92c891471d7c4b9486d9136228a432c50f09dd1f966818a510d571aac60a47cd9d0a375c60a82af17c11e4e1b48d86841f03cc0a8404b8aca012c037820e8f1730f42808c1a8e57132461d461d8d0e1662300c5f10bd748647f88fe708663faa2efcc13056e2f7a2bec29719461f3445c440b8b46102a22ac43311750eae0c0817909290a8643694a08097083c0258e990bbe29440388ac70e620a8430d8be1056a02f460a836907ce0f8493e8c4f03fe2d0c1d5809f18450eae0f780dd0c0221949c083bb18ad0a860388ac703de087c2af857d0aba1cc4301873f0c3a30bc14a80bf0e560eac13c86c318aa2cac26487ed189e1e4c41b82a10fca03721d5c0bf04b215f430182750756115406e8bad0f721edc4438779294216cc2a785a10bd6110488d44558f1620c422a88859e825282395c29500e22b1c12c857d0e621cfc39582251cc61ef413a8243102a1b0c5f88c55069637ca395c03b0066402a2ddc14f06750a8612c8295110a14d439886030e7e0a84121827517e20f9c1e48c151c8a2eb43dc88870bda17ac3a985bd0b76114c41a872b0d1e1b0c62a4e4584ea09647eb8fd9068a50f22efc7310bbe087c2ae873f1cca186c0308eb904f20f8493e825703960ce410f8e449d731cc49b5861b06ee358c22e8d0b9a160ae466d43ab8afa0eac5d687b50f823ae422094189d73447c65191d4875715f47e890131d720eac6514e658bbe0da4732488986d20f9a2efcd030c360a5412c857d0bbe00cc11287b5245222243138a071ac210ec22091df0be244fa444c2591a06177c2be8033044a1ef440a82951112398e11287bd102a1ed43e08ebd1cc60ff48f74e639cc60ff48904ebd87fa475a444c0710afa09d44448df387fa461a2efcd030c360a5412c855f0afa3af43138eb920121ed4a0c92290bbe10cc6f9901b0be23f6275ec57d2936402a75cc225175a00ec8044eb7a9a21ed26f9ca0711720a046f9901a9d630b045224e999d321cc473b80b29d333ac474c8c14910b16fc44285ea9d33294415a8be10c3630bc05f81f501321cc430180dd0f1620c422980b308e23a646114eb19a06186c39880b308e249c46dd48899a06090c32d8de106961e046b34885910a222491487bf244e089274cc40f267e144462447918f220372651c5a3194539360d986228cb72f9c1608a3e841f083c726865a9d271cc4747c36d1b0d389e7138e1a8cf74814814843523dd196e107804b043e196c6ea846b189e16642648c550cf630e23e2c1eb074e22f232dc20f0096087c32d82bd00da2ae42358c130b3213246b8867b1819196e107804b043e196c3e28599099235c433d8b8e9d0b375c5cb4e4d8abe15747264e7182da4f1c9ef4e57993e2b1a62fc59d168925ce93b83d88c7f1ce4398863e841f012c62f8691041e1cc472b83e107ce49f462781ff16860e7c5288973075e0eec6018c570c164e0272bcc5f14a234a430d8c2f017e14d434886031d0a2d0c0f4836b06da2b1c62a8e5709924a846274c5f9ce234a430d82950d221cc415f8e851ab63a3c1f083e724fa293c0f2839f075e0eec520838302d61b2c282938126ba217c43087f10f4a4e849498c5e9d1f0afc523853504b6180c7474e9189e61ad2747c36b06da0d541688ddd147e1d541e4868f0992056c52787eb254221cc1d783bb14821b2c1c14e858d221cc473bc3b9263d39c634887311ce20f841f3927d03fe0e7c69482950d220ebc1dd8b971ab628b45ca8b87070614149c0816b0d96217c9a4932d0fe24a4c9d04e719ce239dc7424e87a6aa2e4a742c69106d60db41aa83af07762e5c694861b0c06356c5168b8d07062e1c5528b99170a07a429a80bf0e9e0f1c73fc16b0d96395273bce7107721a42738c6910e624a841f2820306da39b65ca8aa51c0b13245cc419b8a0a4e04941819a9ab7356c5964d299c0a2e5c52882b117c11a463488b971a5229426a8c4c51aa10e2e1c583129ccf09b4130909c9ccb0f9c2384e63809e) (ReplayFast.packedGroup 6 0x123442f85410a062aea246c3cb0e7e20c42468783026612fa1b1c72b186d0b46168827d06c6187c6ff87cc85a309f416883630e62361c1b4836b1c0d105633c86be86c709f430f84150f9a38ac1b1441586c63a4c168436384fa0d8c429827d099210542ef4cbb8a1a151a1b1c363082b11ac16843638e620b446c3827d082a0da41b144158e620b446c3827d06d2132420a4bf58b8e17e22eec6850bb92df610c821d066d2c5639c873116292a9ea0e86cb074a22b437b4785909a21da32dcb07074a05ac9ee4415972a0acc5ef43838b8e17ea1bdc3551b0d0d8e5f182b317310b4613e87310c3e34a4681836305a20ddc39f867f0d7d0d8e1b1827d0c3e340c4448d2886c709f46b187310c3e34a4681936b1a150b4613e8bd90572292213ec27d00de0b4213ec61b0c2a10546178535009625c44ba92b705a21cc439f8a51017e196c3c28ac726d60d8c60a8bf1078a07d41c18c41027a0dec62a83450986313c1028547154e49c42868c57168631241d388bd02da09f21bdc7310e7e0dea3c2c61512e225d495b87310e7e32ec30a897112ea4adc6eb8dcc8cb7185420a8c388c2f0cfc1a883e71829105620a846b0c2d18661a18bf48c2f0b4420a865b0f0a185c30c804b0e7e3c441b8866d28011e1610591288cb71054235865a8d070ecc1cc465b85a21a0c32d80711bc1196e3418d670eaa012c30c86171e22105416886150e621cfc2638dbb24e217ec6b0866b0ce6196c54d85dd02721e145be8a43149628ac0f88657074e0b241ec941b12012df62f282c103de303c59c8657013e141c16e908917ed21b64368b7c92df05d46bc466b86ae19aa341c41511120b42246c7390c0607140b4816d08a62b0c206848d09e119ae1218f308caf1ce439f84850ce6195a1bdc37b0cd61afa20ac96f05a21a0c609806f0829375e39f8ee292df0b440258dd712de3c8c30b86191e323b82791c37b1cb525be6eb868305a23c8c793896f098601ac5604f3185b20cda793cd670986303c1608a4a9e47375c34182d100de185c30c804b0e7e378478883831b753c66398873f06e219b435e4f119e220b0478ac95112a615ea6ebcdd71c560b42786c3f5097538ae1b88e5a9baf1a0c168806f1bad2a6ea4a9452915f08741fa86550af51a0e39882d10e7e1a0c1bb86c28d0738ac30d82d106ba1cc49b588af158a30b45f78c5115361a0c3aa868f079214d4398936b158a180c05f81ef06d20f841dc83bb075e2d046298c010d9605ac97248af9c560b44398936b1c3638ac168873126d638d471582d10e624dac713435d86ba4f2c12188ae9c570b4471583771cb538ae02582d11c561cfc7868ee3186d3c3e1b483bb07c13c36168804b1c561cfc77182d10e624dac395c72b157d38ae398936b0c2e18647438e2b1d793b8647588ed0af53af64bc897d0af53a1e4b5896d0af538ae71592b7099223aa715c4c911d9380616c83388f2b19b435d42d18c2a0b44348806d0c2a0b44348846b0c2a0b44348879500961cc439f8e2b1c0225d45638c4f256e132465dccbb18a93806715861505a21a443ca804b0e621cfc7008e87057a254c60992b7099232ec60b4e87972a3c3c70286a90cd63b82715c61518722e3c16882bd1819382e820825b20710b4606382d0997719ac35d47958436086465d42d19e160b421c1c48525650b4630a861b0e620b44715820b25420e7c7058aff24e21ad4279850d1d0e0e0c5288c2f1846315c5a18c4903de02fc364809f081e22c43ca80dc87070afc1c18d5b148e29149aa8a4c9d0f2e5c5c68b8b17363a1c5964e2b9e2a1cc439f8e0b1c5619ac75e4e2b8c2a3c347154f158c2a185c30c804b1e1e3c4415f897112ea4ada788c8cd119615ea787c92d125e4ada786c61505a213246ee4f05875e0f82771c4850975382e30a8e0a85a30b445634e2b9c56313a6eecddd18a9382e7058c389d733c145ca4ea994a60ad45f14e859dc6293a3c0c4691825012e3c0804b0c2a3c3412c8e8508da3ae23c0c04b08da3c343c0804b0c2a01c47544f0d8f023c2e39889029cc7398c5ca4f0985622912783c40f107137ce2608df3097539fe046828e977f2c849cf8b24975f1b240b686f7116b22d40cb4bab846609e2597c3cb177e2f3c29a874d1cca0d541d78b2f175639fc5d74f0597be0abc6094eff874e2d025d6c2350d962eb2770c7310e7e1aec5cc47818f0211b40254e7f818a079c73f4a379842223e2648aba8f03012c2348ee1149e3b8450d8a370f02223a770cee1009628dc30a8ee31de6132477f4f0189923b8a77fc04b0c2a3bfc15a8781182d3bfe5f1878186e21e0277dc51726b53be660482b517ad3bce55982b515713b8e60982b517bd06fe1b481be9dc3012c51b86150aba1cc439f822d06d20f8493e82790396015412b833905e218bc2cc4edf899231649c08b44946f012c30a8a371da33a147548eb994860abc51e4ea9945a3a1675482bb05622f52651c14f067928de0258e8508d218547328a3719463ae41c7867d1da13ae602586150992398a51bcedf154a28b45c18a371d722e6a76fc3bb0c7d3ae65968b8b013e2e5405e879127013a16317804a9ccb0ee49c94e63949e0ac45ef4ca394360ac4559438f9732294c1588be280971cc41c789030096328c563404b871e1cc4025890386d64bda025cca3071e)) (q (ReplayFast.packedGroup 6 0x1f5e66887d715d12c465888b42937b09f44de4c3f9346276c49289cd135e27f434784fd06f52eb611685fa961b1644a0c427d961a0d4413e4b1b8e220bec25449bb81ee04c247ac9bb099223d2589cd31098a2c4a588c3a11805251e58d894716212b961ab8b7d15c922d608184a48df322d437c4b81a7024a3c9d0448b82f6122a163c5a3058d26f64de890e96a32e041d183a716a12e065c083a119792cbe0e981db012e04fa1c3c5cf08ae109a0e1c1c3070d2ca6289871294bb07dc5944a57898629723a5cd0f0e96295c221843f23c12ca604f850326812bc62f2941095af072c2a34acf8a321c5a548c67106292a36a488ccf056a3202543ca6b14fe0adc52d4a7382061252537ca21143a1324513440b809e102a536cc7d056a330a52eca7314da2972513ca2714dd29ce53982b9056a3362513ca2705822b5a539cc710582321a537ca6f151929b653682b7150d289e66f82b5191d28865108a2719c60ad46494a27a4224b42510ca73152128765138acf14420adc50e4ad7857231ca513caf1144e0ad456b4a6f94be0adc5374a73a42229ca591c0f909412c6629a8f06961b09f41a288f0937b26f41a189a695d710c421f901a858f013c1634ad98b2617da56ac67105b20c3a507d19f1fde11048c24995941e26ec15b899495a71d641ec499b81f204c24becad3133625f456a84c31631266e569899b1aa22b62569cb0d12fa2b542618aeb056e2b4a4bec4c9098e25f2586c99b15b213146444af3886a41fa577c5e51541122e27884ef091614aa56ccb2915e60adc56c4ad596462bbc15b8ad495833c346a048bd8c9622f24bec97d1909066e0f6819a957b141c27f8d0092db1d1c39c87450e6225b251fc5cf0855266e6ae8ce1056e32424becd4b056e335a043c087010a078a2e8c5d1051d25b69698256928f130c58648f787ea128245ec8af0949214e01281308faf132466647918f2215023cbc36907c11e562e8828c8f0b007c06893748e5718541c146ab87764a82314c503032912361d982dd0c5109f647b834b133505a6468834b1189053e6ad8b428097053c715814f0e621cfc3618169029e1844307827d00961cc439f86ab0f2a1232355c36d029d12362468f1485a30db41f34169829e38ac0b4814f04fa1cc474787cc82d3053c168827d1a52294472d83770d55053e0b48071029d05a6395816904fa11b4768472b82d2053c168827d0f9a1aac0358a508c2f3be452245dd86d60f9a246c48d0af628644a1448d928e0abc497423b97a20ad451f41699e16053e0b482d1158e11a40a74169829e0b440b4846918a905a60a7873102d249c411d4489852e2f5a104cf0917ad05a60a782d102d208ec10484690c2d082623482d104fa012c3988be1182a1aac5a181f114a2082461183830bba315c1d388bd100e20dc2a3850d08ca31245928c2e86f714d459086cf0f090a766058c09081e304211dc27d02d2053c235816f981a2f6415a8a4882d3053c1f3827d06d211a42358d28829f0b4411d814f08da2b1a0a7c23b05a2053c2368c54829f0dec168827d0096053c2648c4f1d72304c5ef81691682184c61680c50a6a25ac4b68ba903e21d641e287390e62180c39f8c21077e1234338930d0e2e300462384f302de2c8436788550ffe21d43d5868f02662fbc1ab8e0082d3184c61680c512d625b45d481f106a21d641e287390e6219c41b1816917de04e414e8717073e0ed41ec8c01100e05ac5a5429d9842184c616853512da25ac2798513188e05b420787ad0f2e21343f584d9120211cc16488a682d325ac4b68ba905b2195c710414f86f60b4413e804b0c061cfc2648c4f182625ac4b68eb918a6183c309875906a207c45d48c2d0a6a05a42468c0107460f64400941d0d1e1a345f78c3f06ae053c70041698a6a304c0f883510eb2314c5ef87390c062d041d383d9100a201c40087eb0fae0a745f781390d1e24045a5941d059205a40b68c01188e0e74147809509e212241b1429d818a1ce4301873f06ae0b6470083370266074c1198b4b053a05ac13d839d1801124667f8398891b05d41d9848c86f708ec9f9849115922b143ab852f009623b41688ac711d62ea413e8ab30e6208ec10383e51b0e0cfc3018acb06f62ad41b183690e560b9432b8aa5156e2eb456044918476124442993f318b1214e248837b17e63144297804b12fa0b4462a8979175209f45f187310476081c1f28d87067e180c3a88c3b06d21cac1728657173230145d68c42892308ec168827d00961324627837b27e62fbc3098c2d0a6a25b44b58ba917be1cc410383e51b0e0cfc3018c530e9a0d8c1b4872b05ca195c5978c01175a30fa1bdc73106f608ea1c7c51f092108ee13e823b090a0e3c305cef3143512167548c16871f1324742423b85a209f4025873104760e3c62a897b12ee294c5648c5106d249f41f081ff073e2d1439583bb180a31643058ede84770b4413e804b0e62180c39f8485189e293c5ef896b12da2b14731861303de0f2c5d48c2d0a6a0da493e83e1039607fc5a0872b07763004629816b0e9a1b2c7008bef02721a3c11d44858e6239dc1b184c909091cae39883af091a177e0e483e4891b183c39c83990736087416e828f00522ea2242c7570a5e0b4413e804b158e286c55988eb11da2a4c30981f7017a2ea455e8e35090a) (q (ReplayFast.packedGroup 6 0xabc15b83d3051a16dc17c8c9b1c29062e3588f3303160f3435887470e6a18cc60a4003856e0ad45fc83a10746000a539c6b11e662704a2a8d99079e4afc78d843b07a62f5a4e0c6b11cf20b2c4e08eeb05f627047758f3305f23854949808093830f4c1e78bd3079a2f5439e8735073e0e8c1c08be514e63a8a358c3cf039e075c1e983cd0d620e7ca288e79059652f45ea8bd31d8a0e041d08ea3166617b617485ed058520462d085b28d63270477594510596112c1e883d30d622f4457482f91d8a0bb44084ae99dd651441658e791afe2704796844b0466385413c882b05fa1ed43dd8f392452222c140855319491ac622582330d62020417d82788d630b0c7518f2d08961cd41e8874307a60be41838ec50d7a3ce418d86b118c527062258f2d04c6514416583d31705204618d8ea28de70f54574455596b633dc2828cf284df3cac2aa8e2f014a00e408686ad0b060fac1fe8811101a204c44586f31cba003c7c68f6f192e3b5c13889c11eba2bd46f18e8b04de3e224e0c5551c5e10d42198db525da3e22379cf2b0e8a078429c853d04663acc03a84291eba10d421980831b6a3e243798e8a90233cac08685830aaa38bc052803907fe204444388131116205c3c4880d1f363d744e08db501c22dd474580831f3d2dd62aa8e2f00820a6c08681d103b248bc0dc830705f22dd24e0cf2b021a160c2aa8e2f014a00e41ff880d102e1e2440888871f363d7402086ad05360fac03e8eb31cba003c1398f8d1ede4b1c7c485bd0f6612a44e04eb39e56155471780a500723acc1f582110eea013c7a44f9f9e56155471780a500723acc08686ad0b060fac10985c50eea1ecc7b78f491f1a013c0074f9ba4523cac2aa8e2f014a00e4086858315ea27146f18e8b1b6a3e2450394a50572493a5bacf8d1dae3dbc64b45559e56164401d8b75021a155435682250f6e1de42d9861f1f3314dc29e80e108e12dd62aa8f2b1b6a00cc2c882250f7a20545ba8f5d1186378c7c44eb381d603a47594f6f8c7618e4759ceb315da3dba7c9c03b007240ba7c2c07b0a9f153c2a5854904830904140454f844a3adc3da854f24520a0275bceb704493dee3b886329eef072c93e4f738d3212ea7b1c30905fa059a7a9c36925453d36178924882ff143c919417b82fe05ea376c03d0dd93d163bb84029e83081c1ef4f318dee4de45694f2783021b841cc437986f2080c1f14f238aca15dc3444f0987e6164c791417b82f600ba212c4830db64f4425e87370d42074c0a6857b084a13c236ec18126d91b6636c86dd0af500ae2c68f088037006c015813090a7005c4294efb8bca3cd2634ce031df631a2791c5cb0af53c6601a8ee3104a0ffa78ac2f31bd93c4629a85310106171420f48579df2215c2844c698a6614bc6344ee38a6a14c47714f0f835e4d9a167c49b059d1426298852f0a113c2e99c83fc9e130ff499c8f078a6214cc31c84788ddb022c01745098dda142277dc847103d3be629a85310b7a105a701c5350a66380a771c07d08313b860c7850a9dbf14c429980eb08f53ae620c88579032215a749c76707c13a3e2de841c8bd31bbc2c385e8914707e44514e6387a21a6c3a44e3b8d161cfc190823305552b3604a8acc9c6b0efc38d4e2ba426095a1c8c39127c12ed630a9235176a0a9a713c16b27424f14a064e218b1e50ba70dc5f11bfe10aa700c6510c9a1d2234ec69d0e92194425f4dff819a48b25dac0cd0521288e0f381e91445191e32386450e911a5e08e812b26291a5634b86950af52e963b6836d00a52e7e3b68d86882b1d9c1b68414951b19dc31044238846116a543c7610e2517b604c81b4800717b49cd800294731a642604a3187664fba090c121174a28e415a8bb4945f2a34543412182420b0415b8a2e82432e7c15c8a308233048408c83d3262a078c0b993769baf505c017931500aa0aaa6ddc25b04ce442a03cc4a900f2128a402ca49181a0b0461c41c3900a20043f587f103860c7a6b3c51f0e35358e39c872d0c65045e39687370d75003e007810c8223045c00281109127073491a4453881e181c3a785e509f61b2431688930ffe20dc26e81c508a526e607580e922bd1ea64dc87a90a553586130826d222d321e2c88c8698e706bc63948658daa21926aec7671e1d19ae34f866a92e70d2c4b946db8d3a3b8a246c6db0919356e36a8efa8b771a942dd4d518a624ec241cc535107104d609c81349a831c4438583169627386c7138e3a93e31a141b1490d80824b1a483cb131a751e3e483878f1219241e6a08907098e27c26a0c4c90986202a687cabf186e131461a4bcf8b9e109a5e5c15f03c52abe5e78bcb098e2aba67fc25f0b61338ea16866699c3074c2764cdf8a12216642c8810979b13f42818d349563163401c93250ccd1696173833c84a316941284aad979a2ac42618aac979b13245e6442f8eb610bc2a04cd997122e641a28b8499af2e24552835117312c465888c14999b303459e83a117f932f698c8b489927163487c4c91869e0d245f34c8f81d64b8a644c31713760c3a643c5890b0643da642c5850b1616448f74c8184be4e3a63ec63925b131ce021849b133518fe39c87310e2a18fc3388ba898e319e43104c4380724b62539c2eb0e29195632a8a7295372a6c55c4afd89f233c2574ca9b15fa2b22447c88f1849) (ReplayFast.packedGroup 6 0x254c3f08d5d0ece008c2b583bb06aa0f9412a81cd00960aaa652c1ff077232923f0c3bb1d25060e4a987e10305470e8e18a090eb628428e1c7550eae28128dbca091212131c4f9502187ea224e09684a2877b07fc1de92ca8fc34a7c2b180290ae200741f980b10bfe46da0c1c9530052007405781828bbf177c50545f987ea19fc25045df89f2280a1d8c36d25450a8e148922c8307470c2fc85630ae2406463385fb0ece008c2b5902103060ec42ef8db527221f844494183805a008c01485710ad62ed4148818304aa4cf40e681e103b649f419682a2a04300a42b886d70e060a448e5939098cf0fcc1fa8c66a033158c2b885fea023027c1f983f50a06297480c902120221d5c3a8840f095a285c50189fb13da1a649e851c387e646da2fcc3f30bf2470c2b185711aba17fa8e5c1cd2679470e3a589cf237b1dc499445f98bf2187c2b185710bf646f22efc7670762177c96651bd87e61d2c6ae89d48bf3187c2b1857107e61b942fc91b78e96256a8d8c9fd135e0e945d751a7a34e13fc28289fca34f249427b8922a2b3027c738515784f62e02893c511224d454e1d2941091ef19dc47b514f8c360fcc06a845aa27b074c0e581b8a2771a64786461387e6184c22d513987ea44be0a284bca24f05dc9e9460387e6180c303845b13ad446e1f9874b138543fe1f980bd017e43fa88cc4c9098a44644f5869913c544461fa81390276444288cc4c51e1a278a38ec0d50e39444e0fd8123037144464cf924113c543fe4eb871d131543d61b0869b0672072c93f4def8aba15a40c544d787461b2c26b438b87160c5a3bdc77b1bdd433e59c82bb14552eee8678bba97431d242728ba0a19b1c1c380874898db19f43604a69a19a098c84a4a5994b231b41588a68a1e334a476890ed8ee2240a5d0ce01092928ce5d08a32a1ab1dbc99f4f8f8e063762554c35f155136de7c784411b6d432693d8526a0072f5c5c582b318453d9622084351ec93f5e28281ed26b93ef63b586c29ccf399c7de803521a9399e019803b200536ee6dd8e671fad1b8e27086e294c340747ff8435127b24f412d8a60927b3f441348fb0926324f449882b71269171e2e385c90e912ec686487cc97432ec415a8ba0a1b70daca024c7598ea0f92868c1cb03b64e241f250cf8c3e223c1608a32a1931a44863c04b1f11307e1ac8c1f04061cbc93e4a6b857a29aa862d2b70af6173491650b39af217f2851c7610d85426e2e385cd269938162648b44998738145ca4c878cfa1662642d3cf147e321253bc2bd057629da447ca6919862ec21eec88f18410e461c883dd0e9132162f882a68bb3023404785d88ceb321464390db0afe4362334c6690cea15ea649c76d1925395e72b8c4ea1131134563411983f604640b34d65839a059a667cc17178b359462a4a7f94fe333c5e2507fa79e17c2667c2bb199d41c615f82c11765024e1e980cd0126078a557c48709492ab65568aae94db052425f487b94da29da005c2970b7e21ec0058280a0df41bc1318269213d41be87b825b2255410e176914e98df1abc8914a5b94b60ac41578a6a94b731bc15d8a5aa07714ac293902b89be12921c4c3890a55122e24585269f8b17347e2501da03a425c13190d8a03b09a412d911e9fff3ffc134825b22493ffe8758263213529c62c6932094c3098c7e148bf917e29c45304cc3857e330a52cc2bb055e296263ac1cd055529c615882af14e1298653082bb18e93fee1dc92bc9fbb13246104fd79b76424c13190c09fab2e2c60482bb148936ee1348dba9fa7430435790c494cb0e0453282829f970a5c1c08bd29f8b2dac146808d05553ede1338fa58b22526a586c2671619307e1aa8203183e50127cfc76b1f371a643614f8d8ec21c5439b86209f1303241554f6f83da13e42a04f5d8b9a18f27a7c76326513d2699781109e73012c3194ca38d4a328a799c4df0ca93b5e24c8ed69e5b165c05b4f2b959a4cec2144f23811e11642144f1b895a456a078c0f10f593bae31c8e209daf192426f84949d8b090c155497382723d3c4b94eb386ea5012738c16b074a0662208c4ff1ce10de63b68378847b137c57b42118fba084431d80e90f661dd411e84109d5314ec9cc4797875e1e5a751c64f05c53a2e2c985fa9cf310d41fc4e5d879204e43d54e2f89ea103c70ac541275613726dac77107c1366610391a295e31d3c5784d7f80aa0aa2652c35507bd326e1b483de992f19e43604c9386c223ee34d86c291f323ec47c802e98c71614111442d8b9610b2107c20f03c52dd6791830e9667195457b830e95371bcc54d4ae98b2216148c24a738b06324a4e0c03324a2510c05047cf8ae2158c2fb46b18ed20d9436142d785ae0cd2165c739073108ee9d281b483172ea431940a98062063405440038896000c76282610d623ccc1e9818b0f9e0b2c11d8b828f9f0f3c95f94551e3610ec6cc418b80063b1422582610d621d1c5c5823b0f9e504c0c5423b8d62000c76289c104760f441e98bd1068601ac55947cf8d62000c76289c104760f4415b8bf100d60d0c563423b8e8e0f4c1e68d030476504c3e749c188960f3c1e883d3079a2f545f382cb06360a341458ea30ade52aa11dc3d107a63aa41a2823a83170f441e68be918120d146124003879e1ac479989c1257e51546cc8f1b087629cc0c580031dd6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x20c4228483387ea27e43f4c677234d137609e895306f2265a228c4dd09b21c942568450881315d401680230ac600a42b8856b003a202c47c840f018a23bc09e875f0a82385442f87251062212c22884ad09b1031620783cb164a183406288331072213425884d8869713144b2431f84ba13cc1f983f524823c3425e913b22721a2c39787370e7e04cc0e981cb03b613c422d847d0df20c7c3f687e9100221cc4878a0113be240449481e702da2d2c4cb813d0f8a285c1a589d11412103c2044901a2760fd425e81db07e63c3439f845b13be074c39b84f1140244e4487868b02661be418f87ed106e219c4668a0913a22c944cb813d08d611a45e248cd83e6446428f93f9142d21ce12e83f5227212f40e581d310e6233426488ff06461e84473432389e6061419148cd84ba21cc1fa84bd0396074c27989e70f420c8a439cf0d0d160fd4920913b22721cbc25e81cb08fa04cc37c831f0fd60f240ed83f30e7e116c0e9873709e20d2c466890107ea12f40ed83f31e1a1cfc22d81d30e6e13c434589e513ae27b429886c90e9a11a4439860713d1240628d8923123a24ac29886c90e9a21cc2348607124d23c64e1851b12352336786872f07ea12f40e5868b248244ec89c847d02661be418f87e910021fb40e983f30e6e13c40ed873f119a0fcc22d802d004600a400e88f9139226fc0f3816d11a22d2c4c3434b8a320d2a466cf0d0e5e0fd425e81cb0d16490489d913908fa04cc37c831f0fd220043f688370ffe076c39f81d30e6e13cc1f9845b07ea13c446888cd11e21f14950895291e327845928a0291a304f43e28980919b26644c4898f0fcf103c95c46f987ea44e489d924111e2269c26489a308d211ac4d288d105820ae409e898288fb0cfc868440990ce1ffc466432386460d262ba85630ae215ac2648e8686470fd425e81db07e63c3439f845b03a61cdc27881330d1644e489d9241095600b40118029003a2414478890f11fa239c48488f903da05b43ab840f0a8238bc431885f0e4a1fac418890106462c94228834910410d2e1fa84bd03a60fcc786873709e2076c89c913b2482267c4f588ff13ca0f2488c853113ce04dc235891f11b2079c0b690ff12e50bc636e89aa85df0fd482b84ad20a909761cf85750ac615c42b583f305e211f408381b113721f9c17782fb02520974405892106961be420490b522d63f8c8b1843516191026178847d03621f9c17d825d073e041c4dc85710ad604a42b18575101624841a582ef07ea10248548fdf22be1dfe0198eea881316343bf86390cc64b6444a800508111be61fa9151228e3f6c8a6803518f90d2e0f384f307e613244f9850d0a32271c4f789fb02da1b243a686f9175e176c35985ea84bb11f417881b1137213cc09482fb05de041c1f983f5248244ec12e892911ce24641a591471fb6452c21a891a84bb44ec1fa92411e36097414c90a684bb008c2b589bd07aa0ebc1dd813d04ae39e435990b5220209747d24f1ba2760fd4920914722c626f435983af077639e64878a171362079c32d47e785de1f9a5e4d1d307ea0a6487047e785f61f9c3bf84ad215645248b3803b0d6631f23bfc3f50efd26e6016801d07ea04c4177913913c61f9c4dc84ad053242ba4dcc29921551f9e1fa8f1b22bd11f6178847c8f33131c4f5447da5f62582178c30905fa0bc41fa91dd179212b473c90a91fbe414c8a3803313721f9c0ac8799107611f42a68267287539e68ee8f931cf241447db902e9cf30fcc14c90a71f6642b43f392a71cf12f261f9916522b642ac82a8fe122923e4c2c88bc9254e1f9a8eec3f522be1dfe8578fb722990f0e01d859108620f0c3bf51cf8d360cda8dbc0ef05a70e04169921f255d469e09484a4890314cc2988480a1a30f8c4de4f8587ea3a4e09484a29cbb16744a94ca580663e12633c04b26992c2e3b683e08d631a6c3584975827a261a4b4c6090c0e257e4c3914f137d253e93083fc92770c1c18581bc92671cdc38a48e989ea2efa466c8b10e3e3dba2efc6850e3512de25784da86bb21d425784b72472136a18cd1a70bbe24aa09ec13d018e254a151c50f18cd04f64a9813d06ba0c64011856b119a39941518255122648d447481cd11ce0dac58542a38ee21854014857106d21e5c1518b0a91d3054c12c92de919b23a448b88cd07722e940a98319004615ac1fa92a1257a4c7c1b4872f04aa434425f91b7126613245084933857e24ec261893e91d3233448b83b912be242c95e8369057e23a21aec13d12a623344a783f5126649041ae835512d225d449389f5174a131c5084975857e3fec489496986aa00a42b886151b6a2c2c1d782a3839a0a8a499c91903fe0ee495e836912660afc9c889a4929f254c09e894f123223c44afc3b906d64af24a7c95306aa0d7409e88cd129e239c489820316160afc493494f994a254a4a5c32d04a9060e0ff9128827b254c0c18e93027924be26484c513be44ec4ec48ed87ea14cc29a88fd225e276209ec8cd03d2453c2ba85630ae215ac1fa895f130214d405f892f06ba252c1e488891d0e4e0442f886b129e39743c188ed026604f49b589650e5e12fa4a7c3f307ea05b40b589690dba253a497c8cd09e624bc04f895a925f24bc8a7895f017e26040f485750ac615c42b582bf12ea11a474387510f21472e0c285269d27) (ReplayFast.packedGroup 6 0x276212ec12906d60c320ccc3a703d61d6427984c906a227cc3e2850d100e200c4e389ef0f4e1ffc44d816d03324ae421d93de82eb27ec4f987510aea158c2b8856b02e9032e18f80cb12c905d64fc84c9101607ec09281b525f6074c0ba865902ce01b44d6833f06d6236c4a981f707463cc2065c0cb08a2270c12e891b0a3e275212ec0cb095e11444e1855704ba249417784c31251097612e80cb095e11444e185570a961b9409284db25f619fc4e84557805a008c014801d139a131447c454b9386246c27981fb0a2a04944e689c925f606d43a886c90cb205d437b89a924e622b2268c9e7098a23fa228c96104ba032c257834b096a114426d854b098a155c4878a17024a07ec0da81d302ea059c26889b08aaf032c25784dd0969152e50489e709bb04b433f92fa89b7131c261890913ce282c09281fb036a074c0ba8167135e13461b583a312a5114606584af096a147c22884c313cd11461f9825d019612bc25a8d5b0a3e13cc0fcc9eb13ce279426288ff06f2254c0fc846d00e2236415d893883f3254c0fc89e92532217c418884b09a2136c4eb935908a1136e8a78461145d134620789d7229e11844c582b911b112d649284c3098a247c49482ef11cd12be257847e883b0fcc1fa841c88ff0fcc1fa891f224e04dc4f28469138611744f689e90f9e11fc4eb44af87e60fd428d85190a1a246c491892b08d2117449387cf123a11fe2f2840f083b47fc25691f685df0fd433f91a683130dac95140cb83120974177834b1386032c0c4825d10e60d7c01a834b07f2205c3cf841d098e13cc01680230052007428c850d11f227544e4874d02da04a420042ef883a032c0c484c704ba03c40c682ef013e119c28c850d08fe11ac462447f87e611a43e7877b053211ac22e88d711ba04a4207907688cf11ac46c42ef938600b40118029003a146447c89d502520e9c97d82ef12a60bac951441d8196062426184c712121074078809f00da237a1a5c34b10e610d41af441d89862732200c6c925f6100432c86f71166044c3ff80eb09b50626065831f0aea158c2b8856b076227cc26487571016278c4e389f303da061427983f307ea10744fd85270dba26b432d83a5160e1b2c0c4441d883a01b446d441d8a2627bc0b684f3013e065408384198d0a4bea1d8c41d08d227d415c82c1027a2632065c31f04ba032c20c89f913c6146428689c713f627bc1d8841f13b24d5423489f4883f453c2328463131a213446d43b1874e0ec220ec46b11b510664b084190196097428c841d027a254c951877304160db44cb9391252e284415c88e2883b0e9c4ea80f108d6027c472441984ba0d2c439835f086a256a200c3f508010ec61d88952880341ac256906c81970c7c12e80cb13c603b41a5887306be10d44e140ed830a0fcc1fa89eb13ce446447f837912a60e844d586dd0a45032e18f84f307e60fd406580ed13e627bc0f686dd0a2626b44fd86cb160e1d441d2865b03131fc408388ad25f6196437b40ed8196097423380ed01e30fd407884ad1f7e0a6480240f1a0020a647dd40ed87e60fd407680f103120a640cbd1db095a47420c4c3f307ea437c25690e881e3063407884ad0312127c81a829920e90626256818921a61dfc8ec418980fa00d421a83f9101a206420e854b0aa64b64a3190e681e30fd40cb849f01e2438414c91d281e301f40c6818903da14cc1fa84b3096a03c43a88401006a10d414c83f921e6203496c88191b2d100603e83f521ae3c848f480330dd2228471087b50aa6206454c841e81e30fd407890d723d200cc2c78ce3114103c603e853307d20fd401a843507f2203440988191116107420c854b0aa6155c200844f0cba1dd47bc80f0832f06341fa9079053240da076c1ed09e60fd41a5807d06be00d421a83f9101a204c40c883b11161074747854b0aa617042e180ed26ba19748e389d10cee2752076c1ed0a6613cc25684af08fe3bc407580ed032e41ac3d1849f10e246e43a8865c86bf0fd41af446787e60fd44fe86dd0a2626bc4e68a0b074a0d2c439843506bf46a425691a48197137406589db229e264423088df08be0ae450240cb89ba05b4268831f04ba0d7c06589d9229e263430988db08ce0adc4fa4613a29e0ad44c640cb84ba0c7c268816d09ba0d7c2628833019612c4439861311fa1eb403688d68f5b027c4df4613a29e1184467809f130d12c61fa87ad0cee1294480914f025223ba065c4c507ea0a5425887e30f5a19dc25289010c26032c469c1291189184e1ea861308c2234a480c12911f91f8e3af81ed02da13cc74c84d1030a041c3f192fa90e70fd47fb84ad1ff112c605e875f078a07b40b6853109621e0c42f8f6e89630fd425884b5179120ce4ef8461229e238c15a899686bf07b40c2813d12a621cc2628901121e265c4ef846104060f2c41980bd06be4b2c293435f867e0d7c64c89a692030de447788fd08c220cc22f82b9121521ce09e898d13b2118446d845f109b0ae44fa483391c60de446247ad874e285c488867f02520dcc18b44b78a62071c3d68875109a12da26ec4d1030a0c7c12e84f30a4e0314204c5750ac615c42b58e8686970fcc1fa91b3095a46ea062c16d07ea07b41a58409018a1fa44e840c583da05b4419895309ba0de406289f89067103c0f6816d0ebe150442f884b1066)) (q (ReplayFast.packedGroup 6 0x32e01680c58ac615c44e18b53032d008e01685630ae2247c09b8023138500b60169139076100b6016913b076100b61f983f513c623fc4f58f0d097a1be488887370e7e074c0ed83c908d613c4234845b11b227944f489d7138607bc87f8603081e0dec41c816d02d1004e00981c10811008e2ff81968027004c261802d032e070427985630ae20fd401185f70e22031425a851f03f103160168013032e158c2b880230bee1c441a5870b098a130c0e084ab09e60fd40768513094a0314469809f01e103162308901018a04a4482402380261314261802d01960b24279845f08da0e140f6802313d6277c47180bf013e1e442298751081e285c2898a008047008c2b58367083a04f44a9859d21ea4b7c12b847f86ee09e220ec09f03da1d7c3c880b9038a02fc05e90ff14ba0e7c2584367804615ac462836700e2095446483731b750e16009802d032e11b42618385083a236426e88c6883b00b40098197098613141c2841d11ce01c42ce89130576254a20ec013098600b40cb81c109e60fd420e851f0e2207e654e81f8883b004c0169019032d0fa626e84d0870b158c2b889eb1252147c2ff435d873e0e9c1bc895286931d6c30383e8805b0704009853301960b240168023005200741fa89cd098613144e189d111f20d9c4ce86930fd20d244e7846d00e2235449b82bb1cb90d264e689d50ea225a41a484dd0a4d0d2627983f307ea1b7428a89a912362a9c32c91a68383004c23484b70f9e065c1c284b7002611a43e7819713aa11ac46a89cf12d21d3c1a489c90d92070429984f31386146c48d81e902da35441ae43498a1a270a0e0c0bf017a257a0cbc3f503820d240cb843b08fe40120e0c3f50382107421a9023095a405225bc2a30a3211744e184b709b6119a25bc4b713ad136e09b809f122d12de0098453081e279223fc4ad2001065e1f983f5032d0d26220843308a507061fa91e7095a475a060c46909e611ac22e80c10276070428d85190a1a1f3c1a489d51236273c46a8a23139226fc3a786c902da25a405f84b7070b0f141e5897486930e141a489dc870b0e1446e88e111ca103c2f2841c870b0e14207841d08a6027c49385e51255114e1f983f5201e12b480b43858aae27fa0e0c13b0a6613cc1f983f5138627a423f88d913ae07a404f80bf0c0e07044f286dd054626ac4f683c702d64d948ac41c182da103c6d18838818311ac22e88c511fa23fc011801d005a00a447c890b07e6146c28c850d11ce24443e78905013e17941c2401392ca44ec89c8013026623c401680230052007406088f882673c341f983f5097a074c39b84f1030a04cc0e0852687d321d44338f6e838344e401680230052007447c86f903ce3c3439f83f307ea12f40ed845b03a61cdc27883c9227627444e489bf13aa14c40b6874d0d9211a423589cf11aa25a405f8e54826704cc28c89c2826744e401680230052007447c913b0181030e88c89e68183273426489d080272594786873f07e60fd425e81db08b6074c39b84f10df20f2409991392276490406584f307d2030406191c30382152c0c281e70a4e114c5048a0113be3dbc207885f1cce212c0094453830a0fcc1fa84f1059213244ed8a050c0e35e461f40c38182259406181691e1a1cbc1fa84bd0e7e0fcc0ed845b03a61cdc27886f907921a2c89d84db08d60dec9388923123a249c49588c70a62103c3a786070d9202fc43a883726ad0dee3e78f0d0e7e0fcc1fa84bd03b6116c0e9873709e244ec2ba856313ca275c4f489ed0d12103c22985e50d5e48220b4c1370a32247a061c9651e1a0fd425e80c10e7e0fcc0ed845b03a61cdc27886f9079204cc06582c902d2079c061851913ca275c4f4816d081e180c41c846b017e2362061c96501960b2406081691e1a0fd425e81d307e61cdc27881330df244e489d924109e60dec06189ff08d623742abc2b9058204f44c7437b9e1a1cfc1f983f5097a076c22d89dd08d60d2646b82b9058204f44c440c383ce0f2423580c282d33c3439f83f307ea12f40ed845b03a61cdc27886f907921a2c89c913b09e6243c48288fd12161d54303837b11e60e641cf93551222146447f40c188d20302061c3f3081e399c0b6853107d2004c4288855106a20243d59395017e233c471816911a10306065896506923c3439f83f307ea12f40ed845b03a61cdc27886f9079204cc89c913b09e60fa42a581e70182282450089df081e399c0098851109620d442f93950a82265c3af813c818304cc1f984c913fa276c2078e6702da14c40f383c907d2004c427885110aa1fac41a87ab02b64e5405f823313224c2c46f401382da085445884d90e4a03bca1988391086030406180128a9708541f483f31212243c48288fd11da1d5c0f6816d081e3dbc733885f10961e0c26c80c1018603bc3be9432869311a40e0cf0d0e7e0fcc1fa84bd03b6116c0e9873709e21be41e481330d1644e489d84f30692242447388ff121e241447e88ed0eae147c20789110d9207043f688750c1a23bc09e83451c750d2616483491e1a1cfc1f983f5097a076c22d81d30e6e13c489d84f3141224a450089df119a217c4258b210d0626c226dc9eb0a3624a2228c9f313f61d3427983f307ea07b48e586dd135a271c0b586cb14ba236c236935d0bca27d218fc9c713f611a44fa935508ca) (ReplayFast.packedGroup 6 0x1bc15a88ca8037006c4a8425d86de0c320adc01b12a22854191401b843a086c1e183b106c225fc3a7815b072e1b1c00d415b876225fc3a7836107862534365801b864624b411a86090796086400d825d12f223ac2d6868f02b639843f743619292087410c8ca306ce23ac4b18361098e25e21b0c21d04320d821d8c3b1269625c21e1c3b1040e326a1d8c3b100360974951897911d613244b543b186d20dea1c2c37716150dee50f832286f313244bc436186c2473a1b3c21d04322aa21afc2032595006e5d2801a84bb087410b836b154609745ba401b843a085c1b68379061a0c3c33f801a86bb0a9439881cd24f90d2e1df91128647250c18fc04b282d0c66027854e85e31b5438b42ef866e0cd43978f7685471bf438f86fa84fb0da47fd41f981164d9a0e0c62f0c62191a0ccc0390d720ff20cbc1ed0a06027c3c84121917e04820c4ca7f20e229ac51a4175911e29dc5dd413d8cf2148209dc7690d7504ce3b486bc81e31ce438b40ed99fa3fb2065c7370e2d03168f590090872477a061c5e1203e478c21d900c81831b348e091af08624722029c58316e2167c987402d8ee2014a014c3b3279900761d2930480270fcc1fa8013003a490478684bd227644e439787370396151c274802901da1284251802d0d0a0c241858303063211f48c18299217d00b61fa80130052007489c889301d900a61fa801d097a072c0098f0d0e5e151c89c8909018612840148685141500a600983f5003a44e425e81cb1e1a1cbc2a389092276282406184a109460bdc083865907e61cdc27481d30dca1d348108319124a0c240f3839923610076060802d002600a400e80cb018a4bac2358469015e1f3c88d40c5805a032c06289e68197004c7c240c5819600b400983f50986031474989ea818b030401680c505de247a062c02d002603141cf835d06f2254c1d080f10ec204cc4d586790dae1c5a078c02d05de27b2062c0f100260fd406284a10cb2128c083813d09f205b423b87a510c204ec0f680c10052007494c8a1308da239422f80af13aa40444f0413d89f207b43a88bae818b03c427c813b03da27b406289e915de270a09dc0cb005a004c1fa813300e224e41b990a315461a6c4a9899f0682465c256918a8267004c47b40f1805a004c1f983f505de0dcc4f28d0909d1032e016801307ea3a4c4f140c1805a03044b040c58ea213dc009846d11b2117c0fb8aa113ae176c05f911b01321e42060c01307ea0494251402d802600b406080c52042278a062c013005a03044f986b512a615c42b585630aea202c1f983f51242031425084a30bf227e4342830b06060c2417b835113f60e9c8b79171228a45d485b83c322e5031601689e30183004c06280c10bf2134435a876b08d611a422e89530a8e1f241e281c9039a4f4c47f813b123e27a44f288d913ae180c87f89c302da2c62060c0c100261ad44a980cb098e11a42358a110582238a065c0130d6a254c234846b12160b0446240c580260314810879911fd031600993fd07d100b600980c5019617e401640cb802603142ba85630ae215ac40584c90bf227e2060c909098e2822016c4c3098a243a009c01300523512011c643236d004e2ba85630ae215ac011853f005a030406580130986132440580f1124204cc4fd8129083104ce3728451074e436c4a940f18046004c26186a901960304016853f09e6147c28a817513f61b244f74013819603040168023002603c44fc84c5121e01c4094893f25f60c0403688e3026604f20b4c1fb036a074c0b3413d92a636d415f8a108267008c07880cb13f21314487806d11c601c415d893e81e3030400983f50cfe129417f86c081973c3439b83f307ea12f40e984f12276008c06584c914021cfc0ed845b125e44e401692410e5e072c23e80c10a7e004c3d089290266103c2938685094a0bfc17983e322e20e6497840cb9e1a1cfc1f983f5097a076c22d913b227200b40e5873703a613c406080230a7e243c48288fd0eae1e84473813303da0c8c0b682c91c5e0e6436788f28183008c06080cb13c644e4076d11911fd032e26189ea8183008c89d80c1018b14fc26889e28183004c0389312805b008c0098307060a4bec88c88ff227203144f140238046102428d85190a1a0304065802d2272062449089fb13de254c1d3831f11b611a416089f4805b032c060850d0a32146c00985750ac615c42b583f307ea03c425282ff2546254c01680ed22761dac35f880b1242271c4f7841f0d360e9c4ec89a1081e0d0c8b840ed8a32030400983f501e2129417f80cb254600b44a9851b0ac615c41f980ec805b158c2b883f307ea27ec4ea9241227626f401640f18196030428c80130ac615c41f983f50cfe0c0495180f113f6285c4ea924104fa00b2078c0cb2546254c06085190a36158c2b883f307ea03b60769241137a03c4016c02d0bd503c6099891a81db15d42b185710ad6202c490819913f1032e00983f5060e0c1425240c18026030406583f5060e469a065c0c102a6143428c84f3095e032c1af834b10e627544e4803502da06244a987530252335420040cb895e030410280cb13aa0e9c4a9877306d60f8a065c5630ae2065c016c4690bed008e4f3802d0046032c4e1834b01da0a8c4f2846708ba027c4eb840f08a503b60c283f307ea27b429483a505e1))) (q (q (ReplayFast.packedGroup 6 0x43400786ad046619b4763833b0d6e056403c8ae31c320c6c334466d821a014c13783fb1e4a055424f8de701d60c0470c8585169a0bf4777466b80a609bc1fd8f2502aa127c6f380eb0062077c0e8815302ce044c180923b1c321eec0868ae1001d0556003810703be14dc29d81d1021a003c335860302ce01c4180815504be3862335c10d0d5a003c39987410d521b0c03c83011c3109ae03e807b04d508e611c8c428cd30bd475345b382b200e46a4457382b24b8a2acc4ad07da51e4a1944ff8d5a2b6a27cc0391e910fb6256926c869700cc710426b9e3e2bd473e42398c7218ec7148aed1c190766789942b1d41055e92380390f85055629b853b02aa2f1a03cc0371901014e02985371842055c03c83ed03b219b402985390d1609ac33f87410275076602980790a7614dc3d8407980a613cc0ec853902ae08e40ab84f303b24d4c09285390a7601b4a66807884d741ec6884239869619aa0abc26b07da055c029823909fe15cc3a0855884d70fb402987410a72061426984f904d608e42618d050ab319dc09d43ed8ab216cc0c282390252014c29b8c210b66061402985390cd213e41f645b38ab216cc33e812d0d17014c29b85390cd633ca33ec5b30ab2048c2d9866d80a613cc39d87330a6e14ec1df87170cf25222335ccf709ee33c22d9c55900a608e42d98129152d16ce029853716c213140ab455980a613cc0e881d91f3206dc2ac8b3a8ae7130c5b145598a72014c11880530a6e308227fc0530a6e14e426a8d0d1a0213fc5b044d589a62d9427b8b5e89a713e42828d0687db131457d423980a614e43358afd16b5028e2b785610bf5014e1f68053014610e47cc823887db378c33640a380a63c7c21f8f991b51014e3a287330c660fb429e853900a6109c78f83ed0a7a14e40298427087e36a408685830a7a14e421386ad0c3e13cc23680a31c4a09a401d85b309aa220a1f6c4d308da0fb2269c431086e3cda1f6c43904720434356843100a6187c27980a31c32161413494a6814707440ec829b0b2a17fc05983bf0371014e33e85cb0ace15bc2b9846f0a6e028c269868b1e7e0fb40298107035a156477b8f6d0de2314a1f6c5390a0213d46264213802a2a3a029c4f303a2076434581b90cfa106c2b385730ade11bc2e580a30b9a3a0c269810d0b6e14ec29c846d299a125c7ac8f1f07da084c01c8b7100a6205c31c87bf1eda21a41838e248d17159c2b9856f0cfa11bc2e580a309a61a0e23680b289a713cc29b81d103b214e46d48007020e063c0db8b7b1681028e21c8239007a028a1f7c6390c763c945768ea6814710c433e85cd1cfa084c0f0933d0ace15bc2b9846f0c3e14dc29d853908da53340588497003e3c9426980a31e7a003c14b8c8b0a023232051c3ef021a1ab42b385b70b0218e43d987af10f221042d980a304b209a413180a504a6425a33ec66d0cfa3da42188f368cfb10f421b8f1e8cdb14e429e92870cda3cdc2218d9c8cdb10f421f8dc08cd714dc5b685370a722f34679466984d6055a132c86f04c9197617e8f4c84572cac121866b045608b40a3847d0ae1196e00b801f012201cc0b28bca8c7f00f49d946138a02228a306c67d0cda107a304c6091612130c5824609898a1fe2303c63b0b0e1bbc2df8665112a48a43ee8a6488ff0b8c1728dbc86f7120c25e436191960c8c15c89710c0e0dec4658323042e086415a896b12a211fca0a83608c0f11a44b84603928e241a2fcc75b269d175e2ab81b6851f02542eb828e8bc3034c01745c386b24d122e0c73f0e621af22d6c49b259d0466286854703964f92009c013023115ee00990c48aef004c3344575802637ba2b8c01327a915b600986ec8ad7004c36c4425802610920c5c013031505ee009817a8477004c11d45638026375a2abc0132749153e00986948a97004c34b452980264dba26ec0130c7d136e0098b2e89a3004c57244b78026229a25ac0131f5512c60099376895f004c5f6447d80264ada23bc013276911be009931a88cf004c5d44465802649ba229c0132485114600986d28297004c0a5413f802604fa0a6c013029900be009802e883f004c2bd42a3874e1f149bc82a2883b17c47958bcf1bfd10662bb85650ae615b43c74409806e100631d8e2087f310ec220911c87eb00d41fc4265889638c41328e0e87e71a646b942158ac208521f4c4fb0fcd056e0ad893087c710d478c43c58daa2ca21d8c03311410d9e2c68ae685af16445394147828e0b5a158c013052a0c8c98a40498a6201220f6c1ed1d3109760fb8790842b15a445e4135842a04d2035c3431b01006e12e801b00d60c8c94f82b712a1097612e82af88da25c212ec8cb078a0ac41b383b1126a0f8c4da825d055e23d21f1c01b0ec601ac93889b28563232c1588322878b0ad419143b180d6006c94f83b087871a6454643b180d6006c1918295026e289c090825d055e28742648994855f006c10e82170cf20dc4187425d80d6087410b812304b901ae035891482b70c8c15782b3136d01ae0ad88cb00d611944ae846f12ae087410d801b2602253419185650ae617ec1bc896709fa2efa1bcc765270d0d9e950806a86c30de4475406b8646006c4b5815b11964a7450c806b0aee15942b9856d11d6132475e83711b05056e00d832301b20ad450f8d5d12a1006e00d815b0646) (ReplayFast.packedGroup 6 0x1acc8e6464783f606d231fc5ff0da2107a31bc3df07c207349c445c7a2f61abc8bb45b58b8e05642da425384d6094c2ff45c18b82504a31ac01b03aa07342a581b48c131654a0445e78b4e252a26ec01b0ec6137431945c7a0924134218904a8b6b44d48988431226515ce33c87610e29008601085628a7b07540e681b88a7706ac0d1807882a3054403c45398b2617fc267c5f50ec6070437f84ce854300ec2c88269054114de0b2815f010d14b63b48d090d6213fe089825689ab021c05844cf8226107a259cd730d82164c2a744af811234ca256c55700f111de07b802e88eb11443894473827e1e6a227c14d09790c6614b83188853211c265441b87ae327220cc56b09dd028603e80a0881f03f401743fb82fa0fbe0bc802e877b08b42ff43918ed24ca2093c11b024e0ac21c7c28502fa4dfc9164349828a059a196c05900ae01e214dc0411e590a4e1e6832d065608e40488078800f001c31f426f800e196a0e0c0070381024e003809284d7001c2e3425d800e2e82129c007219908e600383908027001c009420f800e083a112c0071d45078e003869c810f001c04341e1800e38020efc0070c8d07660038e2a83a3001c731415d800e05720ddc0070d89062e003864e82ab001c25740fd800e03f209ec00708ed014600380508227001c969410d800e2ffa079c00701e50296003874880f3001c0f1405386ea0ef2026caab178613145e0404996f61352007c277258d001e09e804900f2014c137810d000e003c57c841b16e2203c3bc805304de14ec29c80e1031602cca66838e801f001c0268079021a160c09e8049095a014c13787330a6e14ec3a08e2901c200ec0598185035e106c7a4800f02a61aec2528602800f04f402484ad00a609bc052841b000e2be46d740a580f204f402484ad009a003c0868b711026222c0dd80a51c821abc11c40a580f211d45b8400f821a014c13783fb001e0554714404d821a04f402484b3095a01e4029826f014a2dc440b8813101e1e7c4458779009a06ec08983fb001e0c045ae8ed2822701e40528039053604342c187330e821aec0ec8f7f15da3afc07481130ae6045426381d11dd1076603c80390b0614dc29685390a7a1abc621947309fe18dc31a81d9094a35bc5bc8d171a7634dc1a48f4883b301e401c853b0a722bb424b80e70ae6045474e81d1831a0be40ec41bb80a609bc6d783fb15da371ca398d8a809b01e4052810d16e2203c3bc829b0b061ab40ef81d10376059c0f08cb901c24ba402641e180f204f45b8880f0ef20124256805304de3b4c0c583fb0dca2a7c5588ee8837701e4052810d027a2dc4407877900921cec399830104ee4bb417c8715031701e401c85830d5a014c13785370a723e64293861f030a16bc2638f48827b01e40868583037604f46d081551c3e3e64052861f00720ff4407877916ba13fc76683011ead04f608681bb02aa04f470f415599fe01e209ec10d037601e42c1803507fa203c3bc8b5d1d9a204c44583011eae51cc1738eaa809304f40aa80490a6e14ec3998741021a062c4e28b0f1a5a078435d84a51a9a041c35780071b8d0786086807900a609bc007849f24da106c3bb880d16e1062e086807900a609bc29b853b0316003c9368777101a2dc4696849f0835062e08687330a6e14ec3a086bb1eda1abc6a64049827a055429b853b044a09ac301810d03160784556804904d23892024cd6d021a01e429d8539014a0a6c01c8b7104ba203440b8813099205643ee888b1a8e3b3c18082e7094a3db4757847300910786086807904b23e9471280a504ee09740ac8ece831714ec29b822504d6106439985390a7a378c213855f0ade0784037818b08e1078629e85390a7614dc112826b084e159c214801f15ea04343a281e1155a48b41298263151109ae112813d02aa054c086825d0836001c0b182930d6e09aa149cecf138a3642135c53b025234c212ec0790b061ab45b892e30bce2032112c7330e821b0c29d837106da08945e08ccb057a0aec697846d14f904f6399853b0e8214f409e8d130cfe1afc09d837106da34745de82bd198d04f629d853d03be074409e806d00e2344c53c8bbd0252059c1b584ce82ab14dc29d844f02aa0974a4481df0a760744036807119de29d45dc812902ce0dac15d8cbe84bf0e9c451425d889e055429d8cef044b1ccc3a0822482ab01e429d8539086a103c0aa8d470a7614e439987411a56089633f86ba82ab14ec29c85371a86014c3ab84c904ba2c5c0368a82827b14dc29d853d027a346a050d3110066373a03cc0790e661d0435d80a0827b14ec29e8608814301e479e83ef021a1ab42c086af0cc6225c3bc84ff0b6a04f403c8f3d07de043435785810cc622743c385370a760afc51480e11b3a09b4134829304d600c40508ec71c32063417c8eee827b01e479e85810d5e0fbc33188970ef213fc30f85370a7a01b4238407980a609bc0ef853703a214e40aa8d9d027a01e40b3849f0fbd04f609e807986023864029826f0606379c01b83fb1e4a03ac086800f0d5a161412f8079044a50ec3da84c705d620eca198ea6827b3b1c0aa8d9d138a3c7c029826f0a6e14ec29c853d027a180c24f8de702b2043435b8b09163e103ca44413d80a609bc29b85390cfe04f20aac1550cfe0554335805304de127c6f381df0e82)) (q (ReplayFast.packedGroup 6 0xa3601980371f4d0136004804d051922662cf86ce809b0db40264897959a3c9ca4b4893898212ec0a48ed6851b0a340048d29112311ac1ee488f96261ccc1b1428d911e031c146837c911f0024437ca4517160afc6114839857e336a0adc31f02b51fbe35c82670ac6048237ec7610df91e565a78b6f07462d52369c6790bf917467c487cc8b4f00242d2c7e10bf9124635c85a50ece124463a45a5875e2daa248c7670d721fbc08642a980120132146c46b0921099e00c92da80e712a4252850d092d01364488c2280130024026828d055211b422f804d0be2002429c8073051a17aca0384690d720d8446089d3155a099c3bd804125d2052c2d2428d88da002402686b9051a002429c886f06f914e62368361107101ce004804d00e611b47ea82a98ee20f847bd9329075e1e52039c009009a11b435c8073051b1dc42e88f7a80e711a4248837c801301342e6846d08be11a435c8361121a4fa403984b306b6169c91a81db147217c41b68fd514c20022039c46d0c5e1ae402693e9002a01cc01f8b6b121a11a414694510b9a11b41b0838b0a72223a146c04d28a211b435c93e90b9a18bc3188361051a14e417e886f18ea0df2146c46d0c5e1ae402693e9002a01cc01f8b6b28a22434318886f06fa0ebc63a831507261ab2026c2a90ed20134486828c809b0aa43b4846d06c21b4c154876911261b0c34d8d09021a36ec1f984690099224e154835b0b4e0db4236929b1da1169e3b4846d06c2508402a86ad0bce172429c86ba85530aa4020846d06c21ae448694071582200a154c2a908d2169c447cdbb1cd9169e437846d08be11a435c836106fa2c4c73285a7280e358c7bd8ac1098228fc01f81cb27220d8c1dd82fd0aed169e23686b908d2117c154929b169239b4530820885530154a10846910de4b5c15485a703b621d62608b1290df274c401c469162508ae1ab822a8af70c7c2bd423b803608ea14fc72f1005076614f81d889a7140c2694571a82e15c2283c50710dd08562b7821488a70c7c229438f819a0e3a439c06900c201bc1b0802e90e317d42f9846d06c2107a089c233022508e61e6823890df0e9471344b596fa12d2421cc0d171e0aec52448419082210a434ca591465035e06b807890cf00f4547807286a70d4c66b485596261b6c1b1426f811a09ba093c1270e81202e52d880a90a312942548515092d202e5d98a35056a2e8a2d6c64b10150ce619c8b7d0295138e295852709c6129220cc4f10b5a1062294cb7d0a51210e4218b6c909f10cc8c840ff81fe01e20f1c14503c64e8a426d10304c645da0f1c74303c5210e2838d3c8caf195c233460f829a12fa050c43b014115de0d290c9095115d63b185750c66183c2bb48418a7e4fdc2aa48398ed21b4e3698632906f1a949d1446f8bea1d8c23784511d5120d65628c5106a2304a163c297058d09263b182330896086412446a38d4602923e7c7cf00d51c666ad8c4683031d8c1da86d70eea1c6417586851af206042914833977e2fda418cc59074630123f1c7e315711f9e55c8ac50fc61f9a405c64902091f7e3ef8c1290130c4c1da82e29007086439b868b02191bf62a786fd0dfe02923fcc363207612a23c5c78b186d1ece3d98ab88fdf1b5c5b5434d89922aca1a0c34d06822ad23f3c7e711451fb61d088988fd31ce438c47e79596140455d47e395960e8c55b47df9dfe314a3e7c3a318011f2659f83a718891f0e08e812b005d1d663ac875318b11ece56583a715251ec61be87af93a62c4a3d1cc3b0f4630da369c60f0c221b4a3d6cc91182e0d045f945578d1616a21a9c353182e0d345644353869e0d4c55c43fb8aae0fea3d3cb89154a0d0c5c241138896044a3d1c4c318691b6694286d88f432aec60e84c518411e6e0e9809702951e662ab820e8f2300945a44689862a4fc417141a5895212940d284e30a4d0546028815083bf077c34441e383c64bd420f478f80723e82399c1490e651a8635085a882fb025c2ab817d078116962d2833a8f0f03cc07e84a48eff2b7467a449193a652221fdc3fb07810a2e248828a8df70f0417286fa8efb1754052460d8ed215d4a0386330d7a183c306428d85360c94319428b851a0a2c2af8017016d174699485d0849309243af47758ec61c52329c653061d1d7e2f985f508a21ba23a4c7030b9217fa2bbc57706491d1697a825689ff08cc22582571f1e13fa3a0c1db1ac9036e04880da8e7712a42128526852302441484733890e12f238fc4a5157d1c2608f802e8dfb153c35d452d84f2015413c8d730e8614b237dc6e11ba11be63b18632809b149402641fd83fa06da0ecd437039a0762376c8bb091d076673f856703b11ba634580a48dbb0f4c153922d00ae1ab21edc05704a9005600f801485270f6c14946d9834a1d2a369c60d06491b3e134938e8d9b122c3a546c9891600ba362c69b06b6428a35fc29506460f4c05282ab0d16169c12a46b9802e4b72358c0bf032d1ab6089825480430294089868b04a9005600a80208d473aa4350841e8d3f07140cb469d808a101a34bc0fd25911a5657990848d273e9c7d684331f511a2e351869f083d19f62b5817b09dd174e2e980a48cdb3f14153466b8b9a107a334cfef0d5e3fca331d0dd0d5e43621cec0a5073a062c353465b8e061c24052464f811a035a2e3c5c70d6e) (q (ReplayFast.packedGroup 6 0x90c2dd447d88fa48b245ac06700be00ba3d3c72f0f4d134634584d091671cbc56b46cf85c60e3c12b43358d9e0cd2458d19d0d5e4662456c09f0cd1219e55e88668c9f225c135440f82e6025a128c71d04a10eae3b28451159d0b5e1d582d721ba160486c426f86c209bc327840e91570d84017826f1071229e1b88372913b013c44e456d86c253242b6406f80de22860368008913b0a5c75b44538942213c24b42e188a60b8441c4899a3b249b48914897839e151a433cd0d09fa355a427cb23095121065138a57144120e615882a48f333f048129465200d1e1e095879888ff1e1c428432b88fe149a06bc32d0656035a404c2b12459023e0478b488f531ea486e4251849e094402b845a8bc3033c2f040f18e6203c210ac2e9042903ee07d822481971cbc0654791997a377a247c48f25921e4445d47f98f4e12fa371c1a9033e01e2328c7010ca21b8a3f7c09702991ea63d48fc68b1f31bc88f43ab85ae163c2c291f0872f432c7d291aa872b36f432a8397072a19441d547b1a3d6409421a92008aab21042aa47ad8d5e3f0a1b9c37300111ea621a90ee8f4f1cdc39f87430d451e6e1ac80088f2b10d422092048efb30cc60583a317f51dae527809f16811a4e34991748dc3390c3708654868b2fac61d834518191866565861918311cee54983431669195e32b8a1a8e1330241a18be88dd33c9c2904657a93a290a329c6530ccd032623683610cad025604a80c88da751543be863c866f0cdc19a868b03b6172c3cd46cf83b61e6a1a8ca4314a60d4450d46c9856201e234ac6950d9210fc220919a8d933fc421e8fec8d2f2ce404f8a42886310c434b843d109d10c68c3919b08624652362c809062d19be3378681083d1af61718e4314d9177e28c85de8d2f460c21b917e815f021c0574695a30e460c2218fe68d2745bc21e91788ccf0c3c45583168cc32edc15a8ba68c57061427c46018c2a15c2215cb510855179e38585fc8ba71eb466c45d187ce1a4211bc237172d12e625c86968b9f4cf476844918922293a2d3c499062d15ce1d78db48aa31a2c19b45078b0616248cf44f181f60b8a214c8130d5e10a2270c6670a9a198226cc12f0e11124652984c914350fbe7d8818d20590a161cb8399050a0fba215c42b195e0e9467243a7874e1e5466983a519550e9e3ca83a7074232ca227ccc918ee33745df8cae88572d445ab44098122494216cc2d91521100638286ff00e50fe60b684d886ab113c301435382f613c21a5c46d218e1f321a0c67f0951002600480e1068103fe01c933081f703ec07f434190ce0022154c691246a3b42076c76b11f5036667e80ed01b210c47f5428d8d261a5421d844120ed0a2e41582691f01056e0ad842684cf179469e42398ec21af20e8d02b0951056e2e785d281ef074435640e581ee22d206fc3d10d3609aa06cccfd1fcd024601d828c80c744841fc8fcc809b29a4134825b222d00ce3b08716801301340198063079a1f841f38ffb01b200245cf8d871e82031c06f872f01220a3c072829b060a1fe2048c74b0a56056c293400980120f9c2388d2901220d1c3b68f0481230f9c0488ddc82b74f4458940e59626274c7368d7f1b75036601985a700c501ce1e886e880c700cc026800900c601cc72d8d090a4a1a4423087cd269a17c42f5834103a2274c3b58d0e80e7018c019804d0012154406f846100961f341a986012459018e2a880090bfa012c3e6909b1f1217ec2ae92d70d8a11ac3d7405b9fa60a648c286af231100ce026803306da01cc17c830105fe0b9c03180d9018e4fcc10383e50e5a010402d823b2542085c05b855f0516037c3fc874b0d92149a06cc04100120aa2064cc85112d030e6f9860280e700cc1aa836d009a018c03980c7283e11ac73680a1a0de4074220893c80e700cc031835506da002435c8ddd1a5201cc64292d70ace10ac22e80919cda20e484440738012099c35c834b007e012c694801506da37741aa804d0e961c7423892a105fa0ee41d783bb029e01cc13d82390bce29845168b9b0a0e2e1a039c773054e48b436e92d703b615a4952920f00e6138438f84c71869018e01980091baa00cc1aa80090d72018c5a4804b1a5217f4248933a80c700cc0048d290bfa1c741dd862a806700cc1808041001210241ad83250fde1f349838f8880671744204835b009a002433a8033007e0bec1818117064a1f34348857307a64d34064801501b211ac072846101e617c42b1874b0ef601d41c78091041e3dcc24d852b030a270414c8bfd181a30f41d18ff4806710242e88009009a321c0ad835b0066012c3e6869107a64d3406480151f12018c23580e508c2179c11d85f118e21d2c3d485270cfe129439d817b062a040c0a8403388121744004804d0d520bf417283250f9a1a449a680d908c217c43bd80c3053200cc146840101410886166828d0441174600484090da60d6c66092d7064a17442a846c982f613bc04b86c88aa30024348440980121a4423587b0868f4cec95f871c86830d043d342a98d72099c1a5404d809a002415483471cb61db48d18b9f1926342408681cd055634a21a5c04b0ac634a21a3c04d05520f9c1ee434186822f9c1a38ab8806710241a58033006e3eb21a5c6cf113215448fd834b20291026845920d081245b23c7c0350f1d02867ef80a122b9) (ReplayFast.packedGroup 6 0x37ec611428d83a22b32120c297009e0902144c96f0dd108d639887390e2908369d187a2818b1ec457580c482a3161c2f7924b248d052e3ca843b23bd04ee62382f11841035e1b0814b01ae0cf2097ca67046a298a064c1510e6a032409484a9025e145422f81fb030a0dac1b7815300e63b447ea841d117a017c033828d0476044417c923b05ae1dec3dd8408825f032409484a9094a0dac1b7846902a21cd43b18ed102ca057c03384e307121b22064c477025e04b425485150a3e13cc255845f08d20cfc10683b301921da41be87e7090e09d40348b13155e18040c0832a819301cc064940702750326039820d05f2166423482e501910836097812d094a12ac03981510e5e1cb4398876906fa163c13a82770b520c540728e43115e21cc1448a308303121430b8215099210045ef415180e63ce2097c47700e604bc0a882fb09b90546039812f06c215d42348073025e06042528e430ec612ac1be858f019104be2558469041a01cc09782fb034a0f04254868908ee129423484a90a4e120c1c483cf280e04ec0a8837c825f11dc039860f05fe1664097811f095611a40598361280e04ec1be825904ea180458983dd084a01242938799090a0e5c2eb876a819318cc0648b128c1f129423484a90a4e120c03994070276200a2c7c22d0c3908d611a8a3a89570da40044487985a302c3be88a288030ad4419421598220ad45ee415190e602340a8407380960854039806904ea0da43f287af055615c40ea82db21650d4e30886a084470094243860e842b01cc234807106e20d8c0398371042a09d431784010d42117c234806900e20cfc1b087330db618044388617090a088c2c982eb05fa10942ff821b0dbe1f9c780832a84471004255807304ee01a413a807104b20cfc16b858f025a02cc1118fa506a61a5c3b5843f1146175e26487b28b1f0b5c25584a9094a120c29381850bae088e331858f04461ed43bb889924da1abc8ea45d79bbe0b5c7d285d71f4a1abc871909d207243ac41084f9053a0ad465445d7a1ce1ea4850840710420a5c85245c78e16023a2abc0b303561352200c07306e21002291c5f50be6155c3284401880201cc1b485c71009100620086850a4603542e3c07300e2200a291c68516351006039837100e631e40388b1287f7012c76287e486e70dcc52943db80961f941e980a486e7357c62a43538f5a3f1a195ca41147a291c5268a4f11d22912137c36f06c508561b4807386e601ca0f1d33d07b60a9a086c1630011023e38880d480e71afc34886bf06c218c4317826f0be617d400480730e1a1bfc20082eb00be171c7684073801209bc2fa85f30c5e18c4234836100e6078c0b184a90f4501ce004826f0bea17cc317863108be11a435f83610e221c04039816502c6017c033890d065604340f1831504760854249852306a6023c1544215894a144c10a80e5092d09be31786310d7e3764312826f0b2617fc10d85c900120d6436e8ed084df00240b1800906b209bc25480091bb2117c35f836125ae1a7c17c816502be017c033832b07f6175c1e083cf00f2023c7ea8a61171d1a7e6ec92d70c5e019c48683151da2180416d866c84df00241ac846908be002448686251bb218bc35f92d700be019c13786d90a561a7c76846d9894a3b4434f83890c011a2637d852684df0cac0b283150d1209bc295432b82ca026404088bc84df019c02f8165094a03947238e43115622f49f8826f06551afe1b580088d5b382461c469f86b20efc1d98dd904aa19b20efc59303bd171e1e986ad0b8e1afa104c209171519ae29785330a6a346a314c69f14b9134e13c8061038b044c12b404989a601245b08b7f09f62dda0cbc197038a18a22acd155238a46d42ac91148337027c0cd41338a9e04ca2c2c54f0d85089e1138585291910b6429899b246610b2328c3d10db1133e2f984ce8017098c005456d9c9215b2269c4d310cd08ae18f822a8ad7172432841d983aa076223bc3570f350abe279874a843b087423b421b843619aa0bec2af06c1007e00f817c873b0f3c1ce44198ad6106236cc7630ebd06860d086d8899f086426742dd9ac22132142c2dd0509230625f86028fdf132454946059832181462b419383a6076c3f741918a3a064c0c88fa28b8f19b40ea92cc82e306e40b88177092d147682d9175031e3f9206ac5fd01aa2a8c27ec0710d210eae6048eb11845035600485fd1aba0352178c4fd1681035606a869081e7027c52440d5918a33042fe836101aa1d94079859505e62eb417f8b9d08a20eac36f87170a3a171a079c5fd01aa231405180f3007e0bc464489bb026209d407a92cd0f5f012c33687e485e30bc43b28acf0a322bfc08f87370942072c260849681e717f409b80d588e203542ca8b9d1181035623888c5198217f405188d1041a1ebc03088c9007e08cc13a825708960c3c06a80f3262e1192468c8c5119b04b41b148c5918a0022344ca950d1123164628369119a17f46f58804919f533405992c305c523364628369119711c413a88c9a79e1f92463c04b054e1f92462c317121a33041b085fd062e165422888c50eca2b3c95188048b8f231c66685c6918f334469f82c1150123162fe8d5d062e16545ce847111834cec3f24375a45a1f921afc37506bd0bc63b2850f05e122fe83f828e917b057c03384d49177))))) (q (q (q (ReplayFast.packedGroup 6 0x1c5c1de84ef024604b4312864f25c20792097c7470e6a18cc236844f25da01cc132873508da112c1e8874307a60f3435d8f950cc204ba227c30b089e1196225823307a60f34195444f86062eac225442d826e1c6208ac039022a4a9c1ff4291885a05a20dac63d052206d2217c1fb00da0d8454a88b4885b01b42574427808a0c5a200c42725f21002213ca9b1161100654d83dd08fe0e2420088b11146113a212c7f903ba1a8a0e1c3ef212901e603c839b03860292204c2550ad213c21f2c06d21e103de6848e5b01ed0f0e0ed803d09a90f061e087170bfd0f062e4863e873b09d4004439381d216ca1c6c4770cbd02b60738199030a02b21c5c12705550dde1368a0c86ab09cc0bc434789be2b321a2c5370d710cce166923d02210cc6037807286570d2c76842e18ece1d8c34842c986da15ca15bc8a100e50ab636583a51fad03fe91487fa81d703ac07f41f590e600220e4c2350df106963978932833742f421990c282ff2f5c61182b91489036e31e80db036d03ce42c83fe81cb09e4004408f81e6306a012c06f00e6009202dc667061e0b6c1c98464804b164c360806f01ca066c63c8765011e4b9c004819b00de03941f387e5033631e42c986c100de0394047845d034a02cc01280690b261b041f3876525ce157c213817f0b2a15840e4845313a6016c54d80d880b71b0402d8c248393164c2ca899b0caa0c4a0bfc4a1100900960cd845d18f21d942c986c100de03940478547039221942f881cf039a072c06a81a50b2a15842ae802506f6012c32d82ad0d4d009622e8c7910ca2d24012801702fe1c0c3b292e7091e10b44e986c4833707d4072806f033611c42c986c101aa0ed41a3405b8d822a6c02d41f581ca07d42fe42859fa61adc67c41f58b26039403786c101aa0eec3f241a580de06920f2c74303ba509446041c3866603ea0d2c0730336164c36080e5077e03520cdc5fd01cb164c19586c101ca066c096812308d20d8a0cdc0e50b2a0cac2c985f508da06940cd80b30d82053c61d8a491836027c0fa83450cd1066e23681070d8215942b0855d0252047c004827900aa136423481e5061e1b3c16a814f03864bbc0cd41e58252041c1cf819b8d82053c0e18a53184a31640cd8c5083871b0402d8b1313a62a6a0d2c46d0656039401f85930d8217d431883e724fa240c0e581a50386126c15b41c38b2a02cc2c986c1029e2c4c1ee837b0922012404f8798834b164c360856510a6266c1aa40e58b26070c252859506561b042fa86310c5e15842ae8317062603947238469034a0b5425580a50d4a0cc442882790782240c00441a5862e069418984a9094a390c1c583b3071a40ec2bb839c83870cac2c986c11876164c19585950c5e18c42fa8313062e0e7c23685db149230f414281c305aa2ff436581f507ce49f43c58c3703ca4d720faca4902de303459582bb171d070e2c98c350d1a124c7ca8595062e0e7c16486c10ac215743538beb014a1b1c1c68bfd05c20d1460681c303ea2b4a170c59306ed0a162c9832b0b2a18bc318831308da274c14282e106ef0f9c481871f099230da170c6c1068a016a142cc1b14923e5418b86c102060894370838b075e28c41a280b3115a053a0efc70b03bd032623680c8848b3ef4636854e83e7012ca0987e482f316540bc872b0cd905e6020859505c217340bc86150bf505e62ca82e10b9a4b1c2b88179081235e41de40b18b2a0c7c976804506ee07cc7ae85cd01121b5c1da8245218e02c2122c245048e0a1420f4377808a16541bb88b70bfa11b405843778c2a2fd20f9c0450b2a319ca66872b1011053e0f98a9300da053c0388486829f07cc5498c5f03e62a4c03881f31526053c23483771681053e0f98a9300da053a1bbc37716750b062f985f509a1081e1e98763014a06ec2288247176907ce1038425168a07cc1b283e50d8107ce2128b4502a607cc59c873b040e10bc5a183c3168e0b045a08b3b0bfa14042f283710a4a14ac8cd4207885e2d0c59681f3057a2ce20f9c42f16860b045a083c3168e07cc1038b3a83e710945a283c3168e0b045a081f3167510be0258425168a10bc59f876908da0fcc2a0c0730c6510be16084c516811096160842487872cf41608b41099213145a283c3167d0f9633f8b3c858311a4160820b0ee649f42358369029d0b065a18b39058211ac515437786ee01b41038aa3168d0dde5a190ed0fdd081e2808751145607dc2a088611136081c30f853f029e3acc54983770eda38121bbceb307c20ddc23f4207873e2bc41d78b3683e71d44280876d08da01b410393bf16862a4c59685e503e6150443187eb173e49fc1f2833f166a0e7c09c935d0e461c941908263085d183e3ab875118b117be2e58e8a850716fc14145d7806a19022d4c0910f1d168e62e834315a10c767b2831d1b49163e01d85a3113915ae76c8ac48483168c12044fb8e621fa2271c275021911be07e8ed68233143424181190a8e1cdc6b8432b88da01ca10ac62f08dd060619582150c2e1df40c084f509f6314a255c4a90ad61292243d0cf16590ade25e8b12822f06c408b8a8682fb254415b817c88ff2d14549842589922d02204c02505b62daa200cbdf185a311c09d8bbf18010e5e34c86208713140c09d414d895214ec0a6847e86fb39a460c433d88da012c7c482f19812) (ReplayFast.packedGroup 6 0xc1471841118206112c11983d1079a087c17d82791db650c42e941038006040c14c8e30820707740e783d1079a003c76d83072862059c54d40ff80963dea03bd29f0d21014601c83eb0c7603a422080511186055c08a86eb0dce203440981e7030e1f744458d591aee50ac09c93a10d1e1fd43fb87f30fd6071c43b832100ee16e410840e38356022c26f945f01c63c8c2b7814c812b0624300880a810701442a98150801f09dc004836b00da09dc0208477260e003c17c82e7060204cc3488ed11faa093c203809508d2358c0e486010c6a1b32007c041001d01462c386652646230a01bcacd1e4e4afa003c007086610ec8048023807a001c2198023020647c407f858b00a20384059913f0106000c2c585bd035e06cc83e91ad006e129c2ab94cd24a245843da864b24520a0c2d5837f223e0cbc171405181c20d84001808911523c3c0c281a3035641f40288037005e4944073923e8207001c21980ff0046040c070907d0b7a050431c863b23ca4584059907d006e06140d98205235a08a437787bd0f761ee461e879d1116221c28d811109c217a4264928c828300dc09f81b320b246b209fc0e10165040e12a80ff800e10dc21991ea81d705040884023800e10cc21b91eb000e10ec21990d92012008c83e80e102a9008e00384330876402407591ad042e176c081869d227e04fc8c2814b0b2e03fc37285e505ea4584011838123ca12641ca8e51161618341eb8cac81ff461434e913f07ae03fc1c082f522c103fe95780ff0751081628f85170ca9052e0038433087640240758103027e46b434e913f23e2461404181070b7a176c0a58283050216ac1bf8295223e4ba4139941f280a170c09086c103f61374359842a82970f5c37787d10ffa0eb40a0c185016504fe18091ad0d3a44fc8f8813f05ce458209fc0e90c760b4a081c4330876038480440eb81c232da003c5db000e052c80d4007a3be162421e920104aa420c00380eb0206011403681531ebe057c0b2862b015d040e036869d228216fc022825506c2040c0b381db028204fc0a1807523264504038820523ea44941308240820701b40228f5f0396155a075d1df04aa420c036815321d602cc0c28332800f038405980e106c2477c21e920104aa420c01c85891ebe06140d181ab036646fc14c90eb008a1a748a085bf01d6481c377860715be45a48fe8103000e0144139802f04b2449403a824123e903ae07591fd09320c046e4919284ab038471b42238032088a0c8c1cb0321093e1a582a8847f0da42b94227819e108a10cc40708da02da102c2550ad208642ae847d049d007e0918786802f005c00f419183b612e2087c205197503f60c8851d1fda0634831401180620ffc40b879f0022175a054c03101520634008c011021d038ea2f84df0ade3c8c24a80e301f902de0128b9c814f4204053903d28ca4232053c041211a012c05392c7001202dc847806d07ca157c099823f1ef6117c34e8e1b044e3f5211fc06d06ee1a441b5906882670104025800907ca02dc2ae82a7245a0e3409340a7809609cc82280a70266413c15384888267029c8468273208a168413b906904b201bc038813304ca423c2bf862710222b1c43c888310fa1f043ed888724aa421c1478295047e0d0c162426584e618240bc8d5d0fc904ce038827720d209cc025821704ca16547e285cd0ae604cc54d82d50aa1099623480710b820f72053c2730082029c45f8d1f044f421c7d784352101029e139904504ee41a4025908d209e0a9c14b807100de2acc053885d05da0c6c5e885bb05de473c5ed84c70909029e834907307ae2f546da8b0b17c203540534207807a37da0f9c76f1e7104ee2d08226822701c4342813b0e021c44030846d00e61d8c0f98279061e08cc089844b10e2062c56a861512d907ce0f984a508da01cc09d85190e021d8c2f983610bea161417984b7084a2c4a0f9c13b0a261c442f9846d0bea01cc24d8d41062209cc45783531c2504ee254812d0ec607cc6ae813a83e71b5c1da871682771284254846d00e61d8c09d8703060a09e41198113089621c431781e08277128442784690ec6117c2f9846d06c217d4039858503e603c438b80cb0ad21b54103849713a64c2409d84008463528485d413b829e04ec1c4823083e711b41b0866f07810556059830502aa0bfc09181af04ca04b495e81f30fca43541b1415580fe06740d38123000e0bcc182836104e60552132c0b105fe0c1495e812d02dd055608e81a7033a01fc021854b04ca055441c4265865a1e14165857083cb06bc38d412fa902520c43d407f80fe38dc097407f88d601fa097c1e500ff0ef4097844f03ba1d0c1e983cd00fe099425f841b12fa01b4420441b85fe50c2132c12f07a60f34639806d0fc901fe001809900fe09947d243bd8132106c03f83bd1f4a000a20dc12f07a60f343f2847f28aa0264161844f08961cf41e7873507a60bfc182871708363b947608e731d361bc414b838118d5106ea2a844b07a20f34247831b090e0a5c74a8e750de2106a247ce9f297a39ba243c06d07a20f4c1e68c6518b6318428085a288ff515474482ff060a3b54a5e8efc877b096409783d3079a1f32132c259021a09920f2c735112d04be23687470e6a18cc0978073089e112c119873d0e6a075c3a1804304f20c146fb80b31c6e)) (q (ReplayFast.packedGroup 6 0x4a842e1800f02ce01c4148930703b60a9409041738c8e05cc21741dd8ede18ca02ec06d06c2019402e80a083af0db43f041cf8bea17cc0b041c797d60d0c55f41c38e96008a0adc4410045029605286d502b507063a79274829307040a48d99181907060368abf0382031c264846b18fd070603686a908d61f5a0a4ccd1018e320a0a0c6990c36130438e814902823dca0dfc20d06c506ee025837481c70dc485140038006038a0ccc00309e101e600180788323000c204418b80060f0a0c4c00303bd03de00180f6830f000c10a4185800611ba0c1c0030aad035e00180d6803f000c00f417f80061b8a07dc00301f505d6001853a82cb000c0c8415b8006056a0b1c0030d45058600186fc82bb000c26741578006094a0a8c00303810536001826a8283000c12e413d8006083a099c0030449021e00180868237000c0f0411180064892087c00302b90436001818a81d3000c09e40a580060292010c003004102be9f2848319c1024e09181688107053c3f6837c8047024c057802301060dc407440ad854e1d8c0dd8fc52651008e0568469004602b46b9869901261e82011c09301d2224401140e9984a024c55d84691fb9039e2638820815f02b40418369015a0eac1ce833c815b01bc011c3ab07ce020c01180931aba09f40258abb1842309c0a784c9184a44a43b681cd0f2e48b48ab8bf8815300942ff40a1800607ec256409380e2020e0498082813343b40044093813243b42348a37012502662368fd4812b141412f4093984a024c04a8b8b08da008c61182bd018e302204ac0231faa309c43791bd0bb60254732814e812b11a461082ad05922fe2049c023063e012c041846d0ec618cc2f985f51faa30942a78414810722844374023812a020c0118d5d184d020e0118083012602540df8c208127024c04ac08308da0822049c53f0126008c0c180830c3e11b411f895512b229140a7938317f1024e011808321da0f72041c17f2006008c9df806d0f261dcc1ee40518ede043a011cc0917ae0ad4522846d05e100460118011001e4072026c00309a9004612c8023021a0044026800f1c150136001804d04b200240368023068a00f40288083013101360118259001201b4039802300a2020c01c82590012024c00883fd102e1e243cf893d02a60284054804d012a096c87c82e514e242c204ad3432139024e00780228107003c16b405184b20024011806d060201cc04180510c3e024c05081748127000c0118301203a09640048011021a382c03680730cea0d1405640518006008c180901d04b20024008810d1c1601b4039867500ce017c0af816506c2054c0498345005e039c02880ae8127020c011830104b20024036807320de40740af8165021a16a40508d9310d216f47ff80931909020e01182590d7d008e6dd804100220964004806d010609840119041060a04a408d94050129008e00882591b762434088808304c2447c0118fd108820104004815300963cb41f28571225a039c0ab4083802209646dd890d0222008c0208009230a3fbc507804b1e5a0f942b891a1023641946dd801104b200240a98157010603a482182dc8223467c130912a804736ec0088259001201b49768155004609848c2919f0a0e04cc89b829720ca461401c8111029a464a099c00900da1a72011c01104b200246dd806d02aa410488f803904b24bb489585892216053401191250726325487e82bf05ea44b436086b314a5004612c800900da09b41318011028236ec7e4813302aa443481f86270afe441401c8c952212053604580ac8283000c12c800900da098c0088269001e3ec41a2810d205a40742c180ad807a01b404cc36102a6017c056802e80a306140cc401180a20264131826904da050400881c3001e440c0c6903e82830504131826d04b200240b18dbb221a441c18586270afe167c88786af0b5e220440a88c322090046008805101320964004805f029e052e0fd823a80230504028809904c609a412c800902a600fc020902d038619d4050801120390506028809904c609a413682590012054c0999093009a043481683ef203a160c27c413384b22432028c25900a22434028826904c6096413682b721250146131826904da0144849906f2132189c2bf859f0266428435785af10fe222ca3982e5212104ce028826304d209b417e909280a3098c1368307001e443c8868e4f1c9616043138133060a0bb4882903f00a243ea099c5bf220a00d42208d92810711043778082825f0c5400783108223162421981611171002e43c92290f82002a081c0250bf5023e047814e810318546b4407f800e47ba001c003013201fc0888080800701bc00183d3079e040ca4b9451063a1d1c39a83cd0c6604ba081c1030222112c11983d3079a0cfc13c832a82071cf439a8743079a040c0998e7282070444081844b04c60a5c0a08d8d1c1e32940278ec882831cf439a8743079a04ce099806f07b504ce3a38735022b11b42a0411180de1cf439a8743079a0f6c007846503ba1cd43a1807108d213043618b128207040c78183cf0e8e112c11981111f8a040c0e781d707a60f3474694bd052e3b6c5ea8bd307020e8475a85ed029d044622583cf07a6044404c944105863a347e58eb4822304446db80028223112c11983cd067a0f4c1e686168207040c18481030222) (ReplayFast.packedGroup 6 0x117467441898312083c00185cb15b21a1400141898006172c0d38593031219249678af70612139400d816308ce0e0a0c4c00301d2062422f85ee834f164c38286310bed06262e585930f2217fa074c1a708ba000c24f85330a5e34b40d38457000608f424f819d00fa022c4498f73225e1cbc0c480e908821dfa0d3c003093e14d461440e9811601f401a8f751d763e44077933901d1067617b8002831b01f40458441087e3e1a080c09f151503ce39680ae80fb000c0d3845f00fa179c79a808b01e606740c681a708be01f408085310a5e077c28a851f1aae17946a941df811603cc0ce818d034e117c03e81010a6214bc69a8d390a2e099a080c5310a5e340428a8cf280fb04040d3846106c2063404580f3033a3794001852f1e52229426092f5097a191403e8f1d1e123cd42218210834f063403781a1841e11c20c6c08b01e6067429a853108ba11a409b8c791e6a06346918ceb0bca34920cecde50a6a14c40ce845d08d606845ac8ceb031e3ca42868ce68343053c29a809f148d067629a852f033a2da4676809f00de29ea0cec02308c214bc3b54101811614cc2978101033a2dcc335846119f6027c542419d8a6a14cc235845d16ce33a404f8a78820314d429885330202067422e85111a31067629885330a5e350c335851708be33ec6a785fd1df6352a080c0f31e5204040de85350a6611a422e8137040217f467481a1036d06362888177040206da080c4f30a6214cc2978d430cd605dc22f8461036e352c54281ff020103ce0458f171e5e380c41187bf00063cbc415830b1c2d022e6cd8d9f01e61ddc406808a823715247a28844811709fc6bd808b1aea040e185800281e7380c6dc40ef8c8603bc24040e98b060ff2053c5831e163b7a045cd9b1b3e36e401dc22516e1000e0378003031a040c053803b1b363cd4794808b040e3c72045c43710ad00ee127806f06c2000c08180f31f0e046c6fa81551c5a00ec0ef8f5b011607e40ce81a7023a03a208dc003014e00e47a382291f0503ce08180a7023600e40798f91014e00e410b411b80de093c08180a7023637f40aa8e390076085c7c8411b814e163408d42559bf20554719424f814e1634001818d020636fc6d9811b887a142442d881307ed03ce2c6843d01e61422001c11b01c2000c059811a820f022c044825c8007029c08180031e6a046c0d98eed0dde041c28d81371879041e298852f188e145c629402b8a6a14cc29784cd108a211c3bb881304a9000e08d80e11c6e000c0538de918d237e2001c0a7023603841b0803d0206041c01c802b042e3e447b881df1ec2000c2b6411b831a029c6cd811b1aea00e412741df83be209422a411b831a046c6bd818d014e00ec127c2171b71046e0c6811b1b5a063412783051b29093e0538f07107622540c681031b7e161c3e5411b831a126c182811b049e369a08dc18d1b2a126c298852f09be0d1c79982cf070e36141ca8d8902360e042a18cb4849f029c0c681031b7e365437785310a5e10cc6788cf706f233ca11fc52f03c211746794211842233ca10ac5350a5e19ac2418d14842314c4299852f19f6120c680420d8a6614bc67d41e78a6a14cc205407d80fa14d429884391d72093a0c6c18d1e5e029c0c68c691e2d06360538035042e063408181e708823e420f3c5330a5e078422e81e719f6120c67941e18a6a14c42998ce919d6120c673418d814e00d401581031eea078440687771e86380c7b84103814e0854081820f041a01cc6c785330a5e009405b85fb1b0a1acc2e584cb1b4e211440c8f10820706342e5820f0205063610780a704b616341f180350bfa1b9411f8f5b0e223bd44fb880d102e48a43df83b11c4616542fd8b9d0b6e3a0481382110702053c756818d1e29097673d8f111e39096e05385351e5e1abc12d846b08ba01cc3608c3084b714bc12d80730d82314212dc5350a5e11b423085fd0cd60e5c693425580021012129c62f0705085e299852f042d093e298852f08723b8211fc5310a5e0d9c21f8cde84771e9c9e8422993ee08969308e02842f10a44fb4215842a083629a852f041908561078dab0bfa0854a54933b01664a7c3f2421581660846298852f0859082602080e11bed029e0538f9d041238fc1088f6b1f2e01bc7aa8f3b00e6081c7738dc50d6e0a2a108cf97042237146d58f551d2e380c4138f108423082471f8f3b0b220f8a104c209041f14d4297846908be30b2104c5350a5e0824106c46108d630b2104c0a71f3a16545ce8e970bf6172c7b58f11105a1f5445c82971cd60a542fe80230a5e34a43f28271253e0f9c059876b1b89079e298852f188d029e0538f54832315fc008948e814f08243bb880d1e76029c4618dc4814f064471f80e102aa029c0f3880d0eee08267018f9683cf00e42c483fc83c316243ae41df88663be20c8c1911b8a056c79d41919e7600f4070836103223dac045856d004610f47c58f0f0006029c7be82cd0f6a20ec76f41918a6a14c42de8433082e20644068a2482cf019c02f84b108e5057e85c84412185052e09181fb02ce057c7b1814a82bf11a4036815f00e217420b3c06d08d2059c1b5836f0d21052e0fd806d00be019c026814a82cf11a40fd85c303be059c03883e7062e0c4c02f81db076606445d841df83be11a403683b909f9077e23481fb00da))) (q (q (ReplayFast.packedGroup 6 0x90c02d40a3808a5334058869d056208d49164093877e030c05181bd0a3e024c00c813704dd030e06180a3077e04bc00c836f012601bc09b80d10a3e081406a81a50976180a068c3bf012601bc06a8e3481870cc43b181c91c9a18ca051c33101463e34198811701470cc400c8137077e359c137409386e20062045c5cf0d2101de52782bb1729015e0a1803d0305006602b8019077e024c0044057877e01dc19881c8803301dc02b808b00320efc021812f262e011418b806f00e61dd2045c06f011601dc03983bf039101de03780768143086405188ce8117022c09180088117015c1df806f253e04bc18b92ed1c6a2c5434e81ab2586022c07d922d0ec60482045c3bf062e4bb471a806f03b6060a02bc3bf00de0d8404581d5039a076c01e80a100ae060c0dc4057810a0efc0d787c30196015c29440a1807a022c04281cd03aa0efc0378361014206bc08e82e90a96032c2f080d681430d6c1ac800f011607340ea83bf026e04bc16c81b90652145c28f80c281170efc04580a10086109a050c06f06c2034400481430141022e03780e900e6022a074c3bf00de04bc193817500e638d2068c06f0425029e0be8322811706b40f2407d86aa2432023c09f029d00ee025869105c21502015c5f3096500362368073001a00248768dab001a18bc2368ed10ed248b494d80d101ed0036006802b001e19fc6b9869908d201c4687402b88da5334317803d1b562024039852c801b11b4001c0730d810006000802b00063874a328f4a8007000403e80e1001a000c299852f06023b2c0ac84cd10921e7c075400d801a00ae0008f16801b00046f4800d00023d2a006d4650002040c70e4001800201f400185350a6600f4015808b1ee237e432480e1093a4b3c07c836113a600340f3840508063984023859b005e095c044804b1011003603e808b0056038412a803b0019022e03e80e1001a380c3bb8879103e211c2cf802b0116029c0748ddb0d6e09b495d40e980fa14cc29781551c221adc26540a780060c041818dca81170034701803b8eee203413f402b801a000c29a85330a5e00ec0458e3306023b740ac84cd023600aa045c00d0076164413f802b101a054c0ac87771dba079c1ce8e60801b01f47978e03103a20a40838d44800b01bc10340018002001441e881b1c063cba002c0011dbe03bc0018de505ee3a92000c5350a6214cc000847b08f2001400640018a6a14cc41e883f1036204c20184050a92000203ec0e9014e022c03e80350a6a14c4299810108f611e4006c00d0a9a253c202410180fa029c04580350a6a14cc41e883f1036204c6d8840281d3029c001810f02ee04042a2818501d201f46f8803b1ee1029e001810f02ee04042a2818501d2022c03e80351bd23d0c0538f4a830b137c791818482ef043c08080030a6a14cc22e84690bde06340f081df19d1043e045810f031205dc7718819101a0fd403e4177821e0624074807d011614c42978f5b1bda063c285885b0e1d043e03e808b021e10d4011410f8202043c286807d011614d40bb8f670882117467341778202043c2878c78821f022c03e810f086a11047b3810100061c2c63c410f820214d4298845d19d50406298852f021e05dc5bb85351a42022c23081011a0105de0bb8003033a068424c823e834314cc2978cfb0a6a33b425d873f044e33cc299852f19f644bc39981f4833b043c045819d011601f4220817701d2000c2f38dfd1ea200ec7c8419d88da117c29a852f16d233b404f8a7a82ef06742308176833b043c045852f023105de07485350a5e08542518d1482331dac610410f821e04640c68022823303a408781bd000614c429785930e1a17fc3a485cb26b60672087c10f0006074c074807d011614c429781191a0211046fe8f5102ee147c69a41778a5e14c42998d4309e6000c32c87270e4214846ab849924823dcc89786f50076329c6aa886d1639046628b8515021e117c279852f166203a403e80030cb21ca439387210a5e37f47a8803b1a7234f4316888d0de9043e29a85310a5e348408785350a5e14c4690817701d207f40d0410f8a2a3452074c07d0116000c29a852f01d2046408781a7086a11040c48f6705ee164c3858ead0a5606c41448ef503f232c460383811d0107e607481a70312000c045807d086a11047b381d38e16117c2fe41a7823214bc610410f821e046407480030a6614bc24f849d031213a4275873703a64f9467d419d83123402087c5310a5e046429a8d2101d2117c0878d008233117407480030232127c0c485350a6606740798ce8833b03a40018119093e062429a853119d5062603e808b086a10fc7ad411981d21174234810f0a6a339a087c07d0116000c21a8441087e3d9c2f38f5a81d3043c22e810f00060c2408c8b0101d1046629a8531185503a60748189031a043c0d3800306060c249518119033a14d41bc8f2703f249245818cc5074e32841a18ec283f314d42998d12834f14d4299940b19d1043e0748189031a14d42978ced08b2115c0748189031a083408c80030a5e069c57b84e7044e272c087877f0d3200fc56041a781d206240c6820d023214c429784bb097a1cdc0e984ed1a6904660748189031a000c298852f093a069c0ef84bb097a1cdc0e984ed1a0103ce08c872f01e5077e25d88b30979069e29a8533041a) (ReplayFast.packedGroup 6 0x119c0b180a58026044c3d1403d83aa0ac42d6803c8133029404c40a78d2a4a1c21840a595fe072c97a846b06c214643b280750d0a177c182861d08e902663428dea8117143407940778ec20f12001c06f0bce000c028407588d601cc23480770d8211ac1f385fd0eca014403a854680ef01dc23583e708d202dc463407788d60f9c63c87650e16151c0ae8075816e07340dd40518b8e17f2027c407118d00f616f812e80771da49948615009e00ec2b3855f0ade15ec01e8127029a1a642348d0e809f149430a803d8ed2045201dc46d06c21da42a084b2806b0e4430a81dd045600d401186f30c262b1201ac3d5073e4ca47a787b30fc600861c7898505b621ca00ad05d00420054833402182b63e8c07080230866008200ad05d0026096400a8fa5206100861039060802b4194139903f0b4201bc03e859500d209642c1905f002a3e8c01a8021208e022c6034021809e374c72987c6802b082410c8d4520c2411c03a85c50481004e00980a5004201445ca80150c3e00ec6ee8d290026012c26184c917222a9401e8b8e80a3005430f803b1a523774010801300960afc52784c30992292c50d86ad007b307c01e403b80da005400980c71c0e0084661806d002a381c01082b317be13245f14021802a0084159861f00260f5401d81490d5900ee00a8021057e004c950839f0ee6082c23586b515fe49c4286802314aa053c526845d26aa291a010cb8f08d600ec5528021173600545cc875500264a841cf87730c3e28b40f79271029e1ad42868023046e011c2088b9280431aac0094015802a004c04c8b96802b004c00a83af002602c400a802118aa4a84028940521110146009836b002a008400980b12542395a010c0130ee211b402583af0a8236d200ac013002a053c7328013002a053c01080b118aa0dac5638e770ee61132010c015029e3fec0094015802a02640094015802a004c058804b1a5237740108ac70076313c2618c39188220dc01ec145241e019c3998570807717740094021802a004c0588a511a52004c025803b245a0aac95f8e4507ce4a841498251185e02fc010403b82a6004c05c8e570043300c0b592a1073e29440f48023013e03743c687a51d22503200ac46d1c7a11b40368ac7002602c464f40139142004c17086911da2029c02586330be617d400a8651049a1a2c056401580261a44170804b0c6617d401185f3007a014476880a70ba600ec22f8e1b0012005406c870100420e2a028c0130d22029c02580c280271a4400987691da2029c02586330c4a3764012821b083e037c0f1401381ae0144009834f0195004e06b8843001203440a18051067e04a4979807707ae012c768824b0eb2029c06a8013029d035651686290045014606880d70012210c34880d517322e6c0718051029d038e4e980eb1721035606880d701960aec06a89d31495035607484690d21034606b869101c6035406582bb1496130c06840d581c6035c2e9800917322e6c5c880d5029e03ae0a580e9898601da06ac0d50d21038e2e980d70012210c34880e3029e03a45cd8051812a1f1403b880708c601443ff8023171a0fa45c940e38d2204940fd8349274601cca0340d78012210c60b8b8901ae052c60980e30986303c074d2590021038e0fd81250b85035e3488781029e306460b874d14861a4422f80230d62302a06ac09501a311a403b40cb94a60aec60b40c3839e15d2058c259014b167400440a381fa053a049c33f005a11b40498009014608ac24283511de611a426488348147024c19f802d1535028623683610ce61a1c2334093867e024c3b4846900b1024e19f8524809301246ec867c811701cc3f087e5022605ba043cf730c9237ca006c00d0a7100f6236803c80af0004400404d833642e201ec019016500ce34a8022803300cc0048093003219c41df80a100de048c045830d009a00f402b8291119d00f609181fb077e4e7489e853d0052021c0cc803d096a015419d404d877e048c0fd8093003201bc385913d007a0132045c06f00e600cc03782e100320bac4b7812301260efc019806f253e028c27d939d0a7a1b4c04540a3812601bc0fd8137003219e434281a3031604443d14093877e024c0918172814300cc14d80188127006409b867913e100ce00c8685006500060008782810300043d540599f36343a019c071003219e409b8362803300cc037929f0032147c0b740198126016400c83bf062d006671a83bf00b20064019808100de03c40de8045025e02843b194cd0265020696183b727d606f200cce3500b200640378361077e44f4160808080b3016471a405b843a0ce202cc3bf00b6024c03780cb00b1020606580e301a9016e0198093003201bc3b1805b010218cc9bd80a3060a055422f80cb023a264c052840f10e5028e3b1863304f2092402a81c509fe194a040c62f0c4501760fd81b7114a075402e405b8dae104a02cc23901a900ce02c801900de0d841df8e3501e200cc11680b102f2264c123922d08a21c5c3b18b9c8067024c00c8059077e03c406593c11c6a01bc18b830f023a4c5c01987170ec6035202cc13700de02041df801900b2028c31a82730555016609b806f01020efc28f8517012600641b08317166601642a581a9033e048c39793c9164e12ec09e4059862e0c3c2a5812b02fe0434155922d00b2)) (q (ReplayFast.packedGroup 6 0x1041398003002e0f9c3f08db5005a50540548c07060a0c1c2e580610952012455f8023011e2f642da82971f9d005e0018019121a0094318862f002e0544038846d06c20114486827300820cc417a8037060e01f40138057096600ba02bc04512760c2c19885c90b9617340a686df00ae020c54d8699068201d437685550ab100de19b85cd0aa100be2368094804f09cc2368361066217cc0b0852300462a6c05640178032005c236807d066202aa00bc01900e22432001c331000618bc012863102ae1cdc00c890d04e60104022846d06c20cc405486251bb2301c00b85cb005e0f9c6da802d004e0c1418382ed0aee1b0419a86a6805f01f4318846d0662025403a852500b1006601286310c5e11b4198805d02ae1cdc00c8dab016634cc0d58cb70346021403c809e80330174017800901820094198800901ca032c00c8c070c5e0154236836100d201d44478b131012274c0c98744804f1cdc44f8027006d006619880190e221c2c0898069191100be02e862f004a18c40ab8331002e17cc05a8071053d005e236836121da005c31780250c62055c39b80a90c4a376460385cb08da0d84198806700be01d426d852b0916149c1bd802f02f610643a08096802f00941988019024605a40548c070e82172c00b816680bb004c2368331019601c403a80bf0182008c05680c500ba1adc1b1814f1592294c628811302b2183c06840c1866209e4318862f0b96386c6ef80a90daa092426940bf80d201c4317846d066236ac05994cd101200b404a405d80ba024a05ac2790025016e429805a814b4394410909e806f00dc1b140878d32021a048c0070cf501fe03d87d3140d00de51c8d0e806300c4009804b06ae0da41b8836f00fe0bac17e803700de025413a82a680ff01bc03181d1051a032446387e526760292031c36308d22012018c04f00460cc4007877b055e1d2c018822100c61ef440a88a700de01fc2d8862701224784004839d06d2189c30f833f1a0602dc4028ccf279e1464286851b0d5e181414e82a3029d018e0118331001e1dec11087bd102a00c4031807f8662003c3bd9203066201fa031c0230662003c3bd80310b6202441ce813b00c502be804862720150176091805c815b01bc34a80d906c2172c009804b015200940b0807500e217ec089836281470d74153409f836606bc186408b82be3ed2044c36d0eda3e6c168859d1a1d01b600d8d0b06e501ae63182cd281e41f2032c6270035015e0de80a28037027c627801b00260d5c1f3806500ae31545638dcd07ce004c45d846b0fc901960098357009601b41fd87e5019a090c03281470ac5015e00d809f189e004c014c36501d9006e04580af00360bf417d84a91871006e05a809f189e015c100801301160dbc563837118aa02b460a80af17e200a4044806b0466006a014d2c1008600a2057c09f189e015c28d8c3880af02b402b806f14a102b6046808a80af053c5f8808b01222b1c09c833f0792027c6278013182a0dc462a84c71872015c620408b8116036c563408b97e204e404f8c4f07ce30541a180af029e0f2405a8a511872015c62084c70159015e0f580990116117462b8c49185e1f140b680bf00ad02d604f8e3c815f027c627846b013e313c1f387e5182a2fc40a58ac7068607c400c8c570ea6080402580af18aa30e428d812d0052300c04483d900d6200411987f1118e135c13d80d5257e4d842ea84ef189102be04f8c4f27fe30e2056c52518a9027e0098071187214fc0568e5681130f545888c0300320e8c62b407383d2027c057404f84b2004a021c01304ea03840d78043011a01cc86a804e80e702340708043024601cc00c8df7035a06bc19f8d45010a02246e180dd001a358c22f83dd26b602d43f381810181037602180e11bee048c23888cd08b60c0c19240db80e2004a048c36f0025011623680450d06012c20394cd1012004c006827d0122004a058c06f016100c62d4803080ef19dc03b40278c9a059200bc027002d035e2c18d6a81ab036c0da40d1813e065a065c03b0a59031e0238a5281874634357918e815f17940e04091890a01c404840ab8d82025624280918c161f9426484691d0902361b48012806302447dc8031206500d60378cce804301bc039808d006a314405c833f00963dec37c8c1718b20084309802280430cfc009804b0df231647bd8c17012a053c99480211061023601a806f01720e7c6288013067e012c1b48541182e1cbc3968763114631641b18b1309e613dc0578c4a806b02e401a82fd01920d8a01ac0b90096004c03785410ec6003c1ab8369011a48d49168233048e00d45f78ac5182602ac03582870fbe12344c28e8705d601cc2cc40358992004c05c804b00de15043b18369157200d4565408d8172012c009806f0a821d8c396836906ae0cfc04681d5046607641cd87e7015702ac2648bef0f9e304a046c0b9009601bc2a08763011a030c2648aca818701bc05c808d00260da42648ab9006b01cc01a40b980260da405bc06f1196004a058cde1158d02b600983710a49006e02587e50556006c2a5853d0a362012046c01306e20dbc1b4804b00361504397876f1d0a4a6c91a808d002630dc589822310e5029620e946e805701bc9744003800601d405685690e22006c0158187014902b638887010be6006c01585f50e0e) (q (ReplayFast.packedGroup 6 0x21c11380628083056483e402180e200ba00bc04f1706005c0218021075e3d4a00bc04117aa00841d78016808701045ea401780822f540278b83070a005c5ef404187aa0062010c021156616745e980211566010400b8bdf00362f94024814b029e01cc5eb4041956600540278b8300a60d7c0a7839f17be006c024816b0eb629745eb402180822f94010801517bd00860a980210082075c5f240418082010c5ef81ff009e2e0c89480168087053c5e980410036010c022807318f5010e1d28945128200040244041809e22245c14021869a2f8a00bc0170a7e013c5c1827d00e2008200bc02300362f8c26480db002d00f634d936900b500ee0258571003100e60e38074801b004c444800c800305ac3a78505000100ce09f80431ff500be011801b005e2b140168889002500be00b853f005a001c7fd40178a7e005c02e8005006600e42f28acb15860ae4559803d00761084589836327a200bc289868125f900f629f801700ee1d840a08d0e807314fc02e8047000a0ae40a78ab30a0617e4430882f088e103438e4033829e01742ad8861105e011c27a82b90eb605b40ca8033156600ec2068039088900ee29f871d000900e62f1855b10be212c27a8433191e0fe2019c05d008e156c43084f5105e1124223840d0a7e04fc00b829900061dea000c001021207b200ec00304f1000699b88610f4a07dc000810b0039005600a86ab0019005634285190eca014438986d1078a0264229400b80160a640098259001600cc00a803900a2000c861858907fa203c3bc90c10c4e08c2019c0db0012002c12c8fa504b2002c019800300a242ec860859f0076189c06b403b8116013421e8e5f217d00ce06d800b0006014401d90c28007000c180829b060e01c4019803d0a4a2c2c006403d80ce0042019c6a90006165c14d807107e20c1c02082f506160c04028804b00ce00640168065055615c40ea81cd03b600f4263800d020a1ccc342849902e2303c60e87c90d25000e028800f0d8201b42bc801304b201c41398033000600640168065052a030c073910a8007003c13986c100820f9c025888f0ae2000a036c013001e1b04139801b00ae01b41f38c511aba316413e814f27020ae442f8be30fe2028c31b827b075e4e84602406d801e1b04008406787ce09cc31b800280cb2a6c11580188077002412c8fa48007000c0364035800602da019c00300c9006e001801a805b000c058402b8006029a013c00301410086001808e8033000c03c4011800600d2006c00300cd001e00180b8800b00cc001c0130006003405f80b500e202ac00880038006001c00c4003805a02f430a8469010a000c034800504e64a6c2b888bf0916070a002c071005a00ec2348021005a11a4059803b07ba0014001861f011201bc54d80470016022c1508fe8800f00b401d846900410016003802704b2000c234827500d201c4002800d1a3e00ac1ee40078046117c013800300f640a400390090be216247ec825904ee09d47e18fd10b1e404a03dc45f000601ec2f8809080f701fc22091d500fe11040138259227e16fc03d82750482447a03fc003228601fc01382590006187c13a912b058e47e203fc07b004e0964001809d04ee09d487b912b063247e2016c04b01b600b40548094804f008c12c801908d204fc038802700fe40247d28fc2804f000c0118019027e024422f85f100e209cc013929b1ae602fc04a407f808e027c02e84c9098a015c1f980368057001c8fc9143240a15f48954011803204fa005c00b217246141348051230e189c5749185110a45f2005c0111afa01448c3918522fa167c898802b220a002c0c8402b84e6004a008c051230e45f47f380db0056004406d802b00a245f48c29105230e167c01181910bd602b443c83470eee0fb48c04011a26216fc03d910500220902000c505266e218444d87a510be1fc44358751078e454c583816b1ce21b2c5c0809b0dee18ec09a8081000202ec03f40bf800603fa058c0db016102f60018f4e816b000c0f940a980063dea044d3c900064ca2042c0031ac5008606d802080eb0224606405180ea005a012c0a91849005e05a80170d0a000c05e8051016a12a40198085000600942fd85cb04a6116c019408581a6033c04240bd816a0cc43608677002d02d600183310b4a019a059c0032379018e34c8062807b076c01e4081879602f404040ab80420252037c06f09210256037809480db01bc03640a980de031a053c06f0c09028603788c680a301bc028402f805e08ea04fc06f0231025e01787c2812700bc122408f80de29ba00fc02f003d021601784d880fb01bc32b407980de1f92033c06f1009018e0178ac080c301bc524405f80de293a02ec06f1435015e0378a52809301bc51e404580de297a01bc06f149500ce0378470805f01bc1b0402d8006504a013c003280d006600c802d004e036c234846d111e0254009804b00d215c2013c02d08d211b41b0800301b600ac04994070c1a117c0138045005e00cc5898e5906c500ce236836100061834a038469037e02840198d33116e0252017c02d005e00da022c12d037d00de23684a900c500be1d981b106262c4c42a89d30d79009e049800316260d8c1ee84bb025a4f442d380a6803311b41b080030c19005e2fe800388be11b41b08331004a0064486804500fa) (ReplayFast.packedGroup 4 0x5011a00041f380048003001400080030b3a015c101805f06d601840948349098600da001c001001e01ba000c0db00060014046800500020f8439783df03962c2c43a4001800a0eec000800706da08ba003c00507760004006822e8003001c002839f075e0ee40a7800f000200240088b130cba008400584c90ad50046002839f075e0ee40a7800f00320002007c00506da003601880048003006c4bb897b180a31440008ac8800b004c06d8017006a0054015800d005a0dc4008800f0662006c12c84c70046179413a8004802f002c0328525001a005c01c4005800a029200cc0050509005e1158016801b0a5400c400581b6009c0278013005e001413e888906d200cc018801b00a23e9405780250992027a002c005114e00740068362803b009c00284e3007e047c01d40058026002c03280270026007402a800b00a200fc2928c970d82396c684830905ee00f404b800501263e7c01482010bb2007a01ec01b005e014409f8131007a03d403e86190e120e6402385e501063ff2018c5250085009e020801304ea0da403480271a3e00c2021c76d00b1010606d80510016013c017806b0f6e1de47d28040800b00140218d0e8083087c33a80410d6e05643ec90748087)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33647 : (runProg 6 (evenMask 217) (s33647,get4 s33647 0) p33647).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H4_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z745 := (m.upC 14 1 [15, 30] (by decide))
  have Z746 := (m.upC 14 1 [15, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2519 := (m.upC 48 0 [52, 32] (by decide))
  have Z2520 := (m.upC 48 0 [52, 16] (by decide))
  have Z2522 := (m.upC 48 0 [56, 16] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2529 := (m.upC 48 1 [49, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
  have Z2533 := (m.upC 48 1 [50, 16] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2539 := (m.upC 48 1 [32, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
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
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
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
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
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
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4253 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4255 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4279 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4301 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4303 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4305 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4307 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4597 := (m.poolC true [37, 42] [16] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4617 := (m.poolC true [37, 61] [16] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4721 := (m.poolC true [55, 59] [16] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4731 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5894 := (m.poolC false [20] [30, 46] 0 1 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5922 := (m.poolC false [36] [30, 46] 0 1 (by decide))
  have Z5930 := (m.poolC false [40] [30, 46] 0 1 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6069 := (m.poolC false [5, 36] [30] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6187 := (m.poolC false [17, 27] [46] 0 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6245 := (m.poolC false [18, 27] [30] 0 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6247 := (m.poolC false [18, 27] [46] 0 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6319 := (m.poolC false [20, 36] [46] 0 0 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6419 := (m.poolC false [24, 36] [46] 0 0 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6443 := (m.poolC false [24, 53] [46] 0 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6451 := (m.poolC false [27, 29] [46] 0 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6481 := (m.poolC false [27, 51] [30] 0 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6497 := (m.poolC false [29, 34] [30] 0 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6521 := (m.poolC false [29, 51] [30] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6523 := (m.poolC false [29, 51] [46] 0 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6525 := (m.poolC false [29, 53] [30] 0 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6545 := (m.poolC false [33, 40] [30] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6669 := (m.poolC false [40, 57] [30] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [24, 27, 36] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [24, 27, 40] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h22 h24 h42 h44 h68 h86 h88 h90 h100 h102 h104 h108
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u15 := Z724
  have u79 := Z725
  have u26 := (R u90 Z1288 90)
  have u36 := (R u100 Z1818 100)
  have u99 := (R u104 (R u100 (R u68 Z1851 68) 100) 104)
  have u98 := (R u104 (R u100 (R u68 Z1857 68) 100) 104)
  have u116 := (R u104 (R u100 (R u68 Z1863 68) 100) 104)
  have u40 := (R u104 Z2030 104)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s33647 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3614,(R (R Z6992 u98 98) u99 99),(R u1 Z3 1)⟩,⟨(R u79 Z788 79),Z4704,(R Z7812 u116 116),(R u79 Z788 79)⟩,⟨Z1783,(R (R Z5359 u22 22) u86 86),Z1783,Z1783⟩,⟨(R (R Z2805 u86 86) u102 102),Z6168,(R (R Z2805 u86 86) u102 102),(R (R Z2805 u86 86) u102 102)⟩⟩,⟨⟨(R u1 Z211 1),Z3799,(R Z7136 u98 98),(R u1 Z211 1)⟩,⟨(R Z1046 u22 22),(R Z4887 u42 42),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2109,(R Z5491 u42 42),Z2109,Z2109⟩,⟨Z3008,Z6319,Z3008,Z3008⟩⟩,⟨⟨(R u65 Z450 65),Z4098,Z7331,(R u65 Z450 65)⟩,⟨(R u90 Z1329 90),(R Z5028 u102 102),(R u90 Z1329 90),(R u90 Z1329 90)⟩,⟨Z2362,(R Z5807 u102 102),Z2362,Z2362⟩,⟨Z3211,(R Z6521 u116 116),Z3211,Z3211⟩⟩,⟨⟨(R u79 Z660 79),(R (R Z4312 u22 22) u86 86),(R Z7646 u98 98),(R u79 Z660 79)⟩,⟨Z1452,Z5192,Z1452,Z1452⟩,⟨(R u49 Z2543 49),Z6040,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3325,(R Z6690 u116 116),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3649,Z7023,(R u65 Z25 65)⟩,⟨(R (R Z885 u22 22) u26 26),Z4740,(R (R Z885 u22 22) u26 26),(R (R Z885 u22 22) u26 26)⟩,⟨Z1911,(R (R (R Z5386 u22 22) u86 86) u102 102),Z1911,Z1911⟩,⟨Z2860,Z6202,Z2860,Z2860⟩⟩,⟨⟨(R Z268 u22 22),Z3854,Z7187,(R Z268 u22 22)⟩,⟨Z1168,Z4919,Z1168,Z1168⟩,⟨(R (R Z2183 u98 98) u108 108),(R Z5625 u42 42),(R (R Z2183 u98 98) u108 108),(R (R Z2183 u98 98) u108 108)⟩,⟨(R u127 Z3061 127),Z6408,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z496,Z4168,(R Z7360 u98 98),Z496⟩,⟨Z1366,Z5050,Z1366,Z1366⟩,⟨(R Z2395 u102 102),Z5828,(R Z2395 u102 102),(R Z2395 u102 102)⟩,⟨(R u63 Z3235 63),(R Z6545 u98 98),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z705,Z4448,(R Z7686 u116 116),Z705⟩,⟨Z1503,(R Z5213 u102 102),Z1503,Z1503⟩,⟨(R u49 Z2598 49),(R Z6068 u99 99),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3434,Z6884,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3704,(R Z7065 u116 116),(R u68 (R u65 Z64 65) 68)⟩,⟨Z940,(R (R Z4787 u22 22) u86 86),Z940,Z940⟩,⟨Z1943,(R (R Z5405 u22 22) u86 86),Z1943,Z1943⟩,⟨(R u49 Z2930 49),Z6232,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u15 Z315 15),Z3885,(R Z7235 u116 116),(R u15 Z315 15)⟩,⟨(R u24 Z1202 24),(R (R Z4946 u22 22) u86 86),(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨(R (R Z2240 u99 99) u108 108),(R Z5720 u102 102),(R (R Z2240 u99 99) u108 108),(R (R Z2240 u99 99) u108 108)⟩,⟨(R (R Z3121 u108 108) u116 116),Z6450,(R (R Z3121 u108 108) u116 116),(R (R Z3121 u108 108) u116 116)⟩⟩,⟨⟨(R u79 Z543 79),(R (R Z4253 u22 22) u86 86),(R Z7465 u116 116),(R u79 Z543 79)⟩,⟨Z1399,(R (R Z5084 u22 22) u86 86),Z1399,Z1399⟩,⟨(R Z2478 u40 40),(R Z5852 u42 42),(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨(R u127 Z3258 127),(R Z6578 u99 99),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u15 Z726 15),(R (R Z4593 u42 42) u102 102),Z7710,(R u15 Z726 15)⟩,⟨(R Z1550 u86 86),(R Z5292 u42 42),(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨(R u49 Z2712 49),Z6096,(R u49 Z2712 49),(R u49 Z2712 49)⟩,⟨Z3498,Z6913,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u100 (R u68 Z177 68) 100),Z3759,Z7110,(R u100 (R u68 Z177 68) 100)⟩,⟨(R u24 Z975 24),Z4810,(R u24 Z975 24),(R u24 Z975 24)⟩,⟨(R u104 (R u100 Z2063 100) 104),Z5439,(R u104 (R u100 Z2063 100) 104),(R u104 (R u100 Z2063 100) 104)⟩,⟨(R (R Z2988 u26 26) u42 42),(R Z6283 u116 116),(R (R Z2988 u26 26) u42 42),(R (R Z2988 u26 26) u42 42)⟩⟩,⟨⟨(R u104 (R u68 Z392 68) 104),Z4040,(R Z7259 u99 99),(R u104 (R u68 Z392 68) 104)⟩,⟨Z1280,Z4987,Z1280,Z1280⟩,⟨Z2327,Z5748,Z2327,Z2327⟩,⟨(R u127 Z3166 127),Z6486,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u68 Z602 68),(R (R (R Z4288 u22 22) u42 42) u86 86),(R (R Z7594 u98 98) u116 116),(R u68 Z602 68)⟩,⟨Z1427,(R Z5161 u102 102),Z1427,Z1427⟩,⟨(R u113 Z2527 113),Z5871,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3291 127),(R Z6619 u116 116),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u79 Z755 79),Z4648,(R Z7746 u98 98),(R u79 Z755 79)⟩,⟨(R Z1654 u88 88),(R (R Z5324 u22 22) u86 86),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨Z2761,Z6128,Z2761,Z2761⟩,⟨Z3557,(R Z6962 u99 99),Z3557,Z3557⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3619,(R (R Z6998 u98 98) u116 116),(R u1 Z7 1)⟩,⟨(R u79 Z793 79),Z4716,Z7817,(R u79 Z793 79)⟩,⟨(R Z1789 u36 36),(R (R (R Z5364 u22 22) u86 86) u102 102),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u63 Z2815 63),Z6176,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u65 Z226 65),Z3817,Z7168,(R u65 Z226 65)⟩,⟨Z1069,Z4892,Z1069,Z1069⟩,⟨Z2115,Z5497,Z2115,Z2115⟩,⟨Z3012,Z6334,Z3012,Z3012⟩⟩,⟨⟨Z460,Z4108,Z7335,Z460⟩,⟨(R u90 Z1333 90),Z5034,(R u90 Z1333 90),(R u90 Z1333 90)⟩,⟨(R Z2369 u42 42),(R Z5811 u102 102),(R Z2369 u42 42),(R Z2369 u42 42)⟩,⟨Z3218,Z6525,Z3218,Z3218⟩⟩,⟨⟨Z679,Z4340,(R Z7651 u98 98),Z679⟩,⟨Z1471,(R (R Z5197 u22 22) u86 86),Z1471,Z1471⟩,⟨(R u49 Z2547 49),Z6051,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3380,Z6696,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3665,(R Z7034 u116 116),(R u65 Z30 65)⟩,⟨(R (R Z889 u22 22) u26 26),Z4749,(R (R Z889 u22 22) u26 26),(R (R Z889 u22 22) u26 26)⟩,⟨(R Z1919 u102 102),(R (R (R Z5390 u22 22) u42 42) u86 86),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u24 Z2874 24),Z6212,(R u24 Z2874 24),(R u24 Z2874 24)⟩⟩,⟨⟨(R Z272 u22 22),Z3866,(R Z7217 u98 98),(R Z272 u22 22)⟩,⟨(R Z1179 u88 88),Z4926,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R (R Z2188 u98 98) u108 108),Z5645,(R (R Z2188 u98 98) u108 108),(R (R Z2188 u98 98) u108 108)⟩,⟨Z3071,(R Z6414 u99 99),Z3071,Z3071⟩⟩,⟨⟨(R u90 Z501 90),Z4184,Z7393,(R u90 Z501 90)⟩,⟨Z1371,Z5054,Z1371,Z1371⟩,⟨(R Z2399 u102 102),Z5837,(R Z2399 u102 102),(R Z2399 u102 102)⟩,⟨(R u63 Z3244 63),(R Z6555 u98 98),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨Z710,(R Z4480 u102 102),(R Z7691 u98 98),Z710⟩,⟨(R (R Z1522 u22 22) u26 26),Z5236,(R (R Z1522 u22 22) u26 26),(R (R Z1522 u22 22) u26 26)⟩,⟨(R (R Z2645 u99 99) u116 116),Z6072,(R (R Z2645 u99 99) u116 116),(R (R Z2645 u99 99) u116 116)⟩,⟨Z3458,Z6893,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3732,(R Z7072 u98 98),(R u1 Z100 1)⟩,⟨Z952,(R (R (R Z4792 u22 22) u42 42) u86 86),Z952,Z952⟩,⟨(R Z1950 u40 40),(R (R Z5409 u22 22) u86 86),(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R u113 Z2946 113),Z6244,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u79 Z334 79),Z3984,Z7240,(R u79 Z334 79)⟩,⟨Z1235,(R (R Z4950 u22 22) u86 86),Z1235,Z1235⟩,⟨(R u44 Z2261 44),Z5730,(R u44 Z2261 44),(R u44 Z2261 44)⟩,⟨(R u63 Z3127 63),(R Z6458 u99 99),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u79 Z551 79),(R (R Z4262 u22 22) u86 86),(R Z7569 u99 99),(R u79 Z551 79)⟩,⟨Z1403,Z5090,Z1403,Z1403⟩,⟨(R u49 Z2509 49),Z5856,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3263 127),(R Z6588 u99 99),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u79 Z742 79),(R Z4604 u102 102),Z7728,(R u79 Z742 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5298,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2731 113),Z6102,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3510,Z6920,Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R u100 (R u68 Z183 68) 100),Z3763,Z7117,(R u100 (R u68 Z183 68) 100)⟩,⟨(R u24 Z983 24),(R Z4850 u102 102),(R u24 Z983 24),(R u24 Z983 24)⟩,⟨(R u104 (R u100 Z2073 100) 104),(R Z5447 u42 42),(R u104 (R u100 Z2073 100) 104),(R u104 (R u100 Z2073 100) 104)⟩,⟨Z2992,Z6290,Z2992,Z2992⟩⟩,⟨⟨(R u1 Z414 1),Z4056,Z7266,(R u1 Z414 1)⟩,⟨(R u90 Z1317 90),(R Z5005 u42 42),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨Z2342,(R Z5790 u102 102),Z2342,Z2342⟩,⟨Z3184,Z6492,Z3184,Z3184⟩⟩,⟨⟨Z618,(R (R Z4296 u22 22) u86 86),(R Z7609 u116 116),Z618⟩,⟨(R u90 Z1431 90),Z5168,(R u90 Z1431 90),(R u90 Z1431 90)⟩,⟨(R u113 Z2531 113),Z5894,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u127 Z3295 127),Z6624,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u15 Z760 15),(R Z4664 u42 42),(R Z7758 u98 98),(R u15 Z760 15)⟩,⟨Z1659,(R (R (R Z5343 u22 22) u86 86) u102 102),Z1659,Z1659⟩,⟨(R Z2775 u22 22),(R Z6135 u99 99),(R Z2775 u22 22),(R Z2775 u22 22)⟩,⟨Z3572,(R Z6973 u99 99),Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3635,(R Z7005 u99 99),(R u1 Z12 1)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4724,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1874,(R (R Z5368 u22 22) u86 86),Z1874,Z1874⟩,⟨(R u127 Z2837 127),Z6187,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u65 Z237 65),Z3830,Z7175,(R u65 Z237 65)⟩,⟨(R Z1074 u86 86),Z4901,(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z2131,Z5504,Z2131,Z2131⟩,⟨(R u63 Z3036 63),Z6342,(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R (R Z482 u26 26) u42 42),Z4120,(R Z7343 u98 98),(R (R Z482 u26 26) u42 42)⟩,⟨(R u90 Z1337 90),(R Z5038 u42 42),(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨Z2378,(R Z5816 u102 102),Z2378,Z2378⟩,⟨Z3223,Z6530,Z3223,Z3223⟩⟩,⟨⟨Z690,Z4356,Z7663,Z690⟩,⟨Z1482,(R (R Z5202 u22 22) u86 86),Z1482,Z1482⟩,⟨(R u49 Z2551 49),Z6056,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3395,(R Z6703 u116 116),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3680,Z7041,(R u1 Z40 1)⟩,⟨(R Z913 u86 86),Z4773,(R Z913 u86 86),(R Z913 u86 86)⟩,⟨Z1929,(R (R Z5395 u22 22) u86 86),Z1929,Z1929⟩,⟨(R u104 Z2899 104),(R Z6222 u116 116),(R u104 Z2899 104),(R u104 Z2899 104)⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),Z3875,(R Z7224 u116 116),(R (R Z296 u86 86) u102 102)⟩,⟨(R u24 Z1188 24),Z4935,(R u24 Z1188 24),(R u24 Z1188 24)⟩,⟨(R u44 Z2193 44),Z5683,(R u44 Z2193 44),(R u44 Z2193 44)⟩,⟨Z3086,Z6428,Z3086,Z3086⟩⟩,⟨⟨Z507,Z4194,(R Z7424 u98 98),Z507⟩,⟨Z1382,Z5071,Z1382,Z1382⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z5841 u42 42),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3250 127),(R (R Z6560 u98 98) u116 116),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z716,Z4508,(R Z7696 u98 98),Z716⟩,⟨Z1530,(R Z5259 u102 102),Z1530,Z1530⟩,⟨Z2669,Z6086,Z2669,Z2669⟩,⟨Z3465,Z6901,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3738,Z7095,(R u68 (R u65 Z115 65) 68)⟩,⟨Z965,(R (R Z4796 u22 22) u86 86),Z965,Z965⟩,⟨(R Z1998 u40 40),(R (R Z5413 u22 22) u86 86),(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨(R u113 Z2955 113),Z6250,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u79 Z343 79),Z4000,Z7247,(R u79 Z343 79)⟩,⟨(R Z1259 u26 26),(R Z4957 u102 102),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2295,(R Z5736 u42 42),Z2295,Z2295⟩,⟨(R u127 Z3151 127),Z6470,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z562,(R (R Z4270 u22 22) u86 86),Z7577,Z562⟩,⟨Z1413,Z5136,Z1413,Z1413⟩,⟨(R u49 Z2515 49),Z5860,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u63 Z3267 63),(R Z6595 u99 99),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u79 Z746 79),(R Z4616 u102 102),(R (R Z7733 u98 98) u99 99),(R u79 Z746 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z5314 u22 22) u86 86),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2739 113),Z6108,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3522,(R Z6929 u116 116),Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u100 (R u68 Z187 68) 100),Z3769,Z7126,(R u100 (R u68 Z187 68) 100)⟩,⟨Z998,Z4856,Z998,Z998⟩,⟨(R u104 (R Z2080 u102 102) 104),Z5458,(R u104 (R Z2080 u102 102) 104),(R u104 (R Z2080 u102 102) 104)⟩,⟨(R u90 Z2998 90),Z6300,(R u90 Z2998 90),(R u90 Z2998 90)⟩⟩,⟨⟨Z429,Z4072,Z7281,Z429⟩,⟨(R u90 Z1321 90),Z5009,(R u90 Z1321 90),(R u90 Z1321 90)⟩,⟨Z2347,(R (R Z5797 u42 42) u102 102),Z2347,Z2347⟩,⟨Z3196,(R Z6497 u99 99),Z3196,Z3196⟩⟩,⟨⟨(R u79 Z645 79),(R (R Z4302 u22 22) u86 86),Z7635,(R u79 Z645 79)⟩,⟨(R u90 Z1435 90),Z5178,(R u90 Z1435 90),(R u90 Z1435 90)⟩,⟨(R u113 Z2535 113),(R Z5942 u116 116),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u127 Z3299 127),(R Z6663 u116 116),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R u15 Z764 15),Z4678,(R (R Z7767 u98 98) u116 116),(R u15 Z764 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5349 u22 22) u86 86),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R Z2779 u22 22),Z6147,(R Z2779 u22 22),(R Z2779 u22 22)⟩,⟨Z3589,Z6980,Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3642,Z7012,(R u65 Z21 65)⟩,⟨(R u113 (R u65 Z853 65) 113),Z4733,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1893,(R (R Z5372 u22 22) u86 86),Z1893,Z1893⟩,⟨(R u127 Z2850 127),(R Z6196 u98 98),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨Z247,Z3845,(R Z7179 u99 99),Z247⟩,⟨Z1141,(R Z4914 u42 42),Z1141,Z1141⟩,⟨Z2168,(R Z5601 u42 42),Z2168,Z2168⟩,⟨(R u127 Z3050 127),Z6348,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z486,Z4140,Z7351,Z486⟩,⟨Z1341,Z5044,Z1341,Z1341⟩,⟨Z2386,Z5823,Z2386,Z2386⟩,⟨Z3227,(R (R Z6536 u98 98) u99 99),Z3227,Z3227⟩⟩,⟨⟨Z695,Z4368,(R Z7682 u116 116),Z695⟩,⟨Z1496,(R (R Z5206 u22 22) u86 86),Z1496,Z1496⟩,⟨(R (R Z2593 u98 98) u116 116),(R Z6062 u98 98),(R (R Z2593 u98 98) u116 116),(R (R Z2593 u98 98) u116 116)⟩,⟨Z3412,(R Z6708 u116 116),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3688,(R Z7050 u116 116),(R u1 Z44 1)⟩,⟨Z934,Z4781,Z934,Z934⟩,⟨Z1933,(R (R (R Z5400 u22 22) u42 42) u86 86),Z1933,Z1933⟩,⟨(R u49 Z2920 49),Z6227,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z300,Z3881,(R Z7228 u98 98),Z300⟩,⟨(R u24 Z1192 24),(R (R Z4941 u22 22) u86 86),(R u24 Z1192 24),(R u24 Z1192 24)⟩,⟨Z2231,Z5701,Z2231,Z2231⟩,⟨Z3093,Z6442,Z3093,Z3093⟩⟩,⟨⟨(R u15 Z518 15),(R Z4228 u42 42),(R Z7434 u98 98),(R u15 Z518 15)⟩,⟨Z1390,(R (R Z5077 u22 22) u86 86),Z1390,Z1390⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z5847 u42 42),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3254 127),(R Z6566 u98 98),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z720,Z4544,(R Z7704 u99 99),Z720⟩,⟨(R u90 Z1538 90),(R Z5279 u102 102),(R u90 Z1538 90),(R u90 Z1538 90)⟩,⟨(R u49 Z2701 49),(R Z6091 u116 116),(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3491,(R Z6907 u98 98),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3745,Z7106,(R u65 Z128 65)⟩,⟨Z970,(R Z4804 u102 102),Z970,Z970⟩,⟨(R u104 Z2007 104),(R (R Z5417 u22 22) u86 86),(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨Z2965,Z6264,Z2965,Z2965⟩⟩,⟨⟨Z353,(R Z4024 u42 42),(R (R Z7254 u98 98) u116 116),Z353⟩,⟨(R u90 Z1265 90),Z4964,(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨Z2317,Z5740,Z2317,Z2317⟩,⟨(R u127 Z3162 127),(R Z6481 u116 116),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u44 Z581 44),(R (R (R Z4279 u22 22) u86 86) u102 102),Z7586,(R u44 Z581 44)⟩,⟨(R u90 Z1423 90),(R Z5157 u102 102),(R u90 Z1423 90),(R u90 Z1423 90)⟩,⟨(R u49 Z2522 49),Z5867,(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨(R u63 Z3271 63),Z6608,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u79 Z750 79),Z4628,(R (R Z7740 u98 98) u99 99),(R u79 Z750 79)⟩,⟨Z1629,(R (R (R Z5320 u22 22) u42 42) u86 86),Z1629,Z1629⟩,⟨Z2750,Z6122,Z2750,Z2750⟩,⟨Z3547,(R Z6943 u116 116),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3793,(R Z7131 u98 98),(R u1 Z199 1)⟩,⟨(R (R Z1018 u88 88) u116 116),Z4877,(R (R Z1018 u88 88) u116 116),(R (R Z1018 u88 88) u116 116)⟩,⟨(R Z2104 u42 42),Z5463,(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R u90 Z3004 90),(R Z6310 u98 98),(R u90 Z3004 90),(R u90 Z3004 90)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4086 u102 102),(R Z7291 u116 116),(R u65 Z441 65)⟩,⟨(R u90 Z1325 90),(R Z5023 u102 102),(R u90 Z1325 90),(R u90 Z1325 90)⟩,⟨Z2352,(R Z5802 u102 102),Z2352,Z2352⟩,⟨Z3201,Z6510,Z3201,Z3201⟩⟩,⟨⟨(R u79 Z656 79),(R (R Z4306 u22 22) u86 86),Z7641,(R u79 Z656 79)⟩,⟨Z1439,Z5185,Z1439,Z1439⟩,⟨(R u113 Z2539 113),Z6034,(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨Z3320,Z6669,Z3320,Z3320⟩⟩,⟨⟨(R u15 Z768 15),Z4688,(R (R Z7794 u99 99) u116 116),(R u15 Z768 15)⟩,⟨(R (R Z1734 u36 36) u42 42),(R (R (R Z5354 u22 22) u86 86) u102 102),(R (R Z1734 u36 36) u42 42),(R (R Z1734 u36 36) u42 42)⟩,⟨(R Z2801 u86 86),(R Z6159 u116 116),(R Z2801 u86 86),(R Z2801 u86 86)⟩,⟨Z3596,Z6986,Z3596,Z3596⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3615,(R Z6993 u98 98),(R u1 Z4 1)⟩,⟨(R u79 Z790 79),Z4708,Z7813,(R u79 Z790 79)⟩,⟨(R Z1786 u36 36),(R (R Z5360 u22 22) u86 86),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨Z2806,Z6170,Z2806,Z2806⟩⟩,⟨⟨(R u1 Z213 1),Z3800,(R Z7149 u116 116),(R u1 Z213 1)⟩,⟨(R Z1048 u22 22),Z4889,(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2110,(R Z5492 u42 42),Z2110,Z2110⟩,⟨(R u90 Z3009 90),Z6320,(R u90 Z3009 90),(R u90 Z3009 90)⟩⟩,⟨⟨(R u65 Z452 65),Z4100,Z7332,(R u65 Z452 65)⟩,⟨(R u90 Z1330 90),(R Z5029 u42 42),(R u90 Z1330 90),(R u90 Z1330 90)⟩,⟨Z2363,(R Z5808 u102 102),Z2363,Z2363⟩,⟨Z3212,(R Z6522 u116 116),Z3212,Z3212⟩⟩,⟨⟨Z669,Z4320,(R Z7648 u98 98),Z669⟩,⟨Z1464,(R (R Z5193 u22 22) u86 86),Z1464,Z1464⟩,⟨(R u49 Z2544 49),Z6042,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3327,(R Z6691 u116 116),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3651,Z7025,(R u65 Z27 65)⟩,⟨(R (R Z886 u22 22) u26 26),(R Z4742 u102 102),(R (R Z886 u22 22) u26 26),(R (R Z886 u22 22) u26 26)⟩,⟨Z1912,(R (R (R Z5387 u22 22) u86 86) u102 102),Z1912,Z1912⟩,⟨(R u24 Z2866 24),Z6203,(R u24 Z2866 24),(R u24 Z2866 24)⟩⟩,⟨⟨Z269,Z3859,Z7200,Z269⟩,⟨Z1174,Z4920,Z1174,Z1174⟩,⟨(R (R Z2184 u98 98) u108 108),(R Z5636 u42 42),(R (R Z2184 u98 98) u108 108),(R (R Z2184 u98 98) u108 108)⟩,⟨(R u127 Z3062 127),(R Z6410 u98 98),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u90 Z497 90),Z4172,(R Z7361 u98 98),(R u90 Z497 90)⟩,⟨Z1367,Z5051,Z1367,Z1367⟩,⟨(R Z2396 u102 102),Z5829,(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨(R u63 Z3237 63),(R Z6546 u98 98),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z706,Z4456,Z7687,Z706⟩,⟨Z1504,(R Z5215 u42 42),Z1504,Z1504⟩,⟨(R u49 Z2610 49),Z6069,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3451,Z6889,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3706,Z7066,(R u65 Z66 65)⟩,⟨Z948,(R (R Z4788 u22 22) u86 86),Z948,Z948⟩,⟨Z1944,(R (R Z5406 u22 22) u86 86),Z1944,Z1944⟩,⟨(R u49 Z2932 49),Z6234,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u15 Z318 15),Z3886,Z7236,(R u15 Z318 15)⟩,⟨(R u24 (R Z1203 u22 22) 24),(R (R Z4947 u22 22) u86 86),(R u24 (R Z1203 u22 22) 24),(R u24 (R Z1203 u22 22) 24)⟩,⟨(R u44 Z2248 44),(R Z5722 u102 102),(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨(R (R Z3122 u108 108) u116 116),Z6451,(R (R Z3122 u108 108) u116 116),(R (R Z3122 u108 108) u116 116)⟩⟩,⟨⟨(R u79 Z544 79),(R (R Z4254 u22 22) u86 86),(R Z7486 u116 116),(R u79 Z544 79)⟩,⟨Z1400,(R (R Z5085 u22 22) u86 86),Z1400,Z1400⟩,⟨(R u104 Z2494 104),Z5853,(R u104 Z2494 104),(R u104 Z2494 104)⟩,⟨(R u127 Z3259 127),(R Z6579 u99 99),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u15 Z731 15),(R (R Z4596 u42 42) u102 102),Z7711,(R u15 Z731 15)⟩,⟨Z1553,(R Z5294 u42 42),Z1553,Z1553⟩,⟨(R u49 Z2717 49),Z6098,(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3500,(R Z6914 u116 116),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u100 (R u68 Z180 68) 100),Z3760,Z7114,(R u100 (R u68 Z180 68) 100)⟩,⟨(R u24 Z977 24),Z4811,(R u24 Z977 24),(R u24 Z977 24)⟩,⟨(R u104 Z2064 104),Z5441,(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨(R (R Z2989 u26 26) u42 42),(R Z6284 u116 116),(R (R Z2989 u26 26) u42 42),(R (R Z2989 u26 26) u42 42)⟩⟩,⟨⟨(R u104 Z394 104),Z4044,(R (R Z7262 u99 99) u116 116),(R u104 Z394 104)⟩,⟨Z1287,Z4989,Z1287,Z1287⟩,⟨Z2328,Z5750,Z2328,Z2328⟩,⟨Z3175,Z6488,Z3175,Z3175⟩⟩,⟨⟨(R u68 Z605 68),(R (R Z4290 u22 22) u86 86),(R Z7596 u98 98),(R u68 Z605 68)⟩,⟨Z1428,(R Z5163 u102 102),Z1428,Z1428⟩,⟨(R u113 Z2528 113),Z5872,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u127 Z3292 127),(R Z6620 u116 116),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u79 Z757 79),(R Z4652 u42 42),(R Z7747 u98 98),(R u79 Z757 79)⟩,⟨Z1655,(R (R Z5325 u22 22) u86 86),Z1655,Z1655⟩,⟨Z2765,(R Z6130 u98 98),Z2765,Z2765⟩,⟨Z3559,Z6970,Z3559,Z3559⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3620,(R Z6999 u98 98),(R u1 Z8 1)⟩,⟨(R u79 Z794 79),Z4720,(R Z7849 u116 116),(R u79 Z794 79)⟩,⟨Z1791,(R (R Z5365 u22 22) u86 86),Z1791,Z1791⟩,⟨(R u63 Z2824 63),Z6182,(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨(R u65 Z227 65),Z3823,(R Z7170 u116 116),(R u65 Z227 65)⟩,⟨(R Z1070 u86 86),Z4894,(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2116,Z5499,Z2116,Z2116⟩,⟨Z3018,Z6336,Z3018,Z3018⟩⟩,⟨⟨Z470,Z4112,(R Z7340 u116 116),Z470⟩,⟨(R u90 Z1334 90),Z5035,(R u90 Z1334 90),(R u90 Z1334 90)⟩,⟨(R Z2370 u42 42),(R Z5812 u102 102),(R Z2370 u42 42),(R Z2370 u42 42)⟩,⟨Z3220,Z6526,Z3220,Z3220⟩⟩,⟨⟨Z683,(R Z4344 u42 42),(R Z7656 u99 99),Z683⟩,⟨Z1478,(R (R (R Z5199 u22 22) u86 86) u102 102),Z1478,Z1478⟩,⟨(R u49 Z2548 49),Z6052,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3392,Z6699,Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3666,Z7036,(R u65 Z31 65)⟩,⟨(R u90 Z904 90),(R (R Z4752 u22 22) u86 86),(R u90 Z904 90),(R u90 Z904 90)⟩,⟨(R Z1920 u102 102),(R (R Z5392 u22 22) u86 86),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u24 Z2877 24),Z6218,(R u24 Z2877 24),(R u24 Z2877 24)⟩⟩,⟨⟨(R Z273 u22 22),Z3868,(R Z7218 u99 99),(R Z273 u22 22)⟩,⟨(R Z1180 u88 88),(R Z4930 u42 42),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2189,(R Z5656 u42 42),Z2189,Z2189⟩,⟨Z3073,(R Z6416 u99 99),Z3073,Z3073⟩⟩,⟨⟨(R u90 Z502 90),Z4188,(R Z7395 u116 116),(R u90 Z502 90)⟩,⟨Z1375,Z5056,Z1375,Z1375⟩,⟨(R Z2400 u102 102),(R Z5838 u42 42),(R Z2400 u102 102),(R Z2400 u102 102)⟩,⟨(R u63 Z3247 63),(R Z6556 u98 98),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z712,(R Z4488 u42 42),(R Z7693 u98 98),Z712⟩,⟨(R (R Z1525 u22 22) u26 26),Z5243,(R (R Z1525 u22 22) u26 26),(R (R Z1525 u22 22) u26 26)⟩,⟨Z2652,Z6078,Z2652,Z2652⟩,⟨Z3460,Z6897,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3733,Z7074,(R u1 Z101 1)⟩,⟨Z960,(R (R Z4793 u22 22) u86 86),Z960,Z960⟩,⟨Z1977,(R (R Z5410 u22 22) u86 86),Z1977,Z1977⟩,⟨(R u113 Z2947 113),Z6245,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u79 Z335 79),(R (R Z3986 u22 22) u86 86),Z7244,(R u79 Z335 79)⟩,⟨Z1247,(R (R Z4951 u22 22) u86 86),Z1247,Z1247⟩,⟨(R u44 (R (R Z2263 u36 36) u42 42) 44),(R Z5732 u42 42),(R u44 (R (R Z2263 u36 36) u42 42) 44),(R u44 (R (R Z2263 u36 36) u42 42) 44)⟩,⟨(R u63 Z3128 63),(R Z6459 u99 99),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u79 Z555 79),(R (R Z4264 u22 22) u86 86),Z7570,(R u79 Z555 79)⟩,⟨Z1404,Z5091,Z1404,Z1404⟩,⟨(R u49 Z2510 49),Z5857,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3264,(R (R Z6591 u99 99) u116 116),Z3264,Z3264⟩⟩,⟨⟨(R u79 Z743 79),(R Z4606 u102 102),(R Z7730 u116 116),(R u79 Z743 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5299,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2732 113),Z6103,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3517,Z6921,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u68 Z184 68),Z3764,(R Z7119 u99 99),(R u68 Z184 68)⟩,⟨Z985,(R Z4852 u42 42),Z985,Z985⟩,⟨(R u104 (R u100 Z2074 100) 104),Z5453,(R u104 (R u100 Z2074 100) 104),(R u104 (R u100 Z2074 100) 104)⟩,⟨Z2994,Z6291,Z2994,Z2994⟩⟩,⟨⟨(R u1 Z415 1),(R (R Z4058 u22 22) u86 86),(R Z7269 u116 116),(R u1 Z415 1)⟩,⟨(R u90 Z1318 90),Z5006,(R u90 Z1318 90),(R u90 Z1318 90)⟩,⟨Z2343,(R Z5791 u102 102),Z2343,Z2343⟩,⟨Z3188,(R Z6494 u98 98),Z3188,Z3188⟩⟩,⟨⟨(R u15 Z621 15),(R (R Z4298 u22 22) u86 86),Z7611,(R u15 Z621 15)⟩,⟨(R u90 Z1432 90),Z5170,(R u90 Z1432 90),(R u90 Z1432 90)⟩,⟨(R u113 Z2532 113),(R Z5915 u98 98),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u127 Z3296 127),Z6627,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R u15 Z761 15),(R Z4668 u42 42),(R (R Z7763 u98 98) u116 116),(R u15 Z761 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R (R Z5345 u22 22) u42 42) u86 86),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R Z2776 u22 22),(R Z6136 u99 99),(R Z2776 u22 22),(R Z2776 u22 22)⟩,⟨Z3575,Z6974,Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3637,(R (R Z7006 u99 99) u116 116),(R u1 Z18 1)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4728,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1879,(R (R Z5369 u22 22) u86 86),Z1879,Z1879⟩,⟨(R u127 Z2840 127),Z6190,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u65 Z238 65),Z3831,Z7176,(R u65 Z238 65)⟩,⟨Z1075,(R (R Z4905 u22 22) u86 86),Z1075,Z1075⟩,⟨Z2133,Z5506,Z2133,Z2133⟩,⟨(R u63 Z3037 63),Z6344,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R (R Z483 u26 26) u42 42),Z4124,Z7345,(R (R Z483 u26 26) u42 42)⟩,⟨(R u90 Z1338 90),(R Z5040 u42 42),(R u90 Z1338 90),(R u90 Z1338 90)⟩,⟨Z2380,(R Z5817 u42 42),Z2380,Z2380⟩,⟨Z3224,Z6532,Z3224,Z3224⟩⟩,⟨⟨Z691,Z4360,(R Z7664 u116 116),Z691⟩,⟨Z1491,(R (R Z5203 u22 22) u86 86),Z1491,Z1491⟩,⟨(R u113 Z2572 113),Z6058,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3397,(R Z6704 u116 116),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3682,(R Z7043 u98 98),(R u1 Z41 1)⟩,⟨Z917,(R Z4775 u102 102),Z917,Z917⟩,⟨Z1930,(R (R Z5396 u22 22) u86 86),Z1930,Z1930⟩,⟨(R (R Z2907 u88 88) u116 116),(R Z6223 u116 116),(R (R Z2907 u88 88) u116 116),(R (R Z2907 u88 88) u116 116)⟩⟩,⟨⟨(R (R Z297 u86 86) u102 102),Z3878,Z7225,(R (R Z297 u86 86) u102 102)⟩,⟨(R u24 Z1189 24),(R (R Z4937 u22 22) u86 86),(R u24 Z1189 24),(R u24 Z1189 24)⟩,⟨(R u44 Z2197 44),(R Z5692 u42 42),(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨(R u44 Z3087 44),Z6436,(R u44 Z3087 44),(R u44 Z3087 44)⟩⟩,⟨⟨Z512,Z4204,Z7426,Z512⟩,⟨Z1383,(R (R Z5073 u22 22) u86 86),Z1383,Z1383⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z5842 u42 42),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3251 127),(R Z6562 u98 98),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z717,(R Z4526 u42 42),(R Z7697 u99 99),Z717⟩,⟨(R u90 Z1532 90),(R Z5261 u42 42),(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨(R Z2670 u36 36),Z6087,(R Z2670 u36 36),(R Z2670 u36 36)⟩,⟨Z3467,Z6904,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3739,(R Z7097 u98 98),(R u68 (R u65 Z116 65) 68)⟩,⟨Z966,(R (R Z4797 u22 22) u86 86),Z966,Z966⟩,⟨(R Z2001 u40 40),(R (R Z5414 u22 22) u86 86),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u113 Z2956 113),(R Z6254 u98 98),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u79 Z344 79),Z4008,(R (R Z7248 u98 98) u99 99),(R u79 Z344 79)⟩,⟨(R Z1260 u26 26),Z4960,(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2300,(R Z5737 u42 42),Z2300,Z2300⟩,⟨(R u127 Z3152 127),Z6472,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z565,(R (R Z4272 u22 22) u86 86),(R Z7578 u98 98),Z565⟩,⟨Z1414,Z5137,Z1414,Z1414⟩,⟨(R u49 Z2518 49),Z5863,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u63 Z3268 63),(R Z6596 u99 99),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u79 Z747 79),(R Z4617 u102 102),(R (R Z7735 u98 98) u99 99),(R u79 Z747 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z5315 u22 22) u86 86),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2743 113),Z6110,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3524,Z6930,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u68 Z188 68),Z3771,Z7127,(R u68 Z188 68)⟩,⟨(R u68 Z999 68),Z4857,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z2083,Z5460,Z2083,Z2083⟩,⟨(R u90 Z3001 90),Z6302,(R u90 Z3001 90),(R u90 Z3001 90)⟩⟩,⟨⟨(R u65 Z434 65),Z4076,Z7282,(R u65 Z434 65)⟩,⟨(R u90 Z1322 90),Z5010,(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨Z2348,(R (R Z5798 u42 42) u102 102),Z2348,Z2348⟩,⟨Z3197,(R Z6500 u99 99),Z3197,Z3197⟩⟩,⟨⟨(R u79 Z646 79),(R (R Z4303 u22 22) u86 86),Z7637,(R u79 Z646 79)⟩,⟨(R u90 Z1436 90),Z5179,(R u90 Z1436 90),(R u90 Z1436 90)⟩,⟨(R u113 Z2536 113),Z6030,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u127 Z3300 127),(R Z6664 u116 116),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨(R u15 Z765 15),Z4680,(R Z7768 u98 98),(R u15 Z765 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5350 u22 22) u86 86),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2781,Z6148,Z2781,Z2781⟩,⟨Z3591,Z6981,Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3644,(R Z7013 u116 116),(R u65 Z22 65)⟩,⟨(R u113 (R u65 Z856 65) 113),(R (R Z4735 u22 22) u86 86),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1894,(R (R (R (R Z5383 u22 22) u42 42) u86 86) u102 102),Z1894,Z1894⟩,⟨(R u127 Z2852 127),(R Z6198 u99 99),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨Z249,Z3847,Z7180,Z249⟩,⟨Z1142,Z4915,Z1142,Z1142⟩,⟨Z2169,Z5606,Z2169,Z2169⟩,⟨(R u127 Z3051 127),Z6402,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u90 Z488 90),(R Z4156 u102 102),(R (R Z7353 u98 98) u99 99),(R u90 Z488 90)⟩,⟨Z1343,Z5046,Z1343,Z1343⟩,⟨Z2387,Z5824,Z2387,Z2387⟩,⟨Z3228,(R Z6538 u98 98),Z3228,Z3228⟩⟩,⟨⟨Z697,Z4428,Z7683,Z697⟩,⟨Z1497,(R (R Z5207 u22 22) u86 86),Z1497,Z1497⟩,⟨Z2594,(R Z6063 u98 98),Z2594,Z2594⟩,⟨Z3417,Z6710,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3697,Z7051,(R u1 Z45 1)⟩,⟨Z935,Z4782,Z935,Z935⟩,⟨Z1934,(R (R (R Z5401 u22 22) u42 42) u86 86),Z1934,Z1934⟩,⟨(R u49 Z2921 49),Z6228,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u15 Z305 15),Z3882,(R Z7229 u99 99),(R u15 Z305 15)⟩,⟨(R u24 Z1199 24),(R (R (R Z4943 u22 22) u86 86) u102 102),(R u24 Z1199 24),(R u24 Z1199 24)⟩,⟨(R (R Z2236 u99 99) u108 108),Z5704,(R (R Z2236 u99 99) u108 108),(R (R Z2236 u99 99) u108 108)⟩,⟨(R (R Z3118 u108 108) u116 116),Z6443,(R (R Z3118 u108 108) u116 116),(R (R Z3118 u108 108) u116 116)⟩⟩,⟨⟨(R u15 Z519 15),Z4232,(R Z7441 u116 116),(R u15 Z519 15)⟩,⟨Z1392,(R (R (R Z5079 u22 22) u86 86) u102 102),Z1392,Z1392⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z5848 u42 42),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3255 127),(R Z6567 u98 98),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z721,Z4546,Z7706,Z721⟩,⟨(R u90 Z1539 90),(R Z5282 u102 102),(R u90 Z1539 90),(R u90 Z1539 90)⟩,⟨(R u49 Z2705 49),(R Z6092 u116 116),(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3493,(R Z6908 u99 99),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u100 (R u68 Z174 68) 100),Z3746,Z7107,(R u100 (R u68 Z174 68) 100)⟩,⟨(R u24 Z971 24),(R Z4806 u42 42),(R u24 Z971 24),(R u24 Z971 24)⟩,⟨(R Z2029 u99 99),Z5432,(R Z2029 u99 99),(R Z2029 u99 99)⟩,⟨Z2966,Z6272,Z2966,Z2966⟩⟩,⟨⟨(R u24 Z356 24),Z4028,(R Z7255 u98 98),(R u24 Z356 24)⟩,⟨(R u90 Z1267 90),Z4980,(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨Z2318,Z5741,Z2318,Z2318⟩,⟨(R u127 Z3163 127),(R Z6482 u116 116),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R Z586 u4 4),(R (R (R Z4280 u22 22) u86 86) u102 102),(R (R Z7588 u98 98) u99 99),(R Z586 u4 4)⟩,⟨(R u90 Z1424 90),(R (R Z5158 u42 42) u102 102),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R u49 Z2524 49),Z5868,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u63 Z3272 63),Z6615,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u79 Z751 79),Z4636,(R Z7742 u98 98),(R u79 Z751 79)⟩,⟨Z1644,(R (R Z5321 u22 22) u86 86),Z1644,Z1644⟩,⟨Z2753,Z6123,Z2753,Z2753⟩,⟨Z3551,Z6959,Z3551,Z3551⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3794,(R Z7133 u98 98),(R u1 Z200 1)⟩,⟨Z1023,Z4879,Z1023,Z1023⟩,⟨(R Z2105 u42 42),(R Z5477 u102 102),(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨Z3005,(R Z6311 u98 98),Z3005,Z3005⟩⟩,⟨⟨(R u65 Z446 65),(R Z4088 u102 102),Z7320,(R u65 Z446 65)⟩,⟨(R u90 Z1326 90),(R Z5024 u102 102),(R u90 Z1326 90),(R u90 Z1326 90)⟩,⟨Z2356,(R Z5803 u102 102),Z2356,Z2356⟩,⟨Z3202,Z6512,Z3202,Z3202⟩⟩,⟨⟨(R u79 Z657 79),(R (R Z4307 u22 22) u86 86),Z7642,(R u79 Z657 79)⟩,⟨Z1440,Z5186,Z1440,Z1440⟩,⟨(R u113 Z2540 113),Z6035,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3321,Z6670,Z3321,Z3321⟩⟩,⟨⟨(R u79 Z785 79),Z4692,(R Z7796 u99 99),(R u79 Z785 79)⟩,⟨(R Z1735 u36 36),(R (R Z5355 u22 22) u86 86),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R (R Z2802 u86 86) u102 102),(R Z6160 u116 116),(R (R Z2802 u86 86) u102 102),(R (R Z2802 u86 86) u102 102)⟩,⟨Z3598,(R Z6989 u116 116),Z3598,Z3598⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3616,(R Z6995 u98 98),(R u1 Z5 1)⟩,⟨(R u79 Z791 79),Z4712,(R Z7815 u116 116),(R u79 Z791 79)⟩,⟨(R Z1787 u36 36),(R (R Z5361 u22 22) u86 86),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u63 Z2811 63),Z6172,(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R u65 Z221 65),Z3810,Z7150,(R u65 Z221 65)⟩,⟨Z1063,Z4890,Z1063,Z1063⟩,⟨Z2112,Z5495,Z2112,Z2112⟩,⟨(R u90 Z3010 90),Z6326,(R u90 Z3010 90),(R u90 Z3010 90)⟩⟩,⟨⟨Z455,Z4104,(R Z7333 u98 98),Z455⟩,⟨(R u90 Z1331 90),Z5030,(R u90 Z1331 90),(R u90 Z1331 90)⟩,⟨Z2364,(R Z5809 u102 102),Z2364,Z2364⟩,⟨Z3214,(R Z6523 u116 116),Z3214,Z3214⟩⟩,⟨⟨Z671,Z4328,(R (R Z7649 u98 98) u116 116),Z671⟩,⟨Z1465,(R (R Z5195 u22 22) u86 86),Z1465,Z1465⟩,⟨(R u49 Z2545 49),Z6043,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3375,(R Z6692 u116 116),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3661,(R Z7031 u116 116),(R u65 Z28 65)⟩,⟨(R Z887 u22 22),Z4745,(R Z887 u22 22),(R Z887 u22 22)⟩,⟨Z1917,(R (R (R Z5388 u22 22) u86 86) u102 102),Z1917,Z1917⟩,⟨Z2870,Z6204,Z2870,Z2870⟩⟩,⟨⟨(R Z270 u22 22),Z3860,Z7201,(R Z270 u22 22)⟩,⟨(R Z1176 u88 88),(R (R Z4921 u22 22) u86 86),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R (R Z2186 u98 98) u108 108),(R Z5637 u42 42),(R (R Z2186 u98 98) u108 108),(R (R Z2186 u98 98) u108 108)⟩,⟨(R u127 Z3063 127),(R Z6411 u98 98),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z498,Z4176,(R Z7374 u116 116),Z498⟩,⟨Z1369,Z5052,Z1369,Z1369⟩,⟨Z2397,Z5831,Z2397,Z2397⟩,⟨(R u63 Z3238 63),(R Z6548 u98 98),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z707,Z4460,(R (R Z7688 u98 98) u99 99),Z707⟩,⟨Z1510,Z5219,Z1510,Z1510⟩,⟨(R u113 Z2633 113),Z6070,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3452,Z6890,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3725,Z7067,(R u65 Z67 65)⟩,⟨Z949,(R (R (R Z4790 u22 22) u86 86) u102 102),Z949,Z949⟩,⟨(R Z1946 u40 40),(R (R Z5407 u22 22) u86 86),(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨(R u113 Z2940 113),Z6236,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u15 Z320 15),Z3976,Z7237,(R u15 Z320 15)⟩,⟨(R u24 (R Z1204 u22 22) 24),(R (R Z4948 u22 22) u86 86),(R u24 (R Z1204 u22 22) 24),(R u24 (R Z1204 u22 22) 24)⟩,⟨(R u44 Z2249 44),(R Z5725 u42 42),(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨(R (R Z3123 u108 108) u116 116),(R Z6454 u98 98),(R (R Z3123 u108 108) u116 116),(R (R Z3123 u108 108) u116 116)⟩⟩,⟨⟨(R u79 Z545 79),(R (R Z4255 u22 22) u86 86),Z7567,(R u79 Z545 79)⟩,⟨Z1401,(R (R Z5086 u22 22) u86 86),Z1401,Z1401⟩,⟨(R u104 Z2495 104),Z5854,(R u104 Z2495 104),(R u104 Z2495 104)⟩,⟨(R u127 Z3260 127),(R Z6580 u99 99),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u15 Z732 15),(R Z4597 u102 102),Z7719,(R u15 Z732 15)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5295 u42 42),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2719 49),Z6099,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3501,Z6915,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u68 Z181 68),Z3761,(R Z7115 u116 116),(R u68 Z181 68)⟩,⟨Z979,(R Z4831 u42 42),Z979,Z979⟩,⟨(R u104 Z2065 104),Z5442,(R u104 Z2065 104),(R u104 Z2065 104)⟩,⟨(R (R Z2990 u26 26) u42 42),Z6286,(R (R Z2990 u26 26) u42 42),(R (R Z2990 u26 26) u42 42)⟩⟩,⟨⟨(R u104 (R u68 Z397 68) 104),Z4048,(R Z7263 u99 99),(R u104 (R u68 Z397 68) 104)⟩,⟨(R u90 Z1315 90),Z4990,(R u90 Z1315 90),(R u90 Z1315 90)⟩,⟨Z2338,Z5752,Z2338,Z2338⟩,⟨Z3177,Z6490,Z3177,Z3177⟩⟩,⟨⟨(R u68 Z608 68),(R (R Z4292 u22 22) u86 86),(R Z7597 u99 99),(R u68 Z608 68)⟩,⟨Z1429,(R Z5164 u102 102),Z1429,Z1429⟩,⟨(R u113 Z2529 113),Z5882,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u127 Z3293 127),Z6622,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨Z758,(R Z4656 u42 42),(R (R Z7756 u98 98) u116 116),Z758⟩,⟨(R Z1656 u88 88),(R (R Z5326 u22 22) u86 86),(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨Z2767,(R Z6131 u98 98),Z2767,Z2767⟩,⟨Z3560,Z6971,Z3560,Z3560⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3632,(R Z7000 u98 98),(R u1 Z9 1)⟩,⟨Z810,Z4721,(R Z7852 u116 116),Z810⟩,⟨Z1871,(R (R (R Z5366 u22 22) u42 42) u86 86),Z1871,Z1871⟩,⟨(R u63 Z2826 63),Z6184,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u65 Z232 65),Z3827,(R Z7171 u116 116),(R u65 Z232 65)⟩,⟨(R Z1071 u86 86),Z4898,(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z2121,Z5502,Z2121,Z2121⟩,⟨(R u63 Z3024 63),(R Z6338 u116 116),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R Z480 u26 26),Z4114,Z7341,(R Z480 u26 26)⟩,⟨(R u90 Z1335 90),(R Z5036 u42 42),(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨Z2375,(R Z5813 u102 102),Z2375,Z2375⟩,⟨Z3221,Z6527,Z3221,Z3221⟩⟩,⟨⟨Z688,Z4348,(R (R Z7657 u99 99) u116 116),Z688⟩,⟨Z1480,(R (R Z5200 u22 22) u86 86),Z1480,Z1480⟩,⟨(R u49 Z2549 49),Z6054,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3393,Z6700,Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3670,Z7037,(R u65 Z32 65)⟩,⟨(R u90 Z905 90),(R (R Z4768 u22 22) u86 86),(R u90 Z905 90),(R u90 Z905 90)⟩,⟨(R Z1922 u102 102),(R (R Z5393 u22 22) u86 86),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R Z2880 u40 40),Z6219,(R Z2880 u40 40),(R Z2880 u40 40)⟩⟩,⟨⟨(R Z294 u86 86),Z3873,Z7219,(R Z294 u86 86)⟩,⟨Z1181,Z4931,Z1181,Z1181⟩,⟨(R u44 Z2191 44),Z5660,(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨(R u44 Z3079 44),Z6419,(R u44 Z3079 44),(R u44 Z3079 44)⟩⟩,⟨⟨(R u90 Z504 90),(R (R Z4190 u22 22) u86 86),(R Z7396 u116 116),(R u90 Z504 90)⟩,⟨Z1376,(R (R Z5057 u22 22) u86 86),Z1376,Z1376⟩,⟨Z2401,(R Z5839 u42 42),Z2401,Z2401⟩,⟨(R u127 Z3248 127),(R (R Z6558 u98 98) u116 116),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z714,Z4492,(R (R Z7694 u98 98) u116 116),Z714⟩,⟨(R (R Z1526 u22 22) u26 26),Z5245,(R (R Z1526 u22 22) u26 26),(R (R Z1526 u22 22) u26 26)⟩,⟨Z2665,Z6079,Z2665,Z2665⟩,⟨Z3462,Z6899,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3735,Z7078,(R u1 Z103 1)⟩,⟨Z961,(R (R Z4794 u22 22) u86 86),Z961,Z961⟩,⟨Z1989,(R (R Z5411 u22 22) u86 86),Z1989,Z1989⟩,⟨(R u113 Z2952 113),Z6246,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u79 Z340 79),(R (R Z3988 u22 22) u86 86),(R Z7245 u116 116),(R u79 Z340 79)⟩,⟨Z1248,Z4953,Z1248,Z1248⟩,⟨(R u44 (R (R Z2264 u36 36) u42 42) 44),(R Z5734 u42 42),(R u44 (R (R Z2264 u36 36) u42 42) 44),(R u44 (R (R Z2264 u36 36) u42 42) 44)⟩,⟨(R u63 Z3136 63),(R Z6460 u99 99),(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R u79 Z556 79),(R (R Z4266 u22 22) u86 86),Z7572,(R u79 Z556 79)⟩,⟨Z1411,(R Z5120 u42 42),Z1411,Z1411⟩,⟨(R u49 Z2511 49),Z5858,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u63 Z3265 63),(R (R Z6592 u99 99) u116 116),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u79 Z744 79),(R Z4608 u102 102),(R Z7731 u116 116),(R u79 Z744 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5301,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2733 113),Z6104,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3519,(R Z6922 u98 98),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u100 (R u68 Z185 68) 100),Z3765,Z7122,(R u100 (R u68 Z185 68) 100)⟩,⟨(R u24 Z988 24),Z4853,(R u24 Z988 24),(R u24 Z988 24)⟩,⟨(R u104 (R u100 Z2075 100) 104),(R Z5455 u102 102),(R u104 (R u100 Z2075 100) 104),(R u104 (R u100 Z2075 100) 104)⟩,⟨(R u90 Z2995 90),Z6292,(R u90 Z2995 90),(R u90 Z2995 90)⟩⟩,⟨⟨(R u1 Z424 1),(R (R Z4060 u22 22) u86 86),Z7270,(R u1 Z424 1)⟩,⟨(R u90 Z1319 90),Z5007,(R u90 Z1319 90),(R u90 Z1319 90)⟩,⟨Z2344,(R Z5792 u102 102),Z2344,Z2344⟩,⟨Z3194,(R Z6495 u98 98),Z3194,Z3194⟩⟩,⟨⟨(R u15 Z622 15),(R (R Z4300 u22 22) u86 86),(R Z7630 u116 116),(R u15 Z622 15)⟩,⟨(R u90 Z1433 90),(R Z5174 u42 42),(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨(R u113 Z2533 113),Z5922,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u127 Z3297 127),Z6628,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R u15 Z762 15),(R Z4672 u42 42),(R Z7764 u98 98),(R u15 Z762 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5346 u22 22) u86 86),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R Z2777 u22 22),Z6139,(R Z2777 u22 22),(R Z2777 u22 22)⟩,⟨Z3578,Z6978,Z3578,Z3578⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3639,(R Z7007 u99 99),(R u65 Z19 65)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4731,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1885,(R (R Z5370 u22 22) u86 86),Z1885,Z1885⟩,⟨(R u127 Z2841 127),(R Z6194 u98 98),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u65 Z239 65),Z3842,Z7177,(R u65 Z239 65)⟩,⟨Z1129,Z4909,Z1129,Z1129⟩,⟨Z2134,(R Z5591 u42 42),Z2134,Z2134⟩,⟨(R u127 Z3045 127),Z6346,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R (R Z484 u26 26) u42 42),(R (R Z4126 u22 22) u86 86),Z7349,(R (R Z484 u26 26) u42 42)⟩,⟨(R u90 Z1339 90),(R Z5041 u42 42),(R u90 Z1339 90),(R u90 Z1339 90)⟩,⟨Z2381,(R Z5819 u42 42),Z2381,Z2381⟩,⟨Z3225,(R (R Z6534 u98 98) u99 99),Z3225,Z3225⟩⟩,⟨⟨Z693,Z4362,Z7665,Z693⟩,⟨Z1494,(R (R Z5204 u22 22) u86 86),Z1494,Z1494⟩,⟨(R u113 Z2574 113),Z6059,(R u113 Z2574 113),(R u113 Z2574 113)⟩,⟨Z3399,(R Z6706 u116 116),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3684,(R Z7044 u99 99),(R u1 Z42 1)⟩,⟨Z922,(R Z4777 u42 42),Z922,Z922⟩,⟨Z1931,(R (R (R Z5397 u22 22) u42 42) u86 86),Z1931,Z1931⟩,⟨Z2912,(R Z6224 u116 116),Z2912,Z2912⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),Z3879,Z7226,(R (R Z298 u86 86) u102 102)⟩,⟨(R u24 Z1190 24),(R (R Z4939 u22 22) u86 86),(R u24 Z1190 24),(R u24 Z1190 24)⟩,⟨(R u44 Z2198 44),Z5698,(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨(R u44 Z3088 44),(R Z6438 u116 116),(R u44 Z3088 44),(R u44 Z3088 44)⟩⟩,⟨⟨(R u15 Z513 15),Z4210,Z7430,(R u15 Z513 15)⟩,⟨Z1388,(R (R Z5075 u22 22) u86 86),Z1388,Z1388⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z5843 u42 42),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3252 127),(R Z6563 u98 98),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z718,Z4538,(R Z7701 u99 99),Z718⟩,⟨(R u90 Z1533 90),Z5265,(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨(R Z2671 u36 36),Z6088,(R Z2671 u36 36),(R Z2671 u36 36)⟩,⟨Z3488,Z6905,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3741,(R Z7098 u99 99),(R u68 (R u65 Z117 65) 68)⟩,⟨Z967,(R (R Z4798 u22 22) u86 86),Z967,Z967⟩,⟨(R Z2002 u40 40),(R (R Z5415 u22 22) u86 86),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u113 Z2958 113),(R Z6256 u98 98),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u79 Z346 79),(R Z4016 u102 102),(R Z7249 u98 98),(R u79 Z346 79)⟩,⟨(R u90 Z1262 90),Z4962,(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨Z2312,Z5738,Z2312,Z2312⟩,⟨(R u127 Z3153 127),Z6478,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u44 Z569 44),(R (R (R Z4277 u22 22) u86 86) u102 102),Z7584,(R u44 Z569 44)⟩,⟨(R u90 Z1421 90),(R Z5141 u42 42),(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨(R u49 Z2519 49),Z5864,(R u49 Z2519 49),(R u49 Z2519 49)⟩,⟨(R u63 Z3269 63),(R Z6599 u99 99),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u79 Z748 79),(R Z4620 u102 102),(R (R (R Z7738 u98 98) u99 99) u116 116),(R u79 Z748 79)⟩,⟨Z1606,(R (R Z5316 u22 22) u86 86),Z1606,Z1606⟩,⟨(R u113 Z2744 113),Z6112,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3525,Z6931,Z3525,Z3525⟩⟩⟩,⟨⟨⟨Z194,Z3773,(R (R Z7128 u98 98) u99 99),Z194⟩,⟨(R u68 Z1004 68),(R Z4870 u102 102),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z2095,Z5461,Z2095,Z2095⟩,⟨Z3002,Z6306,Z3002,Z3002⟩⟩,⟨⟨(R u65 Z437 65),Z4078,Z7288,(R u65 Z437 65)⟩,⟨(R u90 Z1323 90),Z5011,(R u90 Z1323 90),(R u90 Z1323 90)⟩,⟨Z2350,(R (R Z5800 u42 42) u102 102),Z2350,Z2350⟩,⟨Z3198,Z6503,Z3198,Z3198⟩⟩,⟨⟨(R u79 Z647 79),(R (R Z4304 u22 22) u86 86),Z7639,(R u79 Z647 79)⟩,⟨Z1437,Z5182,Z1437,Z1437⟩,⟨(R u113 Z2537 113),Z6031,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3317,Z6667,Z3317,Z3317⟩⟩,⟨⟨(R u15 Z766 15),Z4684,(R (R Z7773 u99 99) u116 116),(R u15 Z766 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5351 u22 22) u86 86),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2790,Z6155,Z2790,Z2790⟩,⟨Z3593,(R Z6982 u98 98),Z3593,Z3593⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3645,Z7014,(R u65 Z23 65)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4736,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1896,(R (R (R Z5384 u22 22) u86 86) u102 102),Z1896,Z1896⟩,⟨Z2855,(R Z6199 u99 99),Z2855,Z2855⟩⟩,⟨⟨Z260,Z3848,(R Z7185 u116 116),Z260⟩,⟨Z1155,Z4916,Z1155,Z1155⟩,⟨Z2172,Z5607,Z2172,Z2172⟩,⟨(R u127 Z3056 127),Z6404,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u90 Z491 90),Z4160,(R Z7354 u98 98),(R u90 Z491 90)⟩,⟨Z1355,Z5047,Z1355,Z1355⟩,⟨Z2390,Z5825,Z2390,Z2390⟩,⟨Z3229,(R Z6539 u98 98),Z3229,Z3229⟩⟩,⟨⟨Z702,(R Z4436 u102 102),Z7684,Z702⟩,⟨Z1499,Z5210,Z1499,Z1499⟩,⟨(R u49 Z2596 49),(R Z6064 u98 98),(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3418,Z6711,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3699,Z7052,(R u68 (R u65 Z62 65) 68)⟩,⟨Z937,(R (R Z4784 u22 22) u86 86),Z937,Z937⟩,⟨Z1941,(R (R (R Z5402 u22 22) u42 42) u86 86),Z1941,Z1941⟩,⟨(R u49 Z2926 49),Z6230,(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R u15 Z308 15),Z3883,Z7230,(R u15 Z308 15)⟩,⟨(R u24 Z1200 24),(R (R Z4944 u22 22) u86 86),(R u24 Z1200 24),(R u24 Z1200 24)⟩,⟨(R (R Z2237 u99 99) u108 108),Z5707,(R (R Z2237 u99 99) u108 108),(R (R Z2237 u99 99) u108 108)⟩,⟨(R Z3119 u116 116),Z6444,(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨(R u15 Z531 15),Z4242,Z7442,(R u15 Z531 15)⟩,⟨Z1393,(R (R (R Z5081 u22 22) u42 42) u86 86),Z1393,Z1393⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z5849 u42 42),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3256 127),(R Z6568 u98 98),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z722,Z4548,Z7708,Z722⟩,⟨Z1542,Z5286,Z1542,Z1542⟩,⟨(R u49 Z2706 49),Z6094,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3495,Z6909,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u68 Z175 68),Z3756,(R Z7108 u98 98),(R u68 Z175 68)⟩,⟨Z972,Z4807,Z972,Z972⟩,⟨(R u104 (R u100 Z2061 100) 104),(R Z5434 u102 102),(R u104 (R u100 Z2061 100) 104),(R u104 (R u100 Z2061 100) 104)⟩,⟨(R Z2986 u42 42),Z6280,(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨(R (R Z375 u4 4) u40 40),Z4032,(R Z7256 u98 98),(R (R Z375 u4 4) u40 40)⟩,⟨(R u90 Z1268 90),(R Z4984 u42 42),(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨Z2319,Z5745,Z2319,Z2319⟩,⟨(R u127 Z3164 127),(R Z6483 u116 116),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u68 Z593 68),(R (R Z4282 u22 22) u86 86),(R Z7589 u98 98),(R u68 Z593 68)⟩,⟨Z1425,(R Z5159 u102 102),Z1425,Z1425⟩,⟨(R u113 Z2525 113),Z5869,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u63 Z3273 63),Z6616,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u79 Z752 79),Z4640,(R Z7744 u98 98),(R u79 Z752 79)⟩,⟨Z1645,(R (R Z5322 u22 22) u86 86),Z1645,Z1645⟩,⟨Z2755,Z6124,Z2755,Z2755⟩,⟨Z3553,Z6960,Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3795,(R (R Z7134 u98 98) u116 116),(R u1 Z201 1)⟩,⟨Z1037,(R Z4883 u42 42),Z1037,Z1037⟩,⟨(R Z2107 u42 42),(R Z5478 u102 102),(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u90 Z3006 90),(R Z6312 u98 98),(R u90 Z3006 90),(R u90 Z3006 90)⟩⟩,⟨⟨(R u65 Z447 65),Z4092,(R Z7329 u116 116),(R u65 Z447 65)⟩,⟨(R u90 Z1327 90),(R Z5025 u102 102),(R u90 Z1327 90),(R u90 Z1327 90)⟩,⟨Z2357,(R Z5805 u102 102),Z2357,Z2357⟩,⟨Z3203,Z6518,Z3203,Z3203⟩⟩,⟨⟨(R u79 Z658 79),(R (R Z4308 u22 22) u86 86),(R (R Z7643 u98 98) u99 99),(R u79 Z658 79)⟩,⟨Z1445,Z5188,Z1445,Z1445⟩,⟨Z2541,Z6036,Z2541,Z2541⟩,⟨Z3323,Z6671,Z3323,Z3323⟩⟩,⟨⟨(R u79 Z786 79),Z4696,(R Z7805 u116 116),(R u79 Z786 79)⟩,⟨(R (R Z1736 u36 36) u42 42),(R (R (R Z5356 u22 22) u42 42) u86 86),(R (R Z1736 u36 36) u42 42),(R (R Z1736 u36 36) u42 42)⟩,⟨(R (R Z2803 u86 86) u102 102),Z6163,(R (R Z2803 u86 86) u102 102),(R (R Z2803 u86 86) u102 102)⟩,⟨Z3602,Z6990,Z3602,Z3602⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3618,(R Z6997 u98 98),(R u1 Z6 1)⟩,⟨(R u79 Z792 79),Z4714,(R Z7816 u116 116),(R u79 Z792 79)⟩,⟨(R Z1788 u36 36),(R (R Z5362 u22 22) u86 86),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u63 Z2814 63),Z6174,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u65 Z225 65),Z3813,Z7151,(R u65 Z225 65)⟩,⟨Z1064,Z4891,Z1064,Z1064⟩,⟨Z2113,Z5496,Z2113,Z2113⟩,⟨(R u90 Z3011 90),Z6328,(R u90 Z3011 90),(R u90 Z3011 90)⟩⟩,⟨⟨Z459,Z4106,(R Z7334 u99 99),Z459⟩,⟨(R u90 Z1332 90),Z5032,(R u90 Z1332 90),(R u90 Z1332 90)⟩,⟨Z2368,(R Z5810 u102 102),Z2368,Z2368⟩,⟨Z3217,(R Z6524 u116 116),Z3217,Z3217⟩⟩,⟨⟨Z676,(R Z4336 u102 102),(R Z7650 u98 98),Z676⟩,⟨Z1470,(R (R Z5196 u22 22) u86 86),Z1470,Z1470⟩,⟨(R u49 Z2546 49),Z6050,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3378,Z6695,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3663,Z7032,(R u65 Z29 65)⟩,⟨(R Z888 u26 26),Z4748,(R Z888 u26 26),(R Z888 u26 26)⟩,⟨(R Z1918 u102 102),(R (R (R Z5389 u22 22) u86 86) u102 102),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u24 Z2872 24),Z6210,(R u24 Z2872 24),(R u24 Z2872 24)⟩⟩,⟨⟨(R Z271 u22 22),Z3861,Z7215,(R Z271 u22 22)⟩,⟨(R Z1177 u88 88),Z4924,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R Z2187 u98 98),Z5643,(R Z2187 u98 98),(R Z2187 u98 98)⟩,⟨Z3068,(R Z6412 u98 98),Z3068,Z3068⟩⟩,⟨⟨(R u90 Z499 90),Z4180,Z7375,(R u90 Z499 90)⟩,⟨Z1370,Z5053,Z1370,Z1370⟩,⟨(R Z2398 u102 102),Z5833,(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨(R u63 Z3239 63),(R Z6554 u98 98),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨Z708,Z4464,(R Z7689 u98 98),Z708⟩,⟨Z1516,Z5220,Z1516,Z1516⟩,⟨(R u113 Z2635 113),Z6071,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3456,(R Z6891 u98 98),Z3456,Z3456⟩⟩⟩,⟨⟨⟨Z88,Z3729,Z7070,Z88⟩,⟨Z950,(R (R Z4791 u22 22) u86 86),Z950,Z950⟩,⟨(R Z1948 u40 40),(R (R Z5408 u22 22) u86 86),(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R u113 Z2943 113),Z6242,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u79 Z328 79),Z3980,(R Z7238 u98 98),(R u79 Z328 79)⟩,⟨(R u24 (R Z1205 u22 22) 24),(R (R Z4949 u22 22) u86 86),(R u24 (R Z1205 u22 22) 24),(R u24 (R Z1205 u22 22) 24)⟩,⟨(R u44 Z2252 44),Z5726,(R u44 Z2252 44),(R u44 Z2252 44)⟩,⟨Z3124,(R Z6456 u98 98),Z3124,Z3124⟩⟩,⟨⟨(R u79 Z550 79),(R (R Z4256 u22 22) u86 86),(R Z7568 u98 98),(R u79 Z550 79)⟩,⟨Z1402,(R (R Z5087 u22 22) u86 86),Z1402,Z1402⟩,⟨(R Z2503 u108 108),Z5855,(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨(R u127 Z3261 127),(R Z6587 u99 99),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u15 Z741 15),(R Z4600 u102 102),Z7722,(R u15 Z741 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5296 u42 42),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2727 113),Z6100,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3505,Z6916,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u100 (R u68 Z182 68) 100),Z3762,Z7116,(R u100 (R u68 Z182 68) 100)⟩,⟨(R u24 Z981 24),Z4836,(R u24 Z981 24),(R u24 Z981 24)⟩,⟨(R u104 Z2066 104),Z5443,(R u104 Z2066 104),(R u104 Z2066 104)⟩,⟨(R (R Z2991 u26 26) u42 42),Z6288,(R (R Z2991 u26 26) u42 42),(R (R Z2991 u26 26) u42 42)⟩⟩,⟨⟨Z406,Z4052,(R Z7264 u99 99),Z406⟩,⟨(R u90 Z1316 90),Z4997,(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨Z2339,(R (R Z5789 u42 42) u102 102),Z2339,Z2339⟩,⟨Z3182,Z6491,Z3182,Z3182⟩⟩,⟨⟨(R Z614 u108 108),(R (R Z4294 u22 22) u86 86),(R Z7604 u99 99),(R Z614 u108 108)⟩,⟨Z1430,Z5166,Z1430,Z1430⟩,⟨(R u113 Z2530 113),Z5890,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 Z3294 127),Z6623,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u15 Z759 15),(R Z4660 u42 42),(R Z7757 u98 98),(R u15 Z759 15)⟩,⟨(R Z1657 u88 88),(R (R Z5341 u22 22) u86 86),(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨Z2774,(R Z6132 u98 98),Z2774,Z2774⟩,⟨Z3561,(R Z6972 u98 98),Z3561,Z3561⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3633,(R Z7001 u99 99),(R u1 Z10 1)⟩,⟨(R u49 (R u1 Z821 1) 49),Z4722,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1873,(R (R Z5367 u22 22) u86 86),Z1873,Z1873⟩,⟨(R u127 Z2834 127),Z6186,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u65 Z233 65),Z3829,Z7172,(R u65 Z233 65)⟩,⟨(R Z1072 u86 86),Z4899,(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z2130,Z5503,Z2130,Z2130⟩,⟨(R u63 Z3025 63),(R Z6340 u116 116),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R Z481 u42 42),Z4116,Z7342,(R Z481 u42 42)⟩,⟨(R u90 Z1336 90),(R Z5037 u42 42),(R u90 Z1336 90),(R u90 Z1336 90)⟩,⟨Z2377,(R Z5815 u102 102),Z2377,Z2377⟩,⟨Z3222,Z6528,Z3222,Z3222⟩⟩,⟨⟨Z689,Z4352,(R Z7659 u99 99),Z689⟩,⟨Z1481,(R (R (R Z5201 u22 22) u42 42) u86 86),Z1481,Z1481⟩,⟨(R u49 Z2550 49),Z6055,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3394,(R Z6702 u116 116),Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3672,Z7040,(R u65 Z34 65)⟩,⟨(R u90 Z910 90),Z4769,(R u90 Z910 90),(R u90 Z910 90)⟩,⟨Z1923,(R (R Z5394 u22 22) u86 86),Z1923,Z1923⟩,⟨(R u104 Z2888 104),Z6220,(R u104 Z2888 104),(R u104 Z2888 104)⟩⟩,⟨⟨(R Z295 u102 102),Z3874,Z7221,(R Z295 u102 102)⟩,⟨(R u24 Z1187 24),Z4933,(R u24 Z1187 24),(R u24 Z1187 24)⟩,⟨(R u44 Z2192 44),Z5661,(R u44 Z2192 44),(R u44 Z2192 44)⟩,⟨(R u44 Z3085 44),Z6420,(R u44 Z3085 44),(R u44 Z3085 44)⟩⟩,⟨⟨(R u90 Z505 90),(R (R Z4192 u22 22) u86 86),Z7397,(R u90 Z505 90)⟩,⟨Z1381,Z5069,Z1381,Z1381⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z5840 u42 42),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3249 127),(R (R Z6559 u98 98) u116 116),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z715,Z4500,(R Z7695 u98 98),Z715⟩,⟨(R u90 Z1527 90),Z5254,(R u90 Z1527 90),(R u90 Z1527 90)⟩,⟨(R Z2668 u36 36),Z6080,(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3463,Z6900,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3737,Z7081,(R u1 Z104 1)⟩,⟨Z964,(R (R Z4795 u22 22) u86 86),Z964,Z964⟩,⟨Z1990,(R (R Z5412 u22 22) u86 86),Z1990,Z1990⟩,⟨(R u113 Z2953 113),Z6247,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u79 Z341 79),Z3992,Z7246,(R u79 Z341 79)⟩,⟨(R Z1256 u26 26),Z4955,(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨(R u44 (R (R Z2266 u36 36) u42 42) 44),(R Z5735 u42 42),(R u44 (R (R Z2266 u36 36) u42 42) 44),(R u44 (R (R Z2266 u36 36) u42 42) 44)⟩,⟨(R u63 Z3140 63),Z6464,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z557 79),(R (R Z4268 u22 22) u86 86),(R Z7575 u116 116),(R u79 Z557 79)⟩,⟨Z1412,(R Z5131 u42 42),Z1412,Z1412⟩,⟨(R u49 Z2514 49),Z5859,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u63 Z3266 63),(R Z6594 u99 99),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u79 Z745 79),(R Z4612 u102 102),Z7732,(R u79 Z745 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5308,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2738 113),Z6106,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3521,Z6928,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u100 (R u68 Z186 68) 100),Z3767,(R Z7125 u116 116),(R u100 (R u68 Z186 68) 100)⟩,⟨(R Z994 u4 4),Z4855,(R Z994 u4 4),(R Z994 u4 4)⟩,⟨(R u104 Z2076 104),(R Z5457 u42 42),(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨Z2997,Z6298,Z2997,Z2997⟩⟩,⟨⟨(R u1 Z426 1),Z4064,Z7271,(R u1 Z426 1)⟩,⟨(R u90 Z1320 90),Z5008,(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨Z2345,(R (R Z5796 u42 42) u102 102),Z2345,Z2345⟩,⟨Z3195,(R Z6496 u98 98),Z3195,Z3195⟩⟩,⟨⟨(R u15 Z634 15),(R (R Z4301 u22 22) u86 86),(R Z7633 u98 98),(R u15 Z634 15)⟩,⟨(R u90 Z1434 90),(R Z5177 u42 42),(R u90 Z1434 90),(R u90 Z1434 90)⟩,⟨(R u113 Z2534 113),Z5930,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u127 Z3298 127),Z6660,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u15 Z763 15),Z4676,(R (R Z7766 u98 98) u116 116),(R u15 Z763 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5348 u22 22) u86 86),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R Z2778 u22 22),Z6140,(R Z2778 u22 22),(R Z2778 u22 22)⟩,⟨Z3579,(R Z6979 u116 116),Z3579,Z3579⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3641,Z7010,(R u65 Z20 65)⟩,⟨(R u113 (R u65 Z847 65) 113),Z4732,(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨Z1892,(R (R Z5371 u22 22) u86 86),Z1892,Z1892⟩,⟨(R u127 Z2847 127),(R Z6195 u98 98),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨Z244,Z3843,(R Z7178 u98 98),Z244⟩,⟨(R u24 Z1130 24),(R Z4912 u102 102),(R u24 Z1130 24),(R u24 Z1130 24)⟩,⟨Z2135,Z5596,Z2135,Z2135⟩,⟨(R u127 Z3049 127),Z6347,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R (R Z485 u26 26) u42 42),(R (R Z4128 u22 22) u86 86),(R Z7350 u116 116),(R (R Z485 u26 26) u42 42)⟩,⟨(R u90 Z1340 90),Z5042,(R u90 Z1340 90),(R u90 Z1340 90)⟩,⟨Z2384,(R Z5821 u42 42),Z2384,Z2384⟩,⟨Z3226,(R (R Z6535 u98 98) u99 99),Z3226,Z3226⟩⟩,⟨⟨Z694,Z4364,Z7674,Z694⟩,⟨Z1495,(R (R Z5205 u22 22) u86 86),Z1495,Z1495⟩,⟨(R u113 Z2576 113),Z6060,(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨Z3403,(R Z6707 u116 116),Z3403,Z3403⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3686,Z7047,(R u1 Z43 1)⟩,⟨Z926,Z4780,Z926,Z926⟩,⟨Z1932,(R (R (R Z5399 u22 22) u42 42) u86 86),Z1932,Z1932⟩,⟨(R u49 Z2917 49),Z6226,(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨(R (R Z299 u86 86) u102 102),Z3880,Z7227,(R (R Z299 u86 86) u102 102)⟩,⟨(R u24 Z1191 24),(R (R Z4940 u22 22) u86 86),(R u24 Z1191 24),(R u24 Z1191 24)⟩,⟨(R u44 Z2199 44),Z5700,(R u44 Z2199 44),(R u44 Z2199 44)⟩,⟨(R u44 Z3091 44),(R Z6440 u116 116),(R u44 Z3091 44),(R u44 Z3091 44)⟩⟩,⟨⟨(R u15 Z517 15),(R Z4220 u102 102),(R Z7431 u116 116),(R u15 Z517 15)⟩,⟨Z1389,(R (R Z5076 u22 22) u86 86),Z1389,Z1389⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z5845 u42 42),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3253 127),(R Z6564 u98 98),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z719,Z4542,(R Z7703 u99 99),Z719⟩,⟨Z1536,Z5266,Z1536,Z1536⟩,⟨Z2700,(R Z6090 u116 116),Z2700,Z2700⟩,⟨Z3489,Z6906,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3742,Z7101,(R u65 Z126 65)⟩,⟨Z969,Z4802,Z969,Z969⟩,⟨(R u104 Z2006 104),(R (R Z5416 u22 22) u86 86),(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨Z2961,(R Z6260 u99 99),Z2961,Z2961⟩⟩,⟨⟨Z349,Z4020,(R Z7251 u98 98),Z349⟩,⟨(R u90 Z1264 90),Z4963,(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨Z2313,Z5739,Z2313,Z2313⟩,⟨(R u127 Z3154 127),Z6480,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u44 Z578 44),(R (R (R Z4278 u22 22) u86 86) u102 102),(R Z7585 u116 116),(R u44 Z578 44)⟩,⟨(R u90 Z1422 90),Z5146,(R u90 Z1422 90),(R u90 Z1422 90)⟩,⟨(R u49 Z2520 49),Z5865,(R u49 Z2520 49),(R u49 Z2520 49)⟩,⟨(R u63 Z3270 63),(R Z6600 u99 99),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u79 Z749 79),(R Z4624 u42 42),(R (R Z7739 u98 98) u99 99),(R u79 Z749 79)⟩,⟨(R u24 Z1617 24),(R (R (R Z5318 u22 22) u86 86) u102 102),(R u24 Z1617 24),(R u24 Z1617 24)⟩,⟨(R u113 Z2745 113),Z6120,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3536,Z6934,Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3774,(R Z7129 u98 98),(R u1 Z195 1)⟩,⟨(R u68 Z1010 68),(R Z4873 u102 102),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z2096,Z5462,Z2096,Z2096⟩,⟨Z3003,Z6308,Z3003,Z3003⟩⟩,⟨⟨(R u65 Z440 65),Z4080,(R Z7290 u116 116),(R u65 Z440 65)⟩,⟨(R u90 Z1324 90),(R (R Z5022 u42 42) u102 102),(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨Z2351,(R (R Z5801 u42 42) u102 102),Z2351,Z2351⟩,⟨Z3200,Z6504,Z3200,Z3200⟩⟩,⟨⟨(R u79 Z648 79),(R (R Z4305 u22 22) u86 86),(R Z7640 u116 116),(R u79 Z648 79)⟩,⟨Z1438,Z5183,Z1438,Z1438⟩,⟨(R u113 Z2538 113),Z6032,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3318,Z6668,Z3318,Z3318⟩⟩,⟨⟨(R u15 Z767 15),Z4686,(R Z7774 u99 99),(R u15 Z767 15)⟩,⟨(R (R Z1733 u36 36) u42 42),(R (R Z5352 u22 22) u86 86),(R (R Z1733 u36 36) u42 42),(R (R Z1733 u36 36) u42 42)⟩,⟨(R Z2800 u102 102),Z6156,(R Z2800 u102 102),(R Z2800 u102 102)⟩,⟨Z3595,(R Z6983 u99 99),Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3647,Z7015,(R u65 Z24 65)⟩,⟨Z864,Z4738,Z864,Z864⟩,⟨Z1897,(R (R (R Z5385 u22 22) u86 86) u102 102),Z1897,Z1897⟩,⟨Z2859,(R Z6200 u99 99),Z2859,Z2859⟩⟩,⟨⟨Z262,Z3849,Z7186,Z262⟩,⟨Z1167,Z4917,Z1167,Z1167⟩,⟨Z2181,(R Z5619 u102 102),Z2181,Z2181⟩,⟨(R u127 Z3057 127),Z6406,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u90 Z495 90),(R Z4164 u42 42),(R (R Z7359 u98 98) u116 116),(R u90 Z495 90)⟩,⟨Z1364,Z5049,Z1364,Z1364⟩,⟨Z2393,Z5826,Z2393,Z2393⟩,⟨(R u63 Z3232 63),(R Z6540 u98 98),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z704,(R Z4444 u42 42),(R Z7685 u116 116),Z704⟩,⟨Z1500,Z5211,Z1500,Z1500⟩,⟨(R u49 Z2597 49),(R Z6067 u99 99),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3420,Z6712,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3703,Z7056,(R u68 (R u65 Z63 65) 68)⟩,⟨Z939,(R (R Z4786 u22 22) u86 86),Z939,Z939⟩,⟨Z1942,(R (R Z5404 u22 22) u86 86),Z1942,Z1942⟩,⟨(R u49 Z2927 49),Z6231,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u15 Z309 15),Z3884,Z7234,(R u15 Z309 15)⟩,⟨(R u24 Z1201 24),(R (R (R Z4945 u22 22) u42 42) u86 86),(R u24 Z1201 24),(R u24 Z1201 24)⟩,⟨(R Z2238 u108 108),(R Z5719 u102 102),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R Z3120 u108 108),Z6448,(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R u79 Z539 79),Z4248,(R (R Z7450 u98 98) u116 116),(R u79 Z539 79)⟩,⟨Z1394,(R (R Z5082 u22 22) u86 86),Z1394,Z1394⟩,⟨Z2454,(R Z5850 u42 42),Z2454,Z2454⟩,⟨(R u127 Z3257 127),(R Z6572 u99 99),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z723,(R Z4592 u102 102),(R Z7709 u116 116),Z723⟩,⟨(R u90 Z1545 90),Z5288,(R u90 Z1545 90),(R u90 Z1545 90)⟩,⟨(R u49 Z2707 49),Z6095,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3496,Z6911,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u100 (R u68 Z176 68) 100),Z3758,(R Z7109 u99 99),(R u100 (R u68 Z176 68) 100)⟩,⟨Z974,Z4809,Z974,Z974⟩,⟨(R u104 (R u100 Z2062 100) 104),(R Z5436 u42 42),(R u104 (R u100 Z2062 100) 104),(R u104 (R u100 Z2062 100) 104)⟩,⟨(R Z2987 u26 26),(R Z6282 u116 116),(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨(R u104 (R u68 Z386 68) 104),Z4036,(R Z7257 u99 99),(R u104 (R u68 Z386 68) 104)⟩,⟨(R u90 Z1271 90),Z4986,(R u90 Z1271 90),(R u90 Z1271 90)⟩,⟨Z2326,Z5747,Z2326,Z2326⟩,⟨(R u127 Z3165 127),(R Z6484 u116 116),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u68 Z599 68),(R (R Z4284 u22 22) u86 86),(R Z7591 u98 98),(R u68 Z599 68)⟩,⟨Z1426,(R Z5160 u102 102),Z1426,Z1426⟩,⟨(R u113 Z2526 113),Z5870,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u63 Z3274 63),(R Z6618 u116 116),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u79 Z753 79),Z4644,(R (R Z7745 u98 98) u116 116),(R u79 Z753 79)⟩,⟨(R Z1653 u88 88),(R (R Z5323 u22 22) u86 86),(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨Z2756,Z6126,Z2756,Z2756⟩,⟨Z3555,(R Z6961 u98 98),Z3555,Z3555⟩⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3797,(R Z7135 u98 98),(R u1 Z206 1)⟩,⟨(R Z1045 u22 22),(R Z4886 u42 42),(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨(R Z2108 u42 42),(R Z5490 u42 42),(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R u90 Z3007 90),(R Z6316 u99 99),(R u90 Z3007 90),(R u90 Z3007 90)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4096 u42 42),Z7330,(R u65 Z449 65)⟩,⟨(R u90 Z1328 90),(R Z5027 u102 102),(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨Z2358,(R Z5806 u102 102),Z2358,Z2358⟩,⟨Z3208,Z6520,Z3208,Z3208⟩⟩,⟨⟨(R u79 Z659 79),(R (R Z4310 u22 22) u86 86),(R Z7644 u98 98),(R u79 Z659 79)⟩,⟨Z1447,Z5189,Z1447,Z1447⟩,⟨(R u49 Z2542 49),Z6038,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3324,Z6672,Z3324,Z3324⟩⟩,⟨⟨(R u79 Z787 79),Z4700,Z7806,(R u79 Z787 79)⟩,⟨(R Z1737 u42 42),(R (R Z5358 u22 22) u86 86),(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R (R Z2804 u86 86) u102 102),Z6164,(R (R Z2804 u86 86) u102 102),(R (R Z2804 u86 86) u102 102)⟩,⟨Z3613,Z6991,Z3613,Z3613⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33647 ok33647)
