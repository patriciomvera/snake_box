import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1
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
private def s32503 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 878301992559493136) (lf 7305757431078695960632) (lf 57349)) (node (lf 12282290311) (lf 1117024657037197340) (lf 12282290311) (lf 12282290311)) (node (lf 1663051) (lf 1004413777510744084) (lf 1663051) (lf 1663051)) (node (lf 8121147495) (lf 7674584201973245181964) (lf 8121147495) (lf 8121147495))) (node (node (lf 9731907719) (lf 1080971124630487086) (lf 7969939303522319876164) (lf 9731907719)) (node (lf 1071961176664260774) (lf 8855274920576303972398) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 12470404365078690807826) (lf 860288695306485802) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 2105567) (lf 9002758786880050085908) (lf 2105567) (lf 2105567))) (node (node (lf 114908697043081) (lf 131954482479194) (lf 114908697043081) (lf 114908697043081)) (node (lf 9076653869361651925142) (lf 1116994970491748410) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 794719) (lf 1098986074036666436) (lf 794719) (lf 794719)) (node (lf 3326247) (lf 7969759141945038684196) (lf 3326247) (lf 3326247))) (node (node (lf 6107144219) (lf 927820693310603280) (lf 6107144219) (lf 6107144219)) (node (lf 516151) (lf 1004393985495842824) (lf 516151) (lf 516151)) (node (lf 7315742795) (lf 6936723444023752441864) (lf 7315742795) (lf 7315742795)) (node (lf 3473751) (lf 7231970444888118886438) (lf 3473751) (lf 3473751)))) (node (node (node (lf 1597575) (lf 1116999919636250640) (lf 7969885253729721565240) (lf 1597575)) (node (lf 90068884532267570048622626) (lf 8855256905078282829868) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 13624713357) (lf 860280998322323492) (lf 13624713357) (lf 13624713357)) (node (lf 66528440393785) (lf 7969795157547918180364) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 13624254603) (lf 1116999922186387510) (lf 9002956974950468698186) (lf 13624254603)) (node (lf 1369155862459154448) (lf 1116988373153153070) (lf 1369155862459154448) (lf 1369155862459154448)) (node (lf 16443400389) (lf 1004411580500721714) (lf 16443400389) (lf 16443400389)) (node (lf 8658034801) (lf 7305739396888977145876) (lf 8658034801) (lf 8658034801))) (node (node (lf 12013707411) (lf 963849490866077712) (lf 12013707411) (lf 12013707411)) (node (lf 16711688377) (lf 105559559454784) (lf 16711688377) (lf 16711688377)) (node (lf 876579) (lf 945870277333106768) (lf 876579) (lf 876579)) (node (lf 3522871) (lf 7674674287159932289060) (lf 3522871) (lf 3522871))) (node (node (lf 86441664369572614215221262) (lf 79171280388112) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1153027620231119008) (lf 1004421473286946824) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 13429788191944845590572) (lf 7453313342881852227592) (lf 13429788191944845590572) (lf 13429788191944845590572)) (node (lf 3490145) (lf 7748461266753439596586) (lf 3490145) (lf 3490145)))) (node (node (node (lf 9463472261) (lf 878297596391964716) (lf 7674728343549600366652) (lf 9463472261)) (node (lf 1417261) (lf 94564443029548) (lf 1417261) (lf 1417261)) (node (lf 114912858300559) (lf 936838888822538276) (lf 114912858300559) (lf 114912858300559)) (node (lf 16712114361) (lf 846753703007846412) (lf 16712114361) (lf 16712114361))) (node (node (lf 9731940491) (lf 107215269347392) (lf 9731940491) (lf 9731940491)) (node (lf 7852204083) (lf 1080959576402952238) (lf 7852204083) (lf 7852204083)) (node (lf 65426915254355) (lf 1004417078461595704) (lf 65426915254355) (lf 65426915254355)) (node (lf 3318163) (lf 7674728321559367811092) (lf 3318163) (lf 3318163))) (node (node (lf 1237127) (lf 6715398548333900709904) (lf 1237127) (lf 1237127)) (node (lf 9224227824150620029082) (lf 6443188296) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1876069) (lf 134148204101727) (lf 1876069) (lf 1876069)) (node (lf 3260741) (lf 7748515306650433257508) (lf 3260741) (lf 3260741))) (node (node (lf 1318945) (lf 864786790262095900) (lf 1318945) (lf 1318945)) (node (lf 1459221259480481796) (lf 860290892316508172) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 1974385) (lf 7969876220142187741192) (lf 1974385) (lf 1974385)) (node (lf 3309941) (lf 936842188229836842) (lf 3309941) (lf 3309941)))) (node (node (node (lf 11208302727) (lf 107213927448620) (lf 9002947960054632546364) (lf 11208302727)) (node (lf 59927477723149) (lf 1116987273641721900) (lf 59927477723149) (lf 59927477723149)) (node (lf 62127843434513) (lf 860290894061338662) (lf 62127843434513) (lf 62127843434513)) (node (lf 70926889492541) (lf 1098955282677858316) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 13892722831) (lf 13087244360) (lf 13892722831) (lf 13892722831)) (node (lf 7852040213) (lf 927841585239539766) (lf 7852040213) (lf 7852040213)) (node (lf 53332287348809) (lf 1099000917242314812) (lf 53332287348809) (lf 53332287348809)) (node (lf 3490077) (lf 9002983966861419020308) (lf 3490077) (lf 3490077))) (node (node (lf 14563942549) (lf 9150404794865009737744) (lf 14563942549) (lf 14563942549)) (node (lf 35738221912093) (lf 136347495694426) (lf 35738221912093) (lf 35738221912093)) (node (lf 1892551) (lf 7231790284410349322248) (lf 1892551) (lf 1892551)) (node (lf 3359055) (lf 7969930278730879074340) (lf 3359055) (lf 3359055))) (node (node (lf 1400995) (lf 927847081589604380) (lf 1400995) (lf 1400995)) (node (lf 963883583311200390) (lf 860278798225293332) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 16577880275) (lf 6789068428839538032652) (lf 16577880275) (lf 16577880275)) (node (lf 3383707) (lf 7305793456577180106802) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 90119) (lf 878307490117713936) (lf 7969840217733447778360) (lf 90119)) (node (lf 11208532105) (lf 6862972516317008347180) (lf 11208532105) (lf 11208532105)) (node (lf 12175256455500754599946) (lf 1004418175557320724) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 7986667575) (lf 9002749775282748817420) (lf 7986667575) (lf 7986667575))) (node (node (lf 1122437) (lf 107214061666350) (lf 1098986069003436100) (lf 1122437)) (node (lf 4362461229) (lf 7600923345159537033262) (lf 4362461229) (lf 4362461229)) (node (lf 16309215443) (lf 909832139498405930) (lf 16309215443) (lf 16309215443)) (node (lf 2056415) (lf 7748398204264028389396) (lf 2056415) (lf 2056415))) (node (node (lf 936828446616682632) (lf 131954482479200) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 4362543159) (lf 105559559307328) (lf 4362543159) (lf 4362543159)) (node (lf 1827031) (lf 972886383981690950) (lf 1827031) (lf 1827031)) (node (lf 3309867) (lf 6936777502612443775012) (lf 3309867) (lf 3309867))) (node (node (lf 102264984453258) (lf 1080943082922901520) (lf 102264984453258) (lf 102264984453258)) (node (lf 1564855) (lf 1004403881100640264) (lf 1564855) (lf 1564855)) (node (lf 7181262891) (lf 7674611221371986198536) (lf 7181262891) (lf 7181262891)) (node (lf 3227993) (lf 9002857875967457067046) (lf 3227993) (lf 3227993)))) (node (node (node (lf 7158066364012550996100) (lf 95668450738204) (lf 7748542339243313807416) (lf 7158066364012550996100)) (node (lf 96218878664843) (lf 837764093523214380) (lf 96218878664843) (lf 96218878664843)) (node (lf 1712269) (lf 1004403882979688484) (lf 1712269) (lf 1712269)) (node (lf 13872528070710259515448) (lf 7305739392490930634764) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 13624369291) (lf 927848738104918074) (lf 9002983999846767853648) (lf 13624369291)) (node (lf 102816619585683) (lf 927837189072076846) (lf 102816619585683) (lf 102816619585683)) (node (lf 2007257) (lf 1004421476105519154) (lf 2007257) (lf 2007257)) (node (lf 8657969217) (lf 7969822183543728963604) (lf 8657969217) (lf 8657969217))) (node (node (lf 12013756563) (lf 79173158928400) (lf 12013756563) (lf 12013756563)) (node (lf 94902964506261946789871642) (lf 9150666030031676768320) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 1990885) (lf 1099000918584492112) (lf 1990885) (lf 1990885)) (node (lf 3506491) (lf 9002839860469435924516) (lf 3506491) (lf 3506491))) (node (node (lf 1564833) (lf 9150666003643397701648) (lf 1564833) (lf 1564833)) (node (lf 614467) (lf 1098953083654496264) (lf 614467) (lf 614467)) (node (lf 7584210991) (lf 828737105475076104) (lf 7584210991) (lf 7584210991)) (node (lf 3309923) (lf 7305757423382114566186) (lf 3309923) (lf 3309923)))) (node (node (node (lf 11074117765) (lf 94568939323436) (lf 9002893916859104002108) (lf 11074117765)) (node (lf 7315234859) (lf 7896134299634698403884) (lf 7315234859) (lf 7315234859)) (node (lf 113813078204559) (lf 972882533879054372) (lf 113813078204559) (lf 113813078204559)) (node (lf 9445854497302812229816) (lf 9002893890470824935436) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 11610988677) (lf 1080971125838446656) (lf 11610988677) (lf 11610988677)) (node (lf 3422855189) (lf 864791188845625398) (lf 3422855189) (lf 3422855189)) (node (lf 103367511432038939215151126) (lf 105015709368376) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3293449) (lf 9002893894868871446548) (lf 3293449) (lf 3293449))) (node (node (lf 14429642899) (lf 7600842263873569800208) (lf 14429642899) (lf 14429642899)) (node (lf 4362575931) (lf 8322285640) (lf 4362575931) (lf 4362575931)) (node (lf 7852564549) (lf 6567671468958578475016) (lf 7852564549) (lf 7852564549)) (node (lf 3211591) (lf 7453376408669798318116) (lf 3211591) (lf 3211591))) (node (node (lf 4362346513) (lf 1080959575597105180) (lf 4362346513) (lf 4362346513)) (node (lf 47834058006599) (lf 909804096918732812) (lf 47834058006599) (lf 47834058006599)) (node (lf 13577380161132323242064) (lf 7969885227341442498568) (lf 13577380161132323242064) (lf 13577380161132323242064)) (node (lf 3449251) (lf 6936804531906789441586) (lf 3449251) (lf 3449251)))) (node (node (node (lf 11208417415) (lf 864786796906020910) (lf 1098981670956924988) (lf 11208417415)) (node (lf 103915460010125) (lf 1116987273910353964) (lf 103915460010125) (lf 103915460010125)) (node (lf 62128917192721) (lf 1004411579695415334) (lf 62128917192721) (lf 62128917192721)) (node (lf 1056887) (lf 7231862348601457147924) (lf 1056887) (lf 1056887))) (node (node (lf 13892706439) (lf 1080977171206242382) (lf 13892706439) (lf 13892706439)) (node (lf 31339772796967) (lf 1080963973644025910) (lf 31339772796967) (lf 31339772796967)) (node (lf 1549291054346977352) (lf 909834883244310596) (lf 1549291054346977352) (lf 1549291054346977352)) (node (lf 3440927) (lf 7305658340891777351716) (lf 3440927) (lf 3440927))) (node (node (lf 14563942537) (lf 7896044212248988041232) (lf 14563942537) (lf 14563942537)) (node (lf 8389107757) (lf 1117024657305698416) (lf 8389107757) (lf 8389107757)) (node (lf 16577781959) (lf 6272631650169745866760) (lf 16577781959) (lf 16577781959)) (node (lf 3178833) (lf 945846088949710884) (lf 3178833) (lf 3178833))) (node (node (lf 11611185285) (lf 105561438289948) (lf 11611185285) (lf 11611185285)) (node (lf 44535120453701) (lf 860285395295158292) (lf 44535120453701) (lf 44535120453701)) (node (lf 16309182643) (lf 7674512144379207122956) (lf 16309182643) (lf 16309182643)) (node (lf 3506559) (lf 9002893911361545863218) (lf 3506559) (lf 3506559))))) (node (node (node (node (lf 77978150488493595035746308) (lf 927848735286345744) (lf 7453367412465659838520) (lf 77978150488493595035746308)) (node (lf 1368201) (lf 783720899605282860) (lf 1368201) (lf 1368201)) (node (lf 15772278987) (lf 105013293449236) (lf 15772278987) (lf 15772278987)) (node (lf 16712130743) (lf 747674511205515276) (lf 16712130743) (lf 16712130743))) (node (node (lf 1812045835) (lf 107214598111286) (lf 7969930297422576746566) (lf 1812045835)) (node (lf 7583834159) (lf 8855301942174068244526) (lf 7583834159) (lf 7583834159)) (node (lf 1089988771729391762) (lf 1099000916034355242) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 1958111) (lf 7231925398996240449556) (lf 1958111) (lf 1958111))) (node (node (lf 3422724115) (lf 1117024662070427760) (lf 3422724115) (lf 3422724115)) (node (lf 12953526455) (lf 7896134310629814681664) (lf 12953526455) (lf 12953526455)) (node (lf 12987084341976450596896) (lf 1098987173548294214) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 3309873) (lf 7748434241857140441124) (lf 3309873) (lf 3309873))) (node (node (lf 10478020867438799962132) (lf 927820694518611984) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 4362575905) (lf 1004410478170505224) (lf 4362575905) (lf 4362575905)) (node (lf 16846250155) (lf 7231925392399170682888) (lf 16846250155) (lf 16846250155)) (node (lf 3391835) (lf 9002893904764476096550) (lf 3391835) (lf 3391835)))) (node (node (node (lf 2483101701) (lf 13086818332) (lf 7969930289725995352120) (lf 2483101701)) (node (lf 129204227498123) (lf 7896071249239915102252) (lf 129204227498123) (lf 129204227498123)) (node (lf 44535523139655) (lf 882795693293994020) (lf 44535523139655) (lf 44535523139655)) (node (lf 13872528070710125068344) (lf 7969822179145682452492) (lf 13872528070710125068344) (lf 13872528070710125068344))) (node (node (lf 15944059559947) (lf 1116999922454822970) (lf 15944059559947) (lf 15944059559947)) (node (lf 837769598262853778) (lf 963865986091106350) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 16443449493) (lf 860290895269298232) (lf 16443449493) (lf 16443449493)) (node (lf 17248952513) (lf 7305757411287486660628) (lf 17248952513) (lf 17248952513))) (node (node (lf 1220629) (lf 7084324422609508073488) (lf 1220629) (lf 1220629)) (node (lf 103916399648939) (lf 113255738097736) (lf 103916399648939) (lf 103916399648939)) (node (lf 1990887) (lf 1098993765584617535) (lf 1990887) (lf 1990887)) (node (lf 3408193) (lf 7674692301558441803812) (lf 3408193) (lf 3408193))) (node (node (lf 1564827) (lf 819749693805658140) (lf 1564827) (lf 1564827)) (node (lf 1663171) (lf 860277698176778252) (lf 1663171) (lf 1663171)) (node (lf 16175194319) (lf 7453331357280361742344) (lf 16175194319) (lf 16175194319)) (node (lf 3309933) (lf 9002857878166480322602) (lf 3309933) (lf 3309933)))) (node (node (node (lf 13221798021) (lf 107213927170092) (lf 7969885255928744820796) (lf 13221798021)) (node (lf 4094009381) (lf 927836089560449068) (lf 4094009381) (lf 4094009381)) (node (lf 8781650092566125265038) (lf 90167202013220) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 8255135803) (lf 891789699281633292) (lf 8255135803) (lf 8255135803))) (node (node (lf 5301739535) (lf 107215269625920) (lf 5301739535) (lf 5301739535)) (node (lf 4094107669) (lf 8855301946572114755638) (lf 4094107669) (lf 4094107669)) (node (lf 119311441649815) (lf 1099000916973879352) (lf 119311441649815) (lf 119311441649815)) (node (lf 3244301) (lf 9002902902068126203924) (lf 3244301) (lf 3244301))) (node (node (lf 10134659209) (lf 8855220860888101011472) (lf 10134659209) (lf 10134659209)) (node (lf 4094124077) (lf 963883576398102606) (lf 4094124077) (lf 4094124077)) (node (lf 1876165) (lf 7674476113383164837896) (lf 1876165) (lf 1876165)) (node (lf 3342663) (lf 891802893421166628) (lf 3342663) (lf 3342663))) (node (node (lf 1581217) (lf 100060390408220) (lf 1581217) (lf 1581217)) (node (lf 98531217821735768226848834) (lf 972854491702034444) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 1990771) (lf 7969930263337716285448) (lf 1990771) (lf 1990771)) (node (lf 3219847) (lf 7748461271151486107698) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1122313) (lf 107214061240366) (lf 9002902928456405270596) (lf 1122313)) (node (lf 103365704237196) (lf 819750796135940142) (lf 103365704237196) (lf 103365704237196)) (node (lf 12396716473473078771728) (lf 972868785353195558) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 1007711) (lf 7748371182666264117268) (lf 1007711) (lf 1007711))) (node (node (lf 1140957193) (lf 117660831137878) (lf 1140957193) (lf 1140957193)) (node (lf 93696104730989123407757334) (lf 8855301948771138011194) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1777879) (lf 945863686705791044) (lf 1777879) (lf 1777879)) (node (lf 3195173) (lf 747687705345048612) (lf 3195173) (lf 3195173))) (node (node (lf 972865490509791368) (lf 864770298124697616) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 105565801365676) (lf 630578720997998600) (lf 105565801365676) (lf 105565801365676)) (node (lf 2040039) (lf 7231862342004387381256) (lf 2040039) (lf 2040039)) (node (lf 3342673) (lf 1098968476817391652) (lf 3342673) (lf 3342673))) (node (node (lf 56628540203047) (lf 8322088988) (lf 56628540203047) (lf 56628540203047)) (node (lf 44535120453641) (lf 860290892853379092) (lf 44535120453641) (lf 44535120453641)) (node (lf 8389599349) (lf 9002677717688710758412) (lf 8389599349) (lf 8389599349)) (node (lf 13087014947) (lf 9002920932959310135346) (lf 13087014947) (lf 13087014947))))) (node (node (node (node (lf 1597573) (lf 107212048171024) (lf 882806689282687032) (lf 1597573)) (node (lf 1515657) (lf 7084369473998944649260) (lf 1515657) (lf 1515657)) (node (lf 14027415749) (lf 1098959680724262932) (lf 14027415749) (lf 14027415749)) (node (lf 16577781943) (lf 7969759128750899150860) (lf 16577781943) (lf 16577781943))) (node (node (lf 5033517067) (lf 107214598307894) (lf 972886378411655238) (lf 5033517067)) (node (lf 7583670289) (lf 963865983540854830) (lf 7583670289) (lf 7583670289)) (node (lf 14564352149) (lf 1004406082942500914) (lf 14564352149) (lf 14564352149)) (node (lf 8658067577) (lf 7969795161945964691476) (lf 8658067577) (lf 8658067577))) (node (node (lf 5570453523) (lf 783705503086903312) (lf 5570453523) (lf 5570453523)) (node (lf 16711622839) (lf 963875879816708160) (lf 16711622839) (lf 16711622839)) (node (lf 942181) (lf 945866978798223434) (lf 942181) (lf 942181)) (node (lf 3359031) (lf 6936804524210208047140) (lf 3359031) (lf 3359031))) (node (node (lf 778273) (lf 963849491537641488) (lf 778273) (lf 778273)) (node (lf 141300197728441) (lf 936823495659749384) (lf 141300197728441) (lf 141300197728441)) (node (lf 68727060930605) (lf 9002812823478508863496) (lf 68727060930605) (lf 68727060930605)) (node (lf 3375457) (lf 9002812842170206535722) (lf 3375457) (lf 3375457)))) (node (node (node (lf 4630618117) (lf 131954482479132) (lf 9002983986652628320312) (lf 4630618117)) (node (lf 8633913991695816810658) (lf 9150449846254446313516) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 100949364644900102929465414) (lf 1004411579561197604) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 16712130745) (lf 7305757406889440149516) (lf 16712130745) (lf 16712130745))) (node (node (lf 9887652990688889487364) (lf 927847087293972544) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 8929061901273685835922) (lf 1080959575597514798) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 16443285653) (lf 1004410481391730744) (lf 16443285653) (lf 16443285653)) (node (lf 3195139) (lf 846758101054357524) (lf 3195139) (lf 3195139))) (node (node (lf 1237015) (lf 774698307187736592) (lf 1237015) (lf 1237015)) (node (lf 138001394393259) (lf 113258019799112) (lf 138001394393259) (lf 138001394393259)) (node (lf 1925315) (lf 118754504335448) (lf 1925315) (lf 1925315)) (node (lf 3547567) (lf 9002857874867945439268) (lf 3547567) (lf 3547567))) (node (node (lf 1826967) (lf 1080958476085461020) (lf 1826967) (lf 1826967)) (node (lf 1459221259681833026) (lf 860285394758287372) (lf 1459221259681833026) (lf 1459221259681833026)) (node (lf 16040911055) (lf 846751503984590856) (lf 16040911055) (lf 16040911055)) (node (lf 3441009) (lf 7674737340853250474026) (lf 3441009) (lf 3441009)))) (node (node (node (lf 4764803079) (lf 1080971124496269356) (lf 7969903270327254335548) (lf 4764803079)) (node (lf 7315365933) (lf 963864886579478572) (lf 7315365933) (lf 7315365933)) (node (lf 62127843434569) (lf 860285396503117862) (lf 62127843434569) (lf 62127843434569)) (node (lf 68727732084845) (lf 936825695555420172) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 5301985295) (lf 13087014984) (lf 5301985295) (lf 5301985295)) (node (lf 7852204053) (lf 100062001168438) (lf 7852204053) (lf 7852204053)) (node (lf 9076798002144061571222) (lf 909830485197799484) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3457297) (lf 7969930269934786052116) (lf 3457297) (lf 3457297))) (node (node (lf 14563860617) (lf 819734301850910736) (lf 14563860617) (lf 14563860617)) (node (lf 68723570860061) (lf 117654187360342) (lf 68723570860061) (lf 68723570860061)) (node (lf 1892455) (lf 6051198663690790535176) (lf 1892455) (lf 1892455)) (node (lf 3195211) (lf 7969903257133114802212) (lf 3195211) (lf 3195211))) (node (node (lf 352291) (lf 102261024309276) (lf 352291) (lf 352291)) (node (lf 98531217821735768159698950) (lf 1099000914021089292) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16577896691) (lf 972852293551194120) (lf 16577896691) (lf 16577896691)) (node (lf 3441021) (lf 7674692309255023198258) (lf 3441021) (lf 3441021)))) (node (node (node (lf 9740205138888510980100) (lf 95668451098670) (lf 9002920942854914785348) (lf 9740205138888510980100)) (node (lf 96218744414351) (lf 7084387489496965791790) (lf 96218744414351) (lf 96218744414351)) (node (lf 16174948497) (lf 1098983323579875366) (lf 16174948497) (lf 16174948497)) (node (lf 115457138689183988937637950) (lf 6789149498030877360148) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 5436088337) (lf 1117010368419266646) (lf 5436088337) (lf 5436088337)) (node (lf 100617327796375) (lf 1080966172667084858) (lf 100617327796375) (lf 100617327796375)) (node (lf 67626072629275) (lf 972885278027612228) (lf 67626072629275) (lf 67626072629275)) (node (lf 3162407) (lf 7231889378995314442276) (lf 3162407) (lf 3162407))) (node (node (lf 972878685320413320) (lf 864770299735310352) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 12685099180) (lf 738665112055087112) (lf 12685099180) (lf 12685099180)) (node (lf 136355549855972) (lf 7969732104954111623176) (lf 136355549855972) (lf 136355549855972)) (node (lf 3277139) (lf 6936804525309719674918) (lf 3277139) (lf 3277139))) (node (node (lf 10847144912192639614982) (lf 117656066375708) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 48933166948361) (lf 1004410478975811604) (lf 48933166948361) (lf 48933166948361)) (node (lf 16712114405) (lf 6936714439023520940044) (lf 16712114405) (lf 16712114405)) (node (lf 878296495001272336) (lf 972875383295377458) (lf 878296495001272336) (lf 878296495001272336)))))) (node (node (node (node (node (lf 90117) (lf 837759150552727568) (lf 7453331383668640809016) (lf 90117)) (node (lf 15503646887) (lf 131949717749788) (lf 15503646887) (lf 15503646887)) (node (lf 58829979639883) (lf 936830092729516052) (lf 58829979639883) (lf 58829979639883)) (node (lf 8121147479) (lf 7748371178268217606156) (lf 8121147479) (lf 8121147479))) (node (node (lf 9731907719) (lf 1116988376039227438) (lf 9002956971651933814852) (lf 9731907719)) (node (lf 1071961176664260750) (lf 9150422825756193669166) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 12470512451469747699730) (lf 1004403883382341674) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 2105535) (lf 6936741465019331723284) (lf 2105535) (lf 2105535))) (node (node (lf 114909770817677) (lf 136352529055834) (lf 114909770817677) (lf 114909770817677)) (node (lf 9076653869361651826838) (lf 927847081589669952) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 778331) (lf 1098986069003329604) (lf 778331) (lf 778331)) (node (lf 3162411) (lf 765702103854563364) (lf 3162411) (lf 3162411))) (node (node (lf 6107389979) (lf 963849490866438160) (lf 6107389979) (lf 6107389979)) (node (lf 516143) (lf 1004400582565707784) (lf 516143) (lf 516143)) (node (lf 7315742763) (lf 7969741112153366380552) (lf 7315742763) (lf 7315742763)) (node (lf 3490135) (lf 7305757421183091310630) (lf 3490135) (lf 3490135)))) (node (node (node (lf 1204363) (lf 107212048400400) (lf 891813888537444408) (lf 1204363)) (node (lf 90068884478223274941366282) (lf 9150404810258172526636) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1663117) (lf 860285396368900132) (lf 1663117) (lf 1663117)) (node (lf 70926621122649) (lf 9002812825677532119052) (lf 70926621122649) (lf 70926621122649))) (node (node (lf 11476787339) (lf 107214598537270) (lf 972888577434910794) (lf 11476787339)) (node (lf 1369155863667114000) (lf 95665833705518) (lf 1369155863667114000) (lf 1369155863667114000)) (node (lf 14161584277) (lf 1004417078058942514) (lf 14161584277) (lf 14161584277)) (node (lf 8658034785) (lf 7453313349478921994260) (lf 8658034785) (lf 8658034785))) (node (node (lf 14161191059) (lf 79171279880208) (lf 14161191059) (lf 14161191059)) (node (lf 2039993) (lf 1080969471202164800) (lf 2039993) (lf 2039993)) (node (lf 106994141370981130044981282) (lf 972891875097378896) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3359035) (lf 7748461263454904713252) (lf 3359035) (lf 3359035))) (node (node (lf 1319067) (lf 1080943082923098128) (lf 1319067) (lf 1319067)) (node (lf 1597507) (lf 74774039224328) (lf 1597507) (lf 1597507)) (node (lf 13429788193594314358828) (lf 7674674271766769500168) (lf 13429788193594314358828) (lf 13429788193594314358828)) (node (lf 3514795) (lf 7969822195638356869162) (lf 3514795) (lf 3514795)))) (node (node (node (lf 10000343173) (lf 878301994438541356) (lf 7748515319844572790844) (lf 10000343173)) (node (lf 3020251173) (lf 1080958476085690412) (lf 3020251173) (lf 3020251173)) (node (lf 131405666967751) (lf 1004417077119418404) (lf 131405666967751) (lf 131405666967751)) (node (lf 17249018073) (lf 7674728317161321299980) (lf 17249018073) (lf 17249018073))) (node (node (lf 11610988683) (lf 105564055797824) (lf 11610988683) (lf 11610988683)) (node (lf 4094058533) (lf 1116988373421981742) (lf 4094058533) (lf 4094058533)) (node (lf 48934106587159) (lf 1004418177973239864) (lf 48934106587159) (lf 48934106587159)) (node (lf 3350935) (lf 7748515297854340235284) (lf 3350935) (lf 3350935))) (node (node (lf 1499287) (lf 6862972500923845558288) (lf 1499287) (lf 1499287)) (node (lf 9224227824150619963546) (lf 131948912263240) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 7852630117) (lf 134155384815724) (lf 7852630117) (lf 7852630117)) (node (lf 3293509) (lf 7969876235535350530084) (lf 3293509) (lf 3293509))) (node (node (lf 2214830097) (lf 95662343831580) (lf 2214830097) (lf 2214830097)) (node (lf 1876165) (lf 882810539720867852) (lf 1876165) (lf 1876165)) (node (lf 7584211053) (lf 882780301003620360) (lf 7584211053) (lf 7584211053)) (node (lf 3252619) (lf 9002956957358282653738) (lf 3252619) (lf 3252619)))) (node (node (node (lf 13355786375) (lf 819750800632234030) (lf 945859283089244220) (lf 13355786375)) (node (lf 103915460059301) (lf 94566322274348) (lf 103915460059301) (lf 103915460059301)) (node (lf 62128917192777) (lf 882810541465698342) (lf 62128917192777) (lf 62128917192777)) (node (lf 68727329366077) (lf 6567779561946705330196) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 11745222795) (lf 963883583041880142) (lf 11745222795) (lf 11745222795)) (node (lf 11363716799950966112276) (lf 963870382258569270) (lf 11363716799950966112276) (lf 11363716799950966112276)) (node (lf 66526963769431) (lf 891820491177246788) (lf 66526963769431) (lf 66526963769431)) (node (lf 3522845) (lf 1098959680724369428) (lf 3522845) (lf 3522845))) (node (node (lf 12416360585) (lf 819734305340571664) (lf 12416360585) (lf 12416360585)) (node (lf 68723839311917) (lf 8322285658) (lf 68723839311917) (lf 68723839311917)) (node (lf 1892519) (lf 7674512142180183867400) (lf 1892519) (lf 1892519)) (node (lf 3440975) (lf 936838889694953508) (lf 3440975) (lf 3440975))) (node (node (lf 1466531) (lf 105559559241756) (lf 1466531) (lf 1466531)) (node (lf 1035941177349128326) (lf 747678908379611156) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 16577880243) (lf 6936642381429482881036) (lf 16577880243) (lf 16577880243)) (node (lf 3408255) (lf 7674728338052042227762) (lf 3408255) (lf 3408255))))) (node (node (node (node (lf 155655) (lf 89619861930000) (lf 846777892263657528) (lf 155655)) (node (lf 1368229) (lf 7084333445201925619756) (lf 1368229) (lf 1368229)) (node (lf 12175328513094792527882) (lf 972882532805312532) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16712130803) (lf 6789149493632830849036) (lf 16712130803) (lf 16712130803))) (node (node (lf 1187977) (lf 878304194132918326) (lf 7969903275824812474438) (lf 1187977)) (node (lf 3154485265) (lf 7896071250339426730030) (lf 3154485265) (lf 3154485265)) (node (lf 14430134419) (lf 972882534281707562) (lf 14430134419) (lf 14430134419)) (node (lf 2023663) (lf 9002776801278559600660) (lf 2023663) (lf 2023663))) (node (node (lf 936836693155233932) (lf 136352529055840) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 8120639543) (lf 1080969471201968192) (lf 8120639543) (lf 8120639543)) (node (lf 1827023) (lf 972886377539240006) (lf 1827023) (lf 1827023)) (node (lf 3178801) (lf 7231925407792333471780) (lf 3178801) (lf 3178801))) (node (node (lf 33537051025421) (lf 1116971880478736400) (lf 33537051025421) (lf 33537051025421)) (node (lf 1564847) (lf 846751500964691976) (lf 1564847) (lf 1564847)) (node (lf 16040943819) (lf 7969759126551875895304) (lf 16040943819) (lf 16040943819)) (node (lf 3277145) (lf 7674728331454972461094) (lf 3277145) (lf 3277145)))) (node (node (node (lf 1089541) (lf 107214597963804) (lf 7969903268128231079992) (lf 1089541)) (node (lf 129204361732267) (lf 837764097012875308) (lf 129204361732267) (lf 129204361732267)) (node (lf 1613965) (lf 860290893927120932) (lf 1613965) (lf 1613965)) (node (lf 113643749955258445950812216) (lf 7453313345080875483148) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 13624500363) (lf 963877535123947578) (lf 1098992666073202768) (lf 13624500363)) (node (lf 133603213631667) (lf 963865984212058158) (lf 133603213631667) (lf 133603213631667)) (node (lf 1777813) (lf 105015306715186) (lf 1777813) (lf 1777813)) (node (lf 8657838145) (lf 828743702544842772) (lf 8657838145) (lf 8657838145))) (node (node (lf 14161240211) (lf 6420241635954756255760) (lf 14161240211) (lf 14161240211)) (node (lf 94905178124558541550665770) (lf 1080969472007602240) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1876163) (lf 972892981051457618) (lf 1876163) (lf 1876163)) (node (lf 3522875) (lf 7231970443788607258660) (lf 3522875) (lf 3522875))) (node (node (lf 1826977) (lf 1080943083728535568) (lf 1826977) (lf 1826977)) (node (lf 680003) (lf 1099000913752653832) (lf 680003) (lf 680003)) (node (lf 7449731119) (lf 9002839845076273135624) (lf 7449731119) (lf 7449731119)) (node (lf 3342691) (lf 7453331375972059414570) (lf 3342691) (lf 3342691)))) (node (node (node (lf 13221601413) (lf 107213927022636) (lf 7453376421863937851452) (lf 13221601413)) (node (lf 24741897609229) (lf 927836087681400876) (lf 24741897609229) (lf 24741897609229)) (node (lf 8781650092566125297862) (lf 972867685841567780) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 8389615731) (lf 7453376395475658784780) (lf 8389615731) (lf 8389615731))) (node (node (lf 774698310208405636) (lf 1116998271643877440) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 7852154917) (lf 7600923349557583544374) (lf 7852154917) (lf 7852154917)) (node (lf 103367511432038939215052822) (lf 122607895412792) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 3326217) (lf 7453376399873705295892) (lf 3326217) (lf 3326217))) (node (node (lf 12282159239) (lf 7895990169053459496976) (lf 12282159239) (lf 12282159239)) (node (lf 35738222026797) (lf 1117024657037197384) (lf 35738222026797) (lf 35738222026797)) (node (lf 7852564517) (lf 6789032397843495747592) (lf 7852564517) (lf 7852564517)) (node (lf 3227975) (lf 7674737337554715590692) (lf 3227975) (lf 3227975))) (node (node (lf 6509830161) (lf 1116988373152940060) (lf 6509830161) (lf 6509830161)) (node (lf 56630151028807) (lf 936825694683004940) (lf 56630151028807) (lf 56630151028807)) (node (lf 16175194321) (lf 891787500258377736) (lf 16175194321) (lf 16175194321)) (node (lf 3506553) (lf 7231952437086679138354) (lf 3506553) (lf 3506553)))) (node (node (node (lf 13355901063) (lf 864786790463569966) (lf 7674737355146901635140) (lf 13355901063)) (node (lf 846771849111306380) (lf 6863008546213539004462) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 12396716473473078771784) (lf 909818390569893926) (lf 12396716473473078771784) (lf 12396716473473078771784)) (node (lf 1056879) (lf 7305649324896429572116) (lf 1056879) (lf 1056879))) (node (node (lf 13892968591) (lf 1080977173353726030) (lf 13892968591) (lf 13892968591)) (node (lf 93694038668630720082395158) (lf 1116992771199860790) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1549304248486510664) (lf 936856480001851455) (lf 1549304248486510664) (lf 1549304248486510664)) (node (lf 3490079) (lf 7453232293481722200100) (lf 3490079) (lf 3490079))) (node (node (lf 14564139169) (lf 837748701971038224) (lf 14564139169) (lf 14564139169)) (node (lf 8389107741) (lf 122606552866852) (lf 8389107741) (lf 8389107741)) (node (lf 16577781927) (lf 6567779555349635563528) (lf 16577781927) (lf 16577781927)) (node (lf 3211601) (lf 9002956954059747770404) (lf 3211601) (lf 3211601))) (node (node (lf 15369347237) (lf 117653516124188) (lf 15369347237) (lf 15369347237)) (node (lf 48933166964805) (lf 1004400583371014164) (lf 48933166964805) (lf 48933166964805)) (node (lf 9224480056519836713138) (lf 7748299120674179547148) (lf 9224480056519836713138) (lf 9224480056519836713138)) (node (lf 3539327) (lf 7969885250431186681906) (lf 3539327) (lf 3539327))))) (node (node (node (node (lf 1106053) (lf 963877532305375248) (lf 7674728341350577111096) (lf 1106053)) (node (lf 12416491657) (lf 8855220876281263800364) (lf 12416491657) (lf 12416491657)) (node (lf 13893197963) (lf 81371108990996) (lf 13893197963) (lf 13893197963)) (node (lf 16577880279) (lf 9002758782482003574796) (lf 16577880279) (lf 16577880279))) (node (node (lf 2885787659) (lf 927848737836482614) (lf 936857581392625734) (lf 2885787659)) (node (lf 7583686673) (lf 9150449847353957941294) (lf 7583686673) (lf 7583686673)) (node (lf 1777875) (lf 860288695843356722) (lf 1777875) (lf 1777875)) (node (lf 1958079) (lf 7305712375291212873748) (lf 1958079) (lf 1958079))) (node (node (lf 5570207763) (lf 131954482577520) (lf 5570207763) (lf 5570207763)) (node (lf 12953526455) (lf 927847082797678656) (lf 12953526455) (lf 12953526455)) (node (lf 106390194929471083827036192) (lf 1098987168514957382) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (node (lf 3326257) (lf 7969795170742057713700) (lf 3326257) (lf 3326257))) (node (node (lf 10478020867438799962124) (lf 8855364976076177129488) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 4362543137) (lf 891787499385962504) (lf 4362543137) (lf 4362543137)) (node (lf 15772246187) (lf 7305712368694143107080) (lf 15772246187) (lf 15772246187)) (node (lf 3490139) (lf 7969885243834116915238) (lf 3490139) (lf 3490139)))) (node (node (node (lf 4630585349) (lf 113262784528412) (lf 936849884811231288) (lf 4630585349)) (node (lf 102816082649227) (lf 864785692495446060) (lf 102816082649227) (lf 102816082649227)) (node (lf 61028331806795) (lf 1004410480049553444) (lf 61028331806795) (lf 61028331806795)) (node (lf 16712130805) (lf 828739304498331660) (lf 16712130805) (lf 16712130805))) (node (node (lf 15944059559941) (lf 107214866972730) (lf 15944059559941) (lf 15944059559941)) (node (lf 1089973376620322978) (lf 95663954804782) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 2007237) (lf 1004406083345154104) (lf 2007237) (lf 2007237)) (node (lf 141303889133760) (lf 7453331363877431509012) (lf 141303889133760) (lf 141303889133760))) (node (node (lf 1946329107) (lf 774698305577123856) (lf 1946329107) (lf 1946329107)) (node (lf 103916399648923) (lf 113256140750920) (lf 103916399648923) (lf 103916399648923)) (node (lf 1892547) (lf 1098993765584724050) (lf 1892547) (lf 1892547)) (node (lf 3440961) (lf 7748479277853414228004) (lf 3440961) (lf 3440961))) (node (node (lf 1826971) (lf 864785690750451740) (lf 1826971) (lf 1826971)) (node (lf 1728707) (lf 738667311078342668) (lf 1728707) (lf 1728707)) (node (lf 16175194287) (lf 7674692286165279014920) (lf 16175194287) (lf 16175194287)) (node (lf 3342701) (lf 7453367404769078444074) (lf 3342701) (lf 3342701)))) (node (node (node (lf 7231862348606289805445) (lf 94568939520044) (lf 891816087560699964) (lf 7231862348606289805445)) (node (lf 3020201997) (lf 963864884700430380) (lf 3020201997) (lf 3020201997)) (node (lf 8781650092016033906830) (lf 1098983323445657636) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16846315707) (lf 9002902897670079692812) (lf 16846315707) (lf 16846315707))) (node (node (lf 3154239499) (lf 113262784528456) (lf 3154239499) (lf 3154239499)) (node (lf 7852236857) (lf 9150449851752004452406) (lf 7852236857) (lf 7852236857)) (node (lf 118211661586583) (lf 882810542942093372) (lf 118211661586583) (lf 118211661586583)) (node (lf 3293453) (lf 7748542319452104507412) (lf 3293453) (lf 3293453))) (node (node (lf 12416376981) (lf 9150368766067990708240) (lf 12416376981) (lf 12416376981)) (node (lf 4094124061) (lf 113256140849230) (lf 4094124061) (lf 4094124061)) (node (lf 1876133) (lf 7969624018563054534664) (lf 1876133) (lf 1876133)) (node (lf 3424585) (lf 9002902910864219226148) (lf 3424585) (lf 3424585))) (node (node (lf 12953329809) (lf 1080963973643681820) (lf 12953329809) (lf 12953329809)) (node (lf 98530627489893313900199942) (lf 76973062479884) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 7852679251) (lf 936823496532164616) (lf 7852679251) (lf 7852679251)) (node (lf 3375485) (lf 7969822200036403380274) (lf 3375485) (lf 3375485)))) (node (node (node (lf 40133315338245) (lf 927837191689322542) (lf 7674755369545411149892) (lf 40133315338245)) (node (lf 103365704188044) (lf 8855256906177794457646) (lf 103365704188044) (lf 103365704188044)) (node (lf 16174948559) (lf 105014501408806) (lf 16174948559) (lf 16174948559)) (node (lf 1007679) (lf 7969732111551181389844) (lf 1007679) (lf 1007679))) (node (node (lf 44531361882121) (lf 117660831187030) (lf 44531361882121) (lf 44531361882121)) (node (lf 93696104730988573316399126) (lf 9150449853951027707962) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 16711885015) (lf 945863680263340100) (lf 16711885015) (lf 16711885015)) (node (lf 3227941) (lf 9002758795676143108132) (lf 3227941) (lf 3227941))) (node (node (lf 972878685320429716) (lf 7600923328666862616592) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 105565801365676) (lf 666607518017028104) (lf 105565801365676) (lf 105565801365676)) (node (lf 1974501) (lf 7305649318299359805448) (lf 1974501) (lf 1974501)) (node (lf 3162451) (lf 6789203551122010554406) (lf 3162451) (lf 3162451))) (node (node (lf 56628003266567) (lf 1080977167783411740) (lf 56628003266567) (lf 56628003266567)) (node (lf 48933166964745) (lf 1004406080929234964) (lf 48933166964745) (lf 48933166964745)) (node (lf 8389566565) (lf 6272631652368769122316) (lf 8389566565) (lf 8389566565)) (node (lf 89619861569552) (lf 7969930286427460468786) (lf 89619861569552) (lf 89619861569552))))) (node (node (node (node (lf 1138823) (lf 1080953530431176720) (lf 9002893914660080746552) (lf 1138823)) (node (lf 101166211170440) (lf 819749695013699628) (lf 101166211170440) (lf 101166211170440)) (node (lf 1712331) (lf 1099000914557960212) (lf 1712331) (lf 1712331)) (node (lf 16577650871) (lf 765688909715030028) (lf 16577650871) (lf 16577650871))) (node (node (lf 9597722763) (lf 1080963977066709046) (lf 9002983994349209714758) (lf 9597722763)) (node (lf 7583834129) (lf 95663552004142) (lf 7583834129) (lf 7583834129)) (node (lf 1728709) (lf 882810542271004722) (lf 1728709) (lf 1728709)) (node (lf 8658067569) (lf 9002812830075578630164) (lf 8658067569) (lf 8658067569))) (node (node (lf 82814444134824463330082835) (lf 864770297587531792) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 16711622839) (lf 8855401031261475225664) (lf 16711622839) (lf 16711622839)) (node (lf 876647) (lf 972888576562495562) (lf 876647) (lf 876647)) (node (lf 3408183) (lf 7231952429390097743908) (lf 3408183) (lf 3408183))) (node (node (lf 221207) (lf 8855401004873196158992) (lf 221207) (lf 221207)) (node (lf 869299194305118368) (lf 945830694914506760) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 110016824881924623630630956) (lf 6936804508817045258248) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (node (lf 3408225) (lf 7231952432688632627242) (lf 3408225) (lf 3408225)))) (node (node (node (lf 2483200005) (lf 136352529055772) (lf 1098979471933669432) (lf 2483200005)) (node (lf 8633859947400709554314) (lf 864785694777147436) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 100949364644900102929465358) (lf 909832139095752740) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 17249018101) (lf 7674692288364302270476) (lf 17249018101) (lf 17249018101))) (node (node (lf 9887652997286160605194) (lf 927848738507571264) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 4094107699) (lf 1116988373153349678) (lf 4094107699) (lf 4094107699)) (node (lf 1098997070428668052) (lf 891813887665029176) (lf 1098997070428668052) (lf 1098997070428668052)) (node (lf 3219847) (lf 9002857866071852417044) (lf 3219847) (lf 3219847))) (node (node (lf 3691175955) (lf 8855211853688846254096) (lf 3691175955) (lf 3691175955)) (node (lf 138001260109995) (lf 117654187327560) (lf 138001260109995) (lf 138001260109995)) (node (lf 1990851) (lf 1098997069152944216) (lf 1990851) (lf 1990851)) (node (lf 3178821) (lf 7305793448880598712356) (lf 3178821) (lf 3178821))) (node (node (lf 1564815) (lf 1116987273641295900) (lf 1564815) (lf 1564815)) (node (lf 1459205866317692932) (lf 1004400582834143244) (lf 1459205866317692932) (lf 1459205866317692932)) (node (lf 16040911023) (lf 9002857859474782650376) (lf 16040911023) (lf 16040911023)) (node (lf 3482023) (lf 7969885246033140170794) (lf 3482023) (lf 3482023)))) (node (node (node (lf 4765048839) (lf 1116987276527599660) (lf 909830486070214716) (lf 4765048839)) (node (lf 7315234829) (lf 94564443177004) (lf 7315234829) (lf 7315234829)) (node (lf 44535523123217) (lf 1004400584578973734) (lf 44535523123217) (lf 44535523123217)) (node (lf 68727732084797) (lf 9002947933666353479692) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 9731956875) (lf 131952334995528) (lf 9731956875) (lf 9731956875)) (node (lf 4093943829) (lf 1080963973643829302) (lf 4093943829) (lf 4093943829)) (node (lf 9076798002144061472918) (lf 972882535489667132) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3391763) (lf 9002947938064399990804) (lf 3391763) (lf 3391763))) (node (node (lf 14564139159) (lf 7896026197850478526480) (lf 14564139159) (lf 14564139159)) (node (lf 4362575917) (lf 1080981565830070358) (lf 4362575917) (lf 4362575917)) (node (lf 6912794663) (lf 6567707497755597504520) (lf 6912794663) (lf 6912794663)) (node (lf 3244363) (lf 909817291930681380) (lf 3244363) (lf 3244363))) (node (node (lf 417827) (lf 1116994970222805020) (lf 417827) (lf 417827)) (node (lf 127008023109831) (lf 860277698713649172) (lf 127008023109831) (lf 127008023109831)) (node (lf 16846332147) (lf 9002983960264349253640) (lf 16846332147) (lf 16846332147)) (node (lf 3506557) (lf 7969840214434912895026) (lf 3506557) (lf 3506557)))) (node (node (node (lf 1188989884648439812) (lf 95668451147822) (lf 7969930296323065118788) (lf 1188989884648439812)) (node (lf 131403384971431) (lf 837765193034842158) (lf 131403384971431) (lf 131403384971431)) (node (lf 131955422773392) (lf 1098969576328912934) (lf 131955422773392) (lf 131955422773392)) (node (lf 2105595) (lf 6936723450620822208532) (lf 2105595) (lf 2105595))) (node (node (lf 82209907356971112272592904) (lf 117660831416406) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 135801968418983) (lf 1116994970222919738) (lf 135801968418983) (lf 135801968418983)) (node (lf 12765696389844703002650) (lf 1004421477313478724) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 3211559) (lf 7305676355290286866468) (lf 3211559) (lf 3211559))) (node (node (lf 1269787) (lf 8855301925681393827856) (lf 1269787) (lf 1269787)) (node (lf 12886450348) (lf 1004392885984198664) (lf 12886450348) (lf 12886450348)) (node (lf 1925227) (lf 738665112927502344) (lf 1925227) (lf 1925227)) (node (lf 3342675) (lf 7231952430489609371686) (lf 3342675) (lf 3342675))) (node (node (lf 12282355879) (lf 6443188252) (lf 12282355879) (lf 12282355879)) (node (lf 48933703852041) (lf 891794096455729172) (lf 48933703852041) (lf 48933703852041)) (node (lf 136355885498596) (lf 7231862344203410636812) (lf 136355885498596) (lf 136355885498596)) (node (lf 783715955024183312) (lf 9002983983354093436978) (lf 783715955024183312) (lf 783715955024183312)))))) (node (node (node (node (node (lf 155653) (lf 878304191582781456) (lf 7674692312553558081592) (lf 155653)) (node (lf 8486322024707295297670) (lf 136347764326428) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 50033081278475) (lf 1004417076045676564) (lf 50033081278475) (lf 50033081278475)) (node (lf 8121147447) (lf 7969732107153134878732) (lf 8121147447) (lf 8121147447))) (node (node (lf 1122439) (lf 1116999921649516590) (lf 972885278900027460) (lf 1122439)) (node (lf 1071961176664227982) (lf 837765196524503086) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 12470512453668770955282) (lf 882810541734133802) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 2056439) (lf 7231889370199221420052) (lf 2056439) (lf 2056439))) (node (node (lf 720655664502898824) (lf 13087244378) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 9076653868811560468630) (lf 963875879145504832) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 778327) (lf 1099000917779185732) (lf 778327) (lf 778327)) (node (lf 3195179) (lf 9002776810074652622884) (lf 3195179) (lf 3195179))) (node (node (lf 12550627475) (lf 79170877587472) (lf 12550627475) (lf 12550627475)) (node (lf 1581247) (lf 860288693024784392) (lf 1581247) (lf 1581247)) (node (lf 7449960523) (lf 6789167505832317108232) (lf 7449960523) (lf 7449960523)) (node (lf 3178841) (lf 7674692302657953431590) (lf 3178841) (lf 3178841)))) (node (node (node (lf 1597579) (lf 94568939094044) (lf 9002902921859335503928) (lf 1597579)) (node (lf 90068884532266470469812234) (lf 819749698503360556) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 1712325) (lf 1004400584444756004) (lf 1712325) (lf 1712325)) (node (lf 66528305946681) (lf 6936804511016068513804) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 13624270987) (lf 864793393975787578) (lf 9002983996548232970314) (lf 13624270987)) (node (lf 1466419) (lf 927837187193028654) (lf 1466419) (lf 1466419)) (node (lf 16443400341) (lf 1004418177570586674) (lf 16443400341) (lf 16443400341)) (node (lf 8658034753) (lf 7674674278363839266836) (lf 8658034753) (lf 8658034753))) (node (node (lf 12013723795) (lf 1080943082922541072) (lf 12013723795) (lf 12013723795)) (node (lf 1531963) (lf 1116998268757999680) (lf 1531963) (lf 1531963)) (node (lf 1892581) (lf 114356457824336) (lf 1892581) (lf 1892581)) (node (lf 3391803) (lf 7969822192339821985828) (lf 3391803) (lf 3391803))) (node (node (lf 1319063) (lf 1116971880478933008) (lf 1319063) (lf 1319063)) (node (lf 565315) (lf 122604674187272) (lf 565315) (lf 565315)) (node (lf 1957999) (lf 7748461248061741924360) (lf 1957999) (lf 1957999)) (node (lf 3539297) (lf 828755797172748330) (lf 3539297) (lf 3539297)))) (node (node (node (lf 13221568645) (lf 864785697394393132) (lf 7969876248729490063420) (lf 13221568645)) (node (lf 4094009387) (lf 1116987273641525292) (lf 4094009387) (lf 4094009387)) (node (lf 114912858267791) (lf 945846088077295652) (lf 114912858267791) (lf 114912858267791)) (node (lf 17249018041) (lf 7969876222341210996748) (lf 17249018041) (lf 17249018041))) (node (node (lf 9731940485) (lf 107215269396544) (lf 9731940485) (lf 9731940485)) (node (lf 4094058517) (lf 7084387493895012302902) (lf 4094058517) (lf 4094058517)) (node (lf 48934106488855) (lf 972882535221231672) (lf 48934106488855) (lf 48934106488855)) (node (lf 3211529) (lf 7969876226739257507860) (lf 3211529) (lf 3211529))) (node (node (lf 1761431) (lf 7084333429808762830864) (lf 1761431) (lf 1761431)) (node (lf 9224227823600260169882) (lf 131948912312392) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 7315693637) (lf 5460866824533992112136) (lf 7315693637) (lf 7315693637)) (node (lf 3342661) (lf 882795694166409252) (lf 3342661) (lf 3342661))) (node (node (lf 4362346525) (lf 927837185984806940) (lf 4362346525) (lf 4362346525)) (node (lf 1613957) (lf 882782499154460684) (lf 1613957) (lf 1613957)) (node (lf 8657969261) (lf 9002893888271801679880) (lf 8657969261) (lf 8657969261)) (node (lf 3375481) (lf 972870985248866346) (lf 3375481) (lf 3375481)))) (node (node (node (lf 11208351879) (lf 878301994572759086) (lf 972880880853516348) (lf 11208351879)) (node (lf 95119232770189) (lf 9150666019036560490540) (lf 95119232770189) (lf 95119232770189)) (node (lf 53331750363153) (lf 882796792805621798) (lf 53331750363153) (lf 53331750363153)) (node (lf 14020102025499227619388) (lf 6789140490831622602772) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 13892706443) (lf 113260637192270) (lf 13892706443) (lf 13892706443)) (node (lf 11363716799950965997588) (lf 8855401025763917086774) (lf 11363716799950965997588) (lf 11363716799950965997588)) (node (lf 66526426882121) (lf 1004411581708681284) (lf 66526426882121) (lf 66526426882121)) (node (lf 3359007) (lf 6789149506826970382372) (lf 3359007) (lf 3359007))) (node (node (lf 14563844233) (lf 7084387473004291375120) (lf 14563844233) (lf 14563844233)) (node (lf 68723839311901) (lf 1117024657037197408) (lf 68723839311901) (lf 68723839311901)) (node (lf 16040911047) (lf 7969660047360073564168) (lf 16040911047) (lf 16040911047)) (node (lf 3457359) (lf 9002947946860493013028) (lf 3457359) (lf 3457359))) (node (node (lf 1351717) (lf 1080969471201902620) (lf 1351717) (lf 1351717)) (node (lf 1035945575395639430) (lf 1004393986301149204) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16846315731) (lf 7231790286609372577804) (lf 16846315731) (lf 16846315731)) (node (lf 3441023) (lf 7969876243231931924530) (lf 3441023) (lf 3441023))))) (node (node (node (node (lf 155659) (lf 107212047974416) (lf 9002857885863061717048) (lf 155659)) (node (lf 12416508041) (lf 783720897994670124) (lf 12416508041) (lf 12416508041)) (node (lf 12175328519691862294538) (lf 972858889748545556) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 16712130791) (lf 6936723446222775697420) (lf 16712130791) (lf 16712130791))) (node (node (lf 1138699) (lf 864791194952532022) (lf 9002920943954426413126) (lf 1138699)) (node (lf 7583686701) (lf 864786792007073838) (lf 7583686701) (lf 7583686701)) (node (lf 16309182611) (lf 105014769844266) (lf 16309182611) (lf 16309182611)) (node (lf 2023647) (lf 6789203541226405904404) (lf 2023647) (lf 2023647))) (node (node (lf 936836693155233928) (lf 13087244384) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 66524816023607) (lf 1116998268757803072) (lf 66524816023607) (lf 66524816023607)) (node (lf 12987084341976450662480) (lf 1004421477447696454) (lf 12987084341976450662480) (lf 12987084341976450662480)) (node (lf 3211569) (lf 7305712384087305895972) (lf 3211569) (lf 3211569))) (node (node (lf 18143888187405) (lf 79173159288848) (lf 18143888187405) (lf 18143888187405)) (node (lf 1581121) (lf 882810539452432392) (lf 1581121) (lf 1581121)) (node (lf 16040943787) (lf 6789203534629336137736) (lf 16040943787) (lf 16040943787)) (node (lf 3342681) (lf 7969876236634862157862) (lf 3342681) (lf 3342681)))) (node (node (node (lf 872488965) (lf 105564055535644) (lf 9002920936257845018680) (lf 872488965)) (node (lf 102815948431499) (lf 864785691287486508) (lf 102815948431499) (lf 102815948431499)) (node (lf 114362766885004) (lf 1004406082002976804) (lf 114362766885004) (lf 114362766885004)) (node (lf 13872496543863466033208) (lf 7674674273965792755724) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 7453250302387237781643) (lf 107214866694202) (lf 1098997064119713880) (lf 7453250302387237781643)) (node (lf 133602945163411) (lf 8855401021365870575662) (lf 133602945163411) (lf 133602945163411)) (node (lf 16443449541) (lf 1098983324385181746) (lf 16443449541) (lf 16443449541)) (node (lf 17249018097) (lf 9002839851673342902292) (lf 17249018097) (lf 17249018097))) (node (node (lf 14161436819) (lf 6715389541134645952528) (lf 14161436819) (lf 14161436819)) (node (lf 94905178124558541550665754) (lf 1116998269026631744) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1876131) (lf 972892974609006674) (lf 1876131) (lf 1876131)) (node (lf 3350935) (lf 7305757420083579682852) (lf 3350935) (lf 3350935))) (node (node (lf 1269911) (lf 1116971880747565072) (lf 1269911) (lf 1269911)) (node (lf 1614019) (lf 860268902083624972) (lf 1614019) (lf 1614019)) (node (lf 16175194347) (lf 7231970428395444469768) (lf 16175194347) (lf 16175194347)) (node (lf 3178861) (lf 7674692304856976687146) (lf 3178861) (lf 3178861)))) (node (node (node (lf 11074183301) (lf 927848737165393964) (lf 7674737350748855124028) (lf 11074183301)) (node (lf 59926403964965) (lf 8855364991469339918380) (lf 59926403964965) (lf 59926403964965)) (node (lf 8191291231262545068174) (lf 1004421475165995044) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 8389615707) (lf 7674737324360576057356) (lf 8389615707) (lf 8389615707))) (node (node (lf 1171471) (lf 1116999922857476160) (lf 1171471) (lf 1171471)) (node (lf 7852154901) (lf 7896071254737473241142) (lf 7852154901) (lf 7852154901)) (node (lf 119311441748167) (lf 1098983324787834936) (lf 119311441748167) (lf 119311441748167)) (node (lf 3178765) (lf 7674737328758622568468) (lf 3178765) (lf 3178765))) (node (node (lf 14429642887) (lf 783705506039840784) (lf 14429642887) (lf 14429642887)) (node (lf 35738222026781) (lf 131949717749832) (lf 35738222026781) (lf 35738222026781)) (node (lf 6778560549) (lf 6936606350433440595976) (lf 6778560549) (lf 6778560549)) (node (lf 3260743) (lf 7748524313849688014884) (lf 3260743) (lf 3260743))) (node (node (lf 6510092321) (lf 95665833492508) (lf 6510092321) (lf 6510092321)) (node (lf 43435608825863) (lf 945832893937762316) (lf 43435608825863) (lf 43435608825863)) (node (lf 17248952529) (lf 9002902895471056437256) (lf 17248952529) (lf 17248952529)) (node (lf 3539321) (lf 7305739413381651562546) (lf 3539321) (lf 3539321)))) (node (node (node (lf 13356032135) (lf 878307492130979886) (lf 7969885260326791331908) (lf 13356032135)) (node (lf 103365704237220) (lf 7084369475098456277038) (lf 103365704237220) (lf 103365704237220)) (node (lf 12396644407632502259728) (lf 945847187588923430) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 1056863) (lf 7453223277486374420500) (lf 1056863) (lf 1056863))) (node (node (lf 7600842263877932630150) (lf 1117005970372755534) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 93696104730989123407855654) (lf 864793387868880954) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1549304248956297288) (lf 936856487451033668) (lf 1549304248956297288) (lf 1549304248956297288)) (node (lf 3522847) (lf 7674593222366639472676) (lf 3522847) (lf 3522847))) (node (node (lf 14564139145) (lf 8855274904083629555728) (lf 14564139145) (lf 14564139145)) (node (lf 68723570745373) (lf 12818677855) (lf 68723570745373) (lf 68723570745373)) (node (lf 15503777959) (lf 6789140484234552836104) (lf 15503777959) (lf 15503777959)) (node (lf 3244369) (lf 972867686713983012) (lf 3244369) (lf 3244369))) (node (node (lf 1026915284114751620) (lf 131948912115740) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 40136939708425) (lf 860288693830090772) (lf 40136939708425) (lf 40136939708425)) (node (lf 2007157) (lf 7969660049559096819724) (lf 2007157) (lf 2007157)) (node (lf 107213926793251) (lf 9002902918560800620594) (lf 107213926793251) (lf 107213926793251))))) (node (node (node (node (lf 1138821) (lf 107212048121872) (lf 7748515317645549535288) (lf 1138821)) (node (lf 1515685) (lf 9150368781461153497132) (lf 1515685) (lf 1515685)) (node (lf 129206509461643) (lf 122605479493652) (lf 129206509461643) (lf 129206509461643)) (node (lf 16577880247) (lf 6789167508031340363788) (lf 16577880247) (lf 16577880247))) (node (node (lf 5033271307) (lf 963877534855512118) (lf 9002947965552190685254) (lf 5033271307)) (node (lf 4362444817) (lf 864786794288775214) (lf 4362444817) (lf 4362444817)) (node (lf 14564352197) (lf 1004403883919212594) (lf 14564352197) (lf 14564352197)) (node (lf 9445859000902036996286) (lf 7674647256766074994708) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 5570224147) (lf 136352529088632) (lf 5570224147) (lf 5570224147)) (node (lf 136902151184567) (lf 9150512907644345892928) (lf 136902151184567) (lf 136902151184567)) (node (lf 843877) (lf 1099000917913403462) (lf 843877) (lf 843877)) (node (lf 3391797) (lf 801730900873592868) (lf 3391797) (lf 3391797))) (node (node (lf 10478020867438799912972) (lf 9150512881256066826256) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 8657575993) (lf 1004411577682149384) (lf 8657575993) (lf 8657575993)) (node (lf 1126030764498567338) (lf 7969795155348894924808) (lf 1126030764498567338) (lf 1126030764498567338)) (node (lf 3539291) (lf 972868786225610790) (lf 3539291) (lf 3539291)))) (node (node (node (lf 1409392645) (lf 117660831105052) (lf 9002947957855609290808) (lf 1409392645)) (node (lf 129205167022219) (lf 864785692898099244) (lf 129205167022219) (lf 129205167022219)) (node (lf 44535523139599) (lf 891817740586237988) (lf 44535523139599) (lf 44535523139599)) (node (lf 136905775554777) (lf 9002839847275296391180) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 24740957921293) (lf 105564055601216) (lf 24740957921293) (lf 24740957921293)) (node (lf 1089971177395601554) (lf 1080959575597465646) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 1613973) (lf 882810542673657912) (lf 1613973) (lf 1613973)) (node (lf 3162371) (lf 7674692292762348781588) (lf 3162371) (lf 3162371))) (node (node (lf 1220755) (lf 7600833256674315042832) (lf 1220755) (lf 1220755)) (node (lf 138001394393267) (lf 1080977167783411784) (lf 138001394393267) (lf 138001394393267)) (node (lf 1892515) (lf 1099000918718709842) (lf 1892515) (lf 1892515)) (node (lf 3506497) (lf 7969840206738331500580) (lf 3506497) (lf 3506497))) (node (node (lf 1237135) (lf 94562832187420) (lf 1237135) (lf 1237135)) (node (lf 1613893) (lf 1004392886252634124) (lf 1613893) (lf 1613893)) (node (lf 16040943823) (lf 7748479262460251439112) (lf 16040943823) (lf 16040943823)) (node (lf 3285391) (lf 7674728333653995716650) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1105927) (lf 107213927219244) (lf 9002902924058358759484) (lf 1105927)) (node (lf 7315234853) (lf 8855401020266358947884) (lf 7315234853) (lf 7315234853)) (node (lf 1712209) (lf 1098968476817285156) (lf 1712209) (lf 1712209)) (node (lf 16846250171) (lf 7969903243938975268876) (lf 16846250171) (lf 16846250171))) (node (node (lf 5301723147) (lf 117660831105096) (lf 5301723147) (lf 5301723147)) (node (lf 3825508373) (lf 864791192335286326) (lf 3825508373) (lf 3825508373)) (node (lf 9076798002144061571270) (lf 882808887433527356) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3326221) (lf 7969903248337021779988) (lf 3326221) (lf 3326221))) (node (node (lf 14563860629) (lf 783705508321542160) (lf 14563860629) (lf 14563860629)) (node (lf 8389107771) (lf 1080977167783559246) (lf 8389107771) (lf 8389107771)) (node (lf 16443547813) (lf 630578721870413832) (lf 16443547813) (lf 16443547813)) (node (lf 3457353) (lf 7674755351953225105444) (lf 3457353) (lf 3457353))) (node (node (lf 303139) (lf 864793387331960860) (lf 303139) (lf 303139)) (node (lf 98531217785703672605851654) (lf 1098983321835044876) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7852679219) (lf 9002947931467330224136) (lf 7852679219) (lf 7852679219)) (node (lf 3391869) (lf 9002839868166017318962) (lf 3391869) (lf 3391869)))) (node (node (node (lf 1188959098322862084) (lf 963865988708352046) (lf 7969903274725300846660) (lf 1188959098322862084)) (node (lf 1433647) (lf 9150404811357684154414) (lf 1433647) (lf 1433647)) (node (lf 14027448465) (lf 91266713640998) (lf 14027448465) (lf 14027448465)) (node (lf 974943) (lf 738671709997269012) (lf 974943) (lf 974943))) (node (node (lf 5435957261) (lf 1080981569252753494) (lf 5435957261) (lf 5435957261)) (node (lf 101717107957927) (lf 864793391358541882) (lf 101717107957927) (lf 101717107957927)) (node (lf 2040025) (lf 1004418178778546244) (lf 2040025) (lf 2040025)) (node (lf 3309861) (lf 6789167521225479897124) (lf 3309861) (lf 3309861))) (node (node (lf 972878684649324680) (lf 7896071233846752313360) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 12886450362) (lf 1004384089891045384) (lf 12886450362) (lf 12886450362)) (node (lf 2040037) (lf 7453223270889304653832) (lf 2040037) (lf 2040037)) (node (lf 3195219) (lf 6936777503711955402790) (lf 3195219) (lf 3195219))) (node (node (lf 10846928735012479320070) (lf 113258019799068) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 48933703852101) (lf 882810540257738772) (lf 48933703852101) (lf 48933703852101)) (node (lf 13724936103172250681444) (lf 6567779557548658819084) (lf 13724936103172250681444) (lf 13724936103172250681444)) (node (lf 107212047613968) (lf 9002947954557074407474) (lf 107212047613968) (lf 107212047613968))))) (node (node (node (node (lf 1204359) (lf 1080971122617221136) (lf 7453376419664914595896) (lf 1204359)) (node (lf 1400875) (lf 7896026213243641315372) (lf 1400875) (lf 1400875)) (node (lf 14027415693) (lf 860278799299035172) (lf 14027415693) (lf 14027415693)) (node (lf 9150697582724241866934) (lf 6789203536828359393292) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 10403029131) (lf 1080971125167358006) (lf 1098987168515063878) (lf 10403029131)) (node (lf 1369129474180087824) (lf 95663954657326) (lf 1369129474180087824) (lf 1369129474180087824)) (node (lf 2007251) (lf 882803389875388466) (lf 2007251) (lf 2007251)) (node (lf 8658067553) (lf 6936804515414115024916) (lf 8658067553) (lf 8658067553))) (node (node (lf 10134659219) (lf 79169669267472) (lf 10134659219) (lf 10134659219)) (node (lf 1581241) (lf 9150548936441364922432) (lf 1581241) (lf 1581241)) (node (lf 942183) (lf 111057922941002) (lf 942183) (lf 942183)) (node (lf 3424567) (lf 7305739405685070168100) (lf 3424567) (lf 3424567))) (node (node (lf 221199) (lf 9150548910053085855760) (lf 221199) (lf 221199)) (node (lf 1153027620231151800) (lf 1004418174752014344) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 13429734148749317144620) (lf 7231952413996934955016) (lf 13429734148749317144620) (lf 13429734148749317144620)) (node (lf 3440993) (lf 7305739408983605051434) (lf 3440993) (lf 3440993)))) (node (node (node (lf 4630683653) (lf 13087244316) (lf 7305793462074738245692) (lf 4630683653)) (node (lf 8633913990596238000266) (lf 927836086473392172) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 100949364644900102929432590) (lf 909817291058266148) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 141303956283609) (lf 7748479264659274694668) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 9887652997285959254020) (lf 963875884313002048) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 3825623077) (lf 95665833902126) (lf 3825623077) (lf 3825623077)) (node (lf 1761367) (lf 1004411580903374904) (lf 1761367) (lf 1761367)) (node (lf 3285391) (lf 7305793440084505690132) (lf 3285391) (lf 3285391))) (node (node (lf 5838921751) (lf 9150359758868735950864) (lf 5838921751) (lf 5838921751)) (node (lf 7010609527555859234970) (lf 1080981565829988424) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1990819) (lf 1098997064119607384) (lf 1990819) (lf 1990819)) (node (lf 3195205) (lf 7453367401470543560740) (lf 3195205) (lf 3195205))) (node (node (lf 1826959) (lf 94566321848348) (lf 1826959) (lf 1826959)) (node (lf 11953940559313576148996) (lf 860288693293219852) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 16040714415) (lf 7305793433487435923464) (lf 16040714415) (lf 16040714415)) (node (lf 3506545) (lf 9002902914162754109482) (lf 3506545) (lf 3506545)))) (node (node (node (lf 9597689991) (lf 1116999921515298860) (lf 7969930291925018607676) (lf 9597689991)) (node (lf 59927477723173) (lf 1080958476085837868) (lf 59927477723173) (lf 59927477723173)) (node (lf 62128917192783) (lf 860288695038050342) (lf 62128917192783) (lf 62128917192783)) (node (lf 68727732019261) (lf 9002956940865608237068) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 9731956871) (lf 131954482479176) (lf 9731956871) (lf 9731956871)) (node (lf 7852236837) (lf 1116992771199664182) (lf 7852236837) (lf 7852236837)) (node (lf 9076798001593970114710) (lf 105015977803836) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3375389) (lf 7969939277134040809492) (lf 3375389) (lf 3375389))) (node (node (lf 10805747849) (lf 819734303461523472) (lf 10805747849) (lf 10805747849)) (node (lf 4362575901) (lf 1117010363385905238) (lf 4362575901) (lf 4362575901)) (node (lf 1958119) (lf 6789068426640514777096) (lf 1958119) (lf 1958119)) (node (lf 3260747) (lf 9002920925262728740900) (lf 3260747) (lf 3260747))) (node (node (lf 1351843) (lf 102262903357468) (lf 1351843) (lf 1351843)) (node (lf 118211393151111) (lf 738671709124853780) (lf 118211393151111) (lf 118211393151111)) (node (lf 16443662547) (lf 1098953083654602760) (lf 16443662547) (lf 16443662547)) (node (lf 3539325) (lf 846774593728774194) (lf 3539325) (lf 3539325)))) (node (node (node (lf 1188989885118226438) (lf 107214061436974) (lf 936856481880997956) (lf 1188989885118226438)) (node (lf 131403384971407) (lf 7896044228741662457902) (lf 131403384971407) (lf 131403384971407)) (node (lf 1728595) (lf 1099000915765919782) (lf 1728595) (lf 1728595)) (node (lf 2105591) (lf 7231871355800711905300) (lf 2105591) (lf 2105591))) (node (node (lf 114908697059469) (lf 10939531354) (lf 114908697059469) (lf 114908697059469)) (node (lf 7010591510958326464662) (lf 102262903472186) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 12765696389844702937114) (lf 107764958199876) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 3227943) (lf 7674611236765148987428) (lf 3227943) (lf 3227943))) (node (node (lf 1946378259) (lf 9150449830861283524624) (lf 1946378259) (lf 1946378259)) (node (lf 532543) (lf 860278797419986952) (lf 532543) (lf 532543)) (node (lf 7449976939) (lf 9002749773083725561864) (lf 7449976939) (lf 7449976939)) (node (lf 3359063) (lf 7674674288259443916838) (lf 3359063) (lf 3359063))) (node (node (lf 11745419399) (lf 131948912312348) (lf 11745419399) (lf 11745419399)) (node (lf 12101460473106039095304) (lf 1004411578487455764) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 2023543) (lf 7305649320498383061004) (lf 2023543) (lf 2023543)) (node (lf 878297594512916496) (lf 1098976173398786098) (lf 878297594512916496) (lf 878297594512916496)))))) (node (node (node (node (node (lf 286725) (lf 864780748316999696) (lf 7748479288848530505784) (lf 286725)) (node (lf 12416508069) (lf 6715398563727063498796) (lf 12416508069) (lf 12416508069)) (node (lf 12175328519692063694914) (lf 945837291984273428) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 7986798679) (lf 738667311950757900) (lf 7986798679) (lf 7986798679))) (node (node (lf 9731907717) (lf 95668451377198) (lf 9002983993249698086980) (lf 9731907717)) (node (lf 8781505959233624260750) (lf 864786790799114286) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 102158438020456222074355730) (lf 882798991828877354) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 2056431) (lf 7305676346494193844244) (lf 2056431) (lf 2056431))) (node (node (lf 7674566190327676371080) (lf 131952334995552) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 1515577) (lf 105559156654144) (lf 1515577) (lf 1515577)) (node (lf 778319) (lf 936857580520210502) (lf 778319) (lf 778319)) (node (lf 3244331) (lf 6789203550022498926628) (lf 3244331) (lf 3244331))) (node (node (lf 12550627467) (lf 79171280240656) (lf 12550627467) (lf 12550627467)) (node (lf 1564859) (lf 828737104602660872) (lf 1564859) (lf 1564859)) (node (lf 8255266891) (lf 6936741458422261956616) (lf 8255266891) (lf 8255266891)) (node (lf 3211609) (lf 846767996659007526) (lf 3211609) (lf 3211609)))) (node (node (node (lf 1597587) (lf 107213926793244) (lf 7674755362948341383224) (lf 1597587)) (node (lf 102816082665643) (lf 7084387488397454164012) (lf 102816082665643) (lf 102816082665643)) (node (lf 14027366541) (lf 860288694903832612) (lf 14027366541) (lf 14027366541)) (node (lf 13872528070710259515480) (lf 7231952416195958210572) (lf 13872528070710259515480) (lf 13872528070710259515480))) (node (node (lf 11476885643) (lf 107214866546746) (lf 972891875969794128) (lf 11476885643)) (node (lf 3959873587) (lf 9150512897748741242926) (lf 3959873587) (lf 3959873587)) (node (lf 1777861) (lf 972882534818578482) (lf 1777861) (lf 1777861)) (node (lf 8657969249) (lf 7748461254658811691028) (lf 8657969249) (lf 8657969249))) (node (node (lf 14161207443) (lf 1116971880478375952) (lf 14161207443) (lf 14161207443)) (node (lf 33539064487979) (lf 105561438552128) (lf 33539064487979) (lf 33539064487979)) (node (lf 1925349) (lf 1098992666073096272) (lf 1925349) (lf 1925349)) (node (lf 3440955) (lf 828752498637864996) (lf 3440955) (lf 3440955))) (node (node (lf 1319055) (lf 79173159485456) (lf 1319055) (lf 1319055)) (node (lf 581699) (lf 1098983321566609416) (lf 581699) (lf 581699)) (node (lf 7584211023) (lf 7969822176946659196936) (lf 7584211023) (lf 7584211023)) (node (lf 3162467) (lf 7231970447087142141994) (lf 3162467) (lf 3162467)))) (node (node (node (lf 10000375941) (lf 878307491996762156) (lf 882808888305942588) (lf 10000375941)) (node (lf 3020251149) (lf 94566322077740) (lf 3020251149) (lf 3020251149)) (node (lf 131405532717255) (lf 1004418176631062564) (lf 131405532717255) (lf 131405532717255)) (node (lf 16711884985) (lf 882782500026875916) (lf 16711884985) (lf 16711884985))) (node (node (lf 11611021453) (lf 1080969474624847936) (lf 11611021453) (lf 11611021453)) (node (lf 7852236851) (lf 837769591081353270) (lf 7852236851) (lf 7852236851)) (node (lf 65426781003799) (lf 1004421476508172344) (lf 65426781003799) (lf 65426781003799)) (node (lf 3227913) (lf 882786898073387028) (lf 3227913) (lf 3227913))) (node (node (lf 12282159251) (lf 783705504831881232) (lf 12282159251) (lf 12282159251)) (node (lf 1548349) (lf 136347495694408) (lf 1548349) (lf 1548349)) (node (lf 7315693605) (lf 6051162634893771505672) (lf 7315693605) (lf 7315693605)) (node (lf 3162439) (lf 9002893903664964468772) (lf 3162439) (lf 3162439))) (node (node (lf 6509830173) (lf 95663954444316) (lf 6509830173) (lf 6509830173)) (node (lf 1630279) (lf 891789698409218060) (lf 1630279) (lf 1630279)) (node (lf 7584194641) (lf 7674737322161552801800) (lf 7584194641) (lf 7584194641)) (node (lf 3424633) (lf 9002983978956046925866) (lf 3424633) (lf 3424633)))) (node (node (node (lf 13355835527) (lf 837765199141748782) (lf 9002983988851651575868) (lf 13355835527)) (node (lf 103915460059277) (lf 1080958476891324460) (lf 103915460059277) (lf 103915460059277)) (node (lf 62127843385361) (lf 1004410480183771174) (lf 62127843385361) (lf 62127843385361)) (node (lf 14020102025499227553852) (lf 6936714443421567451156) (lf 14020102025499227553852) (lf 14020102025499227553852))) (node (node (lf 11745222791) (lf 113262784675918) (lf 11745222791) (lf 11745222791)) (node (lf 1499191) (lf 9150548930943806783542) (lf 1499191) (lf 1499191)) (node (lf 66526963769417) (lf 909834889686761540) (lf 66526963769417) (lf 66526963769417)) (node (lf 3408159) (lf 6936723459416915230756) (lf 3408159) (lf 3408159))) (node (node (lf 14564139157) (lf 837748700360425488) (lf 14564139157) (lf 14564139157)) (node (lf 4094009373) (lf 131949717749856) (lf 4094009373) (lf 4094009373)) (node (lf 16040911015) (lf 9002677715489687502856) (lf 16040911015) (lf 16040911015)) (node (lf 3490127) (lf 7969939285930133831716) (lf 3490127) (lf 3490127))) (node (node (lf 10773348923200854310916) (lf 1116998268757737500) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 8486466157489704943750) (lf 860280997248581652) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16846315699) (lf 7305577262904345001996) (lf 16846315699) (lf 16846315699)) (node (lf 3473791) (lf 882803390747803698) (lf 3473791) (lf 3473791))))) (node (node (node (node (lf 548875) (lf 927831143100301328) (lf 7305793459875714990136) (lf 548875)) (node (lf 1515687) (lf 7895990184446622285868) (lf 1515687) (lf 1515687)) (node (lf 99740291233317385788735498) (lf 1004421474092253204) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16712130775) (lf 7969741114352389636108) (lf 16712130775) (lf 16712130775))) (node (node (lf 1006739467) (lf 878307492667850806) (lf 7748569368537659473990) (lf 1006739467)) (node (lf 4362461201) (lf 864786792409727022) (lf 4362461201) (lf 4362461201)) (node (lf 133605092909203) (lf 1098971775352168490) (lf 133605092909203) (lf 133605092909203)) (node (lf 2023615) (lf 6936777493816350752788) (lf 2023615) (lf 2023615))) (node (node (lf 936836693155217544) (lf 1117024659922944112) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 8120705081) (lf 105561438355520) (lf 8120705081) (lf 8120705081)) (node (lf 12987084341976450662432) (lf 108858899685446) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 3244337) (lf 7674647265562168016932) (lf 3244337) (lf 3244337))) (node (node (lf 33537050976269) (lf 7896134284241535614992) (lf 33537050976269) (lf 33537050976269)) (node (lf 4362575929) (lf 882780300131205128) (lf 4362575929) (lf 4362575929)) (node (lf 16846250187) (lf 6936777487219280986120) (lf 16846250187) (lf 16846250187)) (node (lf 3359067) (lf 882796793678037030) (lf 3359067) (lf 3359067)))) (node (node (node (lf 1409359877) (lf 107215269134364) (lf 7748569360841078079544) (lf 1409359877)) (node (lf 129205167038635) (lf 7600923344060025405484) (lf 129205167038635) (lf 129205167038635)) (node (lf 1695823) (lf 882810541331480612) (lf 1695823) (lf 1695823)) (node (lf 13872528070710259286072) (lf 7748461250260765179916) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 1155085) (lf 1080966176089964602) (lf 1155085) (lf 1155085)) (node (lf 133603213598867) (lf 9150548926545760272430) (lf 133603213598867) (lf 133603213598867)) (node (lf 14564237461) (lf 1099000916571226162) (lf 14564237461) (lf 14564237461)) (node (lf 17249018049) (lf 7231970434992514236436) (lf 17249018049) (lf 17249018049))) (node (node (lf 7748434236364146507923) (lf 6862963493724590800912) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 94905178124558541550600218) (lf 963883575726948424) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1925351) (lf 115455969452114) (lf 1925351) (lf 1925351)) (node (lf 3375425) (lf 7453331372673524531236) (lf 3375425) (lf 3375425))) (node (node (lf 1269903) (lf 783720896249823260) (lf 1269903) (lf 1269903)) (node (lf 1630403) (lf 666609717040283660) (lf 1630403) (lf 1630403)) (node (lf 16175194343) (lf 7305757404690416893960) (lf 16175194343) (lf 16175194343)) (node (lf 3244397) (lf 846770195682263082) (lf 3244397) (lf 3244397)))) (node (node (node (lf 13221666949) (lf 963877534184423468) (lf 7748524327043827548220) (lf 13221666949)) (node (lf 59926403964941) (lf 9150512896649229615148) (lf 59926403964941) (lf 59926403964941)) (node (lf 8781650092566125297806) (lf 105014367191076) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 8389615675) (lf 7969885229540465754124) (lf 8389615675) (lf 8389615675))) (node (node (lf 3154255887) (lf 105564056027200) (lf 3154255887) (lf 3154255887)) (node (lf 4094107685) (lf 864791190456238134) (lf 4094107685) (lf 4094107685)) (node (lf 135804250415303) (lf 1098979471933562936) (lf 135804250415303) (lf 135804250415303)) (node (lf 3195149) (lf 7969885233938512265236) (lf 3195149) (lf 3195149))) (node (node (lf 14429905047) (lf 783705506442493968) (lf 14429905047) (lf 14429905047)) (node (lf 68723839311931) (lf 136347764326472) (lf 68723839311931) (lf 68723839311931)) (node (lf 2007269) (lf 7231754255613330292744) (lf 2007269) (lf 2007269)) (node (lf 3293511) (lf 7969885242734605287460) (lf 3293511) (lf 3293511))) (node (node (lf 1319057) (lf 864791188308672540) (lf 1319057) (lf 1319057)) (node (lf 47834057990151) (lf 972882532268441612) (lf 47834057990151) (lf 47834057990151)) (node (lf 140753663541456) (lf 7969903241739952013320) (lf 140753663541456) (lf 140753663541456)) (node (lf 3187075) (lf 7674674294856513683506) (lf 3187075) (lf 3187075)))) (node (node (node (lf 7305658333200028598407) (lf 95668450951214) (lf 891820485607211076) (lf 7305658333200028598407)) (node (lf 95119165653132) (lf 7896026214343152943150) (lf 95119165653132) (lf 95119165653132)) (node (lf 12396716465226540187664) (lf 972882534013272102) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 1007735) (lf 7674584206371291693076) (lf 1007735) (lf 1007735))) (node (node (lf 1187857) (lf 113262784905294) (lf 1187857) (lf 1187857)) (node (lf 93696104730989123407855638) (lf 864793389479493690) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 16711885015) (lf 936856481008582724) (lf 16711885015) (lf 16711885015)) (node (lf 3178789) (lf 7969741127546529169444) (lf 3178789) (lf 3178789))) (node (node (lf 828750302433935496) (lf 9150422809263519252496) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 106115557187757) (lf 860264503768612872) (lf 106115557187757) (lf 106115557187757)) (node (lf 1974503) (lf 6936714436824497684488) (lf 1974503) (lf 1974503)) (node (lf 3293521) (lf 9002983975657512042532) (lf 3293521) (lf 3293521))) (node (node (lf 1368103) (lf 136347495497756) (lf 1368103) (lf 1368103)) (node (lf 48933703852103) (lf 1004403881905946644) (lf 48933703852103) (lf 48933703852103)) (node (lf 68727597867123) (lf 666609717912698892) (lf 68727597867123) (lf 68727597867123)) (node (lf 107215269134371) (lf 7969903264829696196658) (lf 107215269134371) (lf 107215269134371))))) (node (node (node (node (lf 1204357) (lf 89619862126608) (lf 7969876246530466807864) (lf 1204357)) (node (lf 1351817) (lf 783720901484331052) (lf 1351817) (lf 1351817)) (node (lf 1053955576127045770) (lf 1098983322371915796) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 16577781975) (lf 6936741460621285212172) (lf 16577781975) (lf 16577781975))) (node (node (lf 2885804043) (lf 107214598258742) (lf 9002956972751445442630) (lf 2885804043)) (node (lf 7583834157) (lf 927837185985019950) (lf 7583834157) (lf 7583834157)) (node (lf 16443449555) (lf 860290894866645042) (lf 16443449555) (lf 16443449555)) (node (lf 2105473) (lf 7748434233061047418900) (lf 2105473) (lf 2105473))) (node (node (lf 5570256915) (lf 774698303697944592) (lf 5570256915) (lf 5570256915)) (node (lf 1515703) (lf 927847084676726848) (lf 1515703) (lf 1515703)) (node (lf 876645) (lf 936859779543466058) (lf 876645) (lf 876645)) (node (lf 3424565) (lf 9002812838871671652388) (lf 3424565) (lf 3424565))) (node (node (lf 270359) (lf 927820696397660176) (lf 270359) (lf 270359)) (node (lf 96718788228421268288241696) (lf 909801897895477256) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 68727060930667) (lf 801715507710803976) (lf 68727060930667) (lf 68727060930667)) (node (lf 3318163) (lf 6936777505910978658346) (lf 3318163) (lf 3318163)))) (node (node (node (lf 2483134469) (lf 13087014940) (lf 972878681830260792) (lf 2483134469)) (node (lf 6862972516324592599178) (lf 8855301941074556616748) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 43435743043599) (lf 891802892548751396) (lf 43435743043599) (lf 43435743043599)) (node (lf 16712130777) (lf 7231970430594467725324) (lf 16712130777) (lf 16712130777))) (node (node (lf 9887580933094851559428) (lf 107215269199936) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 1089973376418857106) (lf 95665833852974) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 2007189) (lf 882806688410271800) (lf 2007189) (lf 2007189)) (node (lf 3187075) (lf 7969840197942238478356) (lf 3187075) (lf 3187075))) (node (node (lf 1220741) (lf 7895981161854204739600) (lf 1220741) (lf 1220741)) (node (lf 103916399583387) (lf 1117005965339246664) (lf 103916399583387) (lf 103916399583387)) (node (lf 1990891) (lf 118760074477656) (lf 1990891) (lf 1990891)) (node (lf 3522881) (lf 846766897147379748) (lf 3522881) (lf 3522881))) (node (node (lf 1564823) (lf 94564442800156) (lf 1564823) (lf 1564823)) (node (lf 55530236715013) (lf 747674510333100044) (lf 55530236715013) (lf 55530236715013)) (node (lf 16040943791) (lf 7969840191345168711688) (lf 16040943791) (lf 16040943791)) (node (lf 3408241) (lf 7969876238833885413418) (lf 3408241) (lf 3408241)))) (node (node (node (lf 2617319431) (lf 1080958479508570156) (lf 7748542341442337062972) (lf 2617319431)) (node (lf 4094009357) (lf 9150548925446248644652) (lf 4094009357) (lf 4094009357)) (node (lf 53331750412361) (lf 1099000915631702052) (lf 53331750412361) (lf 53331750412361)) (node (lf 138004951548090) (lf 7969930265536739541004) (lf 138004951548090) (lf 138004951548090))) (node (node (lf 5301723143) (lf 13086965832) (lf 5301723143) (lf 5301723143)) (node (lf 7852204069) (lf 927841584031531062) (lf 7852204069) (lf 7852204069)) (node (lf 8191327264458147414166) (lf 891816085010505788) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3375377) (lf 9002920916466635718676) (lf 3375377) (lf 3375377))) (node (node (lf 12416376969) (lf 7084369458605781860368) (lf 12416376969) (lf 12416376969)) (node (lf 33539064438813) (lf 1117005965339394126) (lf 33539064438813) (lf 33539064438813)) (node (lf 15369543845) (lf 9002641686692668473352) (lf 15369543845) (lf 15369543845)) (node (lf 3162443) (lf 7748542328248197529636) (lf 3162443) (lf 3162443))) (node (node (lf 319523) (lf 102259413696540) (lf 319523) (lf 319523)) (node (lf 98531217821732469624815622) (lf 1098955282677751820) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7718199347) (lf 7969939270536971042824) (lf 7718199347) (lf 7718199347)) (node (lf 3416479) (lf 7231970451485188653106) (lf 3416479) (lf 3416479)))) (node (node (node (lf 9740205138888510980100) (lf 963877534318641198) (lf 909834884116725828) (lf 9740205138888510980100)) (node (lf 3154468903) (lf 819750798014988334) (lf 3154468903) (lf 3154468903)) (node (lf 132505178595473) (lf 1098969576328650790) (lf 132505178595473) (lf 132505178595473)) (node (lf 909407) (lf 9002749779680795328532) (lf 909407) (lf 909407))) (node (node (lf 5435957257) (lf 1080981571400237142) (lf 5435957257) (lf 5435957257)) (node (lf 135802102669491) (lf 102261024423994) (lf 135802102669491) (lf 135802102669491)) (node (lf 67626072694859) (lf 972885277557686335) (lf 67626072694859) (lf 67626072694859)) (node (lf 3326245) (lf 6936741473815424745508) (lf 3326245) (lf 3326245))) (node (node (lf 972878685320429704) (lf 864770299332657168) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 105565801365676) (lf 860277697908342792) (lf 105565801365676) (lf 105565801365676)) (node (lf 2040049) (lf 7674584199774221926408) (lf 2040049) (lf 2040049)) (node (lf 3227987) (lf 9002812839971183280166) (lf 3227987) (lf 3227987))) (node (node (lf 10847144907794593103878) (lf 1080981565829988380) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 44535120437257) (lf 882786897200971796) (lf 44535120437257) (lf 44535120437257)) (node (lf 16712114419) (lf 6789140486433576091660) (lf 16712114419) (lf 16712114419)) (node (lf 774708755769425936) (lf 9002956961756329164850) (lf 774708755769425936) (lf 774708755769425936))))) (node (node (node (node (lf 1335431) (lf 1116982327450206224) (lf 7674737348549831868472) (lf 1335431)) (node (lf 32438747504683) (lf 819749696624312364) (lf 32438747504683) (lf 32438747504683)) (node (lf 1663173) (lf 1004393987374891044) (lf 1663173) (lf 1663173)) (node (lf 2039929) (lf 7231925394598193938444) (lf 2039929) (lf 2039929))) (node (node (lf 11476770955) (lf 1116992774085738550) (lf 7969930299621600002122) (lf 11476770955)) (node (lf 1369155863667130412) (lf 1080959575597318190) (lf 1369155863667130412) (lf 1369155863667130412)) (node (lf 1728661) (lf 1004410480989077554) (lf 1728661) (lf 1728661)) (node (lf 8658067521) (lf 7231952420594004721684) (lf 8658067521) (lf 8658067521))) (node (node (lf 10403094675) (lf 927820693310242832) (lf 10403094675) (lf 10403094675)) (node (lf 16711688377) (lf 963875881695756352) (lf 16711688377) (lf 16711688377)) (node (lf 942187) (lf 1098989367538212938) (lf 942187) (lf 942187)) (node (lf 3506487) (lf 7453313358275015016484) (lf 3506487) (lf 3506487))) (node (node (lf 188431) (lf 963849493416689680) (lf 188431) (lf 188431)) (node (lf 1153027620231151776) (lf 972852292678778888) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 13429788193594314407980) (lf 7305739390291907379208) (lf 13429788193594314407980) (lf 13429788193594314407980)) (node (lf 3473761) (lf 7674674290458467172394) (lf 3473761) (lf 3473761)))) (node (node (node (lf 4630814725) (lf 783720904101576748) (lf 7453367414664683094076) (lf 4630814725)) (node (lf 8633913991695749628042) (lf 963864884029227052) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 114912858300615) (lf 936853736860024868) (lf 114912858300615) (lf 114912858300615)) (node (lf 16712114393) (lf 7969840193544191967244) (lf 16712114393) (lf 16712114393))) (node (node (lf 9887652997286160605188) (lf 963877535526600768) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 3825623061) (lf 9150666020136072118318) (lf 3825623061) (lf 3825623061)) (node (lf 48934106587207) (lf 1004413779926663224) (lf 48934106587207) (lf 48934106587207)) (node (lf 3293443) (lf 7453367392674450538516) (lf 3293443) (lf 3293443))) (node (node (lf 1237139) (lf 774698309066784784) (lf 1237139) (lf 1237139)) (node (lf 9224227824150620029098) (lf 1117010363385823304) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 8929278100447367282850) (lf 1099000919121363032) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3227973) (lf 7674728330355460833316) (lf 3227973) (lf 3227973))) (node (node (lf 8191210140627507527822) (lf 819750793317302300) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 11953940559313576148996) (lf 1004403881369075724) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 8855513644349823500462) (lf 7674728314962298044424) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3277173) (lf 7969930282029413957674) (lf 3277173) (lf 3277173)))) (node (node (node (lf 10134560903) (lf 94568939749420) (lf 936852083834486844) (lf 10134560903)) (node (lf 59926403915789) (lf 1080958476085887020) (lf 59926403915789) (lf 59926403915789)) (node (lf 53331750412305) (lf 1004403883113906214) (lf 53331750412305) (lf 53331750412305)) (node (lf 70926889558125) (lf 972854492574449676) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 11745239183) (lf 136352529055816) (lf 11745239183) (lf 11745239183)) (node (lf 7852236821) (lf 100063880216630) (lf 7852236821) (lf 7852236821)) (node (lf 1777753) (lf 1098983325056270396) (lf 1777753) (lf 1777753)) (node (lf 3391773) (lf 972858890620960788) (lf 3391773) (lf 3391773))) (node (node (lf 12416458901) (lf 8855256889685120040976) (lf 12416458901) (lf 12416458901)) (node (lf 8389140541) (lf 131948912312410) (lf 8389140541) (lf 8389140541)) (node (lf 2023655) (lf 6936642379230459625480) (lf 2023655) (lf 2023655)) (node (lf 3342667) (lf 7748569349845961801764) (lf 3342667) (lf 3342667))) (node (node (lf 1368227) (lf 105557948629020) (lf 1368227) (lf 1368227)) (node (lf 1035945575865442498) (lf 1004392886789505044) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 16443662515) (lf 6051198665889813790732) (lf 16443662515) (lf 16443662515)) (node (lf 3359103) (lf 9002857882564526833714) (lf 3359103) (lf 3359103)))) (node (node (node (lf 1188989885118226436) (lf 1080959579020197934) (lf 9002947964452679057476) (lf 1188989885118226436)) (node (lf 855780147877691534) (lf 837765194645454894) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 12470512453668972421186) (lf 860285396771553322) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 2105583) (lf 7969741118750436147220) (lf 2105583) (lf 2105583))) (node (node (lf 88520417976457) (lf 13087015002) (lf 88520417976457) (lf 88520417976457)) (node (lf 9076653869361651925158) (lf 102262903668794) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1826911) (lf 107759388057668) (lf 1826911) (lf 1826911)) (node (lf 3309863) (lf 7748398213060121411620) (lf 3309863) (lf 3309863))) (node (node (lf 3959660571) (lf 864770301614358544) (lf 3959660571) (lf 3959660571)) (node (lf 516155) (lf 747672311309844488) (lf 516155) (lf 516155)) (node (lf 8255283307) (lf 6789149491433807593480) (lf 8255283307) (lf 8255283307)) (node (lf 3424599) (lf 7969822193439333613606) (lf 3424599) (lf 3424599))) (node (node (lf 15503581351) (lf 8322285596) (lf 15503581351) (lf 15503581351)) (node (lf 12101460473106039078920) (lf 909808494965243924) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 8121147507) (lf 7453223273088327909388) (lf 8121147507) (lf 8121147507)) (node (lf 819744752043212816) (lf 7231970454783723536440) (lf 819744752043212816) (lf 819744752043212816)))))))
set_option maxRecDepth 524288 in
private def p32503 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x44261d2910883070dfc0c1513b874e44ea87bc38b21ed43762a990dc85030e2c140428787160a1a229c50b08a508de0f082368477078411d423983c208e220bc3b1082d43460f190d0889b142c226444b8a16112a228c50b08a10bfe1c482fe86070e24181430587120c121a2c38706890cfe1c3833e867b0e1c19e420583be081211ec1e104790ac60f182b0856b078c15a4491876612421f2c3af07c9137628484dc89b7142426d44d98a12136217ec38905f90c061c48300a19b038c86642b983c60ae2159c1e305650ade0f182b6847f078411f43e7875e0f9a1f1c3af07c50f7e1d783de87c30ebc1f044d58a12135226bc50909ad0e761c2839c87370e141cd51b1875e46c28d6c31b235946360f0918ca20f1424883514183c6450288ac389222946fe3eb87d50cc946f62a785faa37710a413746e78dce06828dcc03d077d46de29885fa8f071e8c3c1471d8f921c728dac1cf02191f063a187c0a36707441cf51b180da15b41f351af81ce038c01443bf874a0efa8d6c3890c22050c18051ab8a021aac28751a98716037c87b51a782fe06428d2c1c70f4a0644371c7390dc5468e0e7816e8a27140428951a18b5e16b429f519f8712050c17e519d8c4e466e3ce87c78f921f1a8ccc3b3075a12ea8cbc3b10b2614fa1a0c387068115ae0d181ad02dd159e2b585670d2946561498a928d931e5c3645193839e05da8c8c1430605463e1d7856107c50d0e1c38342a31b164c055823c9c371a642f88664850b0e2c14241ed83ba15540f64e179c36385c1248e409c3709641228e1aa18f095c863518b850246262dd85b70a7d13ae25f84eaa2d745ac80986b7849e1ada8c3caa1161a0a3c4c5516b8b060764049916b044a461687186cca30703d407b8d4aa303051426c517f807245e28bec1d9013208928bdc1dd04d245ca8bcc54507811ade2a28583074a076404980390d6d1d0e3cb8742a2ef068c0d68176a2eb15542fd5173809207b28b8c69f072d45be28086a708d214428b6c1d3073d0ef61d28545077945ae04991309f67150c7d95169a1c61bba322c5531e8918e631c86450d29043e04c82228213043c0d38108820f073c0708106a2cf459c2a585472111459e7a285431e8d05e60bc907d0a9242aa0bcc5430a8a41fa0bac175034a05e28b2c12d09210bbe1c082eea2c700cc1de807722c31b1439e515f806600b4721515d80660ef28adc3af00ce03ac1f35159805243541568300a2af1e6c8aac7d70dbd454e0e89151828a05da8a7c1d301be04328a6c58b0b7d0e861c286af062a0e828a5c385074145260c084fc889f142c075844ea28f1cd43d0c7a30f414516023811d005119460a181d1062605da0c1c65103060cb28a1c3870caa16b434a51418bd204b415a513f81be44f60e98104a253148c89485a0a277156c02d83d6a273079c03c910f8de21b163e886c48d8316cc2e7425d84ba1bd43608743221d44de2c0902aa21f154480b8553074a3c9401f8541078109762a890170aa63c9401f854f207240dc2a0852d0a4e079c120824d221e097289ac05900f544ce3d786f2a26300b407980b8a25f1d1c39d512d8b3a44ae29191298f5a1f3c3d35127883e40aa892c5810b39448e2c1824f0b394486331859ea23f07440b9511d866e06fa88dc3bd0b42446639f87af8f861eba88bc0ff0195097612e82cb222e3e8a889c2771f451c0e8898702a22f08f480483311fa51ade11287030d6e1cec1e051158c36053c180510d813a44323abc75722271f3c39d511181e2369a887c24d04be3e8c04f8e30a21b026c885c15d02a206fa884c549007a0f02883c61b029e1362882c1c70342143c37287e10f31440e1d585d302261212880c7570f9e1b3287fc6330c761a5287ec47321f716c42e750f9834e0694142868b060543de2d98284a1eb1c643f087c4a1e743cc12a82531aa943ce6a3825b1af543c604f80caa1df15e42d1c6370c861a522cfc5a30a2e167a876c15f02a606fa08ec11f023a06fa875c249000d113e2de844e85070e2c14150e98a1616f422950c583c64312873c50b089d1c0686981be8d871b0c380474f8f2e1d3a872c7cf0ead1d1e35b8746a1c71f3c3814007800e000c2c182229f67198c2d04779828a06fa3a4c5830b023eca35ec6bd0ef11aee35d8748a1c3155c86d50df8eae1f3c3d646fb8fa21bea86ec54f0aa23d1a13fc38b04fd1c1637d87d10e091be63e786f88e0f1f0c38350db83ba07b286cc79f0db31eec36c50d78292053401450d58296051c01450d3828204fc014439f870a0e7a3e9c7230fc21f4a868c1210569433e041808700514336341867f04520a0a865c25504a6090c70d50c99eda096c70250c784b6091c7d750c58242177c15a50c3a18643147e782c72069431616982bb1fe9430e7ec9005058241820f3c1d503cd42f60ef85310556081285cd0bd2172430c79c82bd1fbd42f685e82d305760b3c78b50c385820b5c78450c1a16e2324404829310d942de85b8881051e207285cd0bd217142fe09080290a760ada85ed0bd058e0b7478350bd9e520b0c7ea50bb85220a6c4a150b99e323f24165900ca16f0a4414d87fca16b1a0c34090b380ca01a40df50b185220a6c4a943bb874a0eea6a2d0b11a8a00b40188dde9a8b42c46ac80371a8942c601780350076351a857c1cd072d) (ReplayFast.packedGroup 6 0xa1411581ff0a7d4abe30184e50c4d45e60a281708f03193434e81c724220dac8bc477d8396034493885128cd703443c0877d0eca1e6421e866b25414ab60e8839aa557015c019807b255345841dd52678d3a499a953c0db01ba00a2952c17f0c9e0cb2951c6ab2543072c2328512a53f074c94dc31f2535482e1b6821f24154a762a683bea5371abc8a55145813e07848a25299838e06048e9d1d30a1d4a5e12d82551bed4a5671982531e4d4326864825504a6397a949c14f09b94a46301862a824f04ac09381bea51f19ec2e742f9a17a0be2946c5bd01d611423e0c549077e1f042fa525b827a496a945c469168d4a2693690b8a50f1c943985285964a2c3422b8b14a5072a8422b8aa6966f2cdc4ca845713152cde232845f166d4a061848960a4ff04f430481a10e3e0bba93ec135026e00a293dc041019549e602b81f8a4bf16f492f527784fe06d418252758b2208f2939c2d9059a0bba938c43b24df1d943cf5265827a4992936c121056149ae0a784daa4d3051426d52678a1e45e68bc8664a4cb14141bf8609054e0bbc39087dea4c703440678aa6a4c346bc142525f81d60a1292ec2931429496e30482eea4b31e642885171a2e205dc0ba813721a545c6042808921a645c40145207a40e1d8a8acc13d0c12456292bc4f109b5493e188914b0cfa19fc9275255a3c2064a929c2290505494618b924d83f60a0413f868b2499493e0fd8285249b06d4181524b8ada01b41f2520f86de483a924c227238f03ac8e352478172491636a8744a3ef00443844133826647da921c655045e0d0a910c3872441017e021805f005149060d7810ca47f1cb40c0864d0342130c27d522d845a48b291ec55322e548ee71d825b20bd48e63bf879ca46f1e443cd523583261b8439a51b38d6246ca919c1a7073d48c63be922f8f32144a916c2a9005148ae358916c865f05fc1975229828a137c26d5227818e47c2197c359065d0be617c82b4a44b1b543d952238c261a52910c6530682178e2f18694a43f1ac41cf41ed809a07b290ec04d21b5486e33f8284a4331cd43d08512a42f164411f52158caa0d0a909c17f069a064a908c69d0a21483e8d982270cf619fc1a181af23c948363438342a41705fc197c64f065d1de62848778a4131efc39847558eaa1e7a903c77f0995481613f82850b6e08f2901c6f70e89480604581cf23de47fe0da816ea3fb435418151fb81b210f28fcc6b123c707448f151f782fa06428fac4e1079247ce304813d099547c606f91ef811647b60e78104a3d7050c18051e9802e0ad28f3c653030a0abc1a251e5844e0a0a8f1c31d2295478637187dc85fb0aa417e51df834e06d40b851dd839e042a8edc23b068947662b0844aa3ab071c8ea51d781be0a0a8ead16f23a7455c0c951d1a28e14428e7c17f032547362d383c90879472e1e483fca39316cc14151c78b7a0a0a8e2c21d015e09ba8e1c6bd0e8147061b782b6a32306d40bb518b8a1e199c8bcc7bf0f3545c609a8172a2d71bb43cc51638d7e1e6202fc05d00be06fa8aec0110dd145660d087a8a29316c422851398c9a1eea88dc69d0a1d445e2d98280a20b1cac3d250f9825a17a415b50bf849e45aa857c04701951fae1c491588fd3140488247e7874a446a3f2c38923211f8e1c5918a8fc30e948b147d7806244e23eac1e3217d1f461be91708f9f0e948bc47c9874a4572087c589021d1f0e35885ce8f77140c8a447a3835243e23cbc041222d08860ec8220844b0764112422383b2088a207c3a9081d1446280851087a30e9c1e843d7874e0f5a178c38105e107e60eb81f883ef075c0fb41f583ae07d2205c3a908150bce1c082f285db0e0417642eb87020baa195c37f06551e4e1be90ae872f0df41cb4739807a0eea1dcc3a507710f061d283c089070eac24143d3874e0f4a1eac3a707a90f661d383d888ff0eac23f44878756121a240c3ab090113f628184fc8877141c21d46e58e721b9239bc7390e6d1cae39c872a8e431ce439041a18f460682370c7a30dc11d9e3d187668e5b1e8c3c947138e5a1c4a37bc72d0ded1b5639686d48d971cb436540118f2e00423b7c7970edd1b4e3cb86d28ecb1eec3b247558f761d5238bc7c90e2d1dfe3e4877e8ea71f243a9411b8fae046a3dfc7d70fa91e463eb87908e4b1f5c39247158fae1c52376c7e10dd91afe3f086be8f1f1f843c7477d8fc21df23b0c7e10ec11c8e3f087228e331f8438c47b58f6a1efa3c5c7b50f151db63e1876c8eb71f0c3ad470f8f861c3a368c7c30da11e1e3e887868ed71f443b5470d8fa21c32291c7cf0a451ad63e786b48ee71f3c3b946798fce19e23efc7eb0cf11eae3f186788f531fa433c47a78fca19e2376c7df0cf1148e3d385228dd71eac29146e98f52148a0d0c6eb03411b9637681a08db71ba40d046bf8dca068208dc6db0235004635f80108d731ae400846b58d6a004236fc1c70a0214443cd87d70dbe05fc0c887d50c9e19943cc87e10e460b34196432986fe0ca2196c37f06590cbe1bf832e89f7140c27d44c98a0a1322265c505099510e62838438887b141c21e440987521022206c3a90819101e1d48406890b0eac242450f8a02143a286c5010a1946ae0e691aaa30314248c0519783c2465a322c5510c8945ce0ee9172a2df072c8b7517d8b1245f28b2c5e922c9)) (q (ReplayFast.packedGroup 6 0x4d7609082b6a6b71f1c3d353598a122cec22e8b3ca6af016c2ad83d4a6ab466c31753538eae1f3a995c5090a164caa9a8c53105694d3e285934d81564d2e2c98416a693177c15b40d78036032a06ac0d501ae1ad29a3c7c70c5d4d162aa9172a6870c0c159534189d24cfe3c3873c931f142c284898f13062cec22f8b2ea67b044c2e9915ca6771b4436353398f9e491498d5337832e144a99ac0ef08f54cce0e686ab0c9a0d7c96292090cc94cc601680f104a64cbe970807ea65b09dc0fb516587664592995c06307c14ca62c093118a8a4c42993c1d10642452a992d19b0c554c8e18b8302a643016c0fb531fa63e0b2c1668d58a63f356c1708d6aa5b702542c092daa63b03c498dc09501714c660b5815b037d4c5e19882b6a60f02542c0840a8df74c1c0f346b98df61ae217ac2f505694a4e30d92929a9f00dc0188d4ea62708b40c3833ca61b470c1e053078df61bc2655c743007e15341e04bad96ee2ef45d68cab05860b245f84cab97d20b6c64b4be782e208640b94bad96ee2ef45f38bb905922eb25f3cb77260e2ef46668be718220b246554be78a9a00fc1e087450dee4c345f3824d18694c361648c7f049a309a983cb77177a326c1648bf4a5bb321413b8b7c999b099c62c4c358a9a00fc0f34c278a9a00fc61a4c238dee079a5edcc59190916862c185a097ab1cdc3e64b77977a308c9648b7717b60b146154b77977a30bc5ea8c27189e15140b38c4916fa058c5bb930700ae0fe497c4c538e8a0f025eacc23070e0e1415d837518551b0e3618744977b4b745de838707120e1493682b30bbe0dd46298bdb05be30aa5dec38707124b7c98482b30a522ef460b8bd522f6337c168821519992ef696f8389070e0acc2948bbd05b22eb48bd82d317e12ef696f8bbd042a2fb25dec38707120acc2948bbd22f64c325dec21517794c3616f821519614bd61328c58a5e71be40fb52dd854a4b742a6854b25e94b7696f92f325ba4c3497992df25ba0b845d652dda5ba0b8401f83c10e8a1bdc9849312a62b160c2ce5313870e0e140f382db04820dc466f5311878244642ce52dd870e0e2496e82b2a61f0efc8e18482a5bb14dc96e8be7007e090c61a530da6122f5261acc3503cd4c2e1fb87e0a6130e1c1c48c60a60b008c15852f3a5be4bcc5fa530180ae01d2979c2e1054a4bd296fc387071249b296ec38707164bca901c25f03cd344601182b899db44cc2ce4c1d983a1bba5b7cb6f006600b45e14b6f971a00e45b74bb185160a5454847b197621ec261fc6cd183b43942054bb18da64bc25d3c29305362a1a5c2c2930b392df65be8211036e06a4107816f16fa083c1088ba71762307416b8b84986b4b2c37a4c1d974e2ec42a58b7d041e00c460e81e705ae4c0260ecc35176200c460e8ba70a961bd43a183c10dea1b4c0188b7d25be338c96e83f119da10a45e180f125da02e261acbb1174e0b5c5d88031183a2e9c2a58b7d041e32d498092030f9130765be84af0352084410781b702ed2ec65d38b7d07120e2c2b1820500aa083c108820b25be06dc0d48c35176230746174bb196ee152498383ed077e1d143658079176203dc2148c3e9a1306dc0d48176974f2df410781b70352084460e8ba716fa083c10893051a012e9e5be820f042234249828ba69a132df496f930907da0fe468484b11a214c26984854d07122df41c5820b04224c1c2b1820500aa4be2984cb7d0416314c5be820f04224c12983c03f00662dda982c1b7035212c40bb52dd8482090c96e8c84a60718fc2bc52ed8126025464292ed19cd2ec60788bb0a603090412192dd19011ba63a786e8a5ff438c11252dd870e0e241c5823925ba08da97ec5370bf54bee02c92f9a5d20efa97bc01d04094bd61c383891a02318464d52f3813e08fa978c09301714bbe3a187c8a5db0e1c1c592eb8b2602ac11f52e98e8a4b9e365807aa5cb1e0c26552e38d7a1d32970d10f03cd4b7e1c4838b0adb15b40368204a5bb14bc00d8204a5b71bbc37a86f321ca1b4c3d7840b017211842ce52d380c60f92965c743078131e61c3838918e704b42f482b898bb11dc0864c59870e0e2c96a410b88f2042a60ec4af02ed2df662c8b7d183a085c62e8c6f836e06a40b74c618bbe0aca62cc4b718f20e241c3926d18b24b241638c6098c703c405c4c5d96fa085460e4be18da21bca5becc6f2596316415e8c5d05922f840b18b7d0062318c37a8c7303cd31be9658c59058631841c3838504820dc2631d2cb18b20b245f082bd18ba058c5be803102ce31bc3a192d318c6153496b52d3a59631641648be105964b4a96cc0b9001201d296bc3f9077d4b5604f8236a5a712e463c52d189ea05cc25c8648a59f15841f252cd8bae046424152cb870e0e24159926d0bbe2f841708c78a5930e1c1c2837498e7151c63952c789ea19228a4c47722914b161af87d0a5870dfc32786eca5830d541af8aeca57f0d3c09e8609054e0c2417787d10e321cba599d2bf25822ccc2308986a58311a422e8980a57f262459a845f16894af601f83b92407480c0f352bb8a620f8c95d4b5183c2077c140498f96a2119422b898e96a3266422d8b50a577123c26e45e38bce178a95ccacf159211944ab42ed8c0a0a9c18582eca56f193c33352b59d4a40d41708f20a56717c481a5253805246bc92952b18506) (ReplayFast.packedGroup 6 0xfb47a7543387da3d2aa18c05907da1f82a17c443285b01b48c7542b87da3c728c2d18525e11d563aa851287af1cec3a383d6a61703dc9855429805e35c2a13c7c50f9a1c6439b82f1032e0e5aa12c337014e4812a11d32328430c2c1878a18a83f1a4c34882b505660ccc09281bea83b0734a00541b838e5002a0cc09f04fd505e0d390f104fd50561e484caa82707342739218a8230c3ca07d1e3146d1c36386940d836a0412a05d4070b7e502607091b4a80f037c8da5147a356451c3c952198d5648643c95405945a0a44506540383a6452a9ffc0590fc14fbe6d480f11c654fb651c93d1853624f299cce5901e2374a78acf1505260a444984f1594160a6c495466194760e4614d893e853b149c33f8f150cc20a7412c82490aa64f4c78c8ef70a9e027c79c823b04f60e4499c82950aea4fba99cc67f073a15d49f6439184b20e742e3829705321664798897f02024efa14ec67f1e2a19841ce8553053a28dc1c8838f0a9e4f4479443918cfe0e7451b854f14ce15d49f38a64853b19fc330839d0d16171c2e29339053a28ec148838f072215d450b8a69148e4ffc531940189ce4d5428953ff8c06181452c8a25029e07ec181429d8a9e171c29385250cc63ca47b290dd071e10a420d8e091eba00e49ff8931053a4c6a9ffc0ef05264ffc50553398cfe19841ce868b1e324ce451d8575052229a450b830d144a4fd60fd9322a673153c79c867f073a15d49fa85c71e620a4414d94010852149c292847523e216fa330c54f0cc147a6369931a8e1b149c292869327c604149cc80df0b7d1986183855323d209643868a670cc2198c86e82190aea35f45328a4307ee0fe431887cb14be1e84286470d863a154c8f493390cc61c329a3c6050c5d1c3612c870c817f1e743029346817702fc00180baa67317142e38259060e437410c85751afa4ce451d8a69148e0e441fc86310f961e842898a62a67308646be90dd0aea171c2e28259060e0d7c51c8a2d07f218c43e587a10a1a28d28f4c5530a52149c2a085511e564ce412493d31dee4e4c04f823b04f63b9c10c91e91ade015ca019407052a50143f054079616501621483f71e61500e2e384291e614fee031918ea673154479582191ade00cc99c8a4307ee4ca4798841b1e5d4ce62e38f311ade00cc9fd9338a80324ac9ffc5bd08f54ce6214841b1bf24ce479753fb81e210a46fc53f188be29329eed19b0a251c369fd8a3a853b1b3c23a870d0b7e09d414e4f15a7e2153c78a85531e4e0b4c7b84f15a7e214a429385531e2a09149e98f03013e4e4c8f493ff052e4f728f4c6870cfe0e7c18881a303a6032c8f48340a7ff4fcc9f853f7a6b618ba78ad3f10aa63dc42ba85291e2a4fdc9fec35f27f70d744de53f981be09fa78ac6870cfe0e7c18881a31e2a0d0486882df1ce94fde51d93f58be228e29f9c36906ce27a29f8c5531e6d4fbe9df830f011626a29f6cb2b0be22ca29f5c93b27d30a3c50953e78be20c3c80653e586d22a52515d3e506be0d2451553e5944e0d5451d4f159e6e0b1c16f8f1526ba39d29f1c1a3035e04129f0c12505694f7e03183e2a7bb0da41b38a02a7b711d42df53d988864eba9ebc31721a14f5601c9328a7a74f4c12c82571c0d4f4e6fc825b1e6d4f463318a66a73b00c49ce525396a2494a958d189256149fe282927ea51f1a1c94747eb8a761faa3f3c5450fcd19ae22d866aa79f153495e477d88be1df217cc06905f11b7e1aa86dea40700dc90153cd80720f028e6c45923994dbe2a6936ea793093c9e453a98d62452a0a5c14b27514c8e0a193229a9f00fc6a752a586b24a92908c1c7242145fe1d2917e821f076408747938d561e4a8a4c0e122914f2e12882431f594f26049858304454f1e2a492d6a78b481411b53c388260394226526b8c3649aa9e0c55d0abe1a52177c60505dd4efe2a9821aa77b027c04d8282a7771444937843c9667264c59953b985aa0b646be53b78d161a1c2f591a0a76b14cc2958578a7674ecc1fb83f120d94ece6e483e91b814aee00e81492575264e4c993b308b6119c5aa53b39326264422c89a2a763162c20b499388ca118c22b8992a75f15941f153ad8d261a2c284814d09b64eae03381bea753080418153a79626116c5844ae195c2116c56c4e579cae03dc07a8d529caf37440788e56a74b0a6414d8a2ca7474e8c16482e11fe94e8e76d82cb1d294e869d082cb05923b429d0ce9305c23fb29cfd07105963f829ced2e100e94e6e2f182b6a733142c07081bea70f138c9c34b5d8a0214145ae53978b6a14fa9cac0d108c2169c21e510fa21e01d29c9c09f04794c9e3579326a72306049c5538f838e06429c6c1cb08be48429c5c1c70325484e0e29212a7130a5c14d8938821706f40d5810aa70f1a8c948538585c20b346125383897e4b329c0c09f04ce42ba9bfc11302223292339c4fb0ce61afa9bec31302e50bd62ef82f4a6f7177c2fd53798d464a629bbc001077d4dd60179134983f14242858c1ea6e704c40dc81ab02e145a68b4917ca363007415a4c5ba362316a9b8c09f04751d463658750a6df00fc1df536d8b02148a9b5c24701ea4bc29b4c0570fad4d5e2189356a6cf2bc41498a78a6574cac61c53658e821e2c275536382ce30a260fcc1f236230e2922d245077d4d86284850b18fa46c468a535f8bbe))) (q (q (ReplayFast.packedGroup 6 0xc0a2cdc7372589003e14e8153079615d453285510a9e24ec5218a4d08b6149c29285bf04ea150433f868b001e086410893df0b36171490186ef0de61be4387944d053e0c349fa8a208b8b5044716459ba1560b5c819400f853a054c1e5893b1486116c13a81d50a82169499c8d4f03ce1bbc379870f0f5e0a7c352800f1f7217149df400f8b06003c2cd45c5a8b619721e5c67f23c60f2a2cbc463127110e61f68e50879710e41e5825304aa153c10c8e6105ae38ca1e5cf150b7a1c042838275087207542a085250b4a4e949ef87b90b8a153c2a882190aea08449f68e11006e480c37786f50dee1be43a1879707961d9433083a70b2e1bac2f7864b0bfe3e4463b87a707d61f1c31347979e2a16f43cb847b0f9e41aa708cf150b7a4e9438082750d1638441e683cb1c2607dc37c86ef03ce508c01f8e269c27384c16b8e0a9c231a2ca118e288f73149421c8f150b7a4f7c3cb93a500e215042d2868b0a9e154410c857504224fb435085c90f721d4c8498e110df21bbc0f39423006e38ca708cf150b7a4e9438082751c2200dc0f386f50e861d947c75093a046427431283fc9c2338443b28e508f7b4bcc3774765879a0f2c0fb443983ca10e412a8253176243cc2de85511c8e50fc1fb867988f6396221ccf150b7a11ec21c443b8ec6025e3e38628801f438c283810f04460884007809706fe193c21d87650cf217fc3008522887310e42a085511a9e3c542de8797274a09d421687bd1f72424c05593b08f7b079c37a87430dde438c9e487cf1c8510e678a85bd0f2e16942ba93ed0d4217243de87670a82154423d84389f1f0f047c74701945e0a6c49a44398e024ce421683c7126a100421c4153a8b6054a88ec4650d464362849d4851b113ee62de827b03fa4ebc6c447979f7228f423089328e03374c83e90930df70fb495e40078b0616743d687b321c61bdc00381e682a7054c5d885bd08f614ac14e81530df62ec412a8243289e16f459987008df72ec42de943f08f616f4121825504a22ccc37d470180821a4c3488fc1013e09f43cb87008df714946e9905f1f8209ec2a8911d0daf41f41f6909282a702bc2d2868b02a601c437d8a371276290c14781c9142616f452680d108b603ec36b86d90ec21e7c21e83c7079229540a284db09be4a8c52f46fb82a60a743458f15274a16f410c8085275e4fd423d86faa89f027493d46fb9e2a16f47dc827500e202bc2a09497042215442ba93ed0d42513c1869013289a00fc37d544f926228bc0688a3521b3072c273851321b203eaa26cf7d203e4c862ad9320a6b70ad41a04153853a07940a98a371276290c14781c9142616f4526845b26b6086c2ba81fb14ca28843528605061a51329adc93b1486197618385bd149a28dc18b832314422994302944e82a73c542de847b274a3c542de8fb9053a07940a9821b0a9e15d40fd93ed292e0e04302942106f619720a9d3a51e2a16f47dc829d0a52149c183832327da083c2a79499062e525c1c086050cba054c9d1941f056a038c00b80ca8cbb1a842d286610be2418469390ab0c5219749ad54998d420c1c78a85bd1f7207040d281a704fe4e4c04f90af2932525c3029401271228d2a4cc68b060a0cc433085f11db60b6c8304fb988ce116449a4d899f6a3ee41f68d88a92f286414d892ca92b0c84a01545982525162a49c1c506ca1f4292bc14524ad524601b80bb17c32f840f34dcba0de37646e583eb1b8541bea48906f07e64212a48c3ed07f2426298fc1e5263e359c1648d98a91f4c9c4dd548d8076079aa45c5f12422466c314515784aa094c72041538d261a44857815301c602740df4195a422455c0ca54898f8a18a2a43d06905c23ae236fc69d0dbd521629385250b7e520e1f180e704fd52061858956a8ff0a5c14c897c9deb092477a50cf830a433a8eec0df23b951f655f828b1351518e71a825b20752ec65d8829705320a344a24df39be6518aa3dcf531cd60b34786547995820a2c4d5543fa87e0a5c14c8970a8ef027406554759e8a096c6fd547384b63d42a38cf6304b63802a0bd417052e0a34543546f8d465002a36c48b005151a6a34946ba8d60fec1fa8d70a8d73cfc1fc8d76a8d335e47b083f71e85505e54f8289161544762de94172239519e7b682491e01519602b87e0a8c73c0c1238e068e2b1c5438d541981c6506286ec54f21ba0fdc6be4df384b609246f95461a63e35f2a2fcf6304923bf2a2ed45d072d50ce6bb94331e7d51765ea862ea8b719fc8f15417a31e004ca0b53258be24c942895425835e509413f44d180d613441f2545986660adaa1fc989052a2c2a9d6c6ab25312ec65d8897b0512254288ed3ad223a16f4349869107ce456c00d943ea8af0a9c17753ad8b7a4eb288ec5bd0d261a4426893af0036039c88e54558d3217c4315545381ea381214ec67f23c60a72a28ce0101e235da06bc01301ad513e35281c908b65136a008a5ea897109c08654499eca511e1608f0ea84350845118309147150ae78d942b1ad951161989392a8871d9c3e554418d921c22a1fc06b223b481488e827ea75b4ebc1ef801b01ce4eb4902833704fd1d3e37f874f22750a761bd829ca87b0fac7a55435a86a50f46b883eb1ae550f61f983f91e7550ee0e69218a74b4e94499543981163c52a1bcd7d07da3d4aa1acd791e86) (ReplayFast.packedGroup 6 0x539651991f914c94b96352860525ca52f2a71ca2f146224c4a70c3c908b6407aa6fca2f1262116ca6d54dd838a0d741cb54db941628bc518940f1431517ea2f8a2ca9b347e49f654d783be077410d54d5940e534e147892ca99f533c39954d18396117c28954cf8f8e18b2a55c5af0b5a13e400794ab299e0a3c41f54cf8b5e16b427c800f295646841478840a7e34fc449f54cd832247868f08e1aa99306d408654bb88f20422a51d4a71471525e1ae8a2ca873122426c53978d324e5aa11d173243a4802519c4f928b650e4519800f28460c8c27a94bb02ea464c2ae921d0282081410d54238b824fb60078bb0a74b143c3ce92670f8e4e763378626a72f071c917538983be078c17f52c78b1a4dc2917c36b0be2508c28751cda54e06fa5d8c55d0af128ce2e084f90cfe478c5d849358b724e5a27cc4f9239a28cc2d9885910ae24d2264c1cd099147362de85b309f2003c42b8859231219fc34591e327ea28dc510863114aa42745328a5f127607249ce84c8a13b19fc34585f706464b1a264c6ab061a138c28984c90f3918c627886308cd303441e4866b087a132c3b08669245d384e22d91d08cb70dac4d944c98f8e13242f6929089f3003ca2d84f910a6215451a93890cb624d606f85bb0b7a1a4c34881cf23de022c191862b07be030406290d302de0474014870183fa01ba27cc70109f121161848e128e03022c06f91ef085246d227cc4f928b616dc2dd800f0cfe1a2c422870109be139c9f683230bee1922380c00f0b7616dca2d88450b7a16cc27c847b04ea427433f868b29460a6c0e68f8f0f3a1e643bf87230ec2525c3808935064613cc8c085dd0c911c0638081fb06324e9417f924d07be24dc15285df055608741e491cd212a24bc80f819d05a60ca2a4bc27528b64274a5181cd1f1e1e743e386a70d164fb4a5e93f5292d528ea2d85bd0e021a9c27c868b12624a843cc8761272a528c51953a583f60c642e24a33801e196e2dd85b30af113e6520945b09f24e9406f93f923de022c191884b0182031486984f5232518ae0a2808b064613cc8c944f9a8b6532431584f9148a138c51f462ba8b609d484e44f9801e16ec2db84f914661a9c51681cd1f1e1e743cc94cd148a1f1c1be85010b4a181418686ed287618ac2f6865b09922962a66c68b27ea286a519d3f9109614fa27cc5b70b7616f4007868b27da1c0442293f5292e13e42718a31053624da27cc60508ba1a9c27c829b039a0c3449b8f8f0f3a1f1c26485ed0c5513e61c0845d0d4e14042d289311462072c068877d027a3e3c3cc86ed0d7e13e451954c9a8b616dc2dd85bd001e1a2ca6694cf27f2532c26f94c8a99f137c2db85bb001e1a2c3188844a99b516c13a909d28b61a9c28085a50d1628b4522837d039a4fd47c78a1b0f3a1e64302830d0f8e1bb4315943b0cb6291aa65c53f028a0ecc1d784dc908b52ac14d8845108e14faa64c489029b136426a814d07c5531e1d983af09a953160f183b30bd214fa49ac935125a47d449b524f8622493c3d1c1fb0f45530e520845d1479530642d885d0a7d52fe42988550a7d52f618693468993182409e86870d161dfc38e84c8a977050c18d9192a9730b7c7b754b7859a3c4aa5ad4b314c2138452b54b389ce139452954b18a8e079aa57c0d123a14fe60f081df27f152b686b84da8993132492d847d054a17aa318c489230118b631886690c5952ae3fc87f70a7d003e2b9800ea95352a4144947aa9532a1c1458970a94f24f41478a14a8bf28341478932a7d34fa449c4fc19f82517aa52d40505162a3aa51c3c7079228c40a284f309b552865448457150d527e0a18177293b12ac0b7549ba6e208ec05191eea93303b40df544f8be21a8ca275485838e246aa3dca87052a251a972c7cb079204f497254678c0a4d1c15394010f8a065c38c82eea8c31814a0dc6a32835513ea11850ca89b24d422b8932a8471e743cd87c70f7e18ac3378e1aa823028c11d4fc184aa3f02a05d40b28cd2aa65548aa308ae2af2a07c0d923a304f48e84fc19f82090c7b151d1879218248e8540b848609547e2540986be1ee2865c2391be7432c6f9540592f20a244a753f1942e0a3c51d53e9946a0a3c50853db866208e2175c7190e460bac9d8c27706554e8e1b58194a743506490251a5a34a14429ced3f112754ce69d18f651cde0b34787531fa63e5182997c28d0532254a979c28d05322502903d20705320a4c5085207929e0a3449c474f8e9e4c828e8d2070879473e1b29146a15717c48304bb197623c5284ed09d142229042de845914954276231845d280a16f451e4357838e0d5c8e7509386b650ea7dcc6ab23a21e4a7c7c6a70a2539869d0947a9c270d74a1d4e11833e10f263bcbb11e2a24ec629d3e9146d307627387b988ae50ea3cbc0750d96314a36bc3f7208d0f2e36b8dd2801f14b4007808b07951d9609481be8bdf11642318a4a879714b400783cb0bde47c2382c031265d0f2e29383cb0a4a14b49ed800e879714b41e5800e8dd709dc9908705021d19e62ad83d88cc309dc087465d80ae4e72325c05500e917be00784290797149c292940a853b11d4a044153807e30740f3400f853a054c33f800f0b7a0f2c8f18bb0879716f41e5867f1276284c147940e801f0a740a9800f04aa094c5998678801f11ec00745c5829e)) (q (ReplayFast.packedGroup 6 0xd5e1ab8b2295bb0c3c56e520ba4162d129f2c6a50d522d2a54cc4e709c62a629e5c0c702114e8e47c84e111bd4cde47984e511b14b9627384e316094ade45f888f116e22ec43684e529d52b8e352830729ba1ccc3e394bd0c5e180c5714195838e0652500c9cb05222802941d28313f94a5634986870d2219fc9e08bb10a4e16fa941c291138d1c3600780c70e1927e60e6943b0a261e9439b92c513eb07341ae89cd13ea27c442989f8a4ef15143f0526f86be4f9a932c35d06be281291ac1c506ba48d4a6e4e119c222c928baca8f16322c4c06c91748e1b073ca5d870d1761280e5018291139949065868b1d162a474456949cd86ba0d7c4e64a0386ba0d7c50145678d261a1c348867f0acd48a61a28374a4272d9459282911575482e1488a9ca2eb2c2458991d1159d431e3018762a15722dc1ae8830a127177c8ba4e17839a214a3b1c3c9087a1d8c3b0877f0f324cdca0a4e1195262c3458e8b1529d62b4a529cac914a62b2a629c6930d222aa604e809b037d2a260948333056129f603383e294a7180c1e48e11099528be2c6823a92930a9c92d47fd814e06fa2b3c56704091f560e393a286af2cac9cb89e4843f0b2c7fc400f801e4fb2043c01f155d003e2d9867f23c60a740438a530b9625242d685af0b6616c433f91e3053a003c345835723d64e2410f87fd0a7e177c15583730faa0a544aa836327cd1f5654a93e50faa42aa10fc5ad0b5e16cc14e800f05160a244bf88090a7e0da42f885df055628bc1b98965043e3ec21abc5b30cfe478c14e800f14fa0d5c920830b14d929f62d985b10cfe478c14e828b051250144bf897312ae0da41858a7c92930c5c183867f23c60a740078a8906af16cc93785b10b4a51ec00f84e706ae0a54849845712912a2618385b30b6219fc8f1829d05160a24a02897f12e60da453ec97109ce115ca274357928a2a2453687d524ed021e2d785b3001e073c04580872846086c2e591b5036a03748c9949d0409021e33f800f0b66073c18b830706ae022c2d6949b0b62478c14e868708f2482c04391b502120dcc0d780dd01b602bc0628e17231e2aa43ea836318a629f49414c538b66271c43d887d14fe29c40e28c53257e2aaa53ec6990b4a1a2c3c987330e6a1cbc3e386e1218e52f49148a7ca18f26fc9098a6a94fb140434c8605297a4b0c2718a7c8fab52845474357811616cc2d6949b039e16bc33f91e3053a003c343868b06ae508c10d85cb1be646d40da80dd01b605bc102920b018a1f548f54357853a0a2404585b30b5a526c2d8867f23c6003c3438357165a4a141b4847924160dcc86343578cfe16cc04585ad2936478c3438357241711e48da81af06f60d0a4f0c2551f5d0d5e33f91e306e6003c2d981cf062e0c1c14e8289011616b4a4d85b10b4a11e404391b50212385c0d781b501ba036c06289e106ae2c9c4628acf11862bbc34c8c530c9e499458c4357801e0a7414485b10d460d5c95b81c70b62169400f920b25294ade45d929788ae22da905c6a3116a22f490588b8a52b49f40b884df25290d5e1448ad506ae2b1294ac1c70d464d1c3e587a10a1d49dea578a8a8ffb21b414a87fca4df253c14a94a4a4830a541868940a417139c429520589ce4e5a8e6c1a32481431e0438e171e624dc41298e3a93c327844ef845713c5385e9e58f31048a3bf2043d0db22e6021c0844c538b621a4c348868b2342435c95d91cc8fa706bc1a24357a4161f4c394825b0dc20d5a3e9c36d24161f4c95b4a5394a6254c14a8a9294a70a2c144897c949319340c094cc946745ac2894a3183021fa2517c58d0471287600d80e72409284e591829513450ca60e3817f1f1e44141944a0f84923bda42ed0c71c2d215694b929489f32f543c942ad83c2077c0f19276853b0ab42bb829c829f1a2c0a59115029e4ebca6284dc853b0ab451984f914264c9c629893b14be18ac52a808b14864c9c51b85a5039a13843558853053a2932429c457079249bc28942ad946613e400785a50d16214c50a8a6510b621742d891a1149e18c452b8855294629141568a2314c21384a7542ad8116073c8d0868b02860c5c8f5816f0b960ab409b92a723692156a728853a9b213e4007868b27da16b42d794b3003e28bc50781cf011653a42e591b5036a037406d8a1d02e2214c42a927c941f16bc2d883df09f2003c34593e928be283ca778a31062e4c8c8f5938929bd28be00793ed003e1a2c2d685af296616c4a6c84f92956073c04585cb236a06d4a4e8a1d143e28d45258a5325ca290250ec01f0d1616b42d794b30b6216943518a2f143a180c187862f0f961e848d54a1d839a1a8c5248a3f143a115c302830d2801527618b949c945f28bc516845729b552ae9f685af0b62003c00f868b0b5a52cca6c84f90b4a4fa4a2f8a0f0d4653bc51883172646052c8f594e329560c3c85e8a2b2875538e5058a2f12620f24a68926fa4de47eaa6fc6030d46172c10594e3039a0c3ca004a3189f2283c2d885a51462537aa77c4652899538e2d88847145e538c8d0845729db0f242ef8f4b05ae425200fc5af0b621a2c318814509e2531c26d91a1003e0f8a518d4ab09925352507ca31126e0a3c50754eb81b2115c8e854e98116050c18b9192a96753a427394b30c6252faa74ca4110962124271853f0c6228faa73c4e71485) (q (ReplayFast.packedGroup 6 0x15747df94af25062b9458d8b231f7e25044bd897f08c64aca4a0cfbf2766250430291ce95cb2c6c22a84f115c942c69d392b901f242c2a85d26f1319271607c89c5257242c49d349c5851e2712709cad5152a2c5c7098b1ea98f0a3ca7e8865298e21f2a84ca77157a2a8ca63c605061a27e24cbc98d134e258c4cb84570c0a0c341ab46598dda196431351cf9f7e531c5919195163607348e794012a0f118c492550393ca518614989c096572cac1498a94a83b1814186945c8cf3016c33c414f8aba15cc2d685b1029d4a0e8ca825d0af145d64ab89419282257a87ac29314d9054e18e8152983b117c59c4b5788b62d5a5b4c69d277527e60e58c1c93eb45d40e586a321622b245658a6d10a62b321abc6a52839054e1ab8153060e1c3418b89f513f22da2708d0f528a92da62d884df0b4a2da470881c325062b3c5648acb14da1a8c42984f115994a0e0e185b109be169485893a709e245d2858c6050d4630749a38b030f961e84a684e1193be278c4e781cb0c0a3076351846528012da62d884df0b4a13c470849f9851e16c426f830713f227165b489c3138e27144e68c1c96d328043028a71239e29da4fcc28f29662cdc4e5884514e927d618389f492530d7c1ae8928923f16c44fc891f12e2255c4b989791236115ca30491f8b622da48589283123a248c60e891ea50707148e7945d0c0a2572858c9972162269a5b4cb692a060d7c858c98d12c624a422b884493f325f44938961134a2cdc42249f58b62137c2d284f10df727e485886fb12e2255c4ba897329d625e237dc6a50df61f3439b89f529fe1e4c0e2892293eb1a945b49503250627d422b91cf123927e64be89a5166e1aac4fc5505919a0a3c4425503923e0d944cb4e1381b2384aa80d2632a020a3c9208b1508b62c32a80d26314ea2a845538e13155d53fe35294f317aa1beaa7ec871051e22daa63c6a50d4225ea94ac81b0522201a571c28f14e52506148894086af054c3868357063a3efc58d8a9f08ca13c4a634357863a13c43868b2316363efc26f83071296531c18b860315c64a541ab54c789be0c1c18b8ae4a767255414889aa974f0fb484d4a9f974e2a7a94ac9251403071450050b1928a24644a081c50c0a2802591c971216226224cdcaad1297266c4a54b1b96464eca556caad05260a3c58d415382a60c7454c4b2396460a6c94a4aad95160a6c55653b3a9fe268a4cdc9750522266a54cc70d232a15cc9d994c7153253f4584828f153953f654c84e529be0a3c00f8b18a9bf007c5554a9995320a3c00f92e49533007c54c54c7a98e261c272801f1331531e27184e7003e260a9d9d195276652cc043c087161a0a3c55054b395760a3c592408789c2021c147801f16394ece345898b103e269441084e1234218c44ce51959f7e46549d98b2309ce2a7a591cb23051e2ae29d9c29b05262a3c2738a86a32b46544d184e713114656a7f84e712e242c614889469f7f3efc8588b29051e2afa858d0b123293efe7df89a8a5c34b8403d529585262a3a572c6a32506072c289879d0f8e18bc9a3860315ca0a6c56652838d461bec3e587a10a26256e0e694848df718bc9a3860312b5054e18e81528923124425d415382a615cc00f800f04821c342ae8219042a054c2e585b107be10ac37d520ba74e25e25b4cb69051e27325b4c35d12451bee18390910df60c5c4c5897112b2261c48e8605039a28061ae945c82a71574007868b252a4ed42bc852d018603240a990d7284613641ee946c82a70c5c10c8215252a52b4a57855d0af21504107842f060e1c34007824114022da4221844729fa51a40a98ae315ca0d5ca63945d038a537a571c46308ce52cc571897896d30c1c5b48ae506ae531ca2e9283039a4ecc9054b69848210a45b45283860e50ec571928296d342445b44a01940242c48ca897ca9ff253c14889789f7f42c44be4b699f7e171c5b44e0f9c1e03c46c582771b05383e70782771c31484e54e828f130d1bee90980f70df553f67df921301ee262c4b88959130e1a948d5919b29793efe83d90a71f7e3d825b4cdd901ee2da254fca9f051e2c2aa7dc293156553e636980b8a9ef1a6459354f588f210b2386c08b0e191d963498691024a1d92867c187219d1aa63548396860b084c1048302841b0c0410683048eab1d541fe54f38d4a0e5a577c9e315de0d6459354f1a45a52aca5d54e58bbe0ad2a63ca03298d538e070844c9403280459454dfa28e4a0aa2ec6a528b9536e0199328a9b31514a324b699eda42142a68b68a99b01643eb53698a8a4ffa909cd791bb237047dfc5472579159e03485669f2b016402b8f929ba3122c26c41538482374483d90a7213e42a4018858102a6079c04c86f31f7e1ebc1338fb320b92da66ec8f6d26d23e52572c6030c0a2b92500d2131402473c5b4506fa0de3762a64d08705963f92a63cb2b06d62792a5dc58d047d42469d98dd120f60fb484854b3a506278aa57c54f176152b62a88bb0a957008c15b54a58aca0f7aa06c1a5281952861628fd4a93b403474e82cd1f91280650089e6a93701b49d746fb9ec2429c8488dd120f6151c37d547b82961faaa11d4c72959501646685f111a127761a4835d06be27729f6c1a529911c463648710a7cf07840ee826ea7474e8c99bd33727ce138c46a53a3a746242a9f3c4e7266d) (ReplayFast.packedGroup 6 0x1a6428081cb06fe193c22f84e30c0628ca392c67f23c6003c0648305028a050c0ab86fb0b4a1c3409c85ff0e4a0d1c3be47a78d46138c9ee93868efb16c433f91e30e1a169454c877d216227d23bec28f03925424588941d14dd1c96392827289930a3c56a84c915611c9610a914c8bff314c2ae90c716ba486434e8af315262c74569837f0c9e0a9c30487a70f561c7439293b105e50cb6327832c8acf0dd413941578286159c0a281b5034a06b418285b1001e03249f3867f23c61c3434385a502ae280c37d8b2b03d2098c1a2941f0a76256c20085ff232a0c3c55286990616385c5658acd09c61df28cac5a5001e1c3433f91e3060a16c406486fb0286159c0ab8b2b229b085c2e58b148bff314c59b85fe9657050c0a293e704de086c116808921a6180484a94c7256d1bee0a18145060a16c433f91e30e1a16945728a990df5280e13981e9140517fe62985ff0aba265493192712421280e0a1813f035a4f9c1388341045a0ad429d90d282af055c0ad83070286051418285b10cfe478c064870d0b4a172c54c8e570df5256e0d681b5015a434a334caad14060daca814097812e1cca182c70d0cfe478c7df80c9001e256c18286688e5707ac13746698cfe478c334432d86fe181418582a70fbe1c8439582ef85de066e0cd832c8cd32ab458d8375165609c49b389e9043a4afa182c70d0cfe478c4ad90c1001e03249f3868b232a19a4991814323d60aac0a5820305524b0c138826f066607a40f58305005224d48a680ad034e527a961c2ab27ce0cc4a7881e904e519a633f91e30e1a3efc58d8aad1656072c3b2830b0cd1465633f91e30e1a3efc58d895b155a2cac0e583070cd346543344b2b8be20a3c14d830f26662ad2556caad05362caa709c20b04dd256e386867f23c6247c7df85f116361a8c4ad8e1306d646549d24e139c26249295fcb1b2a064d9c197817f0e521e84370921101ea4e2a95cc45f08ca2c0a959c45f16054a160f58272a3070f24272928525212c568c18e2d01e2368a553c36b12fd26564ca8aa7051e2c522aec55d13594a8e39292a4a50b510c8fd528386d648443cd87bf1c3619bc34e948a817f1a8c05f94d0983b119460e41f980b607e2940c46508be2a5a917c927135a2cdc9085175964e0a3c55e4ad595aa0a3c53b4e1382a6246a3b2c76522e92c7e5878b1f09ca384a4f4c35306aa27a290cc28f0392157453a8a83257e2aba863c35f06aa2bca84ac81910fa0a3c462508f8d4a53da70bcacf051e29c2629d4b313492c462f8869903920c3c9628bd525212b8e16d8eda955b2cac1478ac0954b0c2c56a494b9d3a3f241648f1892830734289491fa76625fa3b2caad05362b8a334c6a32a0648bc595462d8eca00a2300d505104117fe4f3828f13951576561828f1659032633f91e30191054e1488918829f36ac1f6901a8193054c345891f02964e242ae80af0e1a16944a085730b9616b42d8814f07c6032499191eb1532082c10894c50bfe1804316866929fa2c245818b05234214043518603217a5344576879925862c3a334c5b10b96252c58993a7163223141e486692342177c84a494b8b62172c2d286a308ca4a843ce87990f8e1d8433492af162222fc54580d123f6468486c83ed0bbe41fc8548f65095e0b5476d46698bda0b6416b90f51ec212bc737462d8b62541458e8b0d162a4a14a7691a08c0307241478395061e498ca598aaf154e2a8459b83c90cd21d8c263908e8bff16c400782410b4a18b455285ff16122c0c58286a30c064d54a6845ff8bfe2c4c9d3894b163117fe351846513f240cc6d1901f1e4217fc300860300e60e9c0ea85471622079c3be936d0ddd2a9658e8b0d162a4a144a5462d8b6207241478c530c5a53f454e8a972342117c85e9219069229ea316c5b10c5a2a94a7094de8c5b072495184650f3a486479087c705ba18b2629d4b3155e2a9c5508b3712970f2480f40c982a61a2c48f814b128216c40a785730e1a003c2d2932323d62a643f5894b061e03223f5c97d12e225144b9897912ea036422b86a3218d03262d8868b271216944a587eb039a032440689832342180c85e945d0692259a3f5c9990c06280449140c98b621a2c9c48c5308ae030c06488110fd64682629c1cd24320d5c1af8603133d252e4c58953132a26944ce86ab1c2d25060a9868b123e052c9c4855d0e1a003ca5694af0af22c6c8ca81eb12822a7c2329323028647ac108842918a652bc860855d12964a0a4a0c00f0aba15e40f5870d232a2c6ca5794ad1f7e054c345891f02964e245919323028647ac1088941061e25ec231842918a7314c87a84f107c943d6a1982d71bab41fc84a83ed1ba9314e85482d728d127161ba826c92832c8c8ca8b1b295e3efc860855d250625044bd84630852252e95a804702c20484629802892832c8c58d89410c0613c44a5494186ae2804a83491f9532247c0a9855d0e1a16944a085730b62271487a830f06162b245658acf14da1a8c0e58853003e2b328e7c28f061229d24e2c5b121ea271485885b10b4a007c4fa49c583920a3c4e2950906be50eca0e8a70a1eb16c42d2801f2a0125067df8941061e0c2c556d0f515a1250654f8fbf16364a0c4fc860309e22ab248fc70d15ca054c48f894095cb2b94a40897c95cb0c3c94049419f7e250418794809283))))) (q (q (q (ReplayFast.packedGroup 6 0x486462a922f1752464c07b85070a024dbc84a846ca45f48bc90c8c550a9a141c280936f218e1cf43b5846d05324af2863c5070a02431a90cc21724322ea2917c3f502ca34f290cc03301ee464c283850108da1dac39e83bd1a81464e1fb83fb1a0612bc69e40818102464a901c581081943862a681e680a3014487051fb842e154c90e91cf842a05d203fc4f300fd46567c792390995460e35385109f7307347dc51758712184434a516b88ee037ca1690f6a16742cc1025101a2020b841658e90a2bb291c2f88a44a29b185c26d510587e6398219cc33924e9440673482cd1e1536562f182b28bcb36546c983eb1b2117862f285e10d29431e9b7909508d542c68c7856114fa01b487b50958eda1cfa2ecc5db0bb21a52195d2870655331e35686c0998b331c66281bea11f1834305853e9dd30c6c3f24e59836a114270bd31b22024c1a709c61127e9307635381cb08d2144a5d3cfd320720b2c79244d389a601ac1f2407f8c1e136a03ec07f000201f25b4c01d07c52d7629885290af12cae9e0857896530c2c3b24affa5822bfa591d087174e376a54fca9f1645053e0a79024963f14bc2938578962f492c14285bd29492c4e2a9921c850f077c1434701810a1c0257fcb0f06922bf2577c14302dd2b5610d85630af12b4e2b08578959b26a414a8a64959728e4a3f8b28958b0d6c1b48b0e8a6b14d429685789563180c272941495432a84a1f8a2c95432a84a1f893295430a6ca1f8a42909321244258028953314c453e4a9387ca019c8734565875e1592196c32d15dd29be01792d694a700bc98042f9824a0be2519c6a3211d28be30994389407184c95d49f580664f1a318c5472405186e30986308b8b186c2e249d98a0648fa2b2c5650a7d273688c83b8932f018c9d749958ed61b3a4c8c0df020925fea618a4292fb159422185be92eb50340b8496ba9f21c224b0c05b22b9256e0f081dd04d9222686991a28fd7015c02c8ee88f4f1514a18477d84f628ba3b3d0d302ed18b60f1862c8e5737ec1f68dfc820f11d4083472580763582386c54522cd1bee6c2824d1ad91806a3882551cb2094ca3845ff9be60a722aec1c5283913263458565029a529221ec181271d10ee7d38d8707ee3eb2196c32d069e0d944ec432d95fe0d344ff4305825a12ea175c64d030213ea0cdc1230bd503269089105065d02fe05f834f06ca276a05fca05069a2c02043c00f019219fc8f1868b017e159c043820b2645055e31894ca817f066c0ab83050b6219fc8f180c90e1a003c3458087062e4c8c8f5814b017e0ecc30082eb212a169428086a3065a22fc45d88c111a221b4301864d271a0e0c8b5432d851e222443b84e3162102fe15593e70df5021e0cd8157060a16c433f91e3010e02fc84791751c2e0e04302830b065a10f454793a70b6219fc8f18b130be2423c2d2868b0992137c26d83c7087647ea264c5b11626141c84785a528aa1f14376864d164110f62f881c9012e4b12196c0bf03360c142d8867f23c60cb49d3867f23c602fc1968a8f060a16c45898b190336021c70b830b22ea17c484785a523062c22196c67f23c6066c05f808722ea0a3c5558b1109ca2a7205fc0870336055c18285b10cfe478c196843d257210f40e586a30b6219fc8f185a50d1602fc2f884c9061629b456580cf139e0dac90893bb0f3a1e6c1e387c70f7e49a470d84df2739132633f91e30396169434584c901a24a0c4e786050b5e137c26d83c716d113262d8867f23c62b2c30285af09ce2c0a05fc43d0b6219fc8f18ad5154a2c5c05f84e7161d10f62d8828f061e4a040e585b10b4a1a2c264835f258a504ca1d873509be1d9c26d83c7152e034421e44c9939a504c551432d810e066c18285b1001e03249f3867f23c60cb426492b9039619fc8f1855d159a181418592e50b5f1a8c992455d8be2072c35185b10cfe478c2d284e30f4e144c185879d0f321dfc3b08a528993066c043830f001e03249f38305065a0d7c3be432d8b6219fc8f185a5163e16c460e828f061e132455888892342138c94283472875021e0cd83050b6219fc8f1870d0b4a1a2c6298b370aba265493181cb0d3a021c9dd83c724ad021e0cd83050b62498c386867f23c615746298b370b4a0cb42b9808724810cb614791cf06be2abca1d84e11541066e345819b2646003c064867f23c616bc105856685d71a2ca4d84dc833716bc33f91e30e1a16940cd82eb12fe25e44b289570d3214041aa832c85d71c3433f91e30b5e066c18285b10b4a1a941758991134e25744b5850706be0cb2175c305039a1fac386867f23c616bc392819b95ca314c2ae895312fa431c4b789610f26193c153872f0e46066c17545af860a16bc2d6800f01924f9c33f91e30e1a1a2c2ff872b062e4c8c8f582ab12b60cc4709495ba50a256c404853e92b74a1429f937b24de208a395c72b060a1fae2b9801e8e571c3433f91e30bfe0c142d885a50e5625e44ba84e30fd51cae38685ff0e56248c0e287248e5717fc0e687258e1a19fc8f183050b622b9454c899706be53fa2ffc3050b62003c06493e70cfe478c386868b0c0217fc1838ae523d60aac0a586fba5861cac8d045ff92fa15741af8c530f261cd43d0922e82af0c142d8867f23c61c342d28139028a050c0ab86fb0bfe1c94187830b154a385c5628acb159a) (ReplayFast.packedGroup 6 0x8dc64d85371a2124be1c4838b294e0c34a6a42b9870e33f46ab8c5917864824513828f071608e429b8389046e008c15c8c9b04b606ec0d48219020a24bc153892c944f0e1467e8d5718b22f0c12d838914320e1c513838b047214dc11b80230572447a904c38b19fa355c62c8bc304b60e245038387047214dc11b80230572326c1538a089aaf33f464292dd04920d3e1a78d5719a5447e1538c9a9aaf0e1c1c28372869f0e2c1c38a09070a282c1a78a169a5b16aca07496183ae2582685c5090a16136a611c59d18461eca5b0d2470f912d662a683f925791ef63de81e685df0c2c15386050c9e1a642f882ef29112c8618e911e85df1c6439182ee91fb071c93345f98bf217dc29f46759a92355c1658d468c57071c8e944db8ac20f7a0ccc5010332141c2818b5288d71d1c1e843dba4aa19920ccc5010a06115426d81991a1618ac47e88ff0a0a2d64183867f0cfa11ac0a2926923020f6c1ee84a50916055c0b98175034e022487384150051166e0e9839a8333140c2808b4116c219d426d8503033214042cd8d2d16bd166e3588b630b362c8233ac46b0bda19d433686288b37166c3e64d2d8a0614042828b5916c2187c23584550b82119c4d080e11a5a43ee2a7857896c3136c341867f0cf611ac28184ff0a0243fc5b04c878cca4824a7944db89b6186c64344db990e11ac28184ff0a02115447f88fd093a12a426d83db0c5624d429f92630d0a1a3c30790fb1655498e26c81b5036e439c2c78694a2430c841ce50c78ac24b4a696c5b907b61142315c54f08d5122633f85b117620864324446b9a16141c28185050a0211542448b5916a62d0431590c708d61364070867d1342119c2e78b5e88d7140428184551a1612242828b590a0e2d4c26d83db11fa23fc23590e7218e13643098d2ca18f140c2808505028a2d6226dc4d709aa06d434584508913342c28385030a0a140422a8b5916a6136c1ee8489034e039422490c7224210b4023804122f14486280850311fa14145ac83b328d9431e280850311fa14145ac83b328da140c280850516b2013c02291788913141c281850116a6115431590e70a0a2d6426d83db11fa0ecc23584110a7e140c280850509122d62315c5030a0214145ac8b410a0e2d4c23585b116be119c4d0862b1761136e28085030a0e2d4c2828b590766342c22a84db08a21a2c93444db8a02140c47e850716a614145ac8d0b08d611540da914d09b61a2c309844b1a5b104429f4d0b8a06141428084f116b1333e2d890e6990f1414281850116b1312e37b863096772ec42bc856108a11da62af86130a7d1ce612080508933141c2818b3a890f09d42b6446b8aa211aa236c76b0eb111ae24c8739090e141c2808cff08da312c3b4846a989743948c98b6d884633a2236c49919fe1ce42368bc48ee30984890446d8aa630c462585531862121c29480f5006e097c283850108da1dc436a92f105ba321c1658cd5193a048498b4b3b8e961d1c3ad873b0812000c1df45418a0e140c93144998e72121c24c85530a822cec5d18b79007e1e245cd849f05c22dca59dc73d0ed6141c2808b3a8a8315043e48ba316f200fc1de44998e72121c2a084990e760ee224cc773181a150424c816507721d043c585050a0213a424f8d2c893312642a985070a022db45ee91090e7a1dac2354b6d8932171c86344998a82126401f8ccf26de1cec87287471a5e49bc5b682e118252db65b6852d0a56141c28184ff0086048c014808d0812342c68e526f8a0e141402a806307a6343a685c0a9014a442a667c3bf2386303628185050ba611fa24cc55318a1121e60685531862312c606849919e633fc2a98c310a4e15046858b8f0062121c5e28ccf0dde0b740f38cd5048209341658c87288a3272667c5d30a06141466744878062174c281850501e6097c31886ef0dea1dcc3698487001a02e2685c5531a1630c2667c77308fd126660685531862126467c83fb171e333c5fb8d0b85ae058c65b4ccf8aa630341708c3089331264625c2e117ed30362a9854107ee0fd41f48ccf24de2e7c6858c4b27f600fc3c48d2d0782018c296852b0e7643948c98d1b05c230340218123082600a2937c55324de2de401f878909262e6a3c4c5030a0a1e22937c55324de49c461b47898ba61e243e7527185c205945fd526f8a4a13c49694ccf8aa6150429285030a0a343c6288ba31a724b4c01f84cd1a5e174c1e08789a38611fa3b6c7730f091ce639c8d03199e141c2828501094e34f46a084e90f121db4235c5c708d5495e3c5874ca327141c2818581080d306603c86cb0ee12cee07b846c8e731ce459d8d3c8e73333c8c98c190a0a14049a087389a671e2c2744b3ba326306466792571a6600f41dd873b0e8e1414280926f1a26133459d526f8a0e14141e9913b00b231ec1088ba8a4c702542045257807a0eec8e19218999f464c60c8ccf1a0600f41fb83f507d22ea469e8d130ac24b4c2668d3324321af43a083c10a9a490610b8c54999f333c5d483fb094e34f2667d1931832086410b8ccf05aa315290cc5030a0a044c24051939a82486468184af1a7a490468f919324ae1e14282850109d1464e9208d1f0b02495c3d691931752085c2e38c550a8e09542ce52578a0e140c87284070b023502920d219083e340a91fc123005148be02c83d2a433)) (q (ReplayFast.packedGroup 6 0x1a74326825b0ccd211e42393271041211e35387f5038e4bb4408845d0a221e842d38507108e493c6888800908f205432688228fdf1fbc48586a712211fbe35086a312111c2e1a38c4887fb0a9c95243cd88be11a4475439f8cf60e7a14fc14509ad05f61d783b30c0a180c4479293117d04ee97688bb10124c5c462845f039620bc09d86c10d2e234497a85108277202421490d901e24c5c46288b726aa202497688bb08be20bc992879d0ea610a486c80b30162211c12085c101a21fbc13a83a3075e0ecc2bb829f119a1c2c35183fd23960f3445f86b5252605f4447838102761fa29aac3b309ce13844668d33117d4c9690888d0a1b322dc423882f10124c5c462824125da22ec22f85c101a209d42bb88cd0d46436414f87130f664c942cf88c1280a1e02992c3ad075e4c92423c82f25da22ec4049317118a117c0e580d1004a0eb400c83af108e032c05a88b70aee233435190d90a221e6c8aa88c127220964992c4391c8d4c5e464880925da22ec23088c5105e4bf4468921125eb1e6c8aa83ad07624bd421652fda5da11ea97ac0af11820dac9c852ed8b7a4bb2335c64d11810f261e491f509c219aa976c3af076203ac22952dd876634ca96bc5b108954b0e239844aa58303ac87452bf85ba3c4a8e1d1c309094af628f859c8657193c19552bb9e8e406c16a8ec8a57334cc87c91aca56f3ae479b82e120d14a1e94382dd194d4a1e9438e77058e398a943c2c505be3c5a942d25f275e0a1284ad09508dd159e113856698774ca461d5283861e451a224c44508914a06189919ea4eb071c8d2510189e246024cbc5b1132d1ae688086b8a4e32aa4a4c526f9dc239cc1658e98a4cf0b5c1679066a4c7514c7b052558cfa452a923c52725f92496492828f139148fe0969106a46f069c33f8282a46309549e952238292447a6e8c60f1ba1355e0728d56a4130dbc9af51e99e4209548194acd88d21b7a565cacb159a51fc9e851d186d62bd2224c4490859461601c83be8cc319847da5183a2fe00e49235121a30a175288fc60f09b1339e29b8ce6a227444c7bf50eb8b66021a774c273013e09b26abc41521cd34ee87c91149a6f037c142447781c216c423b90e69a67051430784f309b134ae0e385109a230e0430287a89a030d1c12893d28d731ae47a34cfd83a22bba678c22f0caa0d12673c22b0fc5338e02b807a99b710fca16474d9a661d323a8c7512269046e08d86e699a710fc1f14ccd85960b741708e8e994f329c16482db1fbd329e75d82c31d35322e0fd828498f318447744c49863a4ab2605c17f06b2064a1eec5b107ba11425e7c6af2241148e0e39183246e13ea003c24d0a8e09dc2e3800683e70e140f98cdb070e0dd20f9c523181607cc0888387070a10ac5e7818f13ab27744f489d48a470e1c1c4926d194e148c1638d3a8a4707cc25c811083e734dc1c3838903e634ec2918c61194d1eb636690e30bab09dc9e44523a592336c0db81bb035206c41618c49042a0aec66243a5a5ea2eb20f9c38707120e2c0f98c8b074a302c1708c49059a0b7c6538cdb0566098c29b93da874b0e9462492df194e06dc0dd81a903620b0410a8cc4874b0e1c1c482cb19a507ce1d2849f03e634aa1d2cc0b059a31e465341f399c6312463c8ca70baa15145be8119199a07cc1e0917f179e09dc87590e30f5a339a0f9c5830a8a0e945be81d70e761cfc87185230f5e339c5e78093279207cc01c86b499cf160c1248fb322f6336a63cc5830a8a0ed41d28b7d03ae4b7c63c8bbd181634ac01c809322fe044c2e9873b0d6a438c29181f32791338e1c3838905c20b2c6058cd3a4da329a666c387071214a42a98c4905960acc6534cb5a46247d264dc509244532162a693cc985f010c91f4bf589ce1a9c231946697b71ac41ce4bc388be48425c6c35505dd1ff611b80a30ff9116622c85a723a129ae2b885750a7d1ae60f291011fd20b24764434fa0a241742189058850f078414342e3861e0d7c2f882e28573184418042218c221f920fbc6b903ed04465be838707120e2c15c8111190a4b741a78bc3177a326c110826919a60c9c53582e9042a32d2110cb7d17b62e3402b834f177a326c67e8111190a160c96e82b9048230bc2a3803103ce1bbc87186f904420a9c0fa4bdb842e0864617834f177a326c15e8cb4869f044415c80af04de085c1a74b6f887e4fea1a7c111190a33f496e93c90e121b4c97680af057209045c68b6f18c504461a78bc3022203c45c68bdb069e2f0c08880f1171a2fd41c5838725d6339c67e8b7d0c621bbc37c90e526424c1c671842f27f52fd61a78bc302220a4c0788b8d19fa0d3c5e182b904820e2c1c392eb19ce16045138bdb842e30ba513c54719da18c2088c34f17860e2c1c392eb19ce0ae41208cfd022230bc3188037125f47a437a411187160e1c9758ce719fa0d3c5e18581057209041318cd3125e326c10b8b6f02224c6c68086d50f663eca497d30925be340416f8bf482230e2c1c392eb19ce0d3c5e192ed07520ae41208b7d03ae2e345b7805726361b3435a8119022233c42528bf4869f0ae41328c2f199a334c0578bbd0586326a15cccfd0572096c1248bdb17850ae61a782b9196a289c49781bb25ba31648f7492f87160e1478a892f0aee4faa513cb7d070e0e241c583851416286496e82e90472) (ReplayFast.packedGroup 6 0x42422a86df11b10d86411834f876e00441c68833069e4f3c8558f34869f0ebc1d88295052e203446e847708f2234c1a78361106120ce00883af109e21842a693cf10660a546a993ff1c9d21861db8011075e35e47a78e0500b203c493b8f6c909f004446b8347015e20c49d688d89067094c9e7482f8d3a474a1dbc3b7002220c41b588e09047312406743b7904614ac00c90db04820edc00883b11b6e41640198059105e203403c86c70da220cc98d8e3e906714ac00c80c721b520be4118db701ee03c482e84291c7d208e295801921b609041db8011076245ec1318823106603c472a8e191cbe16042a2882f0f9120ce6e78d531b1637642c080390a8a0efc417c73b0e7e438c3d78b85021d208e00888231aa6362c6ec803925e2151492248238066016403c86c70da249dc72f92f11f890ede008852b00320ebc1d88dc9211600cc1db905121b645ec1208e4f213203c404a854516c10ede1d78dc90066004484c852b0032436c12083af0762422c2c087e706d620c2008c3ad075e0ec400883ed0066422c41785c120de0edc828825926510ede1d783ad20de00441f68823075e0edc1058f92905f00441f683af075a4ed4411821520420e84828820b1f2641bc1dbc3af006614ac00c90db048245ec1318e4f1f7603c489043a1868e0e3c06786af07390046411882f075e0eb429583b11b92373c00883b70072354c10a820b1b4e360c0fc86fd0e0e1ebc41993b5074245ec2f282bb1b6d20ce1d783ad0a5600642e0883320dd211e1c780ce8023208c10583b11b9e0ebc6e48823105e0eb429580191b0607e437e87af002217048378545106716042ce824121b500461d78dc91b0607e437e87070dfe016c0eb83b11b9e0ecc6eb83ad0a560e8c00c93b5042a369c86d83a10bca046415d80111b6e02641318d8a874314ac00c90db04820ec46e7853b004e0ad415b8611064a0c0c8be81a5036a362c1d08265044e033c08290b6904720bc1d783ad286a208c419884707da360c0fc86f90dde438412a906e908f20cc42788470435213e1d783b121160eb4a1a854d104614ac29985790b8241bc12a858119da4382423c3ad075e50d429d80270c82426c1658feb10730c6415a4833841e0eb41d794350a9a208c1d8883907da422c81082d505ae0af41678ecf21363fac828935f06620c944198fba90730eb41d794350a9a208c1d88dcf1b4e0b5416b82bd059e35946ed85e51b6e4d7c19883251b1620ce121916903cd20be1d783ad004214cc1738847286a20cc4178205041e04ec1848da6905f0ebc1d6853b05ce009c15a8847286a20cc2f283b11b9e208c2958533105e0b2c41c8dda908f14ec1738027056a082c10a882e90670ebc1f6853b05ce009c15a8feb0762422c01983ad0a5614cc419882f0596426c41cc6410af217048378255265120ce1d783ed05ce00842998205041e04ec1849020905f0ebc41783ed1fd640841748f92905f0eb41d785e51b4e0ba46c1482ba1c645f2411c033007e35e240ac5450f91202689783be900b1a1433d864883f3156c0fc46c3a6421b0c9b74729828a13c426b471f83f649348cf8227056d19ae1f68e4c8b4b14ac299857923f2033e06788d08a1f11cc0be40cf819e20ba26ec4c109f505f61d783b125ad033e46284dd019e233434c817d027621b41c18501038e1c7c28787a10cd61ea226ec13b10da0ebc1d885a50b5216ac46492c31175033e06788c50d3a230432684dd0e3f4d5445b44dd83024b7445f81c70a0204ec43683830a1e28c43cc878f09f6131c37685770b522322067c13b10da0ebc1d880cf01b2202445d83cd88ea538a09dc13b079a4bb445d88c5252e04ec1e6882f1182060446888c50d3a0dac0e391a50f0204c42f6940509ea46621e6c1d325360d9e8fc93b485df0c4c1808331073504ee09d82ef06ce0f321fecccd194d0d9e18e836723f220e4976883308c220f441b83b303a2452c94d839b0cfa20ec1a3830b289e137c271918110690f36177813b06ce14ec013882b03a20c4c9d483cd241e0adc18043cd90720a6441342ef82762014907836725da0bbc06888ef11524c9c1e68b8d11d90bbe9768805241e0d9c17783cd8a76009c99382b70602224c45088a311161a642f8864f06b219943ed87a1271a2262180c1d10626050c92a830085df4bb41e6920f05de06040bf88ac879b140428388e685df483c0e192ed079a1e943e6932707fa04e409e871f09ba4c9c1ac82ef12162f0c476471f875e0ecc45988b111560c2c302945509be135a1fec53b0a5617ec3e683810d7e068436e871f0e520ff445988b106d60c2c30294550322137c098919887fb0ff448a830b28ad0f361c0920f03864bb43728139027a13741e683af0766478c41188f289bb0ebc1d988fb1046478a1e6c3af076647e48f183cd0cfa137436f88aa900b0d9c0e192ed0a7614ac29c8533075e0ecc402884d10c2141c068924f10860e04a5f845f24221e6440a86bf027204f48f1884f104719f426e481583022142402d1f906ce4bb414c80b511d6244c1b68901038606040c991550f364e3448447f988aa10b23fac899252623ca1b3c8190fea211c40e836710461ac43fc920f0dbe20123fcc4550d810d9e1b3879b0fea4bb440888232422115c40643678fea1fe41b38815030245543df938b1046))) (q (q (ReplayFast.packedGroup 6 0x33a125c3af07620ecc82584bf20ad091e26f83608043137c1b084df0a7614ac123861f004208962fd91988043091c010883509c620da010c4b7048e0084299824b071a04ec1128205063a14ec01382b5075a0ebc1d982e30c4a3dcc7e58e1d1f9a3f44783805b0ab60fac64284bf07ad0b8e29d8027056a3f54339830b11290896098834709be0c4c3288301044a23ec4788a490386022c409424b82620d1c067830f0d4a07141cb87330e6a1c5c37082e30e322412123c347048e0c1c1258131063a033c2f9831b10761c6c39a86e10e32240a38dc793121517ce18e80cf060e0c8c2f94719838a06040c845f391f220ec45081c524b61c6439792c51229092e123830709be14ec29591990bf6092c8d685f306420d1c06788f1112e496c38c872f0f2623fa2f9c24709be46642f6853b0a5617ec12591ad060e0d1c19080cf0e361f6447d85f324b51f6699985890fb21c7492d88f28e37228c99988988be71c6c38c87bf0e5e1e4c48685898c9a1a7c332424b89be466429d852b0bf6009c41c4247868e137c29d8027075a0ec42f982b5044a23e441a88f10c2223ec12391990bda23cc3fc8780848f23c441a8181075a0ec409884b70c921a5c47987f924e9089629d8027056e0cc419282b50a560ebc42684b70bf6211c11282470b12213c1258e2905aa379a427c3af07623b2c16a901c8b133e7416a8e86848f0eb41d7900f05aa3af2112c4df075a0ebc1d88e6b1e763d2477d8dfd007a02542c48247044a1c243a183bb286a21261088c78908f0eb41d984bf108e21241d683b107660b546f58ec31da6092c744484d8a76009c15b8331064a0eb41d883b3109a213c25f90a11cba3dac7e1824b2105213e1d683af0762423472990711ea63ef4125c095006e1534125858910a20f02426c3ad075e0ec4426884f0a960b5c80e8e291f3a403c04a93cd04961624428d2ff0e75213e1d683af07623cec7a48efb1bfa15249e6873b21c6091c8be484d875a0ecc25f884705ae21267a08e031dfe1adc7b44847875a0ec41d990291e4638bc7d09015012a092c2c4822507d61c0c9b745f3875e0ecc2f9884d108e12dc33982d7109119ce1d783b31fee12fc7f645f389be23e433984b7235a22541d683af076623ec99380cf06123f547e58e1d1f9a3f442f993cd07d64d92339d19911f617b4339484d875e0ecc419884705aa21267e684bf1fa1211e1d783b31e2212fc7864833875e0ecc74b84bf1d2519ce1d683b1085a20d447988f108aa1e021d0c78f0a0a12fc262867286c30ebc1d9829e844706cc34a409986c20a9429d852b01320b241658223096e0e84754422380221f9c0b18ee08133088c1b08f25002220cc7b782cd013120ce29d852b074319042fd436184460b0415f82bd1ce612dc7b742ff8c220bfa012c0250447085c0084025804a088c1d88832804b088c6138223004a0ebc7a783e91ec20d842148e051eda00e4295853307824ca43a285c10daa15e498d93270536033a111c3ad1e8600441d082bd0592088a1d0c3ad1e863f94423908705c20b5c1d04847875a12dc7628f430a76009c29582b526f60b5418d90169067309c7ac482b85ba0b6c770440b8d5e45b2201d327019d0096201840b00491fb680b82bd1fc9102e008853b0a560eb41d987ed0bf612ec0b1853b004e0eb41d8840b05ae0af47fd90a5210e0adc9b7832506621cec4158fc6881714ec01383ad07621f9c80b82b726de0c94198873b21c6102a3f6c53b004e0eb49e787ed096e3b1416482d51fca20e480b47ed87660eb400890870976058c16b90168fcf3f4c1659038881740ac8be8fa28807009429d852b0806102c2fd84b71d6e0b5432090088817419c00882d705c240240b18eb6880b19049bd4403804a0b3c16d93cf074300441d68223a02e058c762409982c639ca012c02501323cd41d88f59075a3d0c29d852b1eda16043f386631ede17ec32083a11e49026679a83ad1e86004401e8e7302c60574792839b108d009604c8f01075a3d0c0138021004a006411180391c0a099c424422381323c041d78f4f07663d9c1d88f59075a3d0c01285390746088c13387ed047608f49768331109a214478984050806102a111c3b11eb2381404a83ad1e860eec3a286d5017203bc39d90e524c63db499493070b8210bc23d409987623d6429d8027013216244198709044645f419282b7109d102e08c83bb0e7643943b986b508160f3c966484f84ea0044010853304ee3bbc1028301011653f44064833875a3d0c3a183b906c315147b64011802214ac1d68019210a0d84120825521b63d0a1b0c3ad0762004483a8361075e14cc84285810a5615e42e08dc10766420483683a310463d0c1058f8d03ae156c41990870ba6150c896483386c214ec29585fa904700c42a38c2286c30eb400883611e8615dc9938833104609548424833875a00446e080ef01ee430497e907a904700441d68dc100620ebc836805900ea1b1437881e70a8e42123d6c0b9076f1b3c362807486c30eb40088dc1076241d42958019042a082c80b8f8d0742411486d917b0482098c72290851f6e00b407887ad26350d3e018855b0f790046008834f02760edc0138021004a14e400c8361109208eca05436180220d3c09d8871019e0d841b788a710622384411880d052647e446e4823818e) (ReplayFast.packedGroup 6 0x9c187830b0276033c432824b860247049564247848e0dac1b48826848f1694123801904960a2443e92831109091e007824b052a091a125c0190a7614ac29c8533297e4a0ca6042478032091c8a3830f0612208445080df1915091e34f8019121620640c9830f01be34dc645945503de509c44c422585120a5c440417d88aa115c0be88ee8443022c8d141a18b56214a0cfc4f106c1064e1d783b30c0618143fa418b875e0ec41e640bd86b2469a05bc3af0766224c94988e28033006412381928033091c99b93a3016e00640c584e111ba046c4068403033e0a4443883230852384c11280bc833f0ebc1d8845508ba538c469418b89be091c9d18909266e00640578837121a23fc34d8181033e4a7c0c59235019d067e08d881883174a7ca7481a1019d02f61d783b3203e12fc81740b7816e033c99393a2816f137c47988fb033e238c478831b106900661239337003100860d68172803300641238835016e13844184019848e00649d1853b004e0ad4010820b18f100661238019016e08840c58bcf235a033c11284e101790896184889084430064010818b179e0c8c067835d075a0ebc1d98fff1f924004803822509d612fc08c85d70eda120a00cc0210a56006486d826309be14ec013818b06464c9c1258217041645dc11082b5100a48a2125c323096e03520c5c4df06c24e8a05bc247274602dc1a388ff106e243401084df264e0c8c067869f031604c438c915504161cc411094dd03430c2444c418b8646035610b8174816f20dc47f824711e6008405b80d507ae00e40c580d5075e0684112c3eb07f2085c6d741a189da4cfc1dd418b81aa00e41258095121a14ac00c861f09ca0eec3a286d5031604c486d82411492070c05c40b7921a20dc12381a12745008605b8021097a064e2bb93a2816f02dc0c941a186ca0b8a0c9c0211212138446e40b7816e064c43e8021097a068414880cf253e4e8a0d0c2931031064e05b813b0326477414d88188327064c8f8881883274bb499a40d38b4e16a447392ed10f902de01084e3016e034c08dc29b052604ec06793271109034e270880c816f008425e84df2746073c191811a8043091c9d188f3004202dc99380cf039a23ec1a382a511e2034c16082cd258a1cd441a86e10879034e47888fb266646b405ec309112902de9d18835004202dc06788fb054a02f48d68894817b1a7c1b2830929261cd439888f10dc21efc3268719059a199205bc38d0c3e064a010c24701a620d4069883d01a6008405b88370342138c41d40b781aa0f5c01c824b012a20dc27184e110760eec5e78745019e1b5405e8295016d06865e7835f019d062e26f853b0a560892069c0d3048e4cda08dc08b281a05da069c24701a623c40698021075e0ecc47f811b07ae062c25f8dfd05ba0b6c72984b71bcd062e70182dd05b6397425b8dea823706840c7811b07620ecc0c584bf1eae3b4c16e84b72141062e1d783b11e923b2c16e84b72119046e0c784e10a76009c1d7811b097e062c25b88331cd60d7416782b5019e0c54750418b897e0eb41d7818b1e760b74838418b812a14ec01383af00720eec39d874121ca1ed420685170a3e062c3398f53059e0d7481282b50626033a0c5c36b0be9046e1d783b3074212dc08d909705ba3d3208dc18f031613840e384c506d60eb41d9811b1e820b74841411b812a14141d183b300720eec39d874121ca1ed420684090a2e147c29083cf086e17d435a8d3102350e860c7853b004e0ecc4198e7106ba0b3c15a80cf1d4e0c5618a8902834313841d783b30496025406a803907761cec3a090e50ee61ed420692030a2e147c2c2858720c6071c28284bf0982121466b8113022e064475886dd096e1bb482a869d0be903561d683af0766410c25f903c81a7008406a80d31216239c976887d179e033c28782911211034e06a82470042068406988e3033f4bb443b83b1033e204c23b829111ed067e976828f10ed034e010824701aa068427080d311a64bb443840d3851e0d7427083a1019a034c1eb86ab038e06041d783b105120a440cf91a508aa1134469419f875a067a1ebc3af076638e425f8e3c833f060401a80b90d9e1b543b5874508de0eec0cf8f2a87430e8412584e10d560df40e381810a060a2414886e70d7e45543cc9391087a34ac04a80350172265423743a1875e0ecc26184c5209d06860678bcf2745064e1d080ce81ab091c01080d5032604ec06781a107432f3c47c41a1a3660f5c20583a101a22f3c0e38181110a24443f78915070616ac32681a10986148a205c40b27450f5e22e845f074248ac5e7891087432f3c410419389be064c47d831b8636115c46a431b86ca1aac0e38181234a1444098879b23321efc2f68588833f1aac0e391a505aa3ee20c9c6ab06fa071c0c08503075e0ecc1ae824b0326067c82784c309ee1afc18d9258833f0e8421892588327092c1d783b3032610dc27b904e8327067c355837d038e060428183af04960c6c21b91a51f720b5479640d583020e8c1d683af121623cc3f8890d0c9a0b8c1be81c506ca092c1eb86e10e5a27640c8819309f610dc01a81131e5a40f406a873b19090f5e1b2869f0a7614ac29c85330fb6199c1399231297d068628181a10dce1ea43c884dc8637092c1d783b3086210cc21a904f034213043d442e3979e)) (q (ReplayFast.packedGroup 6 0x15249e644338d621b02206c31319f902060a080808327027c0c9440b8b6a355a201c19918050f5e0cc8cee879f06645cc43cd833231021e4c19917950eee0cc8d248767066468b43b1833234821d7c1991a4d0eb60cc8d068747066469143a1802209d40c891ae873f0c3c50043958c2a51ea0d0c4e103410e4e13390f086db154c86e4367870249fa1b0c34913d10d2e35294bc86530644194828f0526231a194d29503210c8607090e686370a3c0c842e383c20c84171831a86430c8418d8c4906c60db44164321863606446248289119d0c6e18d895b10be0c841b2882486430d2c191853d0a5a17ec19083288697077c0ee821b12b60c6c0c8808b051e1fda194c19103be07841944321864206440ee81df03c20b2c77b82771dcd0c6e18d836106460d2a1b0cc4903ba06440ef821b069615dc463808b0526201a1a5cc49119e064429e852d03be078446585fb0be20ca67c482771f610c860c881e303be07847cb82771ee90c6e62488cf06d620b2156c67f246501fe0a2807e850f09fc33f81a7229506460c88361050e4fe4190836708be0d2c40d428786c2064414381e303be07849fc8b5104fe1a2c33f8687035e0ab41a291e3100e1ffc19483091f710a1e0c8831b16a21a2c156867f050e478c446428783222d440ef81e1222e0c6c1b08395118e078c343827f035e0d144528393050e0c1c19188cb17ea22d2143c1e103be09fc0da8b510d0e1a4433f9117050e0e2c0ee852d04364fec45a8b2b079201fc45e4395a8b62d421c9cb510cfe0a1c8f188b886370d840c8839305360c941c681dd03c20d9c1a58395068e09b418d4395850e07740ef81e116a209fc34581b5055a226c7dc8307061a086c48793fb00fe236c1e488f48727064414d81e303be07845a8911704fe1a1c3e988ae86cf0a1c0ef81e1222e23a21b0c1910696241c9fc8b51102e19fc14d91e311850d2e0ef81e1222d0c860c8828706960c8440b434b83220a1c234846111c90cfe7878f21057e39ba194c80710060d343f9432188ba203a18dc857118e0d2c457428781d616f414342e385c60c5612189e085c707740f08295941e3cda148c57721d5067e06393e68323221c4148879033e21a40e282910e621efc39a872d0dc21ccc38e829506ca077c0c0864d0b12386c0c884fb11060b3423e8c791a66218c92d8874852b067c43481df061e0c244418c7910c50a460cf886906be078c0ef87d1060e0c248cf8862833f078c0ef819f2502218a0cfd327033e219c4418b8d110d067e0f181e1033e0cf419f81a3073d067e43d8887068e20a443c819f0bda17c444184f506420b8c14a419f910e1a7441481c710f219341b7883f068e060447e831507b61e0444180b50ff6067c148887e862b139c43742e38e421b8c0f181df03c21abc40282ff0c920cfc43185fd0c1e0d1c43a843d027a49ca14ac8790c9a1a740e387a50fba1e54288911b0cca44e426f85ed052a386c44142958802115443c850303c6077c0f086af100a0bfc324834510c617f434581af07021f7c873843310e50a46231886e84971a8c9a3424786820cf42c89370819f038462e40b78c6a18f434a4099a12202dc04c83f507d6371a05bc0991b7a0fbc6df409987e60fec1fc906a804f071c0e281c312f1009600881b501ca03a40bb8c2f02e500662a483be8023033c008853b004e0ad405b8019013200941918fd2844b16aca75419f8d5a52520c9c2670671062e37d8da88023004442480b6802302dc00c84f50021046e1538328804b02dc0128402819f13d405b402583164bb401283950726033c05b861f0766091c5998193023623ac6998e13033d064e97680cf166602dc00c83b31022206440e8d331c263e3c40981931001062e01280b70aee42da012c3950726033c05b801907660094699808b002215dc31b818b27ea4bb406f91b508aa089414b8309108508960cf88ea831702dc2bb82250315067e00c889d121232d447b4193a47247d2012c0b70032090427a8024819f02dc0cf929f019e092c42582970325092e0cf80b7253e033c12388dd0522489c43842478aee02da0cfc0b70c3e203408d81938aee23720c5c859052221020bec55b0226258209dc6110605036601992f881a71a8c28640b7816e24541b380cf061e1a940cf88fb0c06243447081cd280205f42318912816f0064123813b033e034c34e80d9016e23e446f86091142064c06781cd03420a3c476818b104102de0cf86030c0a225446a80b704961e9439b8197019e064e1898192832f0d7c1878792816f0ebc1d8845508ca115c40994e3016d036609d819f01a61a7406c81970f961e8400c91ab0b49092e34e80190a19036609d819f0032034c34e88f911be092c14a85ab01b21d8a14ac13b11da062c41082930a1e2442125c3af0762115423284571042538c4764197803217c431341938a76009c12540d38706006448588f303261a642f8850501a6065c3e2862681a7242c00c83af01a616ac48488e72292206458885a4832f1bb432688fe8277091c0cf8295027616942f8869900320d7c0cb92ed10ee21f427c9290832f0064171819311e6236447394550f961f343c187371562065c96242e386be00648a3413b8032221448588df25da04eca0488ec852b14ec0138307052a221409d83090e3e228214ac3070a76) (q (ReplayFast.packedGroup 6 0x32a45c183f9266107660ec84b7036612a408c85090a1610ac214832903e22e0c65487cd07f21e849558c5a83e310ac0ec803b096e06cc254849d0232142c320854f27f60ca42fd8ca1194a32a43e6937f0ba212fc1f5854d261d076625b81b302320ca45f541178062338a08acb6b0ba613fc60f87f100b213ac24183d309d201dc3118115022e034422f81cb22c614420dec47d093a127c3b341b382321f743488689037a06e428481ab03661a3464a916519860eac1098cd10ba6076465982dd05be30a45f782170aa648741058b8904820c0c62f828524da075c1a1934f04ca32fc6658bbf020a150c2c0866301e244a44b181f112a907663ee8ccb03b230a43968c8304861a040d5914b042633441708bef06f612d41378cb90852108c01f8cc109da32fa396c7dd042633440ec8c2905c22fbc08c8c9506621a340dc926d06064d3c65f86810356452c1b88267177e332c3098211171107663ee8119192a1a440de855303b2098c19890db04160054142823683b31f7410b8b89023232543f98bef005e14248b28cc30226154c8bd8bbf0756320c665872d0126076402b87f88ed303c4495471786620de2109c1b9035612dc25481728233046416282c30fba0b1c3e58213096e2fba109c2150fed076e10981708233046416482cd0fba06f40dc81ab0366076c6688c290952331438b872d8416317a38bc7dd042e2e2424e8cc31a1632f41f987d883b7046410a8131054a1c5c10c84a926e5046615287dd0eda04645f782150e2e2f7c2548c0f09662fe410c8b7507f21b7460a411983b61f7424f87690e5a330c61483ab0232085c2a98b1304162e248bd82631996317c5df8c8300ae00b404987f9a3ee1752396c7dd096e1da43e582150e5a085424f8c4702c62dec25a8c3313ea1cec3b993830fc7342c61c47cb99a2085462b4769859612dc3ee8cd102ce34fc15281630f961f8c25a87688fc712dc0b38d3f1a8609542158b591a091cb63ee872c8edb1f7465987e30eda085461647e3896e2fca3eec7dd042e0c1c3f187f3837206ac3f947e3860e06e43f187dc8feb2eac68283ed1a291fce25581768fe3311c25f8c1e8fbb1fd43f984ab0fea1fcc3fc8c570fba307c24f8c47060e1a04284868d0fe2192425f8625096a30cc1f58b3e8ff31fd43f987dd05ae31f49b084ab0fe212d4682854d007e0fac1df87450d9644d41088baa8feb12a43fa47f7896e2f7a3fac307037206ac25b81728fbb0c1c0dc868d03de0c0c3ee87f3093a1fdc3fa82d5057a303c6048beb0bbe0ad4259801d17f21f7c2a6803f17fa0fac40487828feb0c1c34681b903de0c0c3ee87f70fe612746268c4717be0afc61285df056a00742598c330a9e1f7c9bd8c390c3e1fd23fbc4a90fe71fcc62b82d917bd1fce16a82d718351f7625584b70fe20c1c34681b903de0c0c25b87dd093e1fcc6238c570c4a1fdc25a8c328fef06e40d5850b02ee4fec61c87f587d61e0c92b84ea8fe70b5c1678caf19c249b41988c91048612d468293cf07d6342c68a47f19a7e0b5c62647ef8fde00f40198b748fdf2fe40178b908fc706ac10b816e8fbf142428583e08fbb0b0415e8c568fb708cc14147d9897e1e0c97192cc8fa709cc137822f06e91f4612a88228f531ea45d083ed19f51f3664f82c917f11db63b68ce1058632ba3e5cbab05962e0a3d4c3f307d62e423d0c54d05921e845c18ca300b24c2a3d0cbfd059232823c9cba117022e743c1c4bf22751db616582dd19311da66828bd904a62d623b3c5090e2e459438f8c088ec7142428584db19c91cd61f793568e5f154c8bd472d989a4d8c5ef471f9a6a0b8462347178e2e306c5ef82cb17d51c5e9c28caf0592315a074c0e501d214e226ac1130905101626a814909ad0ca62a7840486370ca42bb832923f2064418d88cb051e207a18dc32923f21c8438f82e3068e0c6c403880b102e0734273941c86371c8438f83290e2e47e40c8831b051e22d218dc60513f20c6c461472183c6077c18b919e8e3f0ca43ff91f903220a3c44647178652078c0ef83070aee47e48cf871f0e2e0c3c446471f85ce0c2c38b471b9bee38d41658e1c8e330b847464717913e0c2446543298a6a4c9c194470186162fd237dc06b27551ba6055859304751b9e79c82cd1e111b8e07480288dc3113ca1646dd84aa4f3a309c25301e200c4497863089ab1354935861305690f5637483d48d83376484283f7214d1afe2a3865c8d6b3d0c6bc80331eda4ca47ac46ad8d0219fc0f78b7d037e42d40a1850d277a081234fc56303be137234dc48d0bbe04ba008c01124c119ce0088ce68ccf0044617463d802229aa2fcc0110bf118d600887688c5b004484745ff802247f22f9c0110ecd175e00888888b53004431645a5802248b22c4c011219d161e00889348b0b00449db453f8022494a29ec011254d14ee00892b08a73004493e453380224512296c0112311017e008805e8a5700448b8452380224682290c0110fc5143e00890d48a1b004486944fb8022435a014c011005113e6008853e89ef4cbca3e44ed8b8e4ca226ec01121fe16442fc44c584f609bc2ff422384a6095472341b18362088a261c1c7105d13061b28588890b0d1c94342ef83a20bba22ec0e70e010e5629e8394844b1384112443d89de374221bc6ab12810f7607483dc886b) (ReplayFast.packedGroup 6 0x19341ed483fa6920acc0a3813a907b0c6c2b785ac907714dc1594839855208d4014480f86162b3a1d3c931125a0c3449e41d583aa0e9a3fed2690fdd116e1408c7683e32ccc1838bdb0ff505f6045831b03e2116c22a817d0422154440e856f23f216b43fdc80f15ca119459b87fd061a1fea41bc22f0b2920d616a82d91edd07c610b81f0906719f434585ce83e305f40f884b3084a117a417c14302751f0e0d3852a8e6b3efc4cd84e5153d117e16a82d91ec9116e0458b32827704ec181855f0af105f610c817c87ab09bc19b827283ab0f540ea8a3c87ab53bc22d8a4a874f513449c417d883e05f20eac45f148105f63e1821103e24fec24d842b084a129c0be821703aa0b8478e41d583aa0b8478f41d5874e10c441785810a861cd46fb8e0b1c6238bc0ea805b0ab60fbc2e983d4905f0b84793473588624c1c3ac86bb05c23b9439a8f2482fb3df48138e2d203e40cc0be902e8f87085c20f87c3105d20c612a94b0905f12cc414c42520691f0e0f884b308563ca481d8e35205a00ec2a3825f25b618c20f8c42b27f6085c10c82110f8620a4212882f096a39e47508e651bc23aac7568631095a12843778ea903e23a9a417cea5097240d2414c7c3043220a421284b51d4920a63e18219105212d4416c41f1d4507c61f781f090531f0c10c8217105212d473248298f8608642a58825096a209e2158de08f8712d43e1481f84a6207a3e1c4250f85209612988268f87129c3e1481f904e145c41247ff8a8e152c77147c3842e1f0c73784b30fef0b5c76d47c38ffe126c045831b04224fec2a8881d096610ac20f8b330fee15bc87585cf07de1ac440f829f0b5a1f0c3fe830d25c9209e07a803717c22062412c0f5012a30fc40c47ffa7f620942598ed08f871ffc18d8211166615bc87587c30b5a2c241868ad8904b022c9fd8ecd103a3b3c3128b370fff1ffc40f48219dc20b5c739481f966e2d1a40ec5771665206e27d84d6903300dc98d47f79dbe171c3fb48178d1e1a0c32448138c1e0532408c25f0b02289a0dcc5f90371203e9058ae506122b822d6d3230cfa18542d684f88fef3b3c73f8edf1daa3b8476e8ded0ab6075c12d87f68b5b16b42e7480d85c23ad2405c2e120cd201e8548ed905c23d82401c5d1056920062c784168fff2d5c4d247fd92b2117c56b47fba56625c23fcca59148e294450b8a63044a28923fbc5810752150c2e9912b224905f61d385d30a86025401a858102f91fd693782e105923fea3f9c7f305aa0af474a47f39d4a0b247e747f185920b547e947efa96a291451f84e31481061e0c381850051182e324860b05691b761fb86dc8fc700b463147df9b6e0fb482847dd834e47fa3ecc389028606fa18cc31924991b9e07280db08f50ff61fe86e71ccd1f3631a94228f97465c21647a98466061c90682828f430cc487c44d58ba613523c9c42720bd1db62a491b88ecf029c0df47638c9e0d6447e4751864605d237dc1030a6501de03b86fa8d3f01dc34f44dd80ee137205bc077016d1cb603b8d948e3f01dc93845a380ee168a34ac07726311a4603b87fc8d1b01dc9cd468980ee2aa22f0c0770bc1176603b85d88d0301dc859463980ee45d2311c0772215178e03b93c08ba301dc2f1453380ee14ca093c077024d017e03b805e8a2301dc910450b80ee18e2284c07721fd13fe03b9142897f01dc88643ab80ee43ba0edc07721d9047603b811c83b301dc34a41bf80ee06fa0dec17f0c9e0f6a0dcc62d0c9106ce1f8843100b2306423741ab80ee1bec1f1416d8b8e1f4208cc3651f71045689991248217060493a4077836608540d9810b02ce046408a8c570372042c0d984a702da1fbc6198b7b0a9201641f683bf0e8a1b2c03b80f701e2310c2148bb4822b06e408581b3037a152c0b684a703561fbc08a805907da4be20dec10b094e046460d803b03720f1c08581b3022a15340b681ab0fea4bea0dcc7e31a1604645fe82e11a2906ae08c8bab05c22dd208ac1191a0a0b845fc410b83b2042c0de8119037206ac0b884b503b61ea41d58c57188e30cc5bd854900660efc39d87450e821d1c3b986cb0f161e0c08a43ab837206ac0b884b50f520eac5c88cf500621d440d98783041e319a1d5c54d007e06e40d58171096a1ea41df873b0e8e06cc1d5820f0f250eae2a6803f25f5076e0dc81ab021605c425a81d902320eac25f81db1a0a2eac9559360897f342c5ca83f919c9076e0dc81ab02e212d43b1854b0366076c01f83bf0e8a1bdc3658055007e01ec5d2825518690eae0dc81ab021605c425a81d90232315c6198b7b183e00cc4fa83f900ae4ba20edc7df041e2e549558c6883b3042c62681db181e07646858d0c83b312d467d8ba100621ea494e87450d9644d2085c1b3021607640b18c0e83b3042c0de81190366142c0ec876718362f7c1d585d303aa152c9fd820f17fa2f9402d855b0976142c9fd8bfd084a107c60a8c05180216041f7843107a907660b181b2821706f408c813103b612ec28593fb023206f438f8509085610940ec84ff097e0fbc597898f02164d6227fc1191a2a0b8499541d9823207620edc1191a7e0b8462641d99a520b84621411983b212dc0d984a9023206e40d5832903b63092109c25f279d07c63a3878283b306cc10c81b3096612dc19487cd0a9a076408c8bbb0952)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x35bc79883f707e23cac0d98f2c8b1335ec7b183f707e23d147a881b3884206ca285c545212a1f22277c36301fe09141ed84ef0ac609041228363052a027c55081fb041e0e6c1ce81a30cf61abc0658579002e149c294935b27250f6e14a83db048913be27782591ade3cc41fb83f11e56142c79644ef8ac635ec7b183f707e20fec3228f511eda15e4277924a852b03fc3d3829480fb458403e447788be39ba1b1c0ff27a50c860be83158422497a17ac98d05322d32128c98d06c625c20d9c44f216103fe122824104a2090c12a82531c823ebc04f82f501be06cc14293c5001e0c540418db90436191c83283f907f61b82041c68705c6010407f80830b1216a41a0431581be497c18a9047084e05f48da43159f0e497c07782750a9a1b0ca328db883670bd412a825104863ebc1298e41048a06cc18a9047084e084482f8db908420fc4227942d20a50c5606f838b042236e41f683f720a6417c036820f0df6214480541b3848a0bd4077825504a2090c7d782531c820c54823842720be08446dc914f00621084227905b285a414c21881b3052e2c0a18ac0ef0a9a0c546dc832108ee4ffc82944778ac609ec06f838b22d601b437d92b70d3e43ea190c3151b72153413d80df01de11dc21190e6862b037c1c5806101fe14cc19042f584aa09441218faf04a63904122824105ea1e4c92f880d208e109c0be905f062a36e2406cf8724be20346dc83ed07ee414c82f90b108f5203613a93fb20a64c8465586fe8f27027c857832085eb095412882431f5e094c720824504ea090417a925f1f0e1e4c21390470d8636e423d90b120a64c8437f86c9022d1e4e92f905f101a411c0be84211b72416c07b8b33130242c43c9480d9f0e497c13a854d0d8636e402b80f70fc11b0e9fd86c320a50bd604f82f486430c8475c47938862414a370c793208d142e21086e088ef1f84a16805920a50f6e13c91b48643083c16a900a85eb032c85780171d724adc16a82c920160bd47ee42afa01a0b8474e4289855e13e2124c80d20c1091e8268db307da4102122c24105120f6c2858245070a48ac90f86b103464f4c12492c726e2027c11b90f109fe091c00b82f7100509261ed87a707b60a52122c50b07b60a2412093d30492091412c8f030dd24dc404f8237064211dc427852f043235ec42583ed07ee0fe47a88f6310ae3db2425c2191af6083c778805708f235ec4258f628643092412c83db05124f4c12082451e064dc410c8d7b013e08dc28594a90642213e2158f44864314bc1f683f707f23d447b183211ed909261ed93d30a160a241208f3704923bdc3749371013e08dc10782191dce35bc02b884f01de11dc429852f0a8a1f841f683f707f23cb47988f3510af0f7c2e684cf09fd213e1ed828927a6090479b82491dee4dc410c8d6f013e08dc28594a9109e214e2158f2a909f14bc1f683f707f23cb47988f350643173419084fe8a170f6c144824127a6213c12282591e06313c285484f87b64f4c144824118563cdc1248ef70a174b1c9b8852f0a4e16442858578909703dc01992a900f11e9e12282591e05166e79784311e590f6e144824104a2090c12a825307b63ebc66e8e41258e4dc429785270b22142c10785791f0e086423c825104aa36e482f859b07ee0fec8239065095e12b4a43459b84a209546dc80570062094c72080ef00f21b2c3a2936f0856411a1edc25304aa090c128828904823ebc66e8e41258e4dc404f852f0a4e164411b850b0af208646dc83db29520c4490f86b1034643c4123801710050f6e297831520be109c2e6904709fe0fe41f6906520a60c86267847307bd0c561fd83f720ca411c25784ad256d0a2612083db062a1ba442980ef109e21646b788571e6e086c14484271e560c8423b942d0f4e3cb2190c84f07b6215c14484271e560c5412093710b22149c29792c710b235bc61588530b36505c1d5885e8513216410d8241062a215c963884f07b635bc3748f2f10a6166c7988321109650b41448f2c90bf0fe479a4857a7a6213e429859b04820c541ed825510b2213c62c92c726e236e429785270b22086c42b8427208e11e4a0b83ab10bd215e12086e920b64b1c82f832110ae50b4829828988622a5c1448b0290bf0fe483248598116214e18a83db0482214c10d856310be4f4c9b8852710c2090418a83db10a6086c42f93d3013e08dc9b88d6f18ee52a44258f31084e173479584ff07f20fb479a88591e59212e1fb83f11e56212c796485f8482158c12a82531c8236e49b8852710be21865ed839d0d5e15e242fc241013e08dc9b88c772952215c82f84270b9a411c27f83f907da41948298859899e492a42bc3f707e2411c829884b809601b4425485384820c5442993d3062a213c1208853813e49ea428c2d51d71213e1ed9156909b0b6479c484ba6e2027c297884b046d0c561ed83150529211e9478342862b0c541edc251048a09641ed8f02908705a40ac81be87b70904680809f046e4dc429783db04a20964423859b0116086c42680471085213612c82511af63404120884b01ba01b47a881cf021a109c7a2847907da505a425c2e3005208140c282a9048d211e42383da9093004c0238aef0409211e1208d01013e096412890af10870b4473a43db87b6094412c8f269083048401443db9e32095480541818302) (ReplayFast.packedGroup 6 0xa045508b1f019a11ec599911d05fa2b948f44299810609040078103277a030485787dd05060ce42eb828b0436158c0ba838b15422c7c2bc93930a9e154419888952496133c42f428b8482003c0818553042e082c90e82438fba0a12081c2410182175c63b93270532090410b80c10bae31dc1c28083001e090c6f986e903a22c7c081858f28220cdc2298779218d090e06085d709ee090414c82190422085c63b804121e2090c8f1867d0fca0c2c1454299848203042eb8c77264e090406085d718ee0c7442482410182175c63b83850106074414c821b1be6219443381550d220bbc19b889090cf15ac577889090cb07441c2865122ee224214cc5d70182090463b91e30cf619f44248553041648743f2856b0516154c060829909ee020c12090db06f217c4185801528c6424c92391da909303042eb824118ee0c7406085d7048231dc18d808303a2478c4498563109251dc356809b215e1f723c9c6a3233a4a82386d1f906f518ae2f889a68baf47e443f44c38b2a13e2246c16704350a36448821a844b12342f541d38916135a0bdc04702e90306120887f253e003c2eb80c10e1a47e48f78b1f16262262081c241163e432a060c5d710fe020c120804701820c7406f879305e903062eb804710fe0c7404594d703a603042f984df0a1a020c397821b23c61a5c8fc80af04824a7c1c28347113e115407e810308ea047458f817b00524dc4100824309e20894146862b098629c41858aba89874a642618ab68c57227418589ca844b020c1a388a1044a18ac5ad886715d234b45aa422593fa21944f9889d044a27da450cab91582130c4e4489f83a60e148da91cd0a7a22440908300843f087c85645d790fe175c18e92008e1b44fc1088d368baf21fc045831d29ae031606280c10bad0d162a4854d0e1a3dc2178c3450ca60bc22fdc54f0bb217ea44ec9bf051a274a44dc0a108a5094e12990f2913350446f9489781ba14e244ace610d720fb498f4893a77e45ec10d48918ac61a02447c9e70616273a3bec193013e1df42d1488d8716471c2de81930b450956a1a82551b9519fe345867f0c91222e32986550c7920364068da8911348fc88a48878ac24532442c38703b2213e27f884e91070f2c12a94329103165431a487f84820dec04146c18d8221fc6e183f51ba521fe1fc83fb20f921f643d8d9d07ea368a43dc3f907f6404a43ad01720620fdc6d3472b8d0a21d2129c22307da094c11183ed0e5609547284879a03236a41f6902290ef3d0c1f48f4e90eb165430c48738d0a1652121c8731f4a090c793487384aa3bd2438d115249521be20990e690db2c3c2f88b0c86c72bdc1b18ad8846f08dc11c80150a4e436a145d2f305150a66a3c8299051a2552434cd3b220d0a2e4af828b14e50be617c834490cf2a741468b4490cb270c14689ec84a7094ca39486390c6436c009801726a20f8a431c5250a5246c41f1485f801e1acc0ec485da5ee0ad2081c10301fa06fa42ccf291e0e0b34732485780ee0f82429c4cd2949214624a812f002110168a08404909f194c27c46179936185c27c480f901e2c92425c1cb0b5f181418585ae8feb49bc3fa94b71edd1e9e29b823c86c72e345a342f5a3ae19fca0142f18caa13e212cc25906c60bd4302830b1c220bc23c9c1d10e731b5c1bc430d86160c3c18646198c32185427c46d784ea06441c58233066e14340df40c9924e25bc4d280c91359163e23d8b330c0110e6075827908f62ccc7e043db8b1e076214bc7792495096e509829704b5088e1119474878b0f14014436395b60a644ac430d92ae0a64568425b853225e212cc98b05322d2a128c1d9068a174430e42479c8e10e46aa41b3848e06cc6d783e91b5906ce1f883f72079020e041824100a21b5c128885d0aa6085c105821521b648740098015002e08ec297859103661e4c1b1825907da096c3d3918f07ca11142e2856b07b5096612082510dae2174374808300a2085412c8bdb29ea52a212cc2511892505a128c6d70482020c028827503661e4c2a982170416436c90e836324be0c34009802b231e015c3d383ed26421bfc364937500f209446f1425795920c2c58641b38dae0904041825904ae1ce40d98553243a0b446f74739842a020a36bc083048248f212dc083042e0d8c91d86d707ee0fec12d8793094e38fa36bc2170e7236e436b905e901b40641fb90328f4f414c12d8e388f27411c12d8e368df7366c7ff83ed20011b866a58e2707da38a2361d0051b360fdc7ff46af9b363ffc1fc90088c8b06a40dd810c8b3736147cf83f71f3516260aa8161037d13be1cd839d034e486a219c05701ee49da1edd3c504760d0429b82b485fb0a1400881b501460bf411e43639b72096c6a64295852a38ea186ce0d04b63e1a14ac0f501e236ca128c25b048b03c46dc41b38366096412b8e328367389412d900a81ff4c8497786fe81070d8c2148363052a027c12080ff24f609140d980ff06c60a5404f824101be4e8404182848367084407fc4ef06c60a5404f80ff048a0c3492f83db0b1210cc0d990b104a24d2c6b7859b01ee26022c4c24524be2cca277c0ff1e6209647b143dba80e0912186c0ff048a13bc663843303660f6c1288d6f1e6203dc4c5897103f6083c4ac830d1e31094612c8d7b1ec603dc12841b386c603fc122858904b2)) (q (ReplayFast.packedGroup 6 0x230681a82cb1e4122fe1fc83eb1b3d22f69338f3505a63dba157c2af1e3122ee792900905ba40e245cc7b9056d22de2e282b52282488a1a9c35306d62c02455c8ab15e60d6459648b5916a2c3c1b589de916b0d7c1ae89f091670b74571424984923cc2458ce1f05963922457d08905963f9a456d07f05963f8a242c48505ba0b0c7f444859e8e0b1c78543fd890a0ff2455c0bf13cd115e52f8457149922a6345872a914f14948db47b9824a1ee2452c9691242267c36f89988acf159c137458b801e4f3a1edc58b07b50c1609083049147216c15b48a1807e22823e5c52f0a4e1f2a1f3c03907cd228601b803b1bc9227e03193d8913b4d3421645ff8c3217fa44cc58109fd219610888649073078441c465b87e644d2276c00f09d900960d3802484fb09f432d48918d424aba008cb51002119ce29386728efb003c78a453b911a14ea290c88d0a410a8e00782a28543003c15045e78bce1df23d4c1c72235117607187a8887b003c61a4141828211720a4c1490879025e04b831a911b4fe418d423d866214a41318527295608f2441c50522b107de0eb81f689131a2c244488184be289a2d2c1e30b490a76007829c85130b6c16e8eac830b0614144487f8bd6130a428cc73045e5312261c4790636130a311c0a3014e188a3e5c5370f95096e12d92b4882f105c216443988723d82424c84906be2142291c52306ba0dac9728b2c8363172c2e681b090ef09bc42d823e90bf21b458389df0f022c3a42dc26f066209ca428c36b13c521264ff835d164d207634c8c868bff4e242ff425784ae0c2456e47fd87e6403a356c6ad226e40da3fbc5e109b11f6613192288f8b08c4137428985c60a241a147b9825206fa376d31b244a4492356d0171c6240dc815854500721674912931a8c07180c1cf44f789ee27ba314c2b114060aca30bcabd14e22aec5c68a7e8c031a642f8862886c70d8c5a44479811611e2144c22f05120d02093c693024d16ae1b091d08a47148c273926513cd148e4f584e313dd0bf629b859105fa076227dc4fb09b1130e29184c289ef275c4f88b8d13a1067e5a789ef0dbe2bea04bc19f012d11e623c93cb012d092e516830f1489025e23c809681bb466c1254097812e022ca6b91b501b6037429c87dc870750b42b085c507bd0d5e8189021202e3c941f493ce851728b435684f6819f185c0ec4097841e47e423c8323039e46a4183800f04320c5c06791b527da036c06e81cf051628cc04b8a11143e298c52583830c0a17c428385ab0c521f14376864d14b5025e04b84e706ae28ec9cb89b286af1ec45128a510c0a115c1ab428b90b6180426f828a812f291450d8a47145a28cc30285f1012e065a3d8c5f109ce533c0cb465ba7fa196c51d4601948a28e4534835f0c011df619a82b28ef31bec331814e8d5b0d744da466b8f62448a300ca39149e1ee453045d78d0a22022d4c5a907df0fbc1fd83f120a116a66d9905d07e641322c7c4df22a21fba2c2c7d928b2467a287c4df0ff9142e1f88f3a89ff15144e6859c89ef28b4a1d8a40899f14bc29b861d09fd12360d680ad0a1d11de34e918a87cf00f46ef41d38292074a093c5a90052049c2c2406b80d605141f3446d87ee142a0bdc17b0be50fbe6d783ef1b6d117e721866b1aa104762868029023a05ca11cc5910471113e43b83ef07ea3cea21cd43d1e7d0e4e02c80571f050ce6218930708da11ba186cd4b1ada097c6d442fd8abe187214cc01b231d0a5e1fb927684fb0d6c9f9425b88ee117c3fb42558fba09fa129c25305820b6474a42539db60afc7fa422387f20fcc9cf41038fea1ae41fc931e818307449d440838c3247aa025c1650919003e06082410bae040c00793271542012c041822309e6163c075925f162e084494690e90832094a111c04b0106175c0608241001e4c9c55081032192095492f821121e60fe41fd8223084a180212ac04b0106175c060858e8107003c191824109ea096a025c00f064615d4081838b0bae0304041824122f6012c446847b16663f040c9877d0b46086ca12827d1085012e12080830182040c0078575064645ec2eb932715420a5c10881fd0ea242bc04f93bd0096471c9d78254852f086ca0c927a80970904060800f0206109c025842121e2113c40e8fc0851714e45f3425b8aa6085c90e817484b3083c0ba400f8206175c0608259042a083c92f858f020609040078259041e0a1407181b5034e0a04041942501820c6c857831717ce0a2c12d804b10a1096e1208103001e0964107828501ce497c8c785d7063a086410a825a85170cc415985372725096e060824108f62ccc4418aa084b3040c2eb80c10516096414c825b03a20a2c12c8df30206086c13c85630bae03040418241163e163c2bc8551052e1b5c09b8052852f09e41c5918d047a43a4053829684b3090400781030182020c12c821100820e4c14042598516086c2b18241010603040078103277a42bc2b5825b23c607443ee831b0d5a012c0b78139050605d426f81ef249e175c2bc82fd09a2153c198889504b10bf6120800f0206175c0608b1f08724e4c141425b8516040c2eb80c104b60bf414cc21105310bf6145825b10aa03042eb82411596040c10d81fb06190a6692f858e84b703042eb825b04822b2c145800f02060c6c057829900e20844020828524be) (ReplayFast.packedGroup 6 0x172c0158073071203248cf81210b9a1a3423c831b0ae61f9430c822f0d0a106c2ca40bf8d56042a039c0c9095645dc6848073019200ac0d5856f0ae603042e585cd08f20c6c0d08135100602fa0d0c42904e102fe178837480e7032425581ab018211e40d08ae504ae02fc10d802b04c609942b785730482172c2e6831b0b8234248bb88cb05fa0e5c87b92eb047e006c1f282510a46157403983eb1b5d06860d5821b0056099406481a109561ab20d0c0bf043600ac1318265018211e426f8523048e068205fc4f103560304122825708f22b9405f8145043600ac131856f0ae609042e585cd0636170468491770fee0e5c2c98251921241646db904529b6419205fc1450356086c015826304ca15bc2b982410182172c2e684790636170426f8d0922ee1fdc1cb857b04a202fc273884884a315741fc8d4d11c636e2122c4f10489091e6cd80f11c4909160a281ab043600ac13182650ae6090406085cb0b9a11e418d85c11a121fdc2c981a127de23c44748e27006623920d0c8eb1ef2366c7ff900b0d5e5362064c1a1035611e418d85730fca086c01580c904c6172c20d872a83831a8c9ee86a30c4d068606481ab018217342e5802b0ae615bc10d837504c605d4637856b08f20c6c178833509e20942064c1ab02ea137c637856b0ade15cc01582410182172c2e68479063617ec1cb832d06c21f942fe8619085209c42c98511019223ac05f8aff10920b4c3c940c98356030401582410b9a172c63785fb08f20c6c2b9856f065a0d842e28aef0fca15ac1cb84290c3209c42c985110fba43dc229821d0af6070422a85c1048a03242ae8247073e4c42064c0c9146622941878979128a06844b942458056090406084790b820c942ae84ff048a3902288c4790b8223bc47888eb0df60c921b0c1ab018217342e58c6f0bf611e418d85730ade00ac2b58397065a1cb41b089090e5a142e28582d905823a3a285c50b1d750d86a4e8aff13ba21e43bc836115e90cb619681aa8a170afc7ef432d865a05d21cbc51111a6142a196c4f1065900ae0158b13043500ae060837b035631bc1cb80c10b96173423c831b0b82003ca1087e50436154c86d86190bf600ac2bd827d048e4c4475782d92091091e83482d91d7101ce078807307da091c9948e4a8abb36b40788e3688bf0fb4829439f807a00cc6af43978356086c2a9921d0fba43dc63791fb018211e4219837b0ade172c2e685fb08f2003c0608473072e21e43bc93f0872f13c41ef432d88e6136a192c9712a16262a0d5c1ab073e086c47e832d0ade154c060847906360c94572839704c60dd441984ab04ae45dc72b82f12282460421d84e709c20f2e573830916390e5e23c8ae50aa60a54484829508f20c6c4198271045e055c29184ab1cad0c960608479162a0c9443e84ab10e90c96475891d12b225c44c5898d038a18143528601072d06ae875821b073e07a447e832d0ade154c3ee817509be31bc2b580c108f20c6c0d5825715ca157413183750b9e0c941788697212610ec232859b078e0f2c22f8d8901e21adc6df459b88ca072c3aa80f11bd20b6472d455d88f22b9418d8295071e2424447928f030a211c1a081c3045a200c28680290d2e01bc42483c708ca1d5407882d11bd106ae12084790b822c5447581ab0d86098c1ba880d0b360c942c188e7217e238c6ce41ab923a25644b8855d131501de03b81bf03560394014443b901e0c241878aea873f0cb410d80c108f247ec26f800f11fa232458a8931127a24b4302839f122d0a5614a80f501ee3532219c00f28bd0cb648380c10866240c47e821b04ae099488b847915ca09a4485926d12120cb421d8f851fb209dc1748a6d061e29d2485c26504d2211c2559176920f0304219890311fa086c12b8265222e11e45728269048217042b58847065a241c484c38f13aa02fc1b58aa4920f417c21d8eb5208224162c1803d26210cb607b8465065a185c21d82771b0110ce10d890304d209940608432920748f410d49018a1a01ba47fc6190fc923f641987e4919347e4a10476781461d9a285c51111910fa61f4850b1ae10fa61f483f71ae523ee090868c91f3444471848ed83925072307c3f7263d18363fe8da711da405a2c8c60d0c1d0cee19d859091ef0fa46e6489b8136226a47acdc101e23912479c2dd20351d263a4816c91e34fbc07888e891df389c46288e48d5b170435648ed87da4082468c41d205510ce12084790b8210cc40686c30b3621242c188eb08ca404c4688da291d724a4553891a886722d421948e99b3a352c9ea8da08d5b003c6d38e3101e2106c35648e79a96389c70a803311c1239671993291c55238e01c931091c3160c98848dfa2320efa246c1b50919237616382df1d1918065ea86008fef221c27c86350fed236e6d582e11ab9148e291884891b33c2c1608f4691af235c16b82c11ad5235e6cc82bd1af923567e58f1b0596406a469c22f09f110ce8028f791b363ffc219900a91a300cc98848bfa06203dc14b47fd917e1ff46ce47df8fbe4112455ca9309b5195e80b93cf1e4902fe05f88aa8b23164432b48c18f720ad245ec8c11f9d22ee45e88ba919f07442f948cd8ac2114a26ec1e109b9232e0d391908b7f07642f185be8c1f183c1f248c9a42a13e2463c4b508592316019803d1ab9230e2c685910a11))) (q (q (ReplayFast.packedGroup 6 0x3c402b82971fea0edc98d841b1fe1022e078802d04163ddc04586c70da24c6c39b408b80ae03c40454737883e3fc2054c0a910850cb646e94a11d590826104827285f30cb417c4535842a14d2355cf891dce0b2c7ba40038ba6003400191c3078118be29c91de886f497c858434b8aee31da19dc8b9056e008c02e419780a6245c1a589b3067615dc0cb89ba8697523c0cbc19713690cee14d89b8832f26dc19d84e7032e26e48fc89b3086e1e743e386ab00a6245c14789af0aee26ec8fc89b3069626c49fa85fd061e18ba0cbc7a71376014c48b81cb1f1e1e9439b89bd0fb226c40cb89b3249e014c48b85c111e11f664de87a71376014c42589168f4f4c9c0298917053626ca19dc9b7136a0cec2328479122d1e5e15882b300461e9a2dfc3db0b7d0f9e45083e68e43152c2a6901a8d4709bc774822d06e91a060888c2716ed191680b8c271e4914f62b08cd28197011c04f826700a6032a29ac20b042e00aa299c03703cd149601892e086fb290c4998469148103b650394d31431017602e80ec86c30e041be8ac8868b27b448e829b13bd0cfe35186a714c90cee4da846313710be64568f2a85eb1494294885c8493109425d4223948e286c5c68a288443174419d81d883ef016c0fb41cf8fb20dea0adc33110550436a1a8223067d03861a29166818b077c0368028811700b403a408183de2df4577856b0d01014e04580810286073c02983890d1211e418b82210e4214e410093bf027502060458053018e031404082e300a6073c07093ed236a19140b88689112d041e12482c305ba366207ecac5292e26d2070c42900a503160628b13018a020423c84b102ce13d4066cb5d07390316062923d00a50316029808105c60314488805309ea13c426f8081039e0c1c0ad831d01fa11e40668455021a0384007897e81fb02bc5d6847916ba46f413e80fd239a215c0d940fd81fa23041fe40818116014c0638361020e014c0e7837b070a14d404088cb02ee45dc29991e305ea224c33d82f906f114d6255836181160d8222cc4f1028a05ca1b0c10702ea13d402984790a6a031219fc5e5286a1b8c48f82cb07d62c8a189cefd04ee3bb2083c92100a50416019879681bf092c14540538116014a06dc7f3067d014e02981cf24020414a6b836080a7022c18e8053026a04dc06d81dd0a79036e0298135026e14f40f082e304de0dea066c00f0515014e10a81cf12ea073c06689911222056c02980df062644f49f193e70a7a036c249883b025d037e066891102b6014c9f193e70a7a09cc2498913025d0336254810709ea13c426f83071222073c23c831d062e2c7c26d8109020a115406680db01be08ec13e837b1be60a2c3fc87f70be2293c5328a2308b2295a494c50d0a7205ca0b7c177095e05ba490c0c71241249e6cb8d7b05963772488c4b51221247e48f8d7292430c741bd491f9b260b2c6e64911894e244241dc85b107621da48ac37b1227216c1ba49118116477c04581cf289647ba47dc88511f5122e011848b09f510169358404921f003ca51490d853a322c63b487d83f6497a242c87d12790c96242832490fb003c92e8a64900721f4401490b813603b2484d01b05963f2a311c6230a71241e15e8ffe91e70b3c47948678422219a0abc63502ad0fa61f4943290834a24144435186a228aa339c88d0ce520fe05488008d17078c42046598d3219622d6c5df107d025e04b85ac8baf1a2c2eb42fd8b1a0bf2433cc6f10cd220e1c088828f630c3c3d84439889e10e2481c2d71ffd2406036821a91fb497c63b439194760e44533439d8512434485c439b873a48dc1cd4369801e285c49f829314cd0d461ad835106d22bd2478c00f135e0a4c4dc445b853a116a475c93914be0a6c51a484d85262592144c289055f23ac157884d1ccd0abe16982d11ced0a2615782891e520b7c73248ef83965212475c2d5059e0b5c75d450b8a165272474c2b5030a0aca415c7b90561202e405882b297239ca405ceb710163cd2473d0e7089a16e41f248df8bd204b446f47f5a63e44143fa48e58536518246fc0e50b0e439a464c0e908a10d560fe83548a7f07f429f48b38a7e0812456ceaf05c24122452c8a727bd223e4568f3e90fb0e1c158422984521ab243ad041184e3cc2437c02901ca21ba42bd39910ad21262f288479fca0fb47f5480f806201d2406c5ab0ad91fde824905507da36ea3c9caad123d16ae8e385aa8ef32c5c07380eb07c11d5629091e70d591cae4d5835f12f516ae2d5942d0a4a520a371cdc505963642361c63524d10ab613f82ad05011ade03380ec8d5f240401446ad874209fa1aac27b0a7d0d4e1a98a0506aa276a352c1fd005119a68ad82848c4f19a44754619806600f46ac4601a496441c2b645fb81e238222d5d1c7285a148454c827e83370a04290827f0d161a1c1d081210335166e1d082828abb460434780ce8a7b14f48f6452387f20fcc7f04511870a0e1c27fc9d513ba16aa1cbcec1279e39ba072c0e50dc50d8606d8896865b0b6c16e8ec8864b3cac7eb82cb2091033e0a284d90cfa1a1434580ce84a34f3c7f442499afa0b1c6b54245807238020d5c1ab048a0b1c95f42459ff60b0c7b741aba0ce3f6c1658f34834309244598f6505be39ba064c8df0b3900ae2bb802a8183160c2c08faa80e703c470b402b8356) (ReplayFast.packedGroup 6 0x171c00781171d921cd40a685f31ace290c07b80c90212262211cc7d71cee08e41058e8084731f843eb8e77022e3b242f98d670aa607bc3f981dd029a305c10a83ed1da215842688579027618dc11c8263179e0eac343858d0aca110c429897d0bd60f7c1138628875705343eb8e770aa615e40ee8ebb182e0eac44584fe8473158414e83ab111608e450e925f231d1f863eb8e77022e3b2477185f31ace154c02b87f30a8a1f840788df104ca45ca3f9ce8b0fe63a0408b8ec90be6359c0198ee30a8a003c13b80ff1da216ac3fb8df101264f24078896a8fef3b8c2f98d67022e3b240a687d71cee154c2a28e8101fe3b442b0857922e605341348ebb179e031c31340ff87da03fa3f9c7d7041639da3ebc11704763b2239bc25f184d1bc6029892a822f109476d85f31ace053408b86f11cee1cdc1078e81001e03dc3ff865c8e6f05342f98edb022e1f74029855109ea2cec59946f180a6154427a8b33167608543ee41178be605d408b82151ced045e2f98175041e3a046b38edb1dc20fec08b86c50de21cdc2158df08e6f18c4771414d829a3b2411d87d68cd7151433543b780b20fcc1db414d8be6359c39b8df101e200b40078ee30fe615842128833083e126c2538ed71c2e10bc0a684da8fe717cc6b38ed10fe60fc42128eda8fe717cc6b38ed100b21cdc6f880f1005a003c3f98edb08323b5c03c933b26351fce2f98d671da21cdc6f880f11dc6170419c841f1dad1cde21587370faf14d473b47378be6359c00787ff0062079c37987af1dc6170439b91251dad1cde39b84211d911cde2f98d67001e1ffc01881e70de61ebc77185c10dba449476d841d1dad180613a8600819315141208735006603242c18e8b04ca1b7473b473587ee1a966b385f38be63b8c3528ec9087a1bd43a1803f0f9d1a963528edb02fa085c10882191cee497c7408ead001e3b8c3ff80070e6a3a2c2998289057a37c4045826706624b5239ac6f30f5e003c73b85470b8e001c892859d1d163b5c2bd84130dd2108443b84768d4b1a94764842702fa10646f88ee3085e085c76b93071cee1c56625875e8d4b085c11d8e768ca7106c96045f3842e39da2abc47302f911de15e808a872b193423b429985322002172d1c90ade08120dfcbb1119a15e204bcb1304d2312404b40cf87f2151406c40978186025c06782650636011c17281bf035e047c352827e85cb025c0678265034e082c13f41bf812e033c023831b0a1a0cf40df81350741080e15d82d30115025e04b82650aa614d42b78421084e12e4419928f0be5025e10a821705ca04841328269063645dc105802b0aae080c2b78427012e0ac2172c165095e082c01540cf83ca04c406782a502420e54183816706460c5c7df80870eca450439b918113361e4c313925b0be21c541724395819e194c25583948ca7011c04280c30d150e5609081eb04ca09a418d804722ee080c15b82b101860e52101c3430406194c8684681915247aa316c9e511ca246a2cac41d0b29033e25b862704d209940f584ab093e108c19e862d0f26021c7df831b0be2419c3d38145019e21cc26c462d8956127c21181eb04ca0c6c10a867f100a165431685eb0c790cf6057838507161a3c0db84b7067a12d43408b7700a6127c25581f30fae136439a468183ca1a023ebc215102d1a0605784b5001e1a023d3c0530e6917ce251887e867b1a4c341833d0d261a0c057800f0b9e109c340433d8b9e109c29a4203867a490c15584f9040623fa02fc0530636017c2f9460ba18a182a3d2cdab0596363238bc71705111cde33e82f7100505ce0d381b502e5138e4c5898309c6261a0eac00f03a910ce0078433121e139c9f4458b853a00422b5cb291f7d123624688a906050ede00787d68327153c981408b83263ddc3d2856b076e3fd40c98f7701163c5c65680530636162c7f48551095e05f42448ffd000e3e6439b80630c451cde18d88c88b1715ac0458f170b160edc7fa83f50e6d15ae74d808b1e2e15ac3d347d98b0205b23d3c1931eee1e966cc83b71fea03dc0458f17001e1afc7fe456b84320b547ea4255801e03dc12a43e587f2338a08ac547001e045421e43b781163c5c2128fe90477003c61341938326388c108823b1b3109461fb918483271e942b581931fda01647fe808b1e2e003c2a387d701ee3fd42138250832701b41db8563001e32b4a1683e5041e064a2b5c20f0f4e3fb4036856307ca50b41db800f195a064e7ea91150ada203407585bd0326027c133856b1d36014c857456ba22a01c409881750ad605142d181bf03a250823d3c3ed07e23fa42138ff48f4b08446cc43b78116083c85c425587e21f5a11dcffd01e2022c78b800f006218c437a86c90da64b62045c08b0476090413482631ffa388c7cc82171b3200b407892f10d9a438c2ea83b68477022c11d872f1c4508ee0288fe9042a00e410b85531626082c6cc90db1d363ddc00a800f053a03c452986c70da202e497880951f323fc42c982430475022e0458fdf042a3f541688b131d35022e0458e2304aa10ac7f442559fbe022c711804904ca085c2a9820b042a3f547cc8f7704ee4ab412a838f1ffa0ed429a87a51522171c7fa47a5811610a47114255842a066c12a408b8116085c6cc473782ca3fea045c08b076f082c7bb408b9ffa00b4120808b1fd2)) (q (ReplayFast.packedGroup 6 0x1d1c39d8815109e2f5c42983ae909f141c282805907a61d1c39d874b0eb60ebc01693071a3e0ef442c471599b631ea126c715260d02a60548d03049a1cdc5eb48318a0e141402c83ed07a509361d7824d0dde43948c9884e849b0934018883090db003c0f348598832340a126cba9049a2f5c2a383af0a0e02a4681841b1a3e4c1c42bd0e50e764f32054c425075d029605280a8849b0ebc1268853884e340a126c3af049a213e20e8d1e849b01041d78101049a141c2818581080e1d7c37b8c34849b090412690f1191d1d5e3ab9192909710741d743e7912a03e212ac05904a906061f38181108603c44258f1b1e3a4da4793484ba79e40648078547076d210e6ce93cf1ad920aea1b8f46902f193413745cfa1d6173a39ac73500511fce14e828318ed1c6642c82cb01920b2404542cb85961c623efc197038a070c49847b9822e4b4c96b411188463d5202fc11100bd02a608880a88ecf04443b3433b82220cea2dfc1110b7d056e088815a84430444110428d82220a323bec11111f5188e088862280ef044403b44dd822213723aac11111851cd608887b887b704441ed42fd82220bf208ec1110239162608885888e5b0444421469f82221a7a05bc111016d1c7e088872c8d2b044438f45a38222168a349c1110d291a4608886908d1b0444346468982221a222f0c1110bc1176608885d88ba304442e84509822214220edc11103b5076608881d884f7044413d869e8d1f0b54748468385ae032232bc00f141a24cc1498a428c9b04443b3823e8b2f014c63b453f8b2e2f3c2bb853e8bc720e490a4597a64e0dea29fc0531c2631da288c685109d005600a802308ad08a600a8228865f1e6c8aa87990e460cbc60541b98aea06e2114c0230451135e13181b288af14fc008443d84b6318406d43e7801e195a197d1c5065d0e9608885e2871f09847d9438b8b4a08040db43878fbe0c8619083f307d636b2190d03d07f236ba0eac26d03a903169258149018903ce1c58eaf08560e94733838b1d5e3ae46f180f31abe05f4217827304220c843188e7b0dde438c87285d5260e0e1a079c3a51cce3ae431886f50da63ae41c78eb5074a399c12f9131001200dc07986c900e90e961c58eaf074a10ac6f143a587163abc20f838b1d5e085c6af802d071e3ad407b800f1d723acc39a84b301910e3e1c584251d5d0e2e1c58e67087a1bd43a1803f0f9e3ae21c5c38b042e357a1c5c3b500e208ec733838b07da0fe47588eb70ac208542a9820b005613d42bc438b9d7215143e487450d9600cc11d8e670416338c73d438987da53321c3ce830dd23aca1c2c37d0b2e24ea15dc2cf05760b44731434d844e1d5219ec5b10ad24b5a193c64d0e621efc70d41bb80a62cca0dbc22f045a17fa0d4c0850112061a0b8c1fd0d5905be22b897e818f031c0f641118222129c0b78111043206dc0d484b502e105be0b78111036e1a0c0d4868f25a206ea0b7c111036e06a410a821702dd06ee088855116fa07bc34981bb0d06086c0be84d70b9e2cea088d2c9064e04420f9c05308f5044608881f3069a02bc19e83a4869b014c288834d04e6085496f8cb1102e325a1a6c51100a609cc5f882151962205c64b930905b2337a0f9c11104e202bc19e8bbd175a031c429411183e6014c1c5838502221a4c341882b18ee1df461085cf191a045420d8c8883e70e2c5be81ef070a003c088838725d63164029882b0efa0d2c21981f300960f9c4254327871e0d341c48327042a30441688cc8871f0c9c9648cdc869b0e24193821d25922df41c3838b070a2eb400780af04d60d321c4c327043a4b2419e8389001e09ac5be838707160e141a6c2771412282c66e834d032d0e2642b92c9067a1fca193c21d25920e2419e827110ae4b2410e8389067a003c138811116fa0e1c1c5827714120e3c5de8bc1064e2ee21c4c21d259204441c4826d175a003c1c7c19716fa0e1c1c5838504ee17545058a0921c60d34377843d18550e2610a821d259221b40578bbd07122fc465882bf192d0e265be827707122fb41628c9287132df41c4838b070a0e3c1688a6d05d22fa2436d2c904e2215e029882a90a7085463f88171901212e6138c3b189d20f60428089005120ae1c583850a6a31da40bcb7d07120e2c1c282e90a6a1d92384d2cb0e1115ae029856a9003014c57247ff85264f22226c0e508991fee31a84fa8ff3014c04b47f7979e13fa3f9c21d04e10e061c0860527ed1f8602c855b26591f5e07886ec8e6b150c37685c7084a3ad211cc2391cde00bc6bb40038a92000a352c54522490f9601983e48917005c24544bf867a12fa34cc38d01f10f9e1da83e68be7073402988ee8b7311e441e45ad8a9e16b22c6c0530ff5078e0f188de8ad3158445541819bee4f3c71340f980a616342b48b0910be461c4b880f901ea2c3c4368699116a277c0c08b068b1b484c2b49187061e16344c685f1266626122c6c28f15460a3c18785f126662a6a2b4c577153d1596184895889af15442ab817d083206fa093c05d024d115e2f784568757136426b856907c508e6018803b1ac5053658484691615045e2dc91d8819303240a681171d923b8c2a283bf0e8a1b2c2f98d670fae39dc064814d041608e2064c0c91dc2045c76483f90d4908e66718e80829b045c76480330d49032611c8edb1dc6) (q (ReplayFast.packedGroup 6 0x14042b0821716de4fec10884d317ba2ffc92f8b211636170408a8c128017002c063840300022fec10b8b6f17ba2ffc01f8636818f002c60383b316e60fe4063413b8a9e2b4a005c23b0015031e28285010275002e05a800b0ff20f32005c4df0a0a14040058c45018e2de401983f9027713a428185050f0a1e2c3b9874108fe14641df40c78002002c61b80b5008e014c0b1806327f612fc18d815d088a0472005c7f901690016063809680030014005813b000233e41d887590d76133463283db0791000605a813b083a0014000874b0eb6063c1f58d392326346a0c7c7470e76063c3a5875b0a0e140c24c8517080d063e68e85450771000605a813b083a001428385030a0a20c4266818f07d60f4c1e88009000214541df873b21ca10245cb821118d504ee002800b07ae0e8c1dd85450531001600c8497049a04ec0058005016a33cc1f68b9b042234bc63684cd0e961d6c8c983d8849b0014126813b016a0f3c1ecc41d1a310f3e002824d001633cc69785070a0a15148c9849921ca0f4c39d9376876302d420e83cf19fd027604d809d0e59093624b80188333107461e413b8032001424b83b08017001400c80b5084e0f92002c0b50016001409d8427074504ee23580058016001400c8cf9027612c45fb413b800a48643ba86bb099a31941078cb704160b54618400d885202d2005c0050a0a140400587750d761e1c26684a118ca13a41f983c88017001405a80190a0e140c2829219090211fc006800b0a3e14741ec874b0eb6103c09d84b916d904ee05a8bf7084e100a002c5070a0614140cc83eb049a120423f80050275093628385050eea1af435d874107a20f4c28a93768333066439d87470ee620c426692190499066628185050332120423f80050a320f020ccc7750d7620c42668199049b063c266824d042205945f1424d90622dcc258801883331dd435d84cd10620ed400c818f03322dfc2a7863f0ac6083c2bc8535170e0b545bc4199807a1dd435d84cd04221f3c63a418f973e0844638413b8016146440483d2816b16fc31485030a0227ec09d818f003217b4338866d016a2d8c8df87b6816b140c28089fb0a0e2d4c2cc813b049a00e40cc86770cda11d423989a116be02d42e4829314b6309c0548ab3187a336413191c68c5318a409d824d00722ffc31bc0a9182518a625b80188b7f106c2ccc0190b3212dc20145998032166424e83b08b3304ec12692190d7a1d048bf83ba849b0934250c4b300310ebe0788074849b33fc09d83af171e12841268541842e30c2250c41b07ad09361268ce8875f0ebc1eb424d8a0e0932235c4ad00310f9625083b0879308445c7413b80320f245d7813b09722f1209dc5410a0e1414280813b178e0fac14c84e90a2a11ac3c2413b8a821414280859909d21e343c586cb0e824dbc5d985410276082c5b883e5176d16662a083f916e204ee09d8217007e2eca2a0cbd100320f242588bae87932f4c1e48bc5007a006428285010f9e1cec3a087730f1648645e6849717a213a41e48bc5007a0fe41f58b7102762f1a1e4c01909422f3490c87770eb60f245e4919317a50f2620c83c882770f245b78bc901522f4a00cc13b084a00621edc5050a020fcc3a685070a0a48ba1e7d19319d10ece019803d16e50a6628385050a020fac27487850f161d1c3a0829881534d4c8c9401982760064054842908362f4c5e28bc923261d7487286bd0e7644245d78c0d093e2f3209dc019079204ec21583d6827702a41dd854300320f2409d83cd007e0ecc1e0413b80320f2405483bb0276100c88483b38e7643948c98423076504ee00c87f90791006600c80a9077604ec1d883cf09260e8a1e7c54307b60f5c01c83c10e821e2c2a083cf0799150609d83b105c2127c20143cf8a0a140427483f9042e0f3a1edc13b09360ec209dc13b07ae0f6c20f83b287b7141c983875d0d7a303209dc0390f11006605480190a860f6c01c87890276150420d8d188a830f6c05480190a8604ec2a0841b093e2ffa2a0c0a900320f6c2a182e10276106c61e85030a022d042498d1b07f2085c5cb43db884a150400c8507260e1d7c37b842507b618c461843db8152006428384250a0614045b189fb16a6198c239847519aa2d7c1ed89a114b6098c8e394fa8a83106c67444cd8a0e141433c43db8b3202d44d140198032109467f40198152152401c83db1a7204ec68e8019099a343a00cc0a90a0a14041f5934100311336283850316de10fc5d183f916610f6e01c80a90a92124c697930d18190ebe20d802d19d2141c0394299a6ee0f4a09dc8570a8102a66a080a918aa214c1d7884f0532347c20c8d0302760f6c5eb80f129b21c521edc2991096347a14cc0a918aa0ebc00782991a06109c5eb9193012a1d7c36a87e310a50a6609d80a918aa464c872873b102a214a09dc0a918aa0ebc2838217175204ec681842708322f5c68f81dd805a01ca09dc84f0152315410b8ba90aa607741d78507076a00cc1fc8d3d042a082c015800f0276347c039842917ad01ce0078072827715842bc86370c86134409d85070a0210fc29e83db07be0a6400984f9099a16fc2f58a4b069a18a242cd19321be1a92427cd13109e0ebc42c8ba907da1094681485981524902427c0a918aa213c429c21717510ef601c83bc909f141c282805907a6) (ReplayFast.packedGroup 6 0x20cc991815902d205948fc8241084611643dc80d701be06a44e282670b1a037206fc2410d2a0a041a6826703e2037627f887481af0224042831b00521c64094869505020d34133884081a704b4247812b09f2465c67889c4816b01744198211264612a410c821709be15dc23c91f902ca034c1448347001e035c49883a7228e02d206bc0d701ba23b4516846514690376522846514c1035e50d8465143d034e0b2805d0952029610c821704b50176214816902ca021404480d70952084410c82170ae611e418d80d311fe467c06e9117091a029402e873481bb467c8fc883906e60a22069c00f23f2035c2bb942101a5035e27885cb0b9a084410b80df01ae037206fc15902d20594042808908f20c6c29b85e10ba246ec3b38029025e06bc0d490f7047d03768fc82170b9a15cc2bb856f08f20c6c27c84cf05fa271206bc1690422086410b85730ade11e418d88ff2646467c30a86730d0a035c11784730675035e23c831b11fe19cc0b4826f04da130c04e805d0b09034e8fc821908aa084426f8577001e15cc23c808901be243c9f481d501a6029402e872d01ae11cc41f85fd03610176220805c81a7003c18d848d01da037406941d582b205a423c831b0ece1a440d4872d08e6017206fc57721d6085c10c8211095205940ac8089050243dc00881af09261c5c09740d7801e11e48fc80f9121e4fa43ef946e81430b543414083a85a173422a8577015a082c10782110ade035c050817509be47e4a1690eb001e13c406f85d10c2a0754a10808283ab1f74139837523ca0f9a06fc61d03f6037a050c0ad042215dc2b9820f01ae47e43ee85cd21d6082c2b784790636170444281d50ba2088427c826f239215ec1bb80f9055e02820ead1eb01fb0dd442040df85ee0f9a06bc0ad0422083c2548174815b12ac02340a18dc221e4440942a810709f4145837b0df5011e041820f0422232c8fc8137026a02b4023835501f1011e108820f008e020c00780a123f211e449980fd0e1a091a056d1c901f102860078083008e082c2bb8479063647e412b824b04021a8c29c4083801e007e2b9820f042215bc23c831b1196028429c8083249650b400f8157082a11cc87340838106037c23c831b014214e409a81370422011c05691f90aee15bc2e580d724d608c206bc20b0aee1a8c3f7408388f20c6c0508539042247e42bb8573041e232c023820b0ade075404180ab04de0b940cb926b03c6395c20c80d683c724dc49e86031261020e2b78573042211e418d80a10a72075404180ad896a0262041c04708f20c6c05085390aee15cc1078211119645dc056856f23f2037c09a8137041617342e581e309f217440418231916650820f1d1f90b8215ec118823506e20d448328f35104636da0eac4790636492ca16815708e6102a06fc4790636028429c808d008e082c107821103aa40dc7188da71e4a037c318861300b21bd481590210da6336c898903083ab11e418d80a10a7204d409b821123f215cc10788cb22ee011c105856f03aa050c0f18a2f02ae445415b88a306f6178a0f1c20b0aee1a8ca5a41d5840a0b942d98015015608cc1b884ff2006366c78c8e250c26402a050c211041e011c105805500da028406f84b50ff9037e81b8e311b4e23e47928037221e18c2050c4790aee006c036820103fa08448fc80470416508421d8ae51076028472b842501af50d461388f48143139c27083cb0e52128c252810c808f083c1088047249602840fe886501f210ac2148098814311e418d85390136027c172804724960a4444d809f0142026c2b98479063622a48e480472496082c2bb820f042215bc43286810efa19ec2e684c305560dd427f826d001e16a40ea87ef01bd011e0238573041e15bc23c831b074606940d380d70702027c05082e50bae49ac88391150706078c2d885cd0ef90e060238479063600a409183ab09f60e042398cce81af011c1058573041e15bc23c831b0036080403680d72846206c419841d0bae1294133885121710e8e107821122a1054e47281528553008c154823e85ef0bdc17d821a870b2c649728b1c870318d420883aa86fb0bdc991419184ea0644296400180020e02194c0010cb10a6600086da849b0004372419980021eaa0c7c38506fa11942338a5e816b014c49c40a987560f8200cc00f0fc500362a180c88017153c2ec84f88003006400080a9095a00341eb4001801602d40008429074504062b0881309b5000611d83b5000200642a785610c7e15e429a85c1016a0f34628800f10b20662000c001016a10a41d640c790e22032054c00b016a0e8c2138cf88017093410a818f0202002c063803d0a0a14045bc83f9015213a402a92e70f190936080800b0262137c0ba418f8476031a080c10100c6085c063800f184e02a6080800b018e00f41e68c510a7a02a461e41018002063c65d81011726002c10b82d5186d063e000810104322e4a080c0010016031c01e85050a020fe4274878b0e820efc2a28d0e818f002c25080c7171e150416a8219196d031e25080c718620064038800b0262137c0ba832905923272063c071001604c426f91ce8017002c05a842b08520f5a005c0190016129405a8403018e04040c740c7818e063e5b983f90a0e140c598800117f6100c21f8bff18261d5c40a40c780022fec201800b09be))))) (q (q (q (ReplayFast.packedGroup 6 0x6c02e85c1008e397c72285811046007c6a94047801e0094613801b0ade01742e08047084a2044842404783ca20cc21684b5093612cc4039181104a207c218833d07be152c84d40258aee43ac007801b00ba170401282171eda38147ac858111c63d0c00fc17d0aae007c225402580ba006c01288c7008e01ac7ac404780ba006c01288c7008e01ac702404788e60174023801b0ade025402a8d7900d7109429a4055801e03c401687e30d9e1b1403a805507c63e52012c00f02ea083c10a8eef1c0a3d646bc8d45012a03c402b87ac8037006c212856f004a01bc1ef801b00ba01ac419849b09b101be00d8025003e01742b9856f01ae11e418d815707ba102c208853923be333a00fc56f00ba11e418d92d302fa02140448557132e007c43740258036017423c831b004a05f410c85570b624f0c3e18450804b0174012801b09460a7c06b402580ba477c0ba820f004a069403790f7042a47e400d84790636035c9348833084e01dc0e983c480ef15dc3518078804b01748bc80d6803f11e418d81d309164f7c33e90fc8037006c04480850422044c29a85730ade01742bb8479063643ac00f83e30d86074c008802900f2030c3e2401f8aee43ac04480850422086429a91f90ae615bc02e8479063643f4239808d10de19f48c0802501a6333a00dc11323f215cc2b784790636055c00d80f9003e42c423980eb0822333a00fc57721d601740e9801f016a04dc008401f841e020a00dc1130ade15cc23c831b02ae15ec02e85350b8201dc007801f041e044c2bb8437003601e200fc05d0056007c0ba4077801e0a7c2029435015a372c08687d1184e0b242528d6080370c5c2b7857308f20c6c0ab805d0c3615dc87581450a6a006c03b90fd024e491c081407788f20c6c33e848b248e0ad4081401b862e15ec02e800f0a6a15bc2bb84790636170409a813721a2057c03b801b0b9a1b04a358823184e491c371401b8aee43ac29a85730ade11e418d85cf21fa0f8c00d818907aa14441178594824f10145b488028227044c06bc57723f2017423c831b001e43ac06b87ef002a1de40a0862f0a72096487b41138aee47e402e847906360864108800f0fde035c11487c321ed035e07c80d709c2139c1c2899d051e2aba06fc0430f9a1fec031866681af035c2728c5281af0e144cc828f155502d68fc91df21ee03e2056c5e50a462122046d25f00f1020e02e8211015a05d203cc47923f210ca02ec4a70a6a01742e084ab095201e4041808d01c210a420d8d45001e079c37a86f30da61ebc04e80b501ae391c83b80f11031035e89282e120f102d676391251d7d023611d808380f2106c00780790b9a129c29a84a901c2124c255805d0b8243f42148d45010602341e0873b0e8a1cfc37c87730daa1c4c3d780b51c0e3d6c98e8d7a816b351400793292622167c6ba8f571eba39b46ff8eeb0a3615fc2be865f09aa03c405c8091011e02ec93c82a3038a220a046c00f1ae23d1479e87d71bf501e625385350952038424984ab0b82003c04680b51cd23d047a38f450ba6044c03c84bd09061ddc3d780d7224a3cf206bc5c1094e14d4046805d016a35c479f80f7095639a42498f41022612a47a385d300f212f4241877b0e260a8413a87770f5e3d142b7800f251e20cc0708573262a108c0938ef880f3129c29a808d00ba02d46b88f3f01ee15bc03c85770b9e1ac4875800f251e20cc25484930ae611e41ef833d259e492c334801b01be035a05ac08d0956129c02e80b5022300c439240b5811a01e400784a70a6a12a40708493095601742e081e70dde1bd437987730d921ebc04e80b520fe4224064908301ee044c08884bd257a120a088c64b259d02d62bb805d094e12ac254800f011a14d407081e7013a1bcc38784df08f217041708ec101ee0a8c16e82d7228e18ac4d2409d9ac20b846e2408d801e309c08885770b9e1ac400784a7251e20cc2548493095614d402e85730ade170404e80f907ee35f46ac8d7b007a442499487451aea1b54211808c813b02d403c408d801e03e41fb8d7b1a8e238407a80b91ad2023404e41118ade003c253928f106614d425480e1092612ac02e85730b8208e47b193291eaa238408884231dfa09d4093c0ab013904461e084230e8a514438982a080f315dc2e786b1001e129c29a84a901c212ac02e85c1025203e413a80790772309c3a287130542049c7b1945111320442093c00f01ee03d46bd8d471132108c6ba40798b9e1ac4070812901f209d42e08079024e41fc83882551b8901e66b88e691e763cfc07b802f00b20a843888078824f04a4007812f024e0b841cb412781c209540934129801e0fa461380ed025604a4097c2e11d7904ae1708ec082530fc4093c2e11ac103b683f907107e2371206fc423013a09ba06bc933127a24c449c87b1127d02d62788778813b1ba48cb859301390176253805c813b21dc2f5405d80ba15cc2548089010a05a40ac8217016a0274137876708f20c6c014928f106608442b780d724be09bc21687cb232e21dc11240d780ba05a40ac8217016a027413787670f96105a04ec169010a02242548573013a037c06b8479063616c42d9812681bf0174419849502fa108488087b881af02d402e82110952086410b85730aee035a06ec25715ca119421d40d78112021423c831b013a) (ReplayFast.packedGroup 6 0x8360298aca83b3014c0ec832315950766029820d03b1078e00781e3125908360298135060e003c1068197031e0462106c053026a003c49881cb146e11a418b8a190b5e139c5504135801e23aa069c88d026e14e409a80d283e3229c0e241e394320a6c51041d9801e0e4205ec64f23c202f20eac32f0f51074e5ae91bc808b05f4022842708ea11cc10c821704224ab413988fc808b0f0c02240b580a6063a022c41f05c6129c2598045016907162a78124835f03cc4a582d5057e3c220d2c47b0826114a05ac01b091202d20bdc54f15a902de2ed80b68287158426841178aa604562b0812481cb050c9f040dfa5162d2a062c98b16960a6c58640838be6009c4f1407385a60b440644033806601cc00784250c8900ce0198da700a60c6c041901702fa011400d841f016a045c08985b50bf219fa041d0370066369c10890310b8e003c1da80331b4e014c18d825d1efe01cc7928357000e04542b090c727f63e8c81581250822111c20984dd01be020c81c40738066085c6d34033818a405c072820b1efe015c81b88bf01ca01cc0bd8265006505ee072807304ba45ca019c8d1206e3e8c072820b2226031480b85450066003c384810e81cb03140078644818b10ac03940b581ca044a039c00f00e63c94718802d206e151c05a8631084a40c496d9126816b40dc80b80731e4a151c0078e3100e203c430986dd071240ac8189021120214f2039c00f206e38c403880b511f2014480b820b1efe015c00d802d052e536481883ed20420314217843f00e640aa062c1f3206102d6718807111f202d480b80c51f4600b40bd931b20564d3420d842f2062171c236417b805a1b3c362820b26023dfa062c02d25e21b34871820b0baa3dfa05ac0b52042158403888f91c6200b41058f7f018a098c8908fa2818b097400d900910c2109481880530b8e1caa05ac07111f238c406280b5084a40c41f88339224d02d602c807111f202d2062c05900e223e42e39031084a02d680b83ed24ed005e00b8563042202d40ba407d8a8e406200bc20b002e01f4062882902df0b8400640c5884a3c8203ec01d0416084400d807d02ea005c7908f1b1ada3ca4006803d0e320a2409685e71e460314a15918f101a110c19885a316ba0aca062c76d0e761d143b986cb09aa44d425e92cf1e3901f6007800d05c2309c80d401788aa007400d8563040a08441058023002e003c03e8551024a03149468b33279605ba03ec00f001a01f40bd8d6d184e36720bdc3f702d3406c1708f1a80fb003c006884301ee05a47948f1b00fa1db20b4c8430e421c120aac5630249013e034820f034a06b42b181df041608440a28143051a074c967804f035e1c640aa8ba702d204942a88181018605ea0d7c20f041606b40d2821102860a3400d81b50ac6153c0d78578809f014c00d81b50ac6013c2a78579264e0712027c069028a4b3c0e9820f041606b40d2821102860a3402981b50e3242e414e815505062e9c9c08181009e1ce20e9c20f041606b40d2821102860a3409f81b50ac6077c15a82b10a52049427a909d0fb614aa0e2c29d0d3e1fca0c0c8550ffa06020d8c7a51ad906be2a7827b0bee06460c88282835300fc30c403d807a00eca1441938a5e149c092406f80de37520b4c4f50cfe0054295415f8b4605661d2812482af15b413d880c81531114054414983b20cd4346412f85b60b74064412985ae11da093c035005e3532092c01b0af1039622590e70ad2052407241138aa252b48ec857881db222c2d140dda496086a069c7670b35007e071853902e500360068ea5003e109474f401f9d560034752801f0852378200fc0d31aba00e41da800d1d4a03741f68ea108363a8c8bf873b0e8a439436a9307085e007c077800f263503761098e65041639e407894d881af014c18d400d81ae3a7c413800d1aba035c74f821702fa3994217881f1059003600680d7083e3a7a006c00f01ae3a7c75180950fc61b543d98eab0b8e1604259800d0b39035e06b8eab07ee03dc36e94d91cca082c73c40d79aba034e0078217184e399205cc63f114e02d600d8192811b0cc438c40838bda0794165828906621e84434871f056219f409284d880f3014c49d407780ee028446d40779ada4ee46ac406f81da0fdc47b401f88f650b400f402183460082035c0530636055c2b086c280bb07440a1937c808f194c23d4025898a021a00fd3fb0055006e00f800f003601742e0842b084610a429a80250d6a309c83a908520f61f646e04025803e10ac29a842900ba003c00d91f90ae615dc23c8219042216e4322802501ba3d82012c00f184e037483d401f801e006c8fc805d0aee11e42e0801f004a20cc2e78697008e0794613841f1c8a421467b907b006e22042a3863101ea160c37a86f329223edc36486d30ede1c3c3d7934d01720a84151859f085e0024048808f04ea0d94238880f25d61ba48a387e91b82216c57281390419011e00f841f004a007c007801b0ae615bc02e84790636170429a8f431eda38149318f6122fe238c01c88e10e7a15ec780876b02ae4d34217846f089e4b4ca3440258836007e2bb90eb001e006c2b9856f00ba11e418d85c1004a309c00f90a31caa41d42a388810af6055c212804680ab03c44074047a13e0cf42b4817d211609546e7401f801e0094613857721d6)) (q (ReplayFast.packedGroup 6 0xb5416b82bd1d8241fc7f1854f105e431201dc219006f00ec10a901300aa00ec10a9013006e082c6df805320f60264165932722a6390c07884e2806f00dc02a809901f1015605c907f05b212ac760403ba0fa41ac6df803701023cfc2a3803b015e03c4216826f06ee0edc055907b10ee02e4447403ba0fa3cfc2a3800f1b7e00c40f386f50d921bbc37c906b0102390c01d82671f6a1f847c5865b20f602e41078339202500ee79f9041059e404c0e982dd20fd00de01b827520d60204007820b042e3e2c6df805726421bfc37e86c90e0e00ec132842306c900ee721915f075d00de79f827520d6003c0ad80372026083c10c8f8b1b7e015c1a740379e7e056c0a0803720d6003c183803b1b7e01642928099017243d201dcf3f02b609d4029831b0102003c02082111f1608a42ad805b0a1a1ef41c8803b02ba3b0201bcf3f006e390c13a906b001e056c0f386ef0dea1be436493211f1608446df805900a9027e0918d328103003c00d807900a604a40bc820f18ee481c1058f3f20fa151c80982111b7e077c37987af01023ed42d085c319d6065c908879d0f321f1c0e88865264e219c25b84df048e41fc3108328810304a437481790ac60844107801b085a027c0298c77215e074404041df85ca056e2a3907c825305e410881fd041e404c1058f3f053a056c14180e30fba232c09b868b0251056e0bc821103f607f4107901304163cfc0ef8279050208cc13d81d1255a09f40ad8129817204a2140c17903f6083c809820b1e7e0af421e926d1fc509ee0fd820f2026082c79f800f284209ec19c427d823a04dc0ba4179853a003c7c5827d1e7e0a0413a925f050a069c0da80e70722074c10c81791b7e015c01887bd0ab6463c83543919e7e404c16a8ec1026e0e4415e8fe28503014c007801b00f231dc9038281017241ec993824709ce195a140c27d0502404c79f833985ae41fa140c01b067109f610b828104fa41f2140cdbf0aa63e2c14e8fb5050209dc8b9800f1c86014c3b4427d842e36fc2a9820b042a48f4721827d07464874760427d885a1ba41a384ef04f90e8e09880f1001e01c40168f8b20820e8c10d8a5304c61b1c14e87dd0da20a1498d86e920e50e8e078800f1f16085435f8f3e872f13fc1a68626833f067c5a341d5838e0752147c28f14f221341478af0872b0fe4019439182421a2c3b386ac870b3c4c1608f6e850f0a1c14042cb80a6086c04b81748443110c26441e1857a3a620dcc5710c76074c05c81e10eaa06e20f6c6870a9e08820e9c01b0c82074a077cb0b08c225c201ec03d1cd10016002842b01de0b2a002c0ef000a0b2a077c425095200146a58da901de18342a78561024a36740f683851afe0e44221849d09910e4601c84dd1b0a1f3c38185d4870b153c2b08125041650bc34f826e83db36a40f68385084a36a400d839083db01446d484a903da082c6bf800f003601e42e38da3053a367400288c51a961f3c39d80ef21c618342ea8561027613746c243919b46003c1c4c5c700f10e166b680051a961cdc6ce40059b3a001411d8d6c800b36a400288c5084610a46d084ed1b450e0639b8d6c81df36741de873f0f5e1d1436a873b21ca00e420d8da1260e10bc007931b0d4a03bc2e0847a85970e040848b151b460b2c2e38da885970e146a5800f1b560e2400682e11ada0b2c6d44389803636744c483f5095600ca165cd9d0596361400683851b560b7c6cd8263003601e21c2cd9d095200cc00d83f513110e066d18da90b8e003c58a8d4b083e231c6d0800d006a1bb42a184b31b5501f62a6807c86ef1f2c13743718ece09ba1b2d0730cc23e2a1adc55102290d5e1838077014220ac16c8e6b07da39a21a8c6070ab6132a005c00b0c76071219fc0a30156114a06fc0df1315037686380dc867b09bc22d401f89ea0cf48f280e7003d0cf62db867f0b7617e20a9c62d02a62492147d0bb15020a3c4b642ab8a6e0aac11f433b8c9e1f948cf85fd054a4a8c0cc4303801e01e2157c30b061226a4993897a80f3297c0cb807901de0abc1818a370676299429f818f108a288219dc33b146d0c0e1579327063a4ab4532833f068e299c3d4879d0f8e290c18184f114aa17c4957430381de063c52187a90f321e3c3ce8753063a071c019830300e229749bc8395227202cc99483fe860719441858a20855f0abc9938302855f28dc18182af0a7e0c24510433b861e0aba181d4e714c90abe029818f06763ee211cc8bd04725122151c71905460b5c15742fb85f6142a12ec25d0605004601481fd00210cee1ae835b032d0ce618e8596865f014c123432d82521f9a17ec655106d01ae278806a82e3004c0b842cb80720b2a17dc07306590b96018886c822300fc088410d89be0432165c24f0cd50afe094890885630784311408d811a0a220a4c80305f60522157c2c105b2398a151c0c901160afc38c424b8e3604a41258e08854324f4185892c853f0dbc956429785b20b5c73a429192ba118c4af428b8aca25c212ed19f0c2a4d7212cc87105fd095e5a6898d05262a8a0a7c14f025220aa12ac12911ae03c42fd824b858237d20c0c1810065091e0078484848b014c22d4239825222f201bc239007e00dc7214239848a3cfa11ad4e306361132118c563038a09ec07c422f86de13da112c4dd0c9108862fb85870a11) (q (ReplayFast.packedGroup 6 0x115c6248fbe80b713d43a884f5003e15c410a800300a62c4c04b805b1b76129425c863b0c6609c41c382210449016e27a8db7179e08546cd820b0036007c001805308f6497c58d82c109c2363c4cd8c7900b5000e00f80031b1e04046b78db300a608546cd820b00363604174808f05fe0342047c11703660fbc25684af05f5000e0018db30b8e36e2001c1011ade000c10a8d9b0ff2006c2a9820b1626085402682e304e2042414a82af12be06dc9ae853711fd000e6d981271b5a000c05c8db707ea007a001c1271b5a0e7c0a48423024e36b41cf8dbb01e636e46d99109029210043a286d5020235bc2a98b8b05c6353414a800f0b8e4dac8c180bb2622361c048808f031a15ec2bf8139049a1e543dd80031b6a17a444e94c5025a161c2b08e58827336e46dd80f31b66049c6d691090e7e1ebc1cf873b0292003c2e3859f0cbe4c442bf857d0af6353414a9183012210043b981011ade154c5c58139025a36d426a9103098e13f43c88198825b17a409694c50926221c24841499b7236cc6d684ed1b61049e6dc80f31b66003c2e3842b1a9a049c14a841f1b621bb42a184b31b7504060a481011b7105260a48dad1b6636e42118db1007e13b20a4cdb9085604066a681e51b66097c139801b0711025616a80f2805b3cdc0168f35008a35bc24d801f07f60fcc04a8f311e5a37e41ad841902023cbc21781dc812b00b479a80451ade0fec2138f30805b00b42158df8805b107c05c8f391e6e150c25780f30aa201146b7802d1e5e12541d480950b023ccc0a4812502b60d6c2ac8ee70fd6075c99e414981723ce432382d91e31046e11e90da81fb119400f40f983a605d2077c00f0dd5037e090814881a30a44232846715d103160d782bb001a0b6c1628f06817b0dac085405d8646017203fc83b04de08b4982405d89ea109425a805d02ea05cc24d8085083e34cc473405d82fa05d200fc053003602f402e801f161225c40a6885e803f0c8c02e80ef041602f400f8aed068a05fc4b881c303de0314564836101f20a9c03f823101f901fe2d591c700fe2c0c58280d10c1204f406f82f2803f017407c80ef15420c6c107801e81df017407c8aa10aea02f492f8b0301de046c09b834d15da0d1458486df161d046e191805d01f22a84339831b0c7a08a405e811b15da089c8f3827f107a1f7208dc05d068a02f44b8811b161e2b3458440c580ba03e4709811b00ba031435080bd068a05e4576837f023602f402e80f910fa2c0c2d381fb062e0cec587417980ba2a8407c822724a1046e05e805d161502f61c68aa10d320c6c0cf818f017a071c4c4819f071a1a644b38349023616ac18c895905161aa4399871d129201fc4c1411b817a259c10e811b12b205e40e3c1cd130d05e605e81c71319046e34c8e13033d02f60cf838d0d32072414d811b017a05e410e8e1315b62d340e3c2a706120d2419592c482f30e3408d80bd053607240cf86990b56471c18c8b3515b6034418489ed15b60a9c0bf8178833f067c08d838d018a0c3c0cf81c905362d342f880bd0692193c40e419f871a0314187898d06be4f941a294dd064e261208dc38d068a046c55086990636063e191801e82f30d9c03f8b3c82374f941c680c505360c3ca6e87310f7e2d342f884c11685037e38e8298817b2bb414d8af880bb47e40bc831d03a23124993800f00ba195c0c78a411266291c52280eb10fa471c0e5822314361b5c2d780890b1d01760bc91e30d2e31241a3831d03a24c9c18d836f033e017443e90cd238e08bc10e8263017a037c5a68adf15fa11a40ef811a81bf02f40e3831b01be2be457d8ac708d2077c2d740df8636077c0ea40bd92b2262c4b38b8d13190176993825703da08ac36f81c701be02f42f88b8d02621d8c0de84df01ea01744ac419f968a261c1b1829310fa2a720bcd1e318924c9c599817906de067c12b81ed04561b7c5a2898705262a72115c91d13da0a4c4e141ed95f2259c1498a7a833f2ccc18e836f033e1a5c0e8831b04ea493c866822f06c6071c0ef85130f3a1e6438e876103da26345a68adf16722bf49ca830b05da25243a741ed838e16bc56d8ac7159a25620efc4df0a5505e6599847b23c619f418e81d1264e003c32b8a411266291c522915d249e072c50d830b0b5e40d42c788a50a1d059e2988563268501d61de87c91a95006615488a2801301d4004801882b715440aa41418aa20492095c4b5006d04a6031868a8103159c1bd40558556234c15b403b826e1a2a01bc055060e04a401d80810256471c01b820b1e7e1584029831b0b7a08ac0058338825700dc183942d0253020401b803b00b2158410d93bf03d20d342d5812504c61fdc8204059862a4fea01dc03700a601541838059003600ec86382111f1617143b282e91fc6016e2b591411a6500ee029803700aa0c1c01d8f3f0636086c2b6820105ae0b5416782bd20fe3b048208fe30a9e4d7c9bd83350c7618e40f6918e80b300ec79f805501020b5c16a82cf057a41fc760904124123f8a02ac05520f6404c0e9907f00763cfc0b3812a80ab00ec80981d30036137c18b832316ba223c18282b4807700ec10a90128077085c6df907d0102082c7c580570076410413482631c86457c7da80f10baa510403a403b85a60b4483f84b71d8100de00d803b202600dc10882171e7e) (ReplayFast.packedGroup 6 0x6c0428f7b0376001c2e3925f1f360ac4006948d05921bcc7e587af224a1674808857b0826108c43b403581861a8a015c2170001001608880018002367400284251b450016002802b000212d46ce402b805600340008d9d1b5236ac2a184551a9600d420f8da1162a003c2e386ec805700042158d9c800336a406980010ff200146b68dab05ba000c065818b184d00060008da10b02034c1da8d4b012600148bf8dab0e7e1ebc1c7800301ce035a000c4231a960e041da80d30846024c02684ab006600ac6c68097000600041fa841b1b4500ae1da80d3000a36ac04982c701ce000a000c3b51a960984421820b076a024c2a280750e7e1ebc6a580d3000a36ac1c785811b4202ac2bf857d0af6147c3318d7f0056013439d86f90e8e00e407582c70f823634350855301c608746cf914103f236943c1800081d71dc425b8daa81cf098c58940d3876a034c073800d01da000c075809304c60b346c683310f2e08dc927837281db0b7c00640eb81ce00340028dab0e5e0b7c00140e7801a35b400282e11b55038e8bf873f0f5e1d043da85450aa6038c0018263243a00341668d8d066208dc92f82a681c715841c786630a3e15ec2fa818f0c3e2d7206bcd6d061a309a069c0051b55024e6c28d9d1a96024c2c1824f22fe238c8c1873b21c61ffa05bc457102d019e0da8066800b074c00240b5803a05c2054c1210c15029e1ac81bc8133074c2d6406780ce02a2046c8d70361012e00d804b063a076203cc6e70349012e007801b00f202348f193270cfa012c04c8865065e095c3f2801f09ce029c01940998132023402581d100360a740d681b5027e05141418285042205d409b805f0ef20cfc0b34099809602340e8829d164205dc04280d28097023414e804b01320a1c141821103fa038c0db87dc8133006c0468229001e01e4993832f09be02d42558098816b095c00780a7272e065a053c00f0169012e26f808d264e003c00d8079014e0bbc0cb804b065e095c1149397016b09341858293140d012e025808d255a029c19880b9053a0a8c10b820b0485012e04680a705de4ab419b81d102ca2c4c2c4804b04f20a32053c08d06f24ab204cd1e30cfa10341089322811b006c14e8597016a08f411582850132082c0fe80b9014e02343cb82a2811b02d400d823d0132165c14e828503fa029c05c820b0456003c07694210119029e09b8589014e047c0c38188816b006c2cb80e701c602d446587dd017204dc3458b1306f642e205ac00f0036165c0758079003e17bc9fd80b5008e036a05ac01b0b2e0a7407381b5034e034a04cc01b0b2e0a74142821102ea07f405a8099259e127c6994099853a006c2cb8285042207fc041801f008e026205ac01b001e065c115801b03c60834302801f001e04d405a94212835020e02e814080a3003c183801b0aaa085c041934500a2487414e81750fba0a0c142822b0f9607fca1080b7031d020e05c83070106085c2aa88cb0a7614c40e24083842e02e40ba84a500ba34cc3bc8090804f009c2f980d701050aae11285f103990a9e1c1886284a7094c81a8fcf059a0032150c033065a0e1214cc83510410a56053872c8393028495d82d91cd106a622a8b3b0375059e0dd81f302560ed404840e581ca059a016c02d1e5505f6774803a8237139c00f4115a40a007a089c5db0caa063a06dc0a50a9e074c05c821701b6177c1088113218e22dc08a4113814a044401b80b9042e003c088801f184e10e2088c41f00ba05f400d8425022501ae03581ed218e427422940d78392046a01ec1a9022200f2048c099003d014e029809080ab035c02a428f80a60a3a148c053072d0a2e02986b68503035c41e400b81ae002a13ec0d7119d09ee029833c84d7014c157401181ae004212fc0d70d5d095e0299206826b014c09a41e380a6078a126c0530541069602981a48107014c04140ed81ae03b2023c053008d091e029890a847b014c3f9423381ae0e2a0c3c0d7030d054e02981528463035c445422f81ae24a2115c053121908a60298368844b014c3c9422380a6189a110c0d705e1087606b85fe823b035c08e40e981ae03a2013c053004d07be06b866683db035c31e41df80a61d920ebc053133507560298b1a839b014c7df41c781ae161a0e1c053132506de06b8538835f035c295419f81ae14320ccc053128500a606b8028831f035c27c418d80a625320bfc053123105e60298954829b014c4a2414980a6253a09dc053134904e60298946825b014c4bd412780a6254a08dc0531245042602989a88203014c4d540d180a62542066c053134d02ee0298976812f098c08d4091848e17c41b4405b80b6431c10b84df012205440b1801b0422171404b911f0199025e029801b02c60844031815d255a054410b82e30cce12fc3b3826b08b5024610b808f84320a2202dd0c70ac24fec10b84df05c6153c0e2821100b614dc2ee855c80b72f3c92f854f00a60b8c27c875504da0d2a001c00300b635bc212823b1b59016e10a808f017236ec02d80f305b2366a02dc05b011e045c6d7801b16ba02e46dd82151b36082c6c08053095e025c6d68d4d012207e437f87430869024617382e921a2363a047c05b003636dc8e7808f1b7604ec00f84b90641023e02991cf1b6e016c10a8d9b0c4a0b046c781211626013400d85531762)))) (q (q (ReplayFast.packedGroup 6 0x24c0a680e708d2072c057805313820dac90887d523aa1e7c098819d0db203ec27a80710ea1029e04980b7017e014c5e780a701a60c8c27a8231018202c43088c79029608243a89177026e16941a140b1816e02fc0298bcf012629b419180d3014e13d411880c1054a2704073814d08d248443cd91550f3a1c743bf81cb10d60dac09991411a662a2c09e860905e6030c09e8e3f23e60d4405880b303ed030e2708a8681834c4c1a081a3035d02fe0498a95179e025e05b80f5012d02de0888093151e02dc080409781b22aea049c093012e0632049c0930182007c231829b02f202fc0bf40c181260a6c0a440978536024e04b80d10186030400f8465017e024a069c10101a62a5404b829b02f1034e08a80d301a2030407e86de81a7040408a80d305362b344e040d3822a034c0bf4101a64e046c06cc0d90201046e08a91e30cfa2af40618abb138e185c2f88301054a43e495291010e4e2aac3e388911539045608a8a8301b229fa08ad327031d04060298ac281ff074c10a81aa81b303d406c8053152a0a6c04b40f58236014c07a80b7150a036418e92ad068e025c60e87990e4603fc53b8301054a060c55b40ff8e02007a07ac053001e285a06cc17900a7014c06c800f0de10366029812701b205342f8830f2666063206cc0d102fe02dc0cc80d382721b7a053c00f1415014e0e5869d00a6272c0608469014e270c27392a10be203fc337879b0f7e1a743858664814f2394060405383961a74080805302ee03642f88c4906de034c36f80f5014d014e08081cb08d245bc566879b0f7e045402985f1027504561b5869d0cca19bc0078115142a04ee05b8a82822b03fc00f410180360334080830f0229033607380cd151904e623181388223003c50840f9917612ac144408d811a232c131820b264e09fc63c801f020e043c0d2846508c6061a046c8cb011a154c0cb408d828205d4040817b01f20a7c9ae808c81f305ec0ba80810436059c1ba808d01de492401a82f5040200ea046c0db011a0fdc00f40818096129c25a811101f2044425a84a70ea20202041c299006502060c9814106b6020c09d84a7096a04440a7815b056610ac13980810031053e1ad813b094e12d4088814f02b71fd400f414f827610ac42d4083863a04ec0418111043504ee25384b50222473a072c55f01c9020e2b18082805b00b416782d31e8e0fe46be402d80060fe401682d7209104a6199825d24d9048e2248a7c82330af46c8410d847e485ca5d85a3032503fe27381c081b7235415f88d881af00bc07f825a8147028c14a40b5827602d423280d680eb01d4793816f207503362348780817f0d7408c878105b202fa05bc36f18910126024827080d30dbc00d406589fe2f3c1a94025804a044401b4025876a036c012801f0082018c25f815102ca431c0f78d33110e0712020c0b90871009606d80251ebe05947b0812b076a3d94020816302ba0544790868900ca10e4031803b288d01967b28f210c4a15241dc87410f1613ac11c81291e950096091815d02a21a241404015803e082c1088563038a056c0c98141041e00540fd804b0032445492583010036053a00cc01904dd00561058141002a0acc42d804a802b083c10581410ac607141ce8211004a007c0ad81930546092c09b8015040a15b400e806900ca0434150804b02c216241378337016d005600f8563038a082c108815b028207ec10780150002033446a82a307f212ac15040cd856a434400b4015841608442b181c50282083c262800f03f607f40668801049a483c00a82b3036e0a8a066c0f104aa434403b40ab819a119423380aa82e302e432382a281ab083c0b840cd81aa118c06641a580020fec019413b88ce118c09d401b80360aaa0cbc01b035105ee00d817a80a7006c029418f80360a3a0c5c01b0521062600d827a830f006c135417780360c0a03cc01b00f1011e00d804682e3006c122416780362b520a9c01b02a5051600d81be8283006c5ae413f8036089204cc01b013104d600d87a6825b006c417411f8036165a087c01b03bd042600d81d6820f006c0ea4105803652ba080c01b039903fe00d81c281df006c0dd40eb80361aca073c01b1521038e00d812c81b3006c55f40d78036042206ac01b0201034600d80d081a7006c54040c380362ae2060c01b139102d600d8b648157006c5b3409780362b02049c01b1569022e18882b2802311740084049805209b2017c01b03e500a6132804904d2030c0178097003607ac04580b5052213fc01481ff0125025e017826900363124111402f842a10ac13487f9042e082c001802f208e3e1c04b845f255500be134824104ca10ac0558215042e000c105802f006e3eb47c2854500ae09dc07f80cf209a417427a8116805f1fe40798217000600bc105841d012e0e4c0608fa71f0240fc077903c818303042a287cf26220364082873b07da0a4c871904b021e3ea204bc097022d02ae10a821703d61fe404b801b0fba06a204bc4f501a9024e0c391e7242a063a045c2ad040e0e6a03ec2c3011501d605082971ee101360838002801715840c9800a8073000c1fd83f7208900ae10290bd23d5001e139804a800b0004002802b000e3c6c03e90190096090400d81f3085e10a471385330dde4394983841b2021001e78d807d2032012c12080370422) (ReplayFast.packedGroup 6 0x1e2ba857101024c9c003821b016e0374243806d285a164412c84f31a664ae40158915066a0cc404d94c5038e1652003c007006b13d4044808502ba0544010c093045d001e27a80890aea4c9c01080fb046200d4140819f01fa142434d81c703da03bc01780070fa503f60408305054503ee993837480ab15d42b8821b016e037424382591112015205bc081012e12ac05c8357016d01a6000839500bd014e13a810c804b09d40344007800e0092020c007008100ae13a802a80a30144029401b84ea006a02ac27500a9016602c805281ef09d40c740f58ace014a023c04700a503ce13a82a881d31e8c02940e784ea1932070c34d00a5036613a815281ab001c18940d38b56014a068c275027d03361aa80528187066c02940c1800e10e205fc27510ed02de003942a816b09d409a40b3a50a014a058ce1300a502be3bc80528157497c02940a784ea043a043c275010d029613a8108813b09d4083409b800e51a204bc00728690256003836c8117001c1f4407f8a42014a03ec27f00a501ee0038ef280c3001c78e405f800e3c6a027c27900a501360038f20808b001c7b7403f800e35f201ec0071e0900c60038f0c8033001c7b8401784ea08fa009c5bd00a500460038f52801f001c7a3400d803e02d42f880aa80130c9402683f90355001e0f2800f002602040038045007600645ac80090586241a004c0111fae0b3c7e5400783ca001c00980810436003c01f800d0012032c6138009010200440038031002e046400040318022406415e8fe6802f020405c801700620af47cd858302da10a40954031801e00c42a381e70dea1b2404080110cb6031c7f0400981020044003803d057a00240278d490e6e365a027c00f010202e45ac800f186a1bd43a1854d002238847fc8613042609447f7884719b63fca004c0071a9e00446c88fe71c3e18c400486f4807b153c05c80810022001c0f2804f02aa060415c815680131b4c36480091c3d005e00887ec801b004c040803f0172003c01e801716b20034008868f1f9500fe007801100bd004e008800703ca018404081d3041e004c192804d07fa038435582e5007e12ac02b86f501fe1b241fc807a80c3003c008808100c212ac0e9807f00fa022c5ac821e80ff00440038c270dc501f60078c2700fa018406580810852108c3a4812a80fb074c03f81e50022001c03e892681170044457407f8102074c008800703ca01f437187370ce901f604081d3001e079407080071a9e079c37a86d30d9201f45ac807f001303c4004407f802222c203ec061010212ac0e9800f0022309ca6440618102003c00881e503a6309c35c4045800e000c1678000807b0034008800700020b546ad4019802200cc16782bd1fb5003615e82c90019005e00887f103c200ca009c01105ba01f2008c0810022074c00880190026083c00b8121007a04dc2c5403d8092089c18b926c802f0794070800f000e00f409780a703ce000c07986f50e8629bc022880a802307940098019000e086c0fe81fb00224314a728095002d00461448841024205f409b829d0021006600c806127ae0c8c0a04061801e0064009800703ca01140e9812f014e202c5ac8002808b003c05c8c27014d006600992ad03ca004c003803b0436158c00c85df10ba0bdc0a5804502fa047a00cc013001e309c00c403b89be02e407c401991e6240c82440138076004c00c80611512048409b83a103b500ee025801303ca001c10d81fd00320184936836f006a00ea009c08b0032004c030926d0662434429485e701aa0e6418f81588027022c00c80611512003c09081e500fe076c074809b048e0a2c009408b803201848688531001e048400381e5043615b4102801300fe012a009c013084610a4613823501de04aa030c3170032079400382f7029612ac328804b003206dc0f28034803300640e980450172006201bc6470282022a00cc0190852003c613800f03ca01840708097006e03dc107865d0139018611d8060803308ec00c40a18c8e050405080438c8e0504107818906620df4159401983ca010c00c831d041e06243d084ba8033079402180e1012e0b9437786f90c8e083c0c98141013a015c00c80a186220acc1b7804a80330624198837305660b9c00c827503e902767c882e11cf9025e003809c80c30794050816f257501160038174808707940508075001a0b840b487371c69001e021800700c2074c11d8045015d0186003804303ca0ff40b190b8800f001c25b800703a6010c04a800f0149001e0308007097e023e042803a800f010c0f2800680c3010c0f2808e8087020410c81e5008605440ae804b012612ac0d7405f83ca309c06d40438086003c05282bd05aa08ec748404383ca025c0a8815d0086024c02540438242010c0ae84ab036e017c0308128812f025c2ef80b10096099c00780b90422153c11d8173014a064416a80531d0a09dc73e40b1812e07940f893271229025e00780710142025a057c071000a0b3c15e8fd6814f079417c40a580e2025e6138004812b0b3c04a4093897e0dc2029c0b701b2024c04b8a95016e024c04b814d01ce11a44e092110f321e3c029813109ea1d4454680cd05d617b423e82490149014e049809700a602dc0a680e708d22704353834702162a3204bd327012d014e05b80bf00a62f3c05b80bf014e)) (q (ReplayFast.packedGroup 5 0x4740638601009d001e00081170006002c00f800d02c612ac040809b000210a418e80f5003601ec00c800f008a001c01f400d800612ac09b821b02a2018c0ae80208007000c005c00103e1000e0018215000607ac10b80010102082c08b801f001601bc00681b305a603b2006c001022e020400f821700de04940a0826300fe0094072800d04a5002e000800303d6085c3ee802f08360512001c0010102000c00981050016010400f401380060204009801d003e096c04183f5002d007600180810432026c00f40138006020400080130432083c00f808b0ac2049400e81a1001a025200ec01f01020074011800101161584092826701a6035404a8025006e006a011c0a104e5007635c860f2671004e001808104b6007c009807707ee005e0e4805e8027000c12d80750b8e0a2400081930282020412082110026099c00680c9001e241401e40138546228c137885b0046005c055889c800f015c067400388520004001800703a605ea003c001000609bc139819302820204003820f0026007c081809711461e84011801d00ce02fc05940138006001c18e8003000e083c00f800104de09cc0c98081008622542b08143024605ac34983d501ce004a003c001002a086a001c00103e2000c10c800103260504151826f10b6228c159814701e603a45f3400580660fac0304003843202e4151826f10b6028c0298059008d000600f83230006001402e84ab0066001c10b8029000218341fc887b1c4e4064017843f085e07748084007800a017400184ab006a01a2002d327000613d4019875102e601c410b80050aea0fac1fa8061009a4fec02d889f16de0dd417e806a80074c9c00180b1000e085c0f581e900ba082c05580e101de009c255926d119600bc03e805104c6430a013c0ab042e05d43ee84f3017201f401780af00e6135a003c003000e04dc2558027043602dc06980dd013e0332013c081004d001e2ba8081000602c40038751004f016410880c1002702ac01740078076190c0b880b90bce035c009815e8007001c10b802903d607a402e8571041600ac13884f50ea206e410b84f5100a04c4465917718f24c9c30f802700aa490c11681850682531412f8d33078e02740c580a701b20344052800300720c240ca84e10c1204f4078919501c501560328039013a036406886df01ed00ae003820b18f215c40f58029042e4c9c13184f50ea245dc01590c504420dd2015c4f5042e02349938217100a04c48bb826318f2073c8a080a91a661a5c04e80a5014e036406884e1061202f470780ba800f15c42ba800700763ba40248055042200d409680c50512177c47481130131) (q (ReplayFast.packedGroup 3 0x400381eb024a08540a080050092000c09b80e504664342003c005000612ac000801f010205040f8800700164f5c004400b81f200b403440079dd2000c0b1808f21710016003820b0009001e0038003095604dc0008005042e07ac131800b0186007c0408141042a0494048860d0abe49a40068b23004a0b049ae80ac801b00040438217095604dc05a807904f900160038003095604dc040800b003e025c0b18151010a0574049868b0542036c1f5800500220b0401840078002045c003801f000612ac000800d01020054107809b019650bc063880d01be1944075400d80da12ac09b816302a20574049868b03de) (ReplayFast.packedGroup 1 0x96000c2558001000a001c10b8081022e08540f88009003e183410183868013)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32503 : (runProg 6 (evenMask 217) (s32503,get4 s32503 0) p32503).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1.H4 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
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
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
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
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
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
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2520 := (m.upC 48 0 [52, 16] (by decide))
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
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2983 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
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
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3192 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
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
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3910 := (m.poolC true [21] [16, 32] 0 1 (by decide))
  have Z3930 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z3958 := (m.poolC true [47] [16, 32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5947 := (m.poolC false [53] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5967 := (m.poolC false [3, 18] [46] 0 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5985 := (m.poolC false [3, 29] [30] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6039 := (m.poolC false [5, 18] [46] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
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
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6263 := (m.poolC false [18, 36] [46] 0 0 (by decide))
  have Z6271 := (m.poolC false [18, 40] [46] 0 0 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6275 := (m.poolC false [18, 43] [46] 0 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6289 := (m.poolC false [18, 57] [30] 0 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6497 := (m.poolC false [29, 34] [30] 0 0 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6541 := (m.poolC false [33, 39] [30] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6549 := (m.poolC false [33, 43] [30] 0 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6582 := (m.poolC false [34, 43] [30] 1 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6669 := (m.poolC false [40, 57] [30] 0 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [20, 27, 40] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [24, 27, 40] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [24, 36, 43] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [27, 36, 40] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 40] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  intro h24 h26 h76 h84 h88 h90 h100 h102 h106 h110 h116 h118
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u38 := (R u102 Z1924 102)
  have u42 := (R u106 Z2136 106)
  have u46 := (R u110 Z2348 110)
  have u109 := (R u110 (R u106 (R u102 Z2379 102) 106) 110)
  have u112 := (R u110 (R u106 (R u102 Z2385 102) 106) 110)
  have u126 := (R u110 (R u106 (R u102 Z2391 102) 106) 110)
  have u78 := (R u110 (R u106 (R u102 Z2392 102) 106) 110)
  have u49 := Z2507
  have u113 := Z2508
  have u52 := (R u116 Z2647 116)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s32503 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4000,Z7634,(R u1 Z3 1)⟩,⟨(R u84 Z951 84),(R Z5190 u78 78),(R u84 Z951 84),(R u84 Z951 84)⟩,⟨Z1871,Z6140,Z1871,Z1871⟩,⟨(R u63 Z3023 63),Z6910,(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u76 Z172 76),Z4360,Z7754,(R u76 Z172 76)⟩,⟨(R Z1177 u88 88),Z5451,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R Z2105 u42 42),Z6302,(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R u127 Z3251 127),Z7067,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z392,(R Z4700 u109 109),Z392,Z392⟩,⟨Z1390,(R Z5707 u126 126),Z1390,Z1390⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6566,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3506,Z7197,Z3506,Z3506⟩⟩,⟨⟨(R u15 Z622 15),(R Z4860 u100 100),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5968,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2706 49),Z6768,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3721,Z7343,Z3721,Z3721⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4044,Z7655,(R u65 Z27 65)⟩,⟨Z1045,Z5349,Z1045,Z1045⟩,⟨(R u102 Z1957 102),Z6174,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨Z3075,Z6966,Z3075,Z3075⟩⟩,⟨⟨(R u65 Z227 65),Z4464,Z7807,(R u65 Z227 65)⟩,⟨(R u24 (R Z1205 u20 20) 24),(R Z5471 u100 100),(R u24 (R Z1205 u20 20) 24),(R u24 (R Z1205 u20 20) 24)⟩,⟨(R u106 Z2170 106),Z6416,(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨(R u63 Z3269 63),Z7109,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4762 u78 78),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u76 Z1439 76),(R (R Z5743 u109 109) u112 112),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R u49 Z2520 49),Z6631,(R u49 Z2520 49),(R u49 Z2520 49)⟩,⟨Z3579,Z7231,Z3579,Z3579⟩⟩,⟨⟨(R u15 Z741 15),(R (R Z4894 u109 109) u112 112),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R Z1657 u88 88),Z6012,(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R Z2778 u38 38),Z6821,(R Z2778 u38 38),(R Z2778 u38 38)⟩,⟨Z3762,Z7428,Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4256,Z7690,(R u65 Z62 65)⟩,⟨Z1076,(R (R Z5378 u100 100) u112 112),Z1076,Z1076⟩,⟨Z2007,Z6207,Z2007,Z2007⟩,⟨(R u116 Z3112 116),(R Z6990 u118 118),(R u116 Z3112 116),(R u116 Z3112 116)⟩⟩,⟨⟨(R u102 Z277 102),(R Z4536 u109 109),(R u102 Z277 102),(R u102 Z277 102)⟩,⟨(R u26 Z1292 26),(R Z5507 u126 126),(R u26 Z1292 26),(R u26 Z1292 26)⟩,⟨Z2192,Z6468,Z2192,Z2192⟩,⟨Z3326,Z7130,Z3326,Z3326⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z4800,(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨Z1496,(R (R (R Z5779 u100 100) u109 109) u112 112),Z1496,Z1496⟩,⟨Z2541,(R Z6711 u118 118),Z2541,Z2541⟩,⟨Z3637,Z7251,Z3637,Z3637⟩⟩,⟨⟨Z758,(R Z5091 u78 78),Z758,Z758⟩,⟨(R (R Z1737 u38 38) u42 42),Z6058,(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,⟨Z2859,Z6843,Z2859,Z2859⟩,⟨Z3848,(R Z7472 u118 118),Z3848,Z3848⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4312 u126 126),Z7717,(R u65 Z117 65)⟩,⟨Z1096,(R Z5413 u112 112),Z1096,Z1096⟩,⟨Z2040,Z6250,Z2040,Z2040⟩,⟨Z3192,(R Z7036 u118 118),Z3192,Z3192⟩⟩,⟨⟨(R u79 Z335 79),(R (R Z4588 u100 100) u126 126),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R u26 Z1308 26),(R Z5628 u112 112),(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨Z2247,Z6532,Z2247,Z2247⟩,⟨Z3456,Z7166,Z3456,Z3456⟩⟩,⟨⟨(R u76 Z604 76),Z4836,(R u76 Z604 76),(R u76 Z604 76)⟩,⟨Z1514,(R (R Z5864 u109 109) u112 112),Z1514,Z1514⟩,⟨(R u116 (R u113 Z2623 113) 116),Z6738,(R u116 (R u113 Z2623 113) 116),(R u116 (R u113 Z2623 113) 116)⟩,⟨Z3680,Z7273,Z3680,Z3680⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z5140 u78 78),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R Z1813 u100 100),Z6106,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u113 Z2952 113),Z6889,(R u113 Z2952 113),(R u113 Z2952 113)⟩,⟨Z3881,Z7588,Z3881,Z3881⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z4008,Z7638,(R u1 Z8 1)⟩,⟨(R u84 Z999 84),Z5315,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R Z1893 u38 38),Z6148,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u63 Z3037 63),Z6916,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u84 (R u76 Z181 76) 84),(R Z4368 u126 126),(R Z7768 u118 118),(R u84 (R u76 Z181 76) 84)⟩,⟨(R u24 Z1184 24),Z5456,(R u24 Z1184 24),(R u24 Z1184 24)⟩,⟨(R u106 Z2112 106),Z6318,(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨(R u127 Z3255 127),Z7076,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R Z402 u88 88),(R Z4712 u112 112),(R Z402 u88 88),(R Z402 u88 88)⟩,⟨(R u26 Z1395 26),(R (R Z5713 u100 100) u112 112),(R u26 Z1395 26),(R u26 Z1395 26)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6582,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3524,Z7216,Z3524,Z3524⟩⟩,⟨⟨(R (R Z669 u78 78) u109 109),(R Z4865 u100 100),(R (R Z669 u78 78) u109 109),(R (R Z669 u78 78) u109 109)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5984,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2719 49),Z6786,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3727,Z7352,Z3727,Z3727⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4130 u78 78),Z7661,(R u65 Z34 65)⟩,⟨Z1052,(R Z5353 u100 100),Z1052,Z1052⟩,⟨(R u110 (R u102 Z1965 102) 110),Z6188,(R u110 (R u102 Z1965 102) 110),(R u110 (R u102 Z1965 102) 110)⟩,⟨(R Z3093 u52 52),Z6973,(R Z3093 u52 52),(R Z3093 u52 52)⟩⟩,⟨⟨(R u65 Z238 65),Z4484,Z7826,(R u65 Z238 65)⟩,⟨Z1273,(R Z5487 u126 126),Z1273,Z1273⟩,⟨(R u110 (R u106 Z2174 106) 110),Z6432,(R u110 (R u106 Z2174 106) 110),(R u110 (R u106 Z2174 106) 110)⟩,⟨(R u63 Z3273 63),Z7113,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z4767 u78 78) u126 126),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1468,Z5750,Z1468,Z1468⟩,⟨(R u113 Z2527 113),Z6652,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3595,Z7237,Z3595,Z3595⟩⟩,⟨⟨(R u79 Z745 79),Z4901,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6027,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u63 Z2815 63),(R Z6827 u118 118),(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3773,Z7435,Z3773,Z3773⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4274 u100 100),Z7696,(R u65 Z67 65)⟩,⟨(R u24 Z1080 24),Z5391,(R u24 Z1080 24),(R u24 Z1080 24)⟩,⟨Z2016,Z6214,Z2016,Z2016⟩,⟨Z3120,Z7000,Z3120,Z3120⟩⟩,⟨⟨(R u102 Z292 102),Z4544,(R u102 Z292 102),(R u102 Z292 102)⟩,⟨(R u26 Z1296 26),(R Z5598 u100 100),(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨Z2212,(R Z6486 u118 118),Z2212,Z2212⟩,⟨Z3357,Z7136,Z3357,Z3357⟩⟩,⟨⟨(R u79 Z551 79),Z4805,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u26 Z1501 26),(R (R (R Z5785 u100 100) u112 112) u126 126),(R u26 Z1501 26),(R u26 Z1501 26)⟩,⟨(R u49 Z2549 49),Z6718,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3644,Z7257,Z3644,Z3644⟩⟩,⟨⟨(R u15 Z766 15),(R Z5099 u78 78),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1770,Z6071,Z1770,Z1770⟩,⟨(R Z2880 u52 52),Z6851,(R Z2880 u52 52),(R Z2880 u52 52)⟩,⟨Z3861,Z7567,Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4326,(R Z7732 u118 118),(R u65 Z128 65)⟩,⟨Z1119,(R Z5417 u126 126),Z1119,Z1119⟩,⟨Z2050,Z6260,Z2050,Z2050⟩,⟨(R u63 Z3233 63),Z7043,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u79 Z344 79),Z4638,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1343,(R Z5647 u112 112),Z1343,Z1343⟩,⟨(R (R Z2264 u12 12) u42 42),Z6539,(R (R Z2264 u12 12) u42 42),(R (R Z2264 u12 12) u42 42)⟩,⟨Z3463,Z7179,Z3463,Z3463⟩⟩,⟨⟨(R u76 Z609 76),Z4843,(R u76 Z609 76),(R u76 Z609 76)⟩,⟨(R u26 Z1518 26),(R Z5872 u126 126),(R u26 Z1518 26),(R u26 Z1518 26)⟩,⟨(R u113 Z2634 113),Z6749,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3689,(R Z7281 u118 118),Z3689,Z3689⟩⟩,⟨⟨(R u84 Z902 84),(R (R Z5147 u78 78) u126 126),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1819,Z6118,Z1819,Z1819⟩,⟨(R u113 Z2958 113),Z6894,(R u113 Z2958 113),(R u113 Z2958 113)⟩,⟨Z3885,Z7596,Z3885,Z3885⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4020,Z7644,(R u1 Z18 1)⟩,⟨(R u116 (R u84 Z1006 84) 116),(R Z5323 u112 112),(R u116 (R u84 Z1006 84) 116),(R u116 (R u84 Z1006 84) 116)⟩,⟨(R u102 Z1900 102),(R Z6162 u118 118),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u127 Z3051 127),(R Z6930 u118 118),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u1 Z199 1),(R Z4432 u100 100),Z7777,(R u1 Z199 1)⟩,⟨(R u24 Z1191 24),Z5461,(R u24 Z1191 24),(R u24 Z1191 24)⟩,⟨(R Z2135 u109 109),Z6348,(R Z2135 u109 109),(R Z2135 u109 109)⟩,⟨(R u127 Z3260 127),Z7097,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u1 Z414 1),Z4724,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u84 Z1425 84),Z5726,(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R Z2478 u46 46),Z6598,(R Z2478 u46 46),(R Z2478 u46 46)⟩,⟨Z3550,Z7221,Z3550,Z3550⟩⟩,⟨⟨(R Z694 u46 46),(R Z4879 u112 112),(R Z694 u46 46),(R Z694 u46 46)⟩,⟨(R u24 Z1620 24),Z5992,(R u24 Z1620 24),(R u24 Z1620 24)⟩,⟨(R u113 Z2744 113),Z6808,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3735,Z7361,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4152 u78 78) u100 100),Z7668,(R u1 Z38 1)⟩,⟨Z1059,Z5367,Z1059,Z1059⟩,⟨Z1978,Z6195,Z1978,Z1978⟩,⟨(R Z3097 u52 52),Z6977,(R Z3097 u52 52),(R Z3097 u52 52)⟩⟩,⟨⟨Z249,Z4508,Z249,Z249⟩,⟨(R Z1282 u90 90),(R Z5498 u126 126),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u106 Z2178 106),Z6450,(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨(R u127 Z3299 127),Z7119,(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨Z459,Z4788,Z459,Z459⟩,⟨Z1478,(R (R Z5763 u100 100) u109 109),Z1478,Z1478⟩,⟨(R u113 Z2531 113),Z6669,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3615,Z7241,Z3615,Z3615⟩⟩,⟨⟨(R u79 Z749 79),(R Z5075 u78 78),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6034,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u127 Z2840 127),Z6831,(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3816,Z7443,Z3816,Z3816⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4296 u109 109),Z7700,(R u65 Z71 65)⟩,⟨(R u24 Z1087 24),(R Z5396 u126 126),(R u24 Z1087 24),(R u24 Z1087 24)⟩,⟨Z2028,(R Z6227 u118 118),Z2028,Z2028⟩,⟨(R u63 Z3140 63),(R Z7007 u118 118),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u15 Z309 15),(R Z4552 u126 126),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u26 Z1300 26),Z5605,(R u26 Z1300 26),(R u26 Z1300 26)⟩,⟨Z2224,Z6492,Z2224,Z2224⟩,⟨Z3375,Z7144,Z3375,Z3375⟩⟩,⟨⟨(R u76 Z593 76),Z4810,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u26 Z1505 26),(R Z5824 u112 112),(R u26 Z1505 26),(R u26 Z1505 26)⟩,⟨(R u116 (R u113 Z2570 113) 116),Z6724,(R u116 (R u113 Z2570 113) 116),(R u116 (R u113 Z2570 113) 116)⟩,⟨Z3651,(R Z7263 u118 118),Z3651,Z3651⟩⟩,⟨⟨(R u79 (R u76 Z790 76) 79),(R (R Z5117 u78 78) u100 100),(R u79 (R u76 Z790 76) 79),(R u79 (R u76 Z790 76) 79)⟩,⟨Z1786,Z6083,Z1786,Z1786⟩,⟨Z2912,Z6864,Z2912,Z2912⟩,⟨Z3868,Z7572,Z3868,Z3868⟩⟩⟩,⟨⟨⟨Z141,(R Z4332 u100 100),Z7740,Z141⟩,⟨(R (R Z1126 u88 88) u118 118),(R Z5439 u112 112),(R (R Z1126 u88 88) u118 118),(R (R Z1126 u88 88) u118 118)⟩,⟨(R Z2054 u38 38),Z6275,(R Z2054 u38 38),(R Z2054 u38 38)⟩,⟨(R u63 Z3239 63),Z7047,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u24 Z365 24),(R Z4676 u109 109),(R u24 Z365 24),(R u24 Z365 24)⟩,⟨Z1366,Z5660,Z1366,Z1366⟩,⟨(R u106 (R u76 Z2272 76) 106),Z6546,(R u106 (R u76 Z2272 76) 106),(R u106 (R u76 Z2272 76) 106)⟩,⟨Z3489,(R Z7186 u118 118),Z3489,Z3489⟩⟩,⟨⟨(R u76 Z613 76),(R Z4849 u100 100),(R u76 Z613 76),(R u76 Z613 76)⟩,⟨(R (R Z1547 u78 78) u90 90),Z5955,(R (R Z1547 u78 78) u90 90),(R (R Z1547 u78 78) u90 90)⟩,⟨(R u116 (R u84 Z2682 84) 116),Z6754,(R u116 (R u84 Z2682 84) 116),(R u116 (R u84 Z2682 84) 116)⟩,⟨Z3696,(R Z7292 u118 118),Z3696,Z3696⟩⟩,⟨⟨Z935,(R (R (R Z5156 u78 78) u100 100) u126 126),Z935,Z935⟩,⟨Z1825,Z6126,Z1825,Z1825⟩,⟨(R u26 Z2978 26),Z6900,(R u26 Z2978 26),(R u26 Z2978 26)⟩,⟨(R Z3958 u112 112),Z7611,(R Z3958 u112 112),(R Z3958 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4036 u112 112),(R Z7650 u118 118),(R u65 Z23 65)⟩,⟨(R u116 (R u84 Z1016 84) 116),Z5341,(R u116 (R u84 Z1016 84) 116),(R u116 (R u84 Z1016 84) 116)⟩,⟨(R u102 Z1951 102),Z6167,(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨(R u127 Z3062 127),Z6941,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u1 Z213 1),(R Z4456 u112 112),(R Z7789 u118 118),(R u1 Z213 1)⟩,⟨(R u24 Z1198 24),(R Z5467 u100 100),(R u24 Z1198 24),(R u24 Z1198 24)⟩,⟨(R u106 Z2166 106),Z6408,(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨(R u63 Z3265 63),Z7102,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u1 Z426 1),(R Z4753 u78 78),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u84 Z1429 84),(R Z5739 u112 112),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u49 Z2511 49),Z6607,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3572,Z7227,Z3572,Z3572⟩⟩,⟨⟨(R u15 Z730 15),(R Z4890 u112 112),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1645,Z6003,Z1645,Z1645⟩,⟨Z2768,Z6817,Z2768,Z2768⟩,⟨Z3758,Z7422,Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4180 u78 78),Z7681,(R u1 Z42 1)⟩,⟨Z1071,Z5371,Z1071,Z1071⟩,⟨Z1998,Z6200,Z1998,Z1998⟩,⟨(R u116 Z3106 116),Z6983,(R u116 Z3106 116),(R u116 Z3106 116)⟩⟩,⟨⟨(R Z270 u38 38),Z4522,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1287,(R Z5503 u112 112),Z1287,Z1287⟩,⟨(R u106 Z2182 106),Z6456,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨Z3319,(R Z7126 u118 118),Z3319,Z3319⟩⟩,⟨⟨Z512,(R Z4795 u112 112),Z512,Z512⟩,⟨Z1482,(R (R Z5767 u100 100) u126 126),Z1482,Z1482⟩,⟨(R u113 Z2535 113),(R Z6683 u118 118),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3620,Z7247,Z3620,Z3620⟩⟩,⟨⟨(R u79 Z753 79),(R Z5085 u78 78),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R (R Z1733 u38 38) u42 42),Z6050,(R (R Z1733 u38 38) u42 42),(R (R Z1733 u38 38) u42 42)⟩,⟨(R u127 Z2849 127),(R Z6837 u118 118),(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3828,Z7454,Z3828,Z3828⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4304,Z7707,(R u1 Z92 1)⟩,⟨(R u24 Z1091 24),(R Z5407 u126 126),(R u24 Z1091 24),(R u24 Z1091 24)⟩,⟨Z2036,Z6242,Z2036,Z2036⟩,⟨Z3182,(R Z7020 u118 118),Z3182,Z3182⟩⟩,⟨⟨(R u15 Z320 15),(R (R Z4576 u100 100) u112 112),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u26 Z1304 26),(R (R Z5613 u100 100) u112 112),(R u26 Z1304 26),(R u26 Z1304 26)⟩,⟨Z2238,Z6503,Z2238,Z2238⟩,⟨Z3395,Z7153,Z3395,Z3395⟩⟩,⟨⟨(R u76 Z600 76),(R Z4828 u100 100),(R u76 Z600 76),(R u76 Z600 76)⟩,⟨Z1510,(R (R Z5853 u109 109) u112 112),Z1510,Z1510⟩,⟨Z2594,Z6731,Z2594,Z2594⟩,⟨Z3663,Z7267,Z3663,Z3663⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R (R Z5134 u78 78) u112 112),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1791,Z6100,Z1791,Z1791⟩,⟨(R u113 Z2940 113),(R Z6876 u118 118),(R u113 Z2940 113),(R u113 Z2940 113)⟩,⟨Z3876,Z7581,Z3876,Z3876⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4350 u109 109),Z7747,(R Z164 u20 20)⟩,⟨Z1167,Z5443,Z1167,Z1167⟩,⟨(R u102 Z2072 102),Z6290,(R u102 Z2072 102),(R u102 Z2072 102)⟩,⟨(R u63 Z3247 63),Z7056,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u24 Z373 24),Z4688,(R u24 Z373 24),(R u24 Z373 24)⟩,⟨Z1381,(R Z5669 u100 100),Z1381,Z1381⟩,⟨Z2315,Z6551,Z2315,Z2315⟩,⟨Z3498,Z7192,Z3498,Z3498⟩⟩,⟨⟨(R u76 Z617 76),(R Z4855 u112 112),(R u76 Z617 76),(R u76 Z617 76)⟩,⟨(R (R (R Z1551 u78 78) u90 90) u126 126),Z5963,(R (R (R Z1551 u78 78) u90 90) u126 126),(R (R (R Z1551 u78 78) u90 90) u126 126)⟩,⟨(R u116 (R Z2694 u100 100) 116),Z6759,(R u116 (R Z2694 u100 100) 116),(R u116 (R Z2694 u100 100) 116)⟩,⟨Z3703,Z7332,Z3703,Z3703⟩⟩,⟨⟨(R Z941 u20 20),(R (R Z5182 u78 78) u126 126),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1833,Z6132,Z1833,Z1833⟩,⟨(R u106 Z3005 106),Z6906,(R u106 Z3005 106),(R u106 Z3005 106)⟩,⟨Z3988,(R Z7625 u118 118),Z3988,Z3988⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4002,Z7635,(R u1 Z4 1)⟩,⟨(R u84 Z952 84),(R (R Z5191 u78 78) u126 126),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1885,Z6143,Z1885,Z1885⟩,⟨(R u63 Z3024 63),Z6911,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u84 Z173 84),Z4362,Z7758,(R u84 Z173 84)⟩,⟨(R Z1179 u88 88),Z5452,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R Z2107 u42 42),Z6304,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u127 Z3252 127),Z7071,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z394,(R Z4704 u109 109),Z394,Z394⟩,⟨Z1392,(R Z5709 u100 100),Z1392,Z1392⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6567,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3517,(R Z7200 u118 118),Z3517,Z3517⟩⟩,⟨⟨(R u15 Z634 15),(R Z4862 u100 100),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5980,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2707 49),Z6774,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3722,Z7344,Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4048 u126 126),(R Z7658 u118 118),(R u65 Z28 65)⟩,⟨Z1046,Z5350,Z1046,Z1046⟩,⟨(R u110 (R u102 Z1959 102) 110),Z6182,(R u110 (R u102 Z1959 102) 110),(R u110 (R u102 Z1959 102) 110)⟩,⟨Z3083,Z6970,Z3083,Z3083⟩⟩,⟨⟨(R u65 Z232 65),(R Z4468 u126 126),(R Z7810 u118 118),(R u65 Z232 65)⟩,⟨(R u24 (R Z1208 u20 20) 24),(R (R Z5472 u100 100) u126 126),(R u24 (R Z1208 u20 20) 24),(R u24 (R Z1208 u20 20) 24)⟩,⟨(R u106 Z2171 106),Z6424,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u63 Z3270 63),Z7110,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4764 u78 78) u112 112),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u84 (R u76 Z1440 76) 84),(R Z5747 u112 112),(R u84 (R u76 Z1440 76) 84),(R u84 (R u76 Z1440 76) 84)⟩,⟨(R u49 Z2524 49),Z6635,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3589,Z7232,Z3589,Z3589⟩⟩,⟨⟨(R u79 Z742 79),(R Z4898 u112 112),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1659,(R Z6023 u118 118),Z1659,Z1659⟩,⟨(R Z2779 u38 38),Z6822,(R Z2779 u38 38),(R Z2779 u38 38)⟩,⟨Z3763,Z7429,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4264,Z7691,(R u65 Z63 65)⟩,⟨(R u24 Z1077 24),(R Z5379 u100 100),(R u24 Z1077 24),(R u24 Z1077 24)⟩,⟨Z2009,Z6208,Z2009,Z2009⟩,⟨(R u116 Z3114 116),Z6994,(R u116 Z3114 116),(R u116 Z3114 116)⟩⟩,⟨⟨(R u102 Z283 102),(R Z4538 u112 112),(R u102 Z283 102),(R u102 Z283 102)⟩,⟨(R u26 Z1293 26),(R Z5508 u126 126),(R u26 Z1293 26),(R u26 Z1293 26)⟩,⟨Z2193,Z6472,Z2193,Z2193⟩,⟨Z3328,Z7131,Z3328,Z3328⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),Z4801,(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨Z1497,(R (R Z5780 u100 100) u109 109),Z1497,Z1497⟩,⟨(R u49 Z2546 49),(R Z6712 u118 118),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3639,Z7252,Z3639,Z3639⟩⟩,⟨⟨(R u15 Z760 15),(R (R Z5092 u78 78) u100 100),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u106 (R u102 Z1755 102) 106),Z6062,(R u106 (R u102 Z1755 102) 106),(R u106 (R u102 Z1755 102) 106)⟩,⟨(R u24 Z2863 24),(R Z6846 u118 118),(R u24 Z2863 24),(R u24 Z2863 24)⟩,⟨Z3854,Z7478,Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4318,(R Z7721 u118 118),(R u65 Z118 65)⟩,⟨Z1107,(R (R Z5414 u112 112) u126 126),Z1107,Z1107⟩,⟨Z2047,Z6254,Z2047,Z2047⟩,⟨Z3195,Z7040,Z3195,Z3195⟩⟩,⟨⟨(R u79 Z340 79),Z4628,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u26 Z1311 26),(R Z5639 u112 112),(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨Z2248,Z6534,Z2248,Z2248⟩,⟨Z3458,(R Z7172 u118 118),Z3458,Z3458⟩⟩,⟨⟨(R u76 Z605 76),(R Z4837 u126 126),(R u76 Z605 76),(R u76 Z605 76)⟩,⟨Z1515,(R (R (R Z5865 u109 109) u112 112) u126 126),Z1515,Z1515⟩,⟨(R u116 (R u113 Z2624 113) 116),Z6741,(R u116 (R u113 Z2624 113) 116),(R u116 (R u113 Z2624 113) 116)⟩,⟨Z3683,(R Z7276 u118 118),Z3683,Z3683⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R (R Z5144 u78 78) u112 112),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R Z1814 u100 100),Z6107,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u113 Z2953 113),Z6890,(R u113 Z2953 113),(R u113 Z2953 113)⟩,⟨Z3882,Z7590,Z3882,Z3882⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z4010 u100 100),(R Z7641 u118 118),(R u1 Z9 1)⟩,⟨(R u116 (R u84 Z1000 84) 116),Z5316,(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,⟨(R Z1894 u38 38),Z6150,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u127 Z3045 127),Z6920,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u84 (R u76 Z184 76) 84),Z4424,Z7771,(R u84 (R u76 Z184 76) 84)⟩,⟨(R u24 Z1185 24),Z5458,(R u24 Z1185 24),(R u24 Z1185 24)⟩,⟨(R u106 Z2113 106),Z6330,(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨(R u127 Z3257 127),Z7081,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R Z403 u88 88),(R Z4716 u112 112),(R Z403 u88 88),(R Z403 u88 88)⟩,⟨(R u26 Z1398 26),(R Z5714 u100 100),(R u26 Z1398 26),(R u26 Z1398 26)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6583,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3545,Z7217,Z3545,Z3545⟩⟩,⟨⟨Z679,(R Z4866 u100 100),Z679,Z679⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5985,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2738 113),Z6788,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3729,Z7355,Z3729,Z3729⟩⟩⟩,⟨⟨⟨Z35,(R Z4140 u78 78),Z7662,Z35⟩,⟨Z1053,(R Z5362 u126 126),Z1053,Z1053⟩,⟨(R u110 (R u102 Z1968 102) 110),Z6190,(R u110 (R u102 Z1968 102) 110),(R u110 (R u102 Z1968 102) 110)⟩,⟨Z3094,Z6974,Z3094,Z3094⟩⟩,⟨⟨(R u65 Z239 65),Z4492,(R Z7832 u118 118),(R u65 Z239 65)⟩,⟨Z1274,(R Z5495 u112 112),Z1274,Z1274⟩,⟨(R u110 (R u106 Z2175 106) 110),(R Z6442 u118 118),(R u110 (R u106 Z2175 106) 110),(R u110 (R u106 Z2175 106) 110)⟩,⟨(R u63 Z3274 63),(R Z7116 u118 118),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u65 Z450 65),Z4784,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1469,(R Z5751 u126 126),Z1469,Z1469⟩,⟨(R u113 Z2528 113),Z6654,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3596,Z7238,Z3596,Z3596⟩⟩,⟨⟨(R u79 Z746 79),(R Z4902 u126 126),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6028,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u63 Z2826 63),Z6828,(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3774,Z7436,Z3774,Z3774⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4276 u100 100),Z7697,(R u65 Z68 65)⟩,⟨Z1082,(R Z5393 u112 112),Z1082,Z1082⟩,⟨Z2024,Z6215,Z2024,Z2024⟩,⟨(R u63 Z3125 63),Z7001,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R Z294 u78 78),Z4546,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u26 Z1297 26),Z5600,(R u26 Z1297 26),(R u26 Z1297 26)⟩,⟨Z2214,(R Z6488 u118 118),Z2214,Z2214⟩,⟨Z3359,Z7137,Z3359,Z3359⟩⟩,⟨⟨(R u79 Z555 79),Z4807,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1502,(R Z5786 u100 100),Z1502,Z1502⟩,⟨(R u49 Z2550 49),Z6719,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3645,Z7258,Z3645,Z3645⟩⟩,⟨⟨(R u15 Z767 15),(R Z5100 u78 78),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1771,Z6075,Z1771,Z1771⟩,⟨(R u116 Z2891 116),(R Z6854 u118 118),(R u116 Z2891 116),(R u116 Z2891 116)⟩,⟨Z3863,Z7568,Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4327,Z7734,(R u65 Z129 65)⟩,⟨(R Z1123 u88 88),Z5431,(R Z1123 u88 88),(R Z1123 u88 88)⟩,⟨(R Z2051 u38 38),Z6263,(R Z2051 u38 38),(R Z2051 u38 38)⟩,⟨(R u63 Z3234 63),Z7044,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u79 Z346 79),Z4640,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1362,(R Z5648 u112 112),Z1362,Z1362⟩,⟨(R (R Z2266 u12 12) u42 42),Z6541,(R (R Z2266 u12 12) u42 42),(R (R Z2266 u12 12) u42 42)⟩,⟨Z3465,Z7180,Z3465,Z3465⟩⟩,⟨⟨(R u76 Z610 76),(R Z4845 u112 112),(R u76 Z610 76),(R u76 Z610 76)⟩,⟨(R u26 Z1519 26),Z5886,(R u26 Z1519 26),(R u26 Z1519 26)⟩,⟨(R u113 Z2635 113),Z6751,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3690,Z7282,Z3690,Z3690⟩⟩,⟨⟨(R u84 Z903 84),(R (R Z5151 u78 78) u100 100),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1820,Z6120,Z1820,Z1820⟩,⟨Z2961,Z6895,Z2961,Z2961⟩,⟨Z3886,Z7600,Z3886,Z3886⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4028,Z7645,(R u65 Z19 65)⟩,⟨(R u84 Z1010 84),Z5324,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R u102 Z1901 102),(R Z6163 u118 118),(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R u127 Z3056 127),Z6931,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u1 Z200 1),Z4440,(R Z7780 u118 118),(R u1 Z200 1)⟩,⟨(R u24 Z1192 24),Z5462,(R u24 Z1192 24),(R u24 Z1192 24)⟩,⟨(R u110 (R u106 Z2163 106) 110),Z6402,(R u110 (R u106 Z2163 106) 110),(R u110 (R u106 Z2163 106) 110)⟩,⟨(R u127 Z3261 127),Z7098,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4728 u126 126),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u76 Z1426 76),(R Z5728 u112 112),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2479,Z6599,Z2479,Z2479⟩,⟨Z3551,Z7222,Z3551,Z3551⟩⟩,⟨⟨(R Z695 u46 46),Z4880,(R Z695 u46 46),(R Z695 u46 46)⟩,⟨(R u24 Z1623 24),Z5995,(R u24 Z1623 24),(R u24 Z1623 24)⟩,⟨(R u113 Z2745 113),Z6809,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3739,Z7365,Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4160 u78 78),(R Z7671 u118 118),(R u1 Z39 1)⟩,⟨Z1063,(R Z5368 u109 109),Z1063,Z1063⟩,⟨Z1980,Z6196,Z1980,Z1980⟩,⟨(R u116 Z3099 116),(R Z6980 u118 118),(R u116 Z3099 116),(R u116 Z3099 116)⟩⟩,⟨⟨Z258,(R Z4512 u126 126),Z258,Z258⟩,⟨(R Z1283 u90 90),(R (R Z5499 u109 109) u112 112),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨(R u110 (R u106 Z2179 106) 110),Z6452,(R u110 (R u106 Z2179 106) 110),(R u110 (R u106 Z2179 106) 110)⟩,⟨(R (R Z3316 u112 112) u126 126),Z7120,(R (R Z3316 u112 112) u126 126),(R (R Z3316 u112 112) u126 126)⟩⟩,⟨⟨(R u26 Z465 26),(R Z4789 u100 100),(R u26 Z465 26),(R u26 Z465 26)⟩,⟨Z1479,(R (R Z5764 u100 100) u112 112),Z1479,Z1479⟩,⟨(R u113 Z2532 113),Z6671,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3616,Z7242,Z3616,Z3616⟩⟩,⟨⟨(R u79 Z750 79),(R Z5077 u78 78),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6035,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u127 Z2841 127),Z6832,(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3817,Z7445,Z3817,Z3817⟩⟩⟩,⟨⟨⟨Z87,(R Z4298 u112 112),(R Z7703 u118 118),Z87⟩,⟨(R u24 Z1088 24),(R Z5404 u112 112),(R u24 Z1088 24),(R u24 Z1088 24)⟩,⟨Z2029,Z6230,Z2029,Z2029⟩,⟨(R u127 Z3163 127),Z7008,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u15 Z314 15),(R Z4560 u100 100),(R u15 Z314 15),(R u15 Z314 15)⟩,⟨(R u26 Z1301 26),Z5606,(R u26 Z1301 26),(R u26 Z1301 26)⟩,⟨Z2230,Z6494,Z2230,Z2230⟩,⟨Z3378,Z7146,Z3378,Z3378⟩⟩,⟨⟨(R u76 Z594 76),Z4811,(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R u26 Z1506 26),(R (R Z5828 u109 109) u112 112),(R u26 Z1506 26),(R u26 Z1506 26)⟩,⟨(R u116 (R u113 Z2571 113) 116),Z6726,(R u116 (R u113 Z2571 113) 116),(R u116 (R u113 Z2571 113) 116)⟩,⟨Z3654,Z7264,Z3654,Z3654⟩⟩,⟨⟨(R u79 Z792 79),(R Z5124 u78 78),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z1787,(R Z6095 u118 118),Z1787,Z1787⟩,⟨(R u49 Z2920 49),(R Z6867 u118 118),(R u49 Z2920 49),(R u49 Z2920 49)⟩,⟨Z3873,Z7573,Z3873,Z3873⟩⟩⟩,⟨⟨⟨Z154,Z4338,Z7741,Z154⟩,⟨(R (R Z1128 u88 88) u118 118),Z5440,(R (R Z1128 u88 88) u118 118),(R (R Z1128 u88 88) u118 118)⟩,⟨(R u102 Z2059 102),(R Z6286 u118 118),(R u102 Z2059 102),(R u102 Z2059 102)⟩,⟨(R u63 Z3240 63),Z7048,(R u63 Z3240 63),(R u63 Z3240 63)⟩⟩,⟨⟨Z366,(R Z4680 u112 112),Z366,Z366⟩,⟨Z1367,Z5661,Z1367,Z1367⟩,⟨(R u76 Z2278 76),Z6547,(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨Z3491,Z7187,Z3491,Z3491⟩⟩,⟨⟨(R u76 Z614 76),Z4851,(R u76 Z614 76),(R u76 Z614 76)⟩,⟨(R (R Z1548 u90 90) u126 126),Z5959,(R (R Z1548 u90 90) u126 126),(R (R Z1548 u90 90) u126 126)⟩,⟨(R u116 (R u84 Z2686 84) 116),Z6755,(R u116 (R u84 Z2686 84) 116),(R u116 (R u84 Z2686 84) 116)⟩,⟨Z3697,Z7320,Z3697,Z3697⟩⟩,⟨⟨Z936,(R Z5169 u78 78),Z936,Z936⟩,⟨Z1827,Z6128,Z1827,Z1827⟩,⟨(R u26 Z2983 26),Z6902,(R u26 Z2983 26),(R u26 Z2983 26)⟩,⟨(R Z3978 u78 78),Z7613,(R Z3978 u78 78),(R Z3978 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4038,Z7651,(R u65 Z24 65)⟩,⟨(R (R u84 Z1017 84) u88 88),(R Z5342 u100 100),(R (R u84 Z1017 84) u88 88),(R (R u84 Z1017 84) u88 88)⟩,⟨(R u110 (R u102 Z1952 102) 110),Z6168,(R u110 (R u102 Z1952 102) 110),(R u110 (R u102 Z1952 102) 110)⟩,⟨(R u127 Z3063 127),(R Z6944 u118 118),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u65 Z221 65),Z4458,Z7790,(R u65 Z221 65)⟩,⟨(R u24 Z1202 24),(R (R Z5468 u100 100) u109 109),(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨(R u110 (R u106 Z2167 106) 110),Z6410,(R u110 (R u106 Z2167 106) 110),(R u110 (R u106 Z2167 106) 110)⟩,⟨(R u63 Z3266 63),Z7106,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z429,(R Z4757 u78 78),Z429,Z429⟩,⟨(R u76 Z1430 76),Z5740,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R u49 Z2514 49),Z6611,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3574,Z7228,Z3574,Z3574⟩⟩,⟨⟨(R u15 Z731 15),Z4891,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R Z1653 u88 88),Z6007,(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨Z2775,Z6818,Z2775,Z2775⟩,⟨Z3759,Z7424,Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4184 u78 78),(R Z7687 u118 118),(R u1 Z43 1)⟩,⟨Z1072,(R Z5372 u126 126),Z1072,Z1072⟩,⟨Z2001,Z6202,Z2001,Z2001⟩,⟨(R u116 Z3108 116),Z6985,(R u116 Z3108 116),(R u116 Z3108 116)⟩⟩,⟨⟨(R Z271 u38 38),Z4524,(R Z271 u38 38),(R Z271 u38 38)⟩,⟨(R u26 Z1289 26),(R Z5504 u112 112),(R u26 Z1289 26),(R u26 Z1289 26)⟩,⟨(R u106 Z2186 106),Z6459,(R u106 Z2186 106),(R u106 Z2186 106)⟩,⟨Z3320,Z7127,Z3320,Z3320⟩⟩,⟨⟨(R u15 Z524 15),Z4796,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1491,(R (R Z5775 u100 100) u112 112),Z1491,Z1491⟩,⟨(R u113 Z2537 113),Z6686,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3632,Z7248,Z3632,Z3632⟩⟩,⟨⟨(R u79 Z754 79),(R Z5086 u78 78),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R (R Z1734 u38 38) u42 42),Z6052,(R (R Z1734 u38 38) u42 42),(R (R Z1734 u38 38) u42 42)⟩,⟨(R u127 Z2850 127),Z6838,(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3830,Z7456,Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4306,(R Z7710 u118 118),(R u1 Z104 1)⟩,⟨(R u24 Z1092 24),(R (R Z5408 u109 109) u112 112),(R u24 Z1092 24),(R u24 Z1092 24)⟩,⟨Z2037,Z6244,Z2037,Z2037⟩,⟨Z3184,Z7021,Z3184,Z3184⟩⟩,⟨⟨(R u79 Z328 79),(R Z4578 u100 100),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R u26 Z1305 26),(R Z5614 u100 100),(R u26 Z1305 26),(R u26 Z1305 26)⟩,⟨Z2240,Z6514,Z2240,Z2240⟩,⟨Z3403,Z7157,Z3403,Z3403⟩⟩,⟨⟨(R u76 Z601 76),Z4832,(R u76 Z601 76),(R u76 Z601 76)⟩,⟨(R u26 Z1511 26),(R Z5857 u112 112),(R u26 Z1511 26),(R u26 Z1511 26)⟩,⟨(R u49 Z2610 49),Z6735,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3665,(R Z7270 u118 118),Z3665,Z3665⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z5136 u78 78),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1808,Z6102,Z1808,Z1808⟩,⟨(R u113 Z2943 113),Z6877,(R u113 Z2943 113),(R u113 Z2943 113)⟩,⟨Z3878,Z7583,Z3878,Z3878⟩⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),(R Z4354 u112 112),Z7749,(R (R Z165 u12 12) u20 20)⟩,⟨Z1168,(R Z5444 u100 100),Z1168,Z1168⟩,⟨(R (R Z2081 u100 100) u112 112),Z6291,(R (R Z2081 u100 100) u112 112),(R (R Z2081 u100 100) u112 112)⟩,⟨(R u127 Z3248 127),Z7057,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z375,(R Z4692 u126 126),Z375,Z375⟩,⟨Z1382,(R Z5670 u100 100),Z1382,Z1382⟩,⟨(R Z2318 u46 46),Z6552,(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3500,Z7193,Z3500,Z3500⟩⟩,⟨⟨Z618,Z4856,Z618,Z618⟩,⟨(R (R (R Z1552 u78 78) u90 90) u126 126),Z5964,(R (R (R Z1552 u78 78) u90 90) u126 126),(R (R (R Z1552 u78 78) u90 90) u126 126)⟩,⟨Z2700,(R Z6762 u118 118),Z2700,Z2700⟩,⟨Z3706,Z7333,Z3706,Z3706⟩⟩,⟨⟨(R u84 Z948 84),(R (R (R Z5183 u78 78) u109 109) u112 112),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1836,Z6135,Z1836,Z1836⟩,⟨(R (R Z3013 u90 90) u126 126),Z6907,(R (R Z3013 u90 90) u126 126),(R (R Z3013 u90 90) u126 126)⟩,⟨Z3990,Z7626,Z3990,Z3990⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4004,Z7636,(R u1 Z5 1)⟩,⟨Z969,(R (R Z5192 u78 78) u126 126),Z969,Z969⟩,⟨Z1886,Z6144,Z1886,Z1886⟩,⟨(R u63 Z3025 63),Z6912,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u84 (R u76 Z175 76) 84),Z4364,(R Z7761 u118 118),(R u84 (R u76 Z175 76) 84)⟩,⟨(R Z1180 u88 88),(R Z5453 u126 126),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R Z2108 u42 42),Z6310,(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R u127 Z3253 127),Z7072,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R Z400 u88 88),(R (R Z4708 u109 109) u126 126),(R Z400 u88 88),(R Z400 u88 88)⟩,⟨Z1393,(R Z5711 u100 100),Z1393,Z1393⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6568,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3519,Z7201,Z3519,Z3519⟩⟩,⟨⟨(R u79 Z656 79),(R (R Z4863 u100 100) u109 109),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5982,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u49 Z2712 49),Z6781,(R u49 Z2712 49),(R u49 Z2712 49)⟩,⟨Z3725,Z7346,Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4126 u78 78),Z7659,(R u65 Z30 65)⟩,⟨Z1048,(R Z5351 u126 126),Z1048,Z1048⟩,⟨(R u110 (R u102 Z1961 102) 110),Z6184,(R u110 (R u102 Z1961 102) 110),(R u110 (R u102 Z1961 102) 110)⟩,⟨Z3087,Z6971,Z3087,Z3087⟩⟩,⟨⟨(R u65 Z233 65),Z4470,Z7811,(R u65 Z233 65)⟩,⟨Z1235,(R Z5484 u112 112),Z1235,Z1235⟩,⟨(R u106 Z2172 106),Z6428,(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨(R u63 Z3271 63),Z7111,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4765 u78 78),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1447,(R Z5748 u112 112),Z1447,Z1447⟩,⟨(R u113 Z2525 113),(R Z6647 u118 118),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3591,Z7233,Z3591,Z3591⟩⟩,⟨⟨(R u79 Z743 79),(R Z4899 u112 112),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z6024 u118 118),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2806,Z6823,Z2806,Z2806⟩,⟨Z3764,(R Z7432 u118 118),Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4270,Z7692,(R u65 Z65 65)⟩,⟨(R u24 Z1078 24),(R Z5380 u100 100),(R u24 Z1078 24),(R u24 Z1078 24)⟩,⟨Z2010,Z6211,Z2010,Z2010⟩,⟨(R u116 Z3115 116),Z6996,(R u116 Z3115 116),(R u116 Z3115 116)⟩⟩,⟨⟨(R u102 Z286 102),(R Z4540 u112 112),(R u102 Z286 102),(R u102 Z286 102)⟩,⟨(R u26 Z1294 26),Z5587,(R u26 Z1294 26),(R u26 Z1294 26)⟩,⟨Z2198,Z6474,Z2198,Z2198⟩,⟨Z3352,Z7132,Z3352,Z3352⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),Z4802,(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨Z1499,(R (R Z5783 u100 100) u112 112),Z1499,Z1499⟩,⟨(R u49 Z2547 49),Z6713,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3641,(R Z7255 u118 118),Z3641,Z3641⟩⟩,⟨⟨(R u15 Z761 15),(R Z5094 u78 78),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u106 (R u102 Z1756 102) 106),Z6063,(R u106 (R u102 Z1756 102) 106),(R u106 (R u102 Z1756 102) 106)⟩,⟨(R u24 Z2874 24),Z6847,(R u24 Z2874 24),(R u24 Z2874 24)⟩,⟨Z3858,(R Z7481 u118 118),Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4320,(R Z7725 u118 118),(R u65 Z126 65)⟩,⟨Z1108,Z5415,Z1108,Z1108⟩,⟨Z2048,Z6255,Z2048,Z2048⟩,⟨(R Z3200 u46 46),Z7041,(R Z3200 u46 46),(R Z3200 u46 46)⟩⟩,⟨⟨(R u79 Z341 79),(R Z4634 u112 112),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R u26 Z1314 26),Z5640,(R u26 Z1314 26),(R u26 Z1314 26)⟩,⟨Z2250,Z6536,Z2250,Z2250⟩,⟨Z3460,Z7176,Z3460,Z3460⟩⟩,⟨⟨(R u76 Z606 76),Z4838,(R u76 Z606 76),(R u76 Z606 76)⟩,⟨Z1516,(R Z5869 u112 112),Z1516,Z1516⟩,⟨(R u113 Z2632 113),Z6743,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3684,Z7277,Z3684,Z3684⟩⟩,⟨⟨Z864,(R Z5145 u78 78),Z864,Z864⟩,⟨(R Z1815 u100 100),Z6108,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u113 Z2955 113),Z6891,(R u113 Z2955 113),(R u113 Z2955 113)⟩,⟨Z3883,Z7592,Z3883,Z3883⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4012 u100 100),Z7642,(R u1 Z12 1)⟩,⟨(R u84 Z1004 84),(R Z5317 u100 100),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R Z1896 u38 38),Z6151,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u127 Z3049 127),Z6921,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z194,Z4426,Z7775,Z194⟩,⟨(R u24 Z1186 24),(R Z5459 u109 109),(R u24 Z1186 24),(R u24 Z1186 24)⟩,⟨(R u106 Z2119 106),(R Z6342 u118 118),(R u106 Z2119 106),(R u106 Z2119 106)⟩,⟨(R u127 Z3258 127),Z7095,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R Z404 u88 88),(R (R Z4720 u112 112) u126 126),(R Z404 u88 88),(R Z404 u88 88)⟩,⟨Z1401,(R Z5715 u100 100),Z1401,Z1401⟩,⟨(R Z2475 u46 46),Z6584,(R Z2475 u46 46),(R Z2475 u46 46)⟩,⟨Z3546,Z7218,Z3546,Z3546⟩⟩,⟨⟨Z682,(R (R Z4867 u100 100) u126 126),Z682,Z682⟩,⟨Z1606,Z5990,Z1606,Z1606⟩,⟨(R u113 Z2739 113),Z6806,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3732,Z7357,Z3732,Z3732⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4146 u78 78),Z7666,(R u1 Z36 1)⟩,⟨Z1057,(R Z5363 u100 100),Z1057,Z1057⟩,⟨(R (R u102 Z1973 102) u118 118),Z6192,(R (R u102 Z1973 102) u118 118),(R (R u102 Z1973 102) u118 118)⟩,⟨(R Z3095 u52 52),Z6975,(R Z3095 u52 52),(R Z3095 u52 52)⟩⟩,⟨⟨Z244,(R Z4496 u109 109),(R Z7848 u118 118),Z244⟩,⟨Z1277,Z5496,Z1277,Z1277⟩,⟨(R u106 Z2176 106),Z6446,(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R u127 Z3295 127),Z7117,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u65 Z452 65),Z4786,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1470,(R Z5752 u126 126),Z1470,Z1470⟩,⟨(R u113 Z2529 113),Z6655,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3613,Z7239,Z3613,Z3613⟩⟩,⟨⟨(R u79 Z747 79),(R Z4903 u126 126),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6030,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u127 Z2834 127),Z6829,(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3810,Z7437,Z3810,Z3810⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4284,Z7698,(R u65 Z69 65)⟩,⟨Z1083,Z5394,Z1083,Z1083⟩,⟨Z2025,Z6216,Z2025,Z2025⟩,⟨(R u63 Z3127 63),Z7002,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z300,Z4548,Z300,Z300⟩,⟨(R u26 Z1298 26),Z5602,(R u26 Z1298 26),(R u26 Z1298 26)⟩,⟨Z2217,Z6490,Z2217,Z2217⟩,⟨Z3372,Z7138,Z3372,Z3372⟩⟩,⟨⟨(R u79 Z556 79),(R Z4808 u109 109),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1503,(R (R Z5787 u100 100) u126 126),Z1503,Z1503⟩,⟨(R u49 Z2551 49),Z6720,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3647,Z7259,Z3647,Z3647⟩⟩,⟨⟨(R u15 Z768 15),(R (R Z5101 u78 78) u126 126),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1772,Z6079,Z1772,Z1772⟩,⟨(R u116 Z2902 116),Z6855,(R u116 Z2902 116),(R u116 Z2902 116)⟩,⟨Z3864,Z7569,Z3864,Z3864⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4328,Z7736,(R u65 Z130 65)⟩,⟨(R (R Z1124 u88 88) u118 118),Z5432,(R (R Z1124 u88 88) u118 118),(R (R Z1124 u88 88) u118 118)⟩,⟨(R Z2052 u38 38),Z6271,(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨(R u63 Z3235 63),Z7045,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z349,Z4644,Z349,Z349⟩,⟨Z1363,(R Z5653 u100 100),Z1363,Z1363⟩,⟨(R (R Z2268 u12 12) u42 42),Z6542,(R (R Z2268 u12 12) u42 42),(R (R Z2268 u12 12) u42 42)⟩,⟨Z3467,Z7181,Z3467,Z3467⟩⟩,⟨⟨(R u76 Z611 76),Z4846,(R u76 Z611 76),(R u76 Z611 76)⟩,⟨Z1520,(R Z5947 u118 118),Z1520,Z1520⟩,⟨(R u113 Z2636 113),Z6752,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3691,(R Z7285 u118 118),Z3691,Z3691⟩⟩,⟨⟨(R Z915 u90 90),(R (R Z5154 u78 78) u100 100),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1822,Z6122,Z1822,Z1822⟩,⟨Z2965,Z6896,Z2965,Z2965⟩,⟨Z3910,Z7604,Z3910,Z3910⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4032 u109 109),Z7646,(R u65 Z20 65)⟩,⟨(R u116 (R u84 Z1011 84) 116),Z5325,(R u116 (R u84 Z1011 84) 116),(R u116 (R u84 Z1011 84) 116)⟩,⟨Z1913,(R Z6164 u118 118),Z1913,Z1913⟩,⟨(R u127 Z3057 127),Z6934,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u1 Z201 1),Z4448,Z7781,(R u1 Z201 1)⟩,⟨(R u24 Z1196 24),(R Z5463 u126 126),(R u24 Z1196 24),(R u24 Z1196 24)⟩,⟨(R u106 Z2164 106),Z6404,(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R u127 Z3263 127),Z7100,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u1 Z421 1),(R Z4732 u126 126),(R u1 Z421 1),(R u1 Z421 1)⟩,⟨Z1427,Z5730,Z1427,Z1427⟩,⟨(R u49 Z2509 49),Z6600,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3564,(R Z7225 u118 118),Z3564,Z3564⟩⟩,⟨⟨(R Z697 u46 46),Z4881,(R Z697 u46 46),(R Z697 u46 46)⟩,⟨(R u24 Z1624 24),Z5996,(R u24 Z1624 24),(R u24 Z1624 24)⟩,⟨(R Z2750 u118 118),Z6813,(R Z2750 u118 118),(R Z2750 u118 118)⟩,⟨Z3741,(R Z7390 u118 118),Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4168 u78 78),Z7672,(R u1 Z40 1)⟩,⟨Z1069,(R Z5369 u112 112),Z1069,Z1069⟩,⟨Z1981,Z6198,Z1981,Z1981⟩,⟨Z3100,Z6981,Z3100,Z3100⟩⟩,⟨⟨Z261,(R Z4514 u100 100),Z261,Z261⟩,⟨(R Z1285 u90 90),(R Z5500 u109 109),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨(R u110 (R u106 Z2180 106) 110),Z6454,(R u110 (R u106 Z2180 106) 110),(R u110 (R u106 Z2180 106) 110)⟩,⟨Z3317,Z7121,Z3317,Z3317⟩⟩,⟨⟨(R u106 (R u76 Z489 76) 106),Z4791,(R u106 (R u76 Z489 76) 106),(R u106 (R u76 Z489 76) 106)⟩,⟨Z1480,(R Z5765 u100 100),Z1480,Z1480⟩,⟨(R u113 Z2533 113),Z6672,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3618,Z7243,Z3618,Z3618⟩⟩,⟨⟨(R u79 Z751 79),(R (R Z5078 u78 78) u100 100),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1712,Z6036,Z1712,Z1712⟩,⟨(R u127 Z2846 127),Z6833,(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3823,Z7446,Z3823,Z3823⟩⟩⟩,⟨⟨⟨Z88,(R Z4300 u112 112),Z7704,Z88⟩,⟨(R u24 Z1089 24),Z5405,(R u24 Z1089 24),(R u24 Z1089 24)⟩,⟨Z2030,Z6231,Z2030,Z2030⟩,⟨(R u127 Z3165 127),Z7011,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u15 Z315 15),(R Z4568 u100 100),(R u15 Z315 15),(R u15 Z315 15)⟩,⟨(R u26 Z1302 26),(R Z5607 u126 126),(R u26 Z1302 26),(R u26 Z1302 26)⟩,⟨Z2236,Z6495,Z2236,Z2236⟩,⟨Z3380,Z7147,Z3380,Z3380⟩⟩,⟨⟨(R u76 Z595 76),(R Z4812 u126 126),(R u76 Z595 76),(R u76 Z595 76)⟩,⟨(R u26 Z1507 26),(R Z5832 u112 112),(R u26 Z1507 26),(R u26 Z1507 26)⟩,⟨(R u113 Z2576 113),(R Z6729 u118 118),(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨Z3656,Z7265,Z3656,Z3656⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z5127 u78 78),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1788,Z6098,Z1788,Z1788⟩,⟨(R u49 Z2921 49),Z6868,(R u49 Z2921 49),(R u49 Z2921 49)⟩,⟨Z3874,Z7577,Z3874,Z3874⟩⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),Z4346,Z7743,(R (R Z162 u12 12) u20 20)⟩,⟨Z1129,Z5441,Z1129,Z1129⟩,⟨(R u102 Z2060 102),(R Z6287 u118 118),(R u102 Z2060 102),(R u102 Z2060 102)⟩,⟨(R u63 Z3242 63),(R Z7051 u118 118),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u24 Z369 24),Z4682,(R u24 Z369 24),(R u24 Z369 24)⟩,⟨Z1369,(R Z5662 u126 126),Z1369,Z1369⟩,⟨(R u106 (R u76 Z2284 76) 106),Z6548,(R u106 (R u76 Z2284 76) 106),(R u106 (R u76 Z2284 76) 106)⟩,⟨Z3495,Z7190,Z3495,Z3495⟩⟩,⟨⟨(R u76 Z615 76),Z4853,(R u76 Z615 76),(R u76 Z615 76)⟩,⟨(R (R (R Z1549 u78 78) u90 90) u126 126),Z5960,(R (R (R Z1549 u78 78) u90 90) u126 126),(R (R (R Z1549 u78 78) u90 90) u126 126)⟩,⟨(R u116 (R u84 Z2688 84) 116),Z6756,(R u116 (R u84 Z2688 84) 116),(R u116 (R u84 Z2688 84) 116)⟩,⟨Z3699,Z7321,Z3699,Z3699⟩⟩,⟨⟨(R Z938 u20 20),(R (R Z5171 u78 78) u126 126),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1829,Z6130,Z1829,Z1829⟩,⟨(R Z2986 u42 42),Z6904,(R Z2986 u42 42),(R Z2986 u42 42)⟩,⟨(R Z3980 u78 78),Z7617,(R Z3980 u78 78),(R Z3980 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4040,Z7652,(R u65 Z25 65)⟩,⟨Z1023,Z5346,Z1023,Z1023⟩,⟨(R u102 Z1954 102),Z6170,(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨Z3068,Z6959,Z3068,Z3068⟩⟩,⟨⟨(R u65 Z225 65),Z4460,(R Z7796 u118 118),(R u65 Z225 65)⟩,⟨(R u24 (R Z1203 u20 20) 24),(R (R Z5469 u100 100) u112 112),(R u24 (R Z1203 u20 20) 24),(R u24 (R Z1203 u20 20) 24)⟩,⟨(R u110 (R u106 Z2168 106) 110),Z6411,(R u110 (R u106 Z2168 106) 110),(R u110 (R u106 Z2168 106) 110)⟩,⟨(R u63 Z3267 63),Z7107,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4758 u78 78) u100 100),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u84 (R u76 Z1437 76) 84),Z5741,(R u84 (R u76 Z1437 76) 84),(R u84 (R u76 Z1437 76) 84)⟩,⟨(R u49 Z2515 49),(R Z6623 u118 118),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3575,Z7229,Z3575,Z3575⟩⟩,⟨⟨(R u15 Z732 15),Z4892,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R Z1654 u88 88),Z6008,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R Z2776 u38 38),Z6819,(R Z2776 u38 38),(R Z2776 u38 38)⟩,⟨Z3760,Z7425,Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4188 u78 78) u126 126),Z7688,(R u1 Z44 1)⟩,⟨Z1074,(R Z5374 u100 100),Z1074,Z1074⟩,⟨Z2002,Z6203,Z2002,Z2002⟩,⟨Z3109,Z6986,Z3109,Z3109⟩⟩,⟨⟨(R Z272 u38 38),Z4530,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R u26 Z1290 26),(R (R Z5505 u112 112) u126 126),(R u26 Z1290 26),(R u26 Z1290 26)⟩,⟨Z2189,Z6460,Z2189,Z2189⟩,⟨Z3324,Z7128,Z3324,Z3324⟩⟩,⟨⟨(R u15 Z531 15),Z4797,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1494,(R Z5776 u100 100),Z1494,Z1494⟩,⟨(R u113 Z2538 113),Z6687,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3633,Z7249,Z3633,Z3633⟩⟩,⟨⟨(R u79 Z755 79),(R (R Z5087 u78 78) u126 126),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R Z1735 u38 38),Z6054,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u127 Z2852 127),Z6839,(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3831,Z7460,Z3831,Z3831⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4308,Z7713,(R u65 Z115 65)⟩,⟨Z1094,(R Z5409 u109 109),Z1094,Z1094⟩,⟨Z2038,Z6246,Z2038,Z2038⟩,⟨Z3186,Z7026,Z3186,Z3186⟩⟩,⟨⟨(R u79 Z331 79),(R Z4580 u100 100),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R u26 Z1306 26),(R Z5615 u100 100),(R u26 Z1306 26),(R u26 Z1306 26)⟩,⟨Z2241,(R Z6526 u118 118),Z2241,Z2241⟩,⟨Z3451,Z7158,Z3451,Z3451⟩⟩,⟨⟨(R u76 Z602 76),(R Z4834 u112 112),(R u76 Z602 76),(R u76 Z602 76)⟩,⟨(R u26 Z1512 26),(R Z5858 u112 112),(R u26 Z1512 26),(R u26 Z1512 26)⟩,⟨(R u116 (R u113 Z2621 113) 116),Z6736,(R u116 (R u113 Z2621 113) 116),(R u116 (R u113 Z2621 113) 116)⟩,⟨Z3666,Z7271,Z3666,Z3666⟩⟩,⟨⟨(R u113 (R u65 Z847 65) 113),(R (R Z5137 u78 78) u126 126),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨Z1809,Z6103,Z1809,Z1809⟩,⟨(R u113 Z2946 113),(R Z6883 u118 118),(R u113 Z2946 113),(R u113 Z2946 113)⟩,⟨Z3879,(R Z7586 u118 118),Z3879,Z3879⟩⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u20 20),(R Z4356 u112 112),(R Z7752 u118 118),(R (R Z166 u12 12) u20 20)⟩,⟨Z1171,Z5448,Z1171,Z1171⟩,⟨Z2083,Z6292,Z2083,Z2083⟩,⟨(R u127 Z3249 127),Z7058,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z383,(R (R Z4694 u109 109) u112 112),Z383,Z383⟩,⟨Z1388,(R (R Z5671 u100 100) u126 126),Z1388,Z1388⟩,⟨(R Z2319 u46 46),(R Z6562 u118 118),(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨Z3501,Z7195,Z3501,Z3501⟩⟩,⟨⟨(R u15 Z619 15),Z4857,(R u15 Z619 15),(R u15 Z619 15)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5966,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2701 49),Z6763,(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3716,Z7336,Z3716,Z3716⟩⟩,⟨⟨(R u84 Z949 84),(R (R Z5187 u78 78) u112 112),(R u84 Z949 84),(R u84 Z949 84)⟩,⟨(R Z1843 u52 52),Z6136,(R Z1843 u52 52),(R Z1843 u52 52)⟩,⟨Z3018,Z6908,Z3018,Z3018⟩,⟨Z3992,(R Z7632 u118 118),Z3992,Z3992⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4006,Z7637,(R u1 Z6 1)⟩,⟨(R u84 Z998 84),Z5314,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R Z1892 u38 38),Z6147,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u63 Z3035 63),(R Z6915 u118 118),(R u63 Z3035 63),(R u63 Z3035 63)⟩⟩,⟨⟨(R u84 Z179 84),(R Z4366 u126 126),Z7762,(R u84 Z179 84)⟩,⟨Z1181,(R Z5454 u100 100),Z1181,Z1181⟩,⟨Z2109,Z6311,Z2109,Z2109⟩,⟨(R u127 Z3254 127),Z7073,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z401,(R Z4710 u112 112),Z401,Z401⟩,⟨Z1394,(R (R Z5712 u100 100) u109 109),Z1394,Z1394⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6575,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3521,Z7215,Z3521,Z3521⟩⟩,⟨⟨(R u79 Z658 79),(R (R Z4864 u100 100) u112 112),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5983,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2717 49),Z6782,(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3726,(R Z7351 u118 118),Z3726,Z3726⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4128 u78 78),Z7660,(R u65 Z32 65)⟩,⟨Z1051,Z5352,Z1051,Z1051⟩,⟨(R u102 Z1963 102),Z6186,(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨(R Z3092 u52 52),Z6972,(R Z3092 u52 52),(R Z3092 u52 52)⟩⟩,⟨⟨(R u65 Z237 65),(R Z4476 u100 100),(R Z7825 u118 118),(R u65 Z237 65)⟩,⟨(R u26 Z1236 26),Z5486,(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨(R u110 (R u106 Z2173 106) 110),Z6430,(R u110 (R u106 Z2173 106) 110),(R u110 (R u106 Z2173 106) 110)⟩,⟨(R u63 Z3272 63),Z7112,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4766 u78 78),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1452,(R (R Z5749 u112 112) u126 126),Z1452,Z1452⟩,⟨(R u113 Z2526 113),Z6651,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3593,(R Z7236 u118 118),Z3593,Z3593⟩⟩,⟨⟨(R u79 Z744 79),(R (R Z4900 u112 112) u126 126),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6026,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u63 Z2814 63),Z6824,(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3765,Z7434,Z3765,Z3765⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4272,(R Z7695 u118 118),(R u65 Z66 65)⟩,⟨(R u24 Z1079 24),(R (R Z5381 u100 100) u126 126),(R u24 Z1079 24),(R u24 Z1079 24)⟩,⟨Z2015,Z6212,Z2015,Z2015⟩,⟨(R u116 Z3117 116),(R Z6999 u118 118),(R u116 Z3117 116),(R u116 Z3117 116)⟩⟩,⟨⟨(R u102 Z289 102),Z4542,(R u102 Z289 102),(R u102 Z289 102)⟩,⟨(R u26 Z1295 26),(R Z5588 u100 100),(R u26 Z1295 26),(R u26 Z1295 26)⟩,⟨Z2205,Z6476,Z2205,Z2205⟩,⟨Z3353,(R Z7135 u118 118),Z3353,Z3353⟩⟩,⟨⟨(R u79 Z550 79),(R Z4803 u100 100),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1500,(R (R Z5784 u100 100) u112 112),Z1500,Z1500⟩,⟨(R u49 Z2548 49),Z6714,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3642,Z7256,Z3642,Z3642⟩⟩,⟨⟨(R u15 Z762 15),(R (R Z5098 u78 78) u112 112),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1765,Z6067,Z1765,Z1765⟩,⟨(R u24 Z2875 24),Z6849,(R u24 Z2875 24),(R u24 Z2875 24)⟩,⟨Z3860,Z7482,Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4322,Z7726,(R u65 Z127 65)⟩,⟨Z1110,(R Z5416 u126 126),Z1110,Z1110⟩,⟨Z2049,Z6256,Z2049,Z2049⟩,⟨(R Z3201 u46 46),Z7042,(R Z3201 u46 46),(R Z3201 u46 46)⟩⟩,⟨⟨(R u79 Z343 79),(R Z4636 u112 112),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1341,Z5641,Z1341,Z1341⟩,⟨Z2259,Z6538,Z2259,Z2259⟩,⟨Z3462,Z7177,Z3462,Z3462⟩⟩,⟨⟨(R u76 Z607 76),(R Z4839 u100 100),(R u76 Z607 76),(R u76 Z607 76)⟩,⟨(R u26 Z1517 26),(R (R Z5870 u112 112) u126 126),(R u26 Z1517 26),(R u26 Z1517 26)⟩,⟨(R u113 Z2633 113),Z6747,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3686,Z7278,Z3686,Z3686⟩⟩,⟨⟨(R Z887 u20 20),(R Z5146 u78 78),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1817,Z6110,Z1817,Z1817⟩,⟨(R u113 Z2956 113),Z6892,(R u113 Z2956 113),(R u113 Z2956 113)⟩,⟨Z3884,(R Z7595 u118 118),Z3884,Z3884⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4018,Z7643,(R u1 Z14 1)⟩,⟨(R u116 (R u84 Z1005 84) 116),Z5321,(R u116 (R u84 Z1005 84) 116),(R u116 (R u84 Z1005 84) 116)⟩,⟨Z1897,Z6152,Z1897,Z1897⟩,⟨(R u127 Z3050 127),Z6927,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u1 Z195 1),Z4428,Z7776,(R u1 Z195 1)⟩,⟨(R u24 Z1190 24),(R Z5460 u112 112),(R u24 Z1190 24),(R u24 Z1190 24)⟩,⟨Z2125,Z6347,Z2125,Z2125⟩,⟨(R u127 Z3259 127),Z7096,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R Z405 u88 88),Z4722,(R Z405 u88 88),(R Z405 u88 88)⟩,⟨(R u26 Z1407 26),(R (R Z5716 u100 100) u126 126),(R u26 Z1407 26),(R u26 Z1407 26)⟩,⟨(R Z2477 u46 46),(R Z6595 u118 118),(R Z2477 u46 46),(R Z2477 u46 46)⟩,⟨Z3547,Z7220,Z3547,Z3547⟩⟩,⟨⟨Z688,Z4877,Z688,Z688⟩,⟨(R u24 Z1617 24),Z5991,(R u24 Z1617 24),(R u24 Z1617 24)⟩,⟨(R u113 Z2743 113),Z6807,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3733,(R Z7360 u118 118),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4148 u78 78),Z7667,(R u1 Z37 1)⟩,⟨Z1058,Z5365,Z1058,Z1058⟩,⟨Z1977,Z6194,Z1977,Z1977⟩,⟨(R Z3096 u52 52),Z6976,(R Z3096 u52 52),(R Z3096 u52 52)⟩⟩,⟨⟨Z247,Z4502,Z247,Z247⟩,⟨Z1280,Z5497,Z1280,Z1280⟩,⟨(R u106 Z2177 106),Z6448,(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R u127 Z3297 127),Z7118,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨Z455,Z4787,Z455,Z455⟩,⟨Z1471,(R Z5762 u100 100),Z1471,Z1471⟩,⟨(R u113 Z2530 113),(R Z6667 u118 118),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3614,Z7240,Z3614,Z3614⟩⟩,⟨⟨(R u79 Z748 79),(R Z5073 u78 78),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6031,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u127 Z2837 127),Z6830,(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3813,(R Z7442 u118 118),Z3813,Z3813⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4292,Z7699,(R u65 Z70 65)⟩,⟨Z1086,Z5395,Z1086,Z1086⟩,⟨Z2027,(R Z6226 u118 118),Z2027,Z2027⟩,⟨(R u63 Z3128 63),Z7004,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u15 Z308 15),(R Z4550 u126 126),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u26 Z1299 26),(R Z5604 u112 112),(R u26 Z1299 26),(R u26 Z1299 26)⟩,⟨Z2223,Z6491,Z2223,Z2223⟩,⟨Z3373,Z7140,Z3373,Z3373⟩⟩,⟨⟨(R u79 Z557 79),(R Z4809 u112 112),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1504,(R (R Z5788 u100 100) u126 126),Z1504,Z1504⟩,⟨(R u116 (R u113 Z2569 113) 116),Z6721,(R u116 (R u113 Z2569 113) 116),(R u116 (R u113 Z2569 113) 116)⟩,⟨Z3649,Z7260,Z3649,Z3649⟩⟩,⟨⟨(R u79 (R u76 Z789 76) 79),(R Z5116 u78 78),(R u79 (R u76 Z789 76) 79),(R u79 (R u76 Z789 76) 79)⟩,⟨Z1783,Z6082,Z1783,Z1783⟩,⟨(R (R Z2909 u88 88) u118 118),Z6858,(R (R Z2909 u88 88) u118 118),(R (R Z2909 u88 88) u118 118)⟩,⟨Z3866,Z7571,Z3866,Z3866⟩⟩⟩,⟨⟨⟨Z139,(R Z4330 u100 100),(R Z7739 u118 118),Z139⟩,⟨(R (R Z1125 u88 88) u118 118),Z5437,(R (R Z1125 u88 88) u118 118),(R (R Z1125 u88 88) u118 118)⟩,⟨(R Z2053 u38 38),Z6274,(R Z2053 u38 38),(R Z2053 u38 38)⟩,⟨(R u63 Z3237 63),Z7046,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z353,(R Z4648 u126 126),Z353,Z353⟩,⟨Z1364,(R Z5659 u112 112),Z1364,Z1364⟩,⟨(R u106 Z2271 106),Z6543,(R u106 Z2271 106),(R u106 Z2271 106)⟩,⟨Z3488,Z7183,Z3488,Z3488⟩⟩,⟨⟨(R u76 Z612 76),Z4847,(R u76 Z612 76),(R u76 Z612 76)⟩,⟨Z1528,Z5954,Z1528,Z1528⟩,⟨(R u116 (R u84 Z2680 84) 116),Z6753,(R u116 (R u84 Z2680 84) 116),(R u116 (R u84 Z2680 84) 116)⟩,⟨Z3694,Z7286,Z3694,Z3694⟩⟩,⟨⟨Z917,(R (R Z5155 u78 78) u100 100),Z917,Z917⟩,⟨Z1823,Z6124,Z1823,Z1823⟩,⟨Z2966,(R Z6899 u118 118),Z2966,Z2966⟩,⟨Z3930,Z7607,Z3930,Z3930⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4034 u112 112),Z7647,(R u65 Z21 65)⟩,⟨(R u116 (R u84 Z1012 84) 116),(R Z5326 u126 126),(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,⟨(R Z1923 u109 109),Z6166,(R Z1923 u109 109),(R Z1923 u109 109)⟩,⟨(R u127 Z3061 127),Z6935,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u1 Z206 1),(R Z4452 u109 109),Z7786,(R u1 Z206 1)⟩,⟨(R u24 Z1197 24),(R Z5465 u100 100),(R u24 Z1197 24),(R u24 Z1197 24)⟩,⟨(R u106 Z2165 106),Z6406,(R u106 Z2165 106),(R u106 Z2165 106)⟩,⟨Z3264,Z7101,Z3264,Z3264⟩⟩,⟨⟨(R u1 Z424 1),(R Z4752 u78 78),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R u84 (R u76 Z1428 76) 84),(R Z5731 u126 126),(R u84 (R u76 Z1428 76) 84),(R u84 (R u76 Z1428 76) 84)⟩,⟨(R u49 Z2510 49),Z6603,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3566,Z7226,Z3566,Z3566⟩⟩,⟨⟨(R u15 Z727 15),(R Z4882 u126 126),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1629,Z5999,Z1629,Z1629⟩,⟨Z2755,(R Z6816 u118 118),Z2755,Z2755⟩,⟨Z3756,Z7412,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4176 u78 78) u112 112),(R Z7680 u118 118),(R u1 Z41 1)⟩,⟨Z1070,Z5370,Z1070,Z1070⟩,⟨Z1990,Z6199,Z1990,Z1990⟩,⟨(R u116 Z3105 116),Z6982,(R u116 Z3105 116),(R u116 Z3105 116)⟩⟩,⟨⟨(R Z269 u38 38),(R Z4516 u100 100),(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R Z1286 u90 90),(R (R Z5502 u109 109) u126 126),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨(R u110 (R u106 Z2181 106) 110),Z6455,(R u110 (R u106 Z2181 106) 110),(R u110 (R u106 Z2181 106) 110)⟩,⟨Z3318,Z7123,Z3318,Z3318⟩⟩,⟨⟨(R u106 (R u76 Z500 76) 106),Z4793,(R u106 (R u76 Z500 76) 106),(R u106 (R u76 Z500 76) 106)⟩,⟨Z1481,(R Z5766 u100 100),Z1481,Z1481⟩,⟨(R u113 Z2534 113),(R Z6682 u118 118),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3619,(R Z7246 u118 118),Z3619,Z3619⟩⟩,⟨⟨(R u79 Z752 79),(R (R Z5084 u78 78) u112 112),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1728,Z6039,Z1728,Z1728⟩,⟨(R u127 Z2847 127),Z6834,(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3827,Z7448,Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4302,Z7706,(R u1 Z91 1)⟩,⟨(R u24 Z1090 24),Z5406,(R u24 Z1090 24),(R u24 Z1090 24)⟩,⟨Z2035,Z6232,Z2035,Z2035⟩,⟨(R (R Z3175 u109 109) u126 126),Z7017,(R (R Z3175 u109 109) u126 126),(R (R Z3175 u109 109) u126 126)⟩⟩,⟨⟨(R u15 Z318 15),(R (R Z4572 u100 100) u109 109),(R u15 Z318 15),(R u15 Z318 15)⟩,⟨(R u26 Z1303 26),(R Z5609 u100 100),(R u26 Z1303 26),(R u26 Z1303 26)⟩,⟨Z2237,Z6497,Z2237,Z2237⟩,⟨Z3392,Z7151,Z3392,Z3392⟩⟩,⟨⟨(R u76 Z599 76),Z4827,(R u76 Z599 76),(R u76 Z599 76)⟩,⟨Z1508,(R Z5833 u112 112),Z1508,Z1508⟩,⟨(R u113 Z2577 113),Z6730,(R u113 Z2577 113),(R u113 Z2577 113)⟩,⟨Z3661,Z7266,Z3661,Z3661⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R Z5128 u78 78) u100 100),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1789,Z6099,Z1789,Z1789⟩,⟨(R u49 Z2932 49),Z6869,(R u49 Z2932 49),(R u49 Z2932 49)⟩,⟨Z3875,Z7578,Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z4348,(R Z7746 u118 118),(R Z163 u12 12)⟩,⟨(R u24 Z1130 24),(R Z5442 u126 126),(R u24 Z1130 24),(R u24 Z1130 24)⟩,⟨Z2066,Z6289,Z2066,Z2066⟩,⟨(R u63 Z3244 63),Z7052,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u24 Z372 24),Z4684,(R u24 Z372 24),(R u24 Z372 24)⟩,⟨Z1371,(R (R Z5668 u100 100) u112 112),Z1371,Z1371⟩,⟨Z2312,Z6549,Z2312,Z2312⟩,⟨Z3496,Z7191,Z3496,Z3496⟩⟩,⟨⟨(R u76 Z616 76),(R Z4854 u109 109),(R u76 Z616 76),(R u76 Z616 76)⟩,⟨(R (R Z1550 u78 78) u126 126),Z5962,(R (R Z1550 u78 78) u126 126),(R (R Z1550 u78 78) u126 126)⟩,⟨(R u116 (R u84 Z2691 84) 116),Z6757,(R u116 (R u84 Z2691 84) 116),(R u116 (R u84 Z2691 84) 116)⟩,⟨Z3701,Z7331,Z3701,Z3701⟩⟩,⟨⟨(R Z940 u20 20),(R Z5180 u78 78),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1831,Z6131,Z1831,Z1831⟩,⟨(R u106 Z2994 106),Z6905,(R u106 Z2994 106),(R u106 Z2994 106)⟩,⟨Z3986,Z7622,Z3986,Z3986⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4042,Z7653,(R u65 Z26 65)⟩,⟨Z1025,(R Z5348 u112 112),Z1025,Z1025⟩,⟨(R u110 (R u102 Z1955 102) 110),Z6172,(R u110 (R u102 Z1955 102) 110),(R u110 (R u102 Z1955 102) 110)⟩,⟨Z3071,Z6961,Z3071,Z3071⟩⟩,⟨⟨(R u65 Z226 65),Z4462,Z7798,(R u65 Z226 65)⟩,⟨(R u24 (R Z1204 u20 20) 24),(R Z5470 u100 100),(R u24 (R Z1204 u20 20) 24),(R u24 (R Z1204 u20 20) 24)⟩,⟨(R u110 (R u106 Z2169 106) 110),Z6412,(R u110 (R u106 Z2169 106) 110),(R u110 (R u106 Z2169 106) 110)⟩,⟨(R u63 Z3268 63),Z7108,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4760 u78 78),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u84 Z1438 84),(R Z5742 u126 126),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R u49 Z2518 49),Z6627,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3578,Z7230,Z3578,Z3578⟩⟩,⟨⟨(R u15 Z735 15),(R Z4893 u126 126),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R Z1656 u88 88),Z6011,(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R Z2777 u38 38),Z6820,(R Z2777 u38 38),(R Z2777 u38 38)⟩,⟨Z3761,Z7427,Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4254,Z7689,(R u1 Z45 1)⟩,⟨Z1075,(R Z5376 u100 100),Z1075,Z1075⟩,⟨Z2004,Z6206,Z2004,Z2004⟩,⟨(R u116 Z3111 116),Z6987,(R u116 Z3111 116),(R u116 Z3111 116)⟩⟩,⟨⟨(R Z273 u38 38),Z4532,(R Z273 u38 38),(R Z273 u38 38)⟩,⟨(R u26 Z1291 26),Z5506,(R u26 Z1291 26),(R u26 Z1291 26)⟩,⟨Z2191,Z6464,Z2191,Z2191⟩,⟨Z3325,Z7129,Z3325,Z3325⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),(R Z4798 u126 126),(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨Z1495,(R Z5777 u100 100),Z1495,Z1495⟩,⟨(R u113 Z2540 113),Z6688,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3635,Z7250,Z3635,Z3635⟩⟩,⟨⟨(R u79 Z757 79),(R Z5089 u78 78),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R Z1736 u42 42),Z6056,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2855,Z6841,Z2855,Z2855⟩,⟨Z3847,Z7469,Z3847,Z3847⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4310 u126 126),(R Z7716 u118 118),(R u65 Z116 65)⟩,⟨Z1095,(R Z5412 u112 112),Z1095,Z1095⟩,⟨Z2039,Z6248,Z2039,Z2039⟩,⟨Z3188,(R Z7029 u118 118),Z3188,Z3188⟩⟩,⟨⟨(R u79 Z334 79),(R Z4584 u100 100),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R u26 Z1307 26),(R (R Z5616 u100 100) u126 126),(R u26 Z1307 26),(R u26 Z1307 26)⟩,⟨Z2242,Z6530,Z2242,Z2242⟩,⟨Z3452,(R Z7165 u118 118),Z3452,Z3452⟩⟩,⟨⟨(R u76 Z603 76),Z4835,(R u76 Z603 76),(R u76 Z603 76)⟩,⟨(R u26 Z1513 26),(R (R Z5863 u109 109) u112 112),(R u26 Z1513 26),(R u26 Z1513 26)⟩,⟨(R u116 (R u113 Z2622 113) 116),Z6737,(R u116 (R u113 Z2622 113) 116),(R u116 (R u113 Z2622 113) 116)⟩,⟨Z3670,Z7272,Z3670,Z3670⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R (R Z5138 u78 78) u100 100),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R Z1812 u100 100),Z6104,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u113 Z2947 113),Z6884,(R u113 Z2947 113),(R u113 Z2947 113)⟩,⟨Z3880,Z7587,Z3880,Z3880⟩⟩⟩,⟨⟨⟨(R (R Z167 u12 12) u20 20),Z4358,Z7753,(R (R Z167 u12 12) u20 20)⟩,⟨(R Z1176 u88 88),(R Z5450 u112 112),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R Z2104 u42 42),Z6298,(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R u127 Z3250 127),Z7063,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z390,(R (R Z4696 u109 109) u112 112),Z390,Z390⟩,⟨Z1389,(R (R Z5704 u112 112) u126 126),Z1389,Z1389⟩,⟨Z2401,(R Z6563 u118 118),Z2401,Z2401⟩,⟨Z3505,Z7196,Z3505,Z3505⟩⟩,⟨⟨(R u15 Z621 15),(R Z4858 u126 126),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5967,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2705 49),Z6767,(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3719,Z7338,Z3719,Z3719⟩⟩,⟨⟨(R u84 Z950 84),(R (R (R Z5189 u78 78) u112 112) u126 126),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R Z1844 u52 52),Z6139,(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨(R u63 Z3019 63),Z6909,(R u63 Z3019 63),(R u63 Z3019 63)⟩,⟨Z3998,Z7633,Z3998,Z3998⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32503 ok32503)
