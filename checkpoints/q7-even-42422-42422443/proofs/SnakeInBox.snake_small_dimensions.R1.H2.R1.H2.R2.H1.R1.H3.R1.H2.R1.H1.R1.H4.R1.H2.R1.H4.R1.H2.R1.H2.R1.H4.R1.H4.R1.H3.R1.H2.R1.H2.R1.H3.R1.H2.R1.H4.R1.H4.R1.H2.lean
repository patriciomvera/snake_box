import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1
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
private def s32334 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3162439) (lf 6936804531906789441586) (lf 57349)) (node (lf 1368103) (lf 9298122867041077215256) (lf 1368103) (lf 1368103)) (node (lf 13893197963) (lf 1004410480452206634) (lf 13893197963) (lf 13893197963)) (node (lf 909391) (lf 1098953083654438920) (lf 909391) (lf 909391))) (node (node (lf 11342585993) (lf 3449251) (lf 8560172059089269456956) (lf 11342585993)) (node (lf 855780147877691534) (lf 9298167915131978907694) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 1089990970954113218) (lf 1099000916571226162) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 16712130803) (lf 7231871355800711905300) (lf 16712130803) (lf 16712130803))) (node (node (lf 14161207443) (lf 1008913530592428078) (lf 8707908152260916215888) (lf 14161207443)) (node (lf 66524279136297) (lf 122604673695752) (lf 66524279136297) (lf 66524279136297)) (node (lf 9224371956933029675162) (lf 1098987168514957382) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 114852675792889672658288700) (lf 8707908119275567382548) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 14698111115) (lf 7084369458605781860368) (lf 14698111115) (lf 14698111115)) (node (lf 1564859) (lf 127558314950668) (lf 1564859) (lf 1564859)) (node (lf 16443580645) (lf 936823494652559368) (lf 16443580645) (lf 16443580645)) (node (lf 3293443) (lf 936846584397054000) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1089541) (lf 3342673) (lf 990889780731117618) (lf 1089541)) (node (lf 1035927981128999046) (lf 7084387486198430908456) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 15906611397) (lf 105015708942384) (lf 15906611397) (lf 15906611397)) (node (lf 13577380159482921549904) (lf 97859890708492) (lf 13577380159482921549904) (lf 13577380159482921549904))) (node (node (lf 1206973497100812292) (lf 107215269134371) (lf 8560235109484052758588) (lf 1206973497100812292)) (node (lf 3691405331) (lf 8043645209526441345082) (lf 3691405331) (lf 3691405331)) (node (lf 7852499033) (lf 1098983324787834936) (lf 7852499033) (lf 7852499033)) (node (lf 66527500640313) (lf 81369766428692) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 5838675991) (lf 927847081589628992) (lf 5838675991) (lf 5838675991)) (node (lf 136901614297257) (lf 1004418174752014344) (lf 136901614297257) (lf 136901614297257)) (node (lf 1843421) (lf 945870277333106768) (lf 1843421) (lf 1843421)) (node (lf 1056887) (lf 6936804525309719674918) (lf 1056887) (lf 1056887))) (node (node (lf 270359) (lf 8265069165716397735952) (lf 270359) (lf 270359)) (node (lf 565315) (lf 860290892853379092) (lf 565315) (lf 565315)) (node (lf 16577798375) (lf 846751500763267080) (lf 16577798375) (lf 16577798375)) (node (lf 3408153) (lf 1098979471933243440) (lf 3408153) (lf 3408153)))) (node (node (node (lf 4765048839) (lf 3408225) (lf 882806687940509752) (lf 4765048839)) (node (lf 101716168335497) (lf 9298122875837170237480) (lf 101716168335497) (lf 101716168335497)) (node (lf 113813078204559) (lf 12818513968) (lf 113813078204559) (lf 113813078204559)) (node (lf 16443662515) (lf 936849882931986444) (lf 16443662515) (lf 16443662515))) (node (node (lf 13892706443) (lf 819738698689306648) (lf 945863679793578052) (lf 13892706443)) (node (lf 4094058517) (lf 9150548936441364922432) (lf 4094058517) (lf 4094058517)) (node (lf 103366625961301253300994070) (lf 1004413780731969604) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 1153058410315284664) (lf 8117396136133673811988) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 48932092846101) (lf 1135026965952036954) (lf 48932092846101) (lf 48932092846101)) (node (lf 94905178124558541550665754) (lf 122605478772748) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 106390194929471084095471648) (lf 1004423677276291154) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 2056415) (lf 9002893904764476096550) (lf 2056415) (lf 2056415))) (node (node (lf 1269903) (lf 8264898033328603856920) (lf 1269903) (lf 1269903)) (node (lf 12027736550504384708614) (lf 1062930883168428052) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16712016103) (lf 7674674271766769500168) (lf 16712016103) (lf 16712016103)) (node (lf 3359023) (lf 936857579513495600) (lf 3359023) (lf 3359023)))) (node (node (node (lf 22541666230281) (lf 3178861) (lf 945857082723811384) (lf 22541666230281)) (node (lf 15772115115) (lf 9297996778346138517550) (lf 15772115115) (lf 15772115115)) (node (lf 14027448465) (lf 1004403883919212594) (lf 14027448465) (lf 14027448465)) (node (lf 1024117) (lf 114355115524108) (lf 1024117) (lf 1024117))) (node (node (lf 87970662170760) (lf 927848736896958504) (lf 8560226109981379395658) (lf 87970662170760)) (node (lf 101717107957927) (lf 9298167932724164952142) (lf 101717107957927) (lf 101717107957927)) (node (lf 66526426882073) (lf 1098986074036666436) (lf 66526426882073) (lf 66526426882073)) (node (lf 16846250203) (lf 9002893894868871446548) (lf 16846250203) (lf 16846250203))) (node (node (lf 720660063086346376) (lf 6715371526736136437776) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 8389140541) (lf 108858027065356) (lf 8389140541) (lf 8389140541)) (node (lf 1876163) (lf 134155384815704) (lf 1876163) (lf 1876163)) (node (lf 8658034753) (lf 93464394334250) (lf 8658034753) (lf 8658034753))) (node (node (lf 1319065) (lf 7896044216647034552344) (lf 1319065) (lf 1319065)) (node (lf 15638077577) (lf 1004418176765280294) (lf 15638077577) (lf 15638077577)) (node (lf 16040943787) (lf 7748515291257270468616) (lf 16040943787) (lf 16040943787)) (node (lf 3440955) (lf 1098992666072973360) (lf 3440955) (lf 3440955))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3293511) (lf 9002839868166017318962) (lf 77978150488493595035746308)) (node (lf 88859811084653856798556166) (lf 9298167903037351002136) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 129207314800843) (lf 936853737262678058) (lf 129207314800843) (lf 129207314800843)) (node (lf 16040943791) (lf 9003074032256896827400) (lf 16040943791) (lf 16040943791))) (node (node (lf 1812045835) (lf 3219847) (lf 8117459208518689669180) (lf 1812045835)) (node (lf 26941189333009) (lf 7896071254737473241142) (lf 26941189333009) (lf 26941189333009)) (node (lf 8929206034056095482002) (lf 882806688410271800) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16577880279) (lf 9002758786880050085908) (lf 16577880279) (lf 16577880279))) (node (node (lf 7748434236364146507923) (lf 1135014320159031342) (lf 1044950569250914386) (lf 7748434236364146507923)) (node (lf 8120705081) (lf 1004403881100640264) (lf 8120705081) (lf 8120705081)) (node (lf 6510321755) (lf 111063492919370) (lf 6510321755) (lf 6510321755)) (node (lf 139105067245757) (lf 828753594659766310) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 14832607387) (lf 7084387473004291375120) (lf 14832607387) (lf 14832607387)) (node (lf 35738222010417) (lf 134153237331980) (lf 35738222010417) (lf 35738222010417)) (node (lf 15906676933) (lf 6567707497755597504520) (lf 15906676933) (lf 15906676933)) (node (lf 3211529) (lf 1062947375842476080) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1409392645) (lf 3359063) (lf 9003056040948131495986) (lf 1409392645)) (node (lf 26940786663433) (lf 9297996775047603634216) (lf 26940786663433) (lf 26940786663433)) (node (lf 129757137731786) (lf 107764957872176) (lf 129757137731786) (lf 129757137731786)) (node (lf 13577380158383141290032) (lf 108856349163532) (lf 13577380158383141290032) (lf 13577380158383141290032))) (node (node (lf 1171471) (lf 878301992559493136) (lf 1062952873400926268) (lf 1171471)) (node (lf 102816619585683) (lf 8265069188806141919290) (lf 102816619585683) (lf 102816619585683)) (node (lf 7852466197) (lf 1004418178241675324) (lf 7852466197) (lf 7852466197)) (node (lf 113643491687329514818043960) (lf 1098959680723877908) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 10268893319) (lf 1008913531800387648) (lf 10268893319) (lf 10268893319)) (node (lf 136902151184537) (lf 990866691188293640) (lf 136902151184537) (lf 136902151184537)) (node (lf 778331) (lf 990906273606893648) (lf 778331) (lf 778331)) (node (lf 1007727) (lf 8560118003799113007142) (lf 1007727) (lf 1007727))) (node (node (lf 221199) (lf 9150548910053085855760) (lf 221199) (lf 221199)) (node (lf 1614019) (lf 1004410478975811604) (lf 1614019) (lf 1614019)) (node (lf 16040911015) (lf 74772696662024) (lf 16040911015) (lf 16040911015)) (node (lf 3490079) (lf 103359999082544) (lf 3490079) (lf 3490079)))) (node (node (node (lf 13355786375) (lf 3514795) (lf 9002893914660080746552) (lf 13355786375)) (node (lf 15637881001) (lf 9150593959243499175976) (lf 15637881001) (lf 15637881001)) (node (lf 8191291231262545068174) (lf 120952655151152) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16846315699) (lf 936852081955274764) (lf 16846315699) (lf 16846315699))) (node (node (lf 7600842263877932630150) (lf 864774695835664408) (lf 9002956971651933814852) (lf 7600842263877932630150)) (node (lf 7852236857) (lf 9298140903429819285568) (lf 7852236857) (lf 7852236857)) (node (lf 118211661586583) (lf 945863680263340100) (lf 118211661586583) (lf 118211661586583)) (node (lf 2056315) (lf 7231970434992514236436) (lf 2056315) (lf 2056315))) (node (node (lf 84628054252200188107210772) (lf 6198790635077291409424) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 138001394393267) (lf 14965669900) (lf 138001394393267) (lf 138001394393267)) (node (lf 1153045214564941984) (lf 1062972121699680338) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 2023615) (lf 8707800042780114944038) (lf 2023615) (lf 2023615))) (node (node (lf 1564823) (lf 7084333434206809341976) (lf 1564823) (lf 1564823)) (node (lf 15503909063) (lf 860280998456541222) (lf 15503909063) (lf 15503909063)) (node (lf 16712016041) (lf 8560117987306438590472) (lf 16712016041) (lf 16712016041)) (node (lf 3211569) (lf 1098987168514752560) (lf 3211569) (lf 3211569)))) (node (node (node (lf 9740061028098951421958) (lf 3285391) (lf 1044936275599753272) (lf 9740061028098951421958)) (node (lf 1548459) (lf 8265006131814288850990) (lf 1548459) (lf 1548459)) (node (lf 1712273) (lf 882810542271004722) (lf 1712273) (lf 1712273)) (node (lf 1135043461982863588) (lf 115454627168268) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 936836693155233928) (lf 1008898681950724136) (lf 1062960569982320714) (lf 936836693155233928)) (node (lf 9076653869361651925158) (lf 9150593984532266614870) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 66526963769369) (lf 936857586962661446) (lf 66526963769369) (lf 66526963769369)) (node (lf 2072701) (lf 8560226080294565445652) (lf 2072701) (lf 2072701))) (node (node (lf 828750302635262088) (lf 7895963147455695224848) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 1548475) (lf 114355585286156) (lf 1548475) (lf 1548475)) (node (lf 1990891) (lf 1062972122370768988) (lf 1990891) (lf 1990891)) (node (lf 17249050873) (lf 9002812842170206535722) (lf 17249050873) (lf 17249050873))) (node (node (lf 10805780625) (lf 7896071238244798824472) (lf 10805780625) (lf 10805780625)) (node (lf 127556637982856) (lf 1004423674323501094) (lf 127556637982856) (lf 127556637982856)) (node (lf 9224444023324234301610) (lf 9002893888271801679880) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3375425) (lf 1062964968028782640) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 1597573) (lf 3244363) (lf 9002857882564526833714) (lf 1597573)) (node (lf 127005338443943) (lf 7895990182247599030312) (lf 127005338443943) (lf 127005338443943)) (node (lf 14832771275) (lf 1004423674591936554) (lf 14832771275) (lf 14832771275)) (node (lf 1076488969238724782) (lf 936830091722391564) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 5033517067) (lf 3441021) (lf 8560199080687033729084) (lf 5033517067)) (node (lf 3288719377) (lf 8043744286519220420662) (lf 3288719377) (lf 3288719377)) (node (lf 5973368853) (lf 1004418177973239864) (lf 5973368853) (lf 5973368853)) (node (lf 16577650871) (lf 9002776801278559600660) (lf 16577650871) (lf 16577650871))) (node (node (lf 204821) (lf 1116999922186387510) (lf 9003056058540317540434) (lf 204821)) (node (lf 35737953443865) (lf 1004410478170505224) (lf 35737953443865) (lf 35737953443865)) (node (lf 1567320846489067610) (lf 1004423676739420234) (lf 1567320846489067610) (lf 1567320846489067610)) (node (lf 139104664527069) (lf 936839987327270950) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 14832607381) (lf 9297996761853464100880) (lf 14832607381) (lf 14832607381)) (node (lf 96718788228421268288176160) (lf 1004393986301149204) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 1876165) (lf 8707529810309797806088) (lf 1876165) (lf 1876165)) (node (lf 3178765) (lf 891813885987192880) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1122437) (lf 3359067) (lf 7748479288848530505784) (lf 1122437)) (node (lf 57727112241161) (lf 8265006128515753967656) (lf 57727112241161) (lf 57727112241161)) (node (lf 44535523139655) (lf 111057050353712) (lf 44535523139655) (lf 44535523139655)) (node (lf 7986896979) (lf 127550328537100) (lf 7986896979) (lf 7986896979))) (node (node (lf 5301739535) (lf 927848735286345744) (lf 9003056046445689634876) (lf 5301739535)) (node (lf 102266796662930) (lf 9150566947541339553850) (lf 102266796662930) (lf 102266796662930)) (node (lf 7852302357) (lf 1062952873400983612) (lf 7852302357) (lf 7852302357)) (node (lf 136905775554745) (lf 8560090972305744085012) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 14429642899) (lf 1135014321366990912) (lf 14429642899) (lf 14429642899)) (node (lf 1116998273120780440) (lf 1044957718224109576) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 1827035) (lf 1044957723055947856) (lf 1827035) (lf 1827035)) (node (lf 115457138689183988937637950) (lf 7674692302657953431590) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 778255) (lf 9298167898639304491024) (lf 778255) (lf 778255)) (node (lf 1613893) (lf 1004418175557320724) (lf 1613893) (lf 1613893)) (node (lf 9076870068535266164902) (lf 1098953083654111240) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3227943) (lf 1098981670956531760) (lf 3227943) (lf 3227943)))) (node (node (node (lf 13355901063) (lf 3228003) (lf 8560199078488010473528) (lf 13355901063)) (node (lf 1400875) (lf 7084369475098456277038) (lf 1400875) (lf 1400875)) (node (lf 1712209) (lf 129749620351024) (lf 1712209) (lf 1712209)) (node (lf 68727597867123) (lf 936856480001851404) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 26939175837705) (lf 1116999920173121560) (lf 1098986069003272260) (lf 26939175837705)) (node (lf 11363716799950966112276) (lf 8043744299713359953998) (lf 11363716799950966112276) (lf 11363716799950966112276)) (node (lf 1108007568553951382) (lf 990899676537126980) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 8255332443) (lf 8707709960891962720276) (lf 8255332443) (lf 8255332443))) (node (node (lf 84122774184073) (lf 7084234350616960499728) (lf 84122774184073) (lf 84122774184073)) (node (lf 9224227824150620029098) (lf 101161445556236) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 876645) (lf 127556167467096) (lf 876645) (lf 876645)) (node (lf 9445859000902036996286) (lf 1044926379995103270) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 8191210140627507527822) (lf 9297942723055982067736) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 15637995717) (lf 860288695038050342) (lf 15637995717) (lf 15637995717)) (node (lf 7315742795) (lf 7305757404690416893960) (lf 7315742795) (lf 7315742795)) (node (lf 3391797) (lf 1044946171204288560) (lf 3391797) (lf 3391797)))) (node (node (node (lf 10268778631) (lf 3457393) (lf 8707854095871248138296) (lf 10268778631)) (node (lf 1433647) (lf 9150512897748741242926) (lf 1433647) (lf 1433647)) (node (lf 6107586579) (lf 105015306551346) (lf 6107586579) (lf 6107586579)) (node (lf 138555110105316) (lf 129749620555788) (lf 138555110105316) (lf 138555110105316))) (node (node (lf 5570207763) (lf 1135014319756378152) (lf 8560235120479169036368) (lf 5570207763)) (node (lf 1515577) (lf 9298276029010826690656) (lf 1515577) (lf 1515577)) (node (lf 104576584825608357357961242) (lf 122608834773062) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 70926889492573) (lf 8117513229723985657876) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 6107389979) (lf 6715398548333900709904) (lf 6107389979) (lf 6107389979)) (node (lf 16980123837) (lf 122609640030220) (lf 16980123837) (lf 16980123837)) (node (lf 1876069) (lf 1099005860212703327) (lf 1876069) (lf 1876069)) (node (lf 17249018049) (lf 7674728333653995716650) (lf 17249018049) (lf 17249018049))) (node (node (lf 15100813457) (lf 9298023787849274884120) (lf 15100813457) (lf 15100813457)) (node (lf 58829979639883) (lf 1098983323579875366) (lf 58829979639883) (lf 58829979639883)) (node (lf 1639378441399517284) (lf 8560226073697495678984) (lf 1639378441399517284) (lf 1639378441399517284)) (node (lf 3506497) (lf 129749620555824) (lf 3506497) (lf 3506497))))) (node (node (node (node (lf 1204363) (lf 3457359) (lf 936846584934170674) (lf 1204363)) (node (lf 127005875364007) (lf 9297942731852075089960) (lf 127005875364007) (lf 127005875364007)) (node (lf 15906611403) (lf 1098971775352168490) (lf 15906611403) (lf 15906611403)) (node (lf 7315726417) (lf 846767993437601804) (lf 7315726417) (lf 7315726417))) (node (node (lf 13624369291) (lf 3383707) (lf 8560226102284798001212) (lf 13624369291)) (node (lf 4362477585) (lf 9150593966940080570422) (lf 4362477585) (lf 4362477585)) (node (lf 7852417093) (lf 990893079467360312) (lf 7852417093) (lf 7852417093)) (node (lf 66528306077785) (lf 882786895388868628) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 1237015) (lf 1008913531397734458) (lf 1062977062656868440) (lf 1237015)) (node (lf 106115288719529) (lf 909801897895477256) (lf 106115288719529) (lf 106115288719529)) (node (lf 16980353243) (lf 1062960569982378058) (lf 16980353243) (lf 16980353243)) (node (lf 9445872513899808129212) (lf 1062940778772693030) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 120958896832666) (lf 8265006115321614434320) (lf 120958896832666) (lf 120958896832666)) (node (lf 1153027620231151800) (lf 1004400583371014164) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7986798663) (lf 747672310840082440) (lf 7986798663) (lf 7986798663)) (node (lf 3326221) (lf 101160975794224) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1105927) (lf 3539291) (lf 8707709980683172020280) (lf 1105927)) (node (lf 57728185999369) (lf 9150512894450206359592) (lf 57728185999369) (lf 57728185999369)) (node (lf 114912858300615) (lf 114355585286192) (lf 114912858300615) (lf 114912858300615)) (node (lf 7718199347) (lf 936846584397053964) (lf 7718199347) (lf 7718199347))) (node (node (lf 9731956871) (lf 1116999919636250640) (lf 936856480538820676) (lf 9731956871)) (node (lf 1089973376620322962) (lf 9150512907644345892928) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 1761367) (lf 891820484734795844) (lf 1761367) (lf 1761367)) (node (lf 136905641238713) (lf 7453313349478921994260) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 7896026202252887867526) (lf 1008923977362178134) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1531963) (lf 1098983321566609416) (lf 1531963) (lf 1531963)) (node (lf 53332555800657) (lf 1098992666073096272) (lf 53332555800657) (lf 53332555800657)) (node (lf 2105567) (lf 7748515307749944885286) (lf 2105567) (lf 2105567))) (node (node (lf 1319055) (lf 6862945483724127797272) (lf 1319055) (lf 1319055)) (node (lf 1630279) (lf 990873288258060308) (lf 1630279) (lf 1630279)) (node (lf 8121032805) (lf 6936804508817045258248) (lf 8121032805) (lf 8121032805)) (node (lf 3195179) (lf 990899676335603760) (lf 3195179) (lf 3195179)))) (node (node (node (lf 13745036271623) (lf 3211625) (lf 8117504242315940200504) (lf 13745036271623)) (node (lf 12550791339) (lf 9297978763947629002798) (lf 12550791339) (lf 12550791339)) (node (lf 6510223377) (lf 134153237332016) (lf 6510223377) (lf 6510223377)) (node (lf 8389599349) (lf 1062957271447273484) (lf 8389599349) (lf 8389599349))) (node (node (lf 82209907429028706310520840) (lf 837761894164414504) (lf 9003074065242245660740) (lf 82209907429028706310520840)) (node (lf 65424633258023) (lf 8265123242996786741326) (lf 65424633258023) (lf 65424633258023)) (node (lf 8120901719) (lf 1044957722250641476) (lf 8120901719) (lf 8120901719)) (node (lf 16980599003) (lf 882786896731209748) (lf 16980599003) (lf 16980599003))) (node (node (lf 101715631349909) (lf 8264825971336519286800) (lf 101715631349909) (lf 101715631349909)) (node (lf 1548349) (lf 107764957872140) (lf 1548349) (lf 1548349)) (node (lf 106994141370981130044981282) (lf 129749620613208) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 8658067553) (lf 828755793683021866) (lf 8658067553) (lf 8658067553))) (node (node (lf 6509830169) (lf 8264961083723387158552) (lf 6509830169) (lf 6509830169)) (node (lf 15637995657) (lf 1004410480183771174) (lf 15637995657) (lf 15637995657)) (node (lf 16846266603) (lf 8560136001704948105224) (lf 16846266603) (lf 16846266603)) (node (lf 3506487) (lf 114355115524144) (lf 3506487) (lf 3506487)))) (node (node (node (lf 10268778629) (lf 3252619) (lf 9003074058645175894072) (lf 10268778629)) (node (lf 91277957943850287122137102) (lf 9298122879135705120814) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 133605361377491) (lf 1044957721042681906) (lf 133605361377491) (lf 133605361377491)) (node (lf 8121147447) (lf 1062977062656868364) (lf 8121147447) (lf 8121147447))) (node (node (lf 10403094675) (lf 864786790463569966) (lf 1062963868517204048) (lf 10403094675)) (node (lf 8120639543) (lf 1004384089891045384) (lf 8120639543) (lf 8120639543)) (node (lf 138003542139083) (lf 1044957722384859206) (lf 138003542139083) (lf 138003542139083)) (node (lf 68727329235005) (lf 1044916484390453268) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 1794203) (lf 8043564121643404345360) (lf 1794203) (lf 1794203)) (node (lf 516155) (lf 120952655151116) (lf 516155) (lf 516155)) (node (lf 7852630117) (lf 666607512983797768) (lf 7852630117) (lf 7852630117)) (node (lf 3187075) (lf 1062942977796276266) (lf 3187075) (lf 3187075))) (node (node (lf 417827) (lf 9298086838244058185752) (lf 417827) (lf 417827)) (node (lf 12175328513094792527882) (lf 860285396771553322) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 2072813) (lf 8707809033486695284744) (lf 2072813) (lf 2072813)) (node (lf 3195205) (lf 1098999263142838320) (lf 3195205) (lf 3195205)))))) (node (node (node (node (node (lf 90117) (lf 3211591) (lf 7674674294856513683506) (lf 90117)) (node (lf 30239724216359) (lf 8265123213309972791320) (lf 30239724216359) (lf 30239724216359)) (node (lf 15772377291) (lf 891817740988891178) (lf 15772377291) (lf 15772377291)) (node (lf 909359) (lf 9003001974662858768392) (lf 909359) (lf 909359))) (node (node (lf 11342651529) (lf 3506553) (lf 8707746011679214305340) (lf 11342651529)) (node (lf 1071961176664260774) (lf 9298276001523035996206) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 981902380672499858) (lf 860290895269298232) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 16712130791) (lf 747678907909849108) (lf 16712130791) (lf 16712130791))) (node (node (lf 12013756563) (lf 1116999921649516590) (lf 9003056057440805912656) (lf 12013756563)) (node (lf 66524279136281) (lf 860285394489851912) (lf 66524279136281) (lf 66524279136281)) (node (lf 9224371956933029609626) (lf 1099000917913403462) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 114852675792889672121417788) (lf 9003056024455457079316) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 14698373275) (lf 7896026197850478526480) (lf 14698373275) (lf 14698373275)) (node (lf 1564855) (lf 129755190755340) (lf 1564855) (lf 1564855)) (node (lf 15638241477) (lf 74772696367112) (lf 15638241477) (lf 15638241477)) (node (lf 3318163) (lf 945853783786012720) (lf 3318163) (lf 3318163)))) (node (node (node (lf 872488965) (lf 3162451) (lf 1062947375842787378) (lf 872488965)) (node (lf 1035927981531652230) (lf 7896044225443127574568) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 1062970472298791108) (lf 122607894986800) (lf 1062970472298791108) (lf 1062970472298791108)) (node (lf 13577299093589848621104) (lf 101158828245004) (lf 13577299093589848621104) (lf 13577299093589848621104))) (node (node (lf 147335631970314) (lf 878285499884830736) (lf 9002956967253887303740) (lf 147335631970314)) (node (lf 7717969971) (lf 8265006138411358617658) (lf 7717969971) (lf 7717969971)) (node (lf 6241853461) (lf 1099000916973879352) (lf 6241853461) (lf 6241853461)) (node (lf 113643749955258445950943320) (lf 990873288056373268) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 3691175955) (lf 927848738507571264) (lf 3691175955) (lf 3691175955)) (node (lf 136901614297241) (lf 105012487979016) (lf 136901614297241) (lf 136901614297241)) (node (lf 2072797) (lf 1004418179583852624) (lf 2072797) (lf 2072797)) (node (lf 1056879) (lf 7231952430489609371686) (lf 1056879) (lf 1056879))) (node (node (lf 270351) (lf 9150512881256066826256) (lf 270351) (lf 270351)) (node (lf 581699) (lf 1004406080929234964) (lf 581699) (lf 581699)) (node (lf 15638257863) (lf 882780298319101960) (lf 15638257863) (lf 15638257863)) (node (lf 3424537) (lf 882808885621522480) (lf 3424537) (lf 3424537)))) (node (node (node (lf 9597689991) (lf 3440993) (lf 8117450199120411656248) (lf 9597689991)) (node (lf 128105521160359) (lf 8265123222106065813544) (lf 128105521160359) (lf 128105521160359)) (node (lf 131405532717199) (lf 6376063024) (lf 131405532717199) (lf 131405532717199)) (node (lf 16577880275) (lf 101160975794188) (lf 16577880275) (lf 16577880275))) (node (node (lf 11745222791) (lf 819738699561877528) (lf 8117513256112264724548) (lf 11745222791)) (node (lf 7852236851) (lf 9298122889031309770816) (lf 7852236851) (lf 7852236851)) (node (lf 103367511432038939215151126) (lf 936856481008582724) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1121531563521933496) (lf 8560117993903508357140) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 48932092846089) (lf 1117015865977405536) (lf 48932092846089) (lf 48932092846089)) (node (lf 94905178124557991190806554) (lf 105014500835340) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 106390194929471083827036192) (lf 1044950569250971730) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (node (lf 2056383) (lf 7748569350945473429542) (lf 2056383) (lf 2056383))) (node (node (lf 1564827) (lf 9150341748868272947224) (lf 1564827) (lf 1564827)) (node (lf 14430101703) (lf 1062972117538930708) (lf 14430101703) (lf 14430101703)) (node (lf 15638257833) (lf 7748461248061741924360) (lf 15638257833) (lf 15638257833)) (node (lf 3506479) (lf 108857557303344) (lf 3506479) (lf 3506479)))) (node (node (node (lf 79790579942186610048679940) (lf 3244397) (lf 8117513249515194957880) (lf 79790579942186610048679940)) (node (lf 15771984011) (lf 7600923345159537033262) (lf 15771984011) (lf 15771984011)) (node (lf 15101206735) (lf 860290894866645042) (lf 15101206735) (lf 15101206735)) (node (lf 139104933028083) (lf 1044949469739221004) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 936836693155233928) (lf 963862685005709347) (lf 8707800062571324244042) (lf 936836693155233928)) (node (lf 101717107859607) (lf 8265123247394833252438) (lf 101717107859607) (lf 101717107859607)) (node (lf 8120967257) (lf 1098986069003329604) (lf 8120967257) (lf 8120967257)) (node (lf 16846250171) (lf 909808494495481876) (lf 16846250171) (lf 16846250171))) (node (node (lf 828750302635278484) (lf 6862945479326081286160) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 12953559227) (lf 122608834625548) (lf 12953559227) (lf 12953559227)) (node (lf 1925351) (lf 1044956066809110620) (lf 1925351) (lf 1925351)) (node (lf 1056865) (lf 1044928579018031146) (lf 1056865) (lf 1056865))) (node (node (lf 1319057) (lf 8264979098121896673304) (lf 1319057) (lf 1319057)) (node (lf 127557309087940) (lf 105014501244966) (lf 127557309087940) (lf 127557309087940)) (node (lf 16846250187) (lf 882780299661443080) (lf 16846250187) (lf 16846250187)) (node (lf 3506491) (lf 115454627168304) (lf 3506491) (lf 3506491))))) (node (node (node (node (lf 1106053) (lf 3342663) (lf 7674692309255023198258) (lf 1106053)) (node (lf 88859811120682653817520134) (lf 6715398561528040243240) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 129207314768011) (lf 936842187357421610) (lf 129207314768011) (lf 129207314768011)) (node (lf 16040911055) (lf 81367081844748) (lf 16040911055) (lf 16040911055))) (node (node (lf 2885787659) (lf 3375485) (lf 7674755365147364638780) (lf 2885787659)) (node (lf 3288719401) (lf 8265006136212335362102) (lf 3288719401) (lf 3288719401)) (node (lf 6241853523) (lf 891817741928415288) (lf 6241853523) (lf 6241853523)) (node (lf 16577880247) (lf 765693303735009300) (lf 16577880247) (lf 16577880247))) (node (node (lf 1220629) (lf 878304194132918326) (lf 1062964968028831826) (lf 1220629)) (node (lf 3825541145) (lf 1004406080123928584) (lf 3825541145) (lf 3825541145)) (node (lf 68725987057755) (lf 111057050468426) (lf 68725987057755) (lf 68725987057755)) (node (lf 141304224719085) (lf 846767993437683750) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 12684894357) (lf 8043618164838932889616) (lf 12684894357) (lf 12684894357)) (node (lf 96716463925156082222497824) (lf 134148203995148) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 1941733) (lf 6789068426640514777096) (lf 1941733) (lf 1941733)) (node (lf 3227913) (lf 1098976173398310960) (lf 3227913) (lf 3227913)))) (node (node (node (lf 4630618117) (lf 3408215) (lf 9003074055346641010738) (lf 4630618117)) (node (lf 57727649128487) (lf 7600923341861002149928) (lf 57727649128487) (lf 57727649128487)) (node (lf 129757137682628) (lf 107758515421232) (lf 129757137682628) (lf 129757137682628)) (node (lf 1990771) (lf 114354578391052) (lf 1990771) (lf 1990771))) (node (node (lf 1140973579) (lf 864770297587589136) (lf 1098981670956761148) (lf 1140973579)) (node (lf 133603213631667) (lf 8043744288718243676218) (lf 133603213631667) (lf 133603213631667)) (node (lf 7852499013) (lf 105015977639996) (lf 7852499013) (lf 7852499013)) (node (lf 113643749955258445145505848) (lf 6789203541226405904404) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 12282175639) (lf 1116998268757737507) (lf 12282175639) (lf 12282175639)) (node (lf 136901614182553) (lf 1004423672310235144) (lf 136901614182553) (lf 136901614182553)) (node (lf 778327) (lf 1004423677142073424) (lf 778327) (lf 778327)) (node (lf 1007711) (lf 8707691956389057855526) (lf 1007711) (lf 1007711))) (node (node (lf 516123) (lf 8265123208911926280208) (lf 516123) (lf 516123)) (node (lf 1630403) (lf 936830092729516052) (lf 1630403) (lf 1630403)) (node (lf 16577781959) (lf 990866690986606600) (lf 16577781959) (lf 16577781959)) (node (lf 3522847) (lf 990895278289027120) (lf 3522847) (lf 3522847)))) (node (node (node (lf 11208351879) (lf 3539297) (lf 891813887195267128) (lf 11208351879)) (node (lf 15637749897) (lf 9298167911833444024360) (lf 15637749897) (lf 15637749897)) (node (lf 8781650092566125297806) (lf 122610311200816) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16309182643) (lf 103359999082508) (lf 16309182643) (lf 16309182643))) (node (node (lf 1187857) (lf 878307490654584856) (lf 990899676335767620) (lf 1187857)) (node (lf 7852204053) (lf 9150593972437638709312) (lf 7852204053) (lf 7852204053)) (node (lf 135804116066455) (lf 1004418178778546244) (lf 135804116066455) (lf 135804116066455)) (node (lf 8389615731) (lf 7674692292762348781588) (lf 8389615731) (lf 8389615731))) (node (node (lf 84628054252196339615170568) (lf 6420151563962208682000) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 138001394393259) (lf 105015306240012) (lf 138001394393259) (lf 138001394393259)) (node (lf 9445746397716005126304) (lf 1099000918718709842) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 1958111) (lf 9002947947960004640806) (lf 1958111) (lf 1958111))) (node (node (lf 1826967) (lf 8043564126041450856472) (lf 1826967) (lf 1826967)) (node (lf 14430036103) (lf 105014500917286) (lf 14430036103) (lf 14430036103)) (node (lf 1117020816129425576) (lf 8707691939896383438856) (lf 1117020816129425576) (lf 1117020816129425576)) (node (lf 3244337) (lf 936859778536783920) (lf 3244337) (lf 3244337)))) (node (node (node (lf 9740061028098951421956) (lf 3375473) (lf 1062950674377670712) (lf 9740061028098951421956)) (node (lf 1941675) (lf 9150449847353957941294) (lf 1941675) (lf 1941675)) (node (lf 1728595) (lf 1004410480989077554) (lf 1728595) (lf 1728595)) (node (lf 138555110105330) (lf 1044950569250865164) (lf 138555110105330) (lf 138555110105330))) (node (node (lf 114359947894920) (lf 1008913530189774888) (lf 1098989367538155594) (lf 114359947894920)) (node (lf 9076653869361651925142) (lf 9298167937122211463254) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1794139) (lf 936857580520210502) (lf 1794139) (lf 1794139)) (node (lf 68727732084845) (lf 8707800032884510294036) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 1269787) (lf 8264898028930557345808) (lf 1269787) (lf 1269787)) (node (lf 16980091067) (lf 122609505796108) (lf 16980091067) (lf 16980091067)) (node (lf 1925315) (lf 1099000919389798492) (lf 1925315) (lf 1925315)) (node (lf 17249050849) (lf 828755795830571050) (lf 17249050849) (lf 17249050849))) (node (node (lf 12953329817) (lf 8043645190834743672856) (lf 12953329817) (lf 12953329817)) (node (lf 127557309087880) (lf 1044940128051331110) (lf 127557309087880) (lf 127557309087880)) (node (lf 1941613) (lf 7748569334452799012872) (lf 1941613) (lf 1941613)) (node (lf 3408193) (lf 1098993765584617520) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 1138823) (lf 3293515) (lf 7674728338052042227762) (lf 1138823)) (node (lf 100616656707719) (lf 8043564134837543878696) (lf 100616656707719) (lf 100616656707719)) (node (lf 15906513099) (lf 1044940128319766570) (lf 15906513099) (lf 15906513099)) (node (lf 7449976937) (lf 1062930883167813644) (lf 7449976937) (lf 7449976937))) (node (node (lf 11476787339) (lf 3473789) (lf 7748569363040101335100) (lf 11476787339)) (node (lf 35737416572945) (lf 8265105215404137693238) (lf 35737416572945) (lf 35737416572945)) (node (lf 6241804357) (lf 105015709204536) (lf 6241804357) (lf 6241804357)) (node (lf 9150697582724241866934) (lf 801722100888240148) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 10268876947) (lf 1135014320695902262) (lf 1044956066809086040) (lf 10268876947)) (node (lf 66524816023593) (lf 891817738707189768) (lf 66524816023593) (lf 66524816023593)) (node (lf 15101305051) (lf 1044946177043005514) (lf 15101305051) (lf 15101305051)) (node (lf 139104664527037) (lf 91265371078694) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 103364831690900) (lf 7600923328666862616592) (lf 103364831690900) (lf 103364831690900)) (node (lf 96718788228421268019740704) (lf 1004396185324437524) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 1892455) (lf 9002677715489687502856) (lf 1892455) (lf 1892455)) (node (lf 3195149) (lf 909828284765110320) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1220741) (lf 3391835) (lf 846777890921480248) (lf 1220741)) (node (lf 31339370061833) (lf 9150449844055423057960) (lf 31339370061833) (lf 31339370061833)) (node (lf 100949364644900102929465414) (lf 122609103093808) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 7986896947) (lf 129749620228108) (lf 7986896947) (lf 7986896947))) (node (node (lf 3154239499) (lf 963877532305375248) (lf 7674737355146901635140) (lf 3154239499)) (node (lf 133053390700723) (lf 9298167921729048674362) (lf 133053390700723) (lf 133053390700723)) (node (lf 12544308438262711205956) (lf 1098983325056270396) (lf 12544308438262711205956) (lf 12544308438262711205956)) (node (lf 136905775456441) (lf 9002812830075578630164) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 12282159239) (lf 1008919579315667022) (lf 12282159239) (lf 12282159239)) (node (lf 1116994424628641944) (lf 1062954524547579912) (lf 1116994424628641944) (lf 1116994424628641944)) (node (lf 1827031) (lf 1062963874087403600) (lf 1827031) (lf 1827031)) (node (lf 2105595) (lf 8117414160427787976742) (lf 2105595) (lf 2105595))) (node (node (lf 86441664369572614215221262) (lf 9298275985030361579536) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1459221259480481796) (lf 105013293285396) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 1908841) (lf 6789203534629336137736) (lf 1908841) (lf 1908841)) (node (lf 3309863) (lf 936856480001851440) (lf 3309863) (lf 3309863)))) (node (node (node (lf 13356032135) (lf 3309923) (lf 9002920936257845018680) (lf 13356032135)) (node (lf 10994520702000933650442) (lf 7600878309163263246382) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 6510223439) (lf 129755190755376) (lf 6510223439) (lf 6510223439)) (node (lf 8121131123) (lf 945863679390810124) (lf 8121131123) (lf 8121131123))) (node (node (lf 44531361882121) (lf 1135014318682636312) (lf 9003002007648207601732) (lf 44531361882121)) (node (lf 1387172460931514388) (lf 8265105228598277226574) (lf 1387172460931514388) (lf 1387172460931514388)) (node (lf 1108007568553853078) (lf 1004423676336767044) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 8255135803) (lf 9002857866071852417044) (lf 8255135803) (lf 8255135803))) (node (node (lf 101715094462613) (lf 7600743184681767469072) (lf 101715094462613) (lf 101715094462613)) (node (lf 9224227824150620029082) (lf 122607894986764) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 827459) (lf 127550328922200) (lf 827459) (lf 827459)) (node (lf 2105473) (lf 1098969576328855590) (lf 2105473) (lf 2105473))) (node (node (lf 1318945) (lf 6863008534118911098904) (lf 1318945) (lf 1318945)) (node (lf 13356277897) (lf 1004403883113906214) (lf 13356277897) (lf 13356277897)) (node (lf 7315742763) (lf 7674692286165279014920) (lf 7315742763) (lf 7315742763)) (node (lf 3424565) (lf 1062960569982206000) (lf 3424565) (lf 3424565)))) (node (node (node (lf 11342520455) (lf 3482023) (lf 9003002001051137835064) (lf 11342520455)) (node (lf 26941189349415) (lf 9298086850338686091310) (lf 26941189349415) (lf 26941189349415)) (node (lf 63227757748243) (lf 122607492595762) (lf 63227757748243) (lf 63227757748243)) (node (lf 2023543) (lf 134148203937804) (lf 2023543) (lf 2023543))) (node (node (lf 3422773267) (lf 819750793317302307) (lf 9002956978249003581520) (lf 3422773267)) (node (lf 4362543159) (lf 105013293342740) (lf 4362543159) (lf 4362543159)) (node (lf 104576584825608357357895706) (lf 990900776048754758) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 70926889492541) (lf 8707809040083765051412) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 1269907) (lf 6862972500923845558288) (lf 1269907) (lf 1269907)) (node (lf 2072765) (lf 12818513932) (lf 2072765) (lf 2072765)) (node (lf 7315726437) (lf 1099005867393450088) (lf 7315726437) (lf 7315726437)) (node (lf 17248821441) (lf 8707746001783609655338) (lf 17248821441) (lf 17248821441))) (node (node (lf 15101075617) (lf 7896134288639582126104) (lf 15101075617) (lf 15101075617)) (node (lf 50033081278475) (lf 1099000915765919782) (lf 50033081278475) (lf 50033081278475)) (node (lf 16980484331) (lf 8707800026287440527368) (lf 16980484331) (lf 16980484331)) (node (lf 3522881) (lf 134148203937840) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 1597579) (lf 3490127) (lf 8560226096787239862322) (lf 1597579)) (node (lf 819750800968704134) (lf 7084369471799921393704) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 14832771269) (lf 1099000916034355242) (lf 14832771269) (lf 14832771269)) (node (lf 7315726385) (lf 936839987327189004) (lf 7315726385) (lf 7315726385))) (node (node (lf 13624500363) (lf 3441023) (lf 8707800054874742849596) (lf 13624500363)) (node (lf 11215908654132681310224) (lf 9298167919530025418806) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 5570600981) (lf 1044940129259290680) (lf 5570600981) (lf 5570600981)) (node (lf 66528306077753) (lf 909808493555744788) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 1677910035) (lf 1116999922454822970) (lf 1099005860212703320) (lf 1677910035)) (node (lf 106115288719513) (lf 936853734980976648) (lf 106115288719513) (lf 106115288719513)) (node (lf 1810651) (lf 1062972121162809418) (lf 1810651) (lf 1810651)) (node (lf 9335178535360133824700) (lf 1098969576328527910) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 120958896783508) (lf 9150449830861283524624) (lf 120958896783508) (lf 120958896783508)) (node (lf 1153027620231151776) (lf 860288693830090772) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 7986798631) (lf 9002758780282980319240) (lf 7986798631) (lf 7986798631)) (node (lf 3375377) (lf 990893079265738800) (lf 3375377) (lf 3375377)))) (node (node (node (lf 1543577607) (lf 3277149) (lf 9002857885863061717048) (lf 1543577607)) (node (lf 12416524455) (lf 8043744278822639026216) (lf 12416524455) (lf 12416524455)) (node (lf 131405666967751) (lf 122609505796144) (lf 131405666967751) (lf 131405666967751)) (node (lf 16577896691) (lf 1062947375842476044) (lf 16577896691) (lf 16577896691))) (node (node (lf 11745239183) (lf 1135014318145765392) (lf 8560226106682844512324) (lf 11745239183)) (node (lf 4094107699) (lf 9298086860234290741312) (lf 4094107699) (lf 4094107699)) (node (lf 48934106587207) (lf 1004411581708681284) (lf 48934106587207) (lf 48934106587207)) (node (lf 141303956185273) (lf 7674674278363839266836) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 1253401) (lf 1117010368419266646) (lf 1253401) (lf 1253401)) (node (lf 33539064487979) (lf 1098953083654496264) (lf 33539064487979) (lf 33539064487979)) (node (lf 106390194929471084095537232) (lf 1099000918584492112) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (node (lf 2105535) (lf 882796792335859750) (lf 2105535) (lf 2105535))) (node (node (lf 1564833) (lf 7084306412609045069848) (lf 1564833) (lf 1564833)) (node (lf 12027736550504854511682) (lf 1004423673115541524) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 7047258153) (lf 7231952413996934955016) (lf 7047258153) (lf 7047258153)) (node (lf 3244331) (lf 1044942872669356080) (lf 3244331) (lf 3244331)))) (node (node (node (lf 22541129293831) (lf 3228009) (lf 8560226100085774745656) (lf 22541129293831)) (node (lf 11745452171) (lf 7084387489496965791790) (lf 11745452171) (lf 11745452171)) (node (lf 1513262256791076880) (lf 134148203995184) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 8121131109) (lf 1098986069003108364) (lf 8121131109) (lf 8121131109))) (node (node (lf 82209907429036952849072140) (lf 878304193193394216) (lf 8707800060372300988486) (lf 82209907429036952849072140)) (node (lf 65424633258007) (lf 9150566958536455831630) (lf 65424633258007) (lf 65424633258007)) (node (lf 5973401625) (lf 1062957277017636932) (lf 5973401625) (lf 5973401625)) (node (lf 16980598971) (lf 8117450179329202356244) (lf 16980598971) (lf 16980598971))) (node (node (lf 101715094446217) (lf 9150269686876188377104) (lf 101715094446217) (lf 101715094446217)) (node (lf 4362575931) (lf 107758515421196) (lf 4362575931) (lf 4362575931)) (node (lf 1892581) (lf 129757338239064) (lf 1892581) (lf 1892581)) (node (lf 8658067521) (lf 846770192460939306) (lf 8658067521) (lf 8658067521))) (node (node (lf 4362346513) (lf 9150404799263056248856) (lf 4362346513) (lf 4362346513)) (node (lf 15638077637) (lf 1004411579695415334) (lf 15638077637) (lf 15638077637)) (node (lf 15906726091) (lf 8707709954294892953608) (lf 15906726091) (lf 15906726091)) (node (lf 3522871) (lf 990906273405468720) (lf 3522871) (lf 3522871)))) (node (node (node (lf 11342520453) (lf 3375481) (lf 7674728343549600366652) (lf 11342520453)) (node (lf 96218744414351) (lf 8265123225404600696878) (lf 96218744414351) (lf 96218744414351)) (node (lf 120410953375891) (lf 1062954527366152242) (lf 120410953375891) (lf 120410953375891)) (node (lf 7986896983) (lf 1099005860212703244) (lf 7986896983) (lf 7986896983))) (node (node (lf 12013707411) (lf 878307492130979886) (lf 1098992666073038928) (lf 12013707411)) (node (lf 35737953558553) (lf 860278797419986952) (lf 35737953558553) (lf 35737953558553)) (node (lf 120410684874907) (lf 1062958376529264710) (lf 120410684874907) (lf 120410684874907)) (node (lf 68726792364093) (lf 1062930883168370708) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 12550627475) (lf 8264925050528321617936) (lf 12550627475) (lf 12550627475)) (node (lf 516151) (lf 122610311200780) (lf 516151) (lf 516151)) (node (lf 7315693637) (lf 74770012012552) (lf 7315693637) (lf 7315693637)) (node (lf 3195139) (lf 8707908131370195288106) (lf 3195139) (lf 3195139))) (node (node (lf 1384581) (lf 8043744270026546003992) (lf 1384581) (lf 1384581)) (node (lf 12175328519691862294538) (lf 860288695306485802) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 1957999) (lf 9002956938666584981512) (lf 1957999) (lf 1957999)) (node (lf 3227973) (lf 1062977062656868400) (lf 3227973) (lf 3227973)))))) (node (node (node (node (node (lf 286725) (lf 3227975) (lf 828760193877082162) (lf 286725)) (node (lf 56628540203047) (lf 9298140881439586730008) (lf 56628540203047) (lf 56628540203047)) (node (lf 14698504331) (lf 909832139498405930) (lf 14698504331) (lf 14698504331)) (node (lf 7449731119) (lf 8707908112678497615880) (lf 7449731119) (lf 7449731119))) (node (node (lf 6198790635083801870468) (lf 3539321) (lf 9002893916859104002108) (lf 6198790635083801870468)) (node (lf 1071961176664260750) (lf 7084387493895012302902) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1089988771729391762) (lf 1004406083345154104) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 16712130775) (lf 8560036929110215540756) (lf 16712130775) (lf 16712130775))) (node (node (lf 14161240211) (lf 1135002771930857507) (lf 9003074071839315427408) (lf 14161240211)) (node (lf 4362543145) (lf 1004400582565707784) (lf 4362543145) (lf 4362543145)) (node (lf 9224371956382669815962) (lf 936859779543466058) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 114852675792886373586534460) (lf 9003074038853966594068) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 12684845205) (lf 9150404794865009737744) (lf 12684845205) (lf 12684845205)) (node (lf 1564847) (lf 129749620613132) (lf 1564847) (lf 1564847)) (node (lf 1908965) (lf 6124985639985762959368) (lf 1908965) (lf 1908965)) (node (lf 3350935) (lf 97862440861744) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1409359877) (lf 3391829) (lf 1098976173398622258) (lf 1409359877)) (node (lf 1384489) (lf 8264979106917989695528) (lf 1384489) (lf 1384489)) (node (lf 120960239354052) (lf 105015977410608) (lf 120960239354052) (lf 120960239354052)) (node (lf 13577380159482921353264) (lf 103358119936012) (lf 13577380159482921353264) (lf 13577380159482921353264))) (node (node (lf 147335430619140) (lf 878294295977984016) (lf 990895278289256508) (lf 147335430619140)) (node (lf 3959840787) (lf 9150449853951027707962) (lf 3959840787) (lf 3959840787)) (node (lf 7852466245) (lf 882810542942093372) (lf 7852466245) (lf 7852466245)) (node (lf 113643749955258445950943288) (lf 1044916484390125588) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 5838921751) (lf 963877535526600768) (lf 5838921751) (lf 5838921751)) (node (lf 106115288604825) (lf 74773166751752) (lf 106115288604825) (lf 106115288604825)) (node (lf 1826911) (lf 114355585351760) (lf 1826911) (lf 1826911)) (node (lf 1056863) (lf 7674674288259443916838) (lf 1056863) (lf 1056863))) (node (node (lf 778273) (lf 9298086833846011674640) (lf 778273) (lf 778273)) (node (lf 614467) (lf 882810540257738772) (lf 614467) (lf 614467)) (node (lf 15638257831) (lf 909801896485978120) (lf 15638257831) (lf 15638257831)) (node (lf 3490073) (lf 936852081955274800) (lf 3490073) (lf 3490073)))) (node (node (node (lf 10134560903) (lf 3473761) (lf 8560172056890246201400) (lf 10134560903)) (node (lf 128104447402121) (lf 9150566937645734903848) (lf 128104447402121) (lf 128104447402121)) (node (lf 131405532684431) (lf 14965997616) (lf 131405532684431) (lf 131405532684431)) (node (lf 16577880243) (lf 1044936275599491084) (lf 16577880243) (lf 16577880243))) (node (node (lf 13892706439) (lf 878304192119652376) (lf 8560235113882099269700) (lf 13892706439)) (node (lf 7852154901) (lf 8265123235300205346880) (lf 7852154901) (lf 7852154901)) (node (lf 103367511432038939215052822) (lf 1004417079266902084) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 1153058410315186360) (lf 8707691946493453205524) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 84626873552489231146975240) (lf 1135030264486920288) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 103916399648939) (lf 122606686879756) (lf 103916399648939) (lf 103916399648939)) (node (lf 1153045214564942032) (lf 1044957723190165586) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 2023663) (lf 936839987864404006) (lf 2023663) (lf 2023663))) (node (node (lf 1826971) (lf 9297915701458217795608) (lf 1826971) (lf 1826971)) (node (lf 15503843527) (lf 1098983322371915796) (lf 15503843527) (lf 15503843527)) (node (lf 16712016101) (lf 828737104132898824) (lf 16712016101) (lf 16712016101)) (node (lf 3522863) (lf 990900775847247920) (lf 3522863) (lf 3522863)))) (node (node (node (lf 9740061023700435124228) (lf 3309933) (lf 9002956965054864048184) (lf 9740061023700435124228)) (node (lf 102816082649227) (lf 7896071250339426730030) (lf 102816082649227) (lf 102816082649227)) (node (lf 123709085573265) (lf 846774592856358962) (lf 123709085573265) (lf 123709085573265)) (node (lf 139104933028069) (lf 1062963868517138444) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 114358941237384) (lf 963862685005930536) (lf 9002947967751213940810) (lf 114358941237384)) (node (lf 100617327796375) (lf 9150566962934502342742) (lf 100617327796375) (lf 100617327796375)) (node (lf 6510288921) (lf 1099000917779185732) (lf 6510288921) (lf 6510288921)) (node (lf 16846119099) (lf 9002920916466635718676) (lf 16846119099) (lf 16846119099))) (node (node (lf 828746454143238280) (lf 7084306408210998558736) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 12953559227) (lf 111057050353676) (lf 12953559227) (lf 12953559227)) (node (lf 1990887) (lf 1044957723861254236) (lf 1990887) (lf 1990887)) (node (lf 1056833) (lf 1062942977795948586) (lf 1056833) (lf 1056833))) (node (node (lf 1581217) (lf 9297996766251510611992) (lf 1581217) (lf 1581217)) (node (lf 114362498449544) (lf 122606687289382) (lf 114362498449544) (lf 114362498449544)) (node (lf 16846250155) (lf 8560172030501967134728) (lf 16846250155) (lf 16846250155)) (node (lf 3522875) (lf 990907372917112880) (lf 3522875) (lf 3522875))))) (node (node (node (node (lf 1138821) (lf 3162443) (lf 846774592386596914) (lf 1138821)) (node (lf 100617059377319) (lf 6862972514117985091624) (lf 100617059377319) (lf 100617059377319)) (node (lf 8634058124478159274122) (lf 1004418177033715754) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16040911023) (lf 828743699054886924) (lf 16040911023) (lf 16040911023))) (node (node (lf 5033271307) (lf 3391869) (lf 909830484728037436) (lf 5033271307)) (node (lf 35737416622097) (lf 9150449851752004452406) (lf 35737416622097) (lf 35737416622097)) (node (lf 5973368901) (lf 909828286174543928) (lf 5973368901) (lf 5973368901)) (node (lf 16577781975) (lf 765693306419363860) (lf 16577781975) (lf 16577781975))) (node (node (lf 1677893651) (lf 878307492667850806) (lf 1098993765584666706) (lf 1677893651)) (node (lf 8120639529) (lf 882810539452432392) (lf 8120639529) (lf 8120639529)) (node (lf 8389369947) (lf 122609103208522) (lf 8389369947) (lf 8389369947)) (node (lf 141304224719069) (lf 882796790993518630) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 14832378005) (lf 8264979093723850162192) (lf 14832378005) (lf 14832378005)) (node (lf 96718788228421268288241712) (lf 134155384815628) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 16443547845) (lf 6936642379230459625480) (lf 16443547845) (lf 16443547845)) (node (lf 3293449) (lf 846777889042399280) (lf 3293449) (lf 3293449)))) (node (node (node (lf 4630683653) (lf 3424599) (lf 7231970454783723536440) (lf 4630683653)) (node (lf 31338833174537) (lf 7896071247040891846696) (lf 31338833174537) (lf 31338833174537)) (node (lf 129757137731780) (lf 122608700391472) (lf 129757137731780) (lf 129757137731780)) (node (lf 7852679251) (lf 5905973260) (lf 7852679251) (lf 7852679251))) (node (node (lf 1140973575) (lf 864770297789153296) (lf 8560280145480326545468) (lf 1140973575)) (node (lf 133602945163411) (lf 8265105217603160948794) (lf 133602945163411) (lf 133602945163411)) (node (lf 6241689621) (lf 122608163684412) (lf 6241689621) (lf 6241689621)) (node (lf 113643749955257345633878072) (lf 6936777493816350752788) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 14429659287) (lf 1116998268757762112) (lf 14429659287) (lf 14429659287)) (node (lf 864792845495894168) (lf 1044940126038065160) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 778319) (lf 1044949475577888848) (lf 778319) (lf 778319)) (node (lf 974959) (lf 9002839861568947552294) (lf 974959) (lf 974959))) (node (node (lf 188431) (lf 9298140877041540218896) (lf 188431) (lf 188431)) (node (lf 1663171) (lf 1004417076045676564) (lf 1663171) (lf 1663171)) (node (lf 16577781927) (lf 1044909887320358920) (lf 16577781927) (lf 16577781927)) (node (lf 3162407) (lf 1044938474622779440) (lf 3162407) (lf 3162407)))) (node (node (node (lf 13355835527) (lf 3162467) (lf 9002902921859335503928) (lf 13355835527)) (node (lf 128105521160329) (lf 9298275998224501112872) (lf 128105521160329) (lf 128105521160329)) (node (lf 8781650092566125265038) (lf 127556167467056) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 9224480056519836713138) (lf 1044938474622779404) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 9346855575561) (lf 963877532842246168) (lf 1044942872669519940) (lf 9346855575561)) (node (lf 7852236821) (lf 9298167925027583557696) (lf 7852236821) (lf 7852236821)) (node (lf 1108007568553951430) (lf 107758515585092) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 8389615707) (lf 846758099712180244) (lf 8389615707) (lf 8389615707))) (node (node (lf 84628054252200188107210760) (lf 6715299469142098378768) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 102816351084699) (lf 122607492284428) (lf 102816351084699) (lf 102816351084699)) (node (lf 1153045214564843680) (lf 120952655151192) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 1958079) (lf 945847187119161382) (lf 1958079) (lf 1958079))) (node (node (lf 1564815) (lf 8264925054926368129048) (lf 1564815) (lf 1564815)) (node (lf 8486466157489704943750) (lf 122606686961702) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1925227) (lf 9002839845076273135624) (lf 1925227) (lf 1925227)) (node (lf 3326257) (lf 111056580591664) (lf 3326257) (lf 3326257)))) (node (node (node (lf 9731907719) (lf 3408241) (lf 1098979471933505592) (lf 9731907719)) (node (lf 1941693) (lf 9298023799943902789678) (lf 1941693) (lf 1941693)) (node (lf 6107619411) (lf 891810589130145842) (lf 6107619411) (lf 6107619411)) (node (lf 136355885498596) (lf 1098993765584617484) (lf 136355885498596) (lf 136355885498596))) (node (node (lf 1204243) (lf 1134999473395925027) (lf 945870276863344720) (lf 1204243)) (node (lf 9076653869361651826838) (lf 9150593986731289870426) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 51133398278219) (lf 1004418178912763974) (lf 51133398278219) (lf 51133398278219)) (node (lf 68727732019293) (lf 9002947938064399990804) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 3959644179) (lf 9150341744470226436112) (lf 3959644179) (lf 3959644179)) (node (lf 1581245) (lf 115461539381260) (lf 1581245) (lf 1581245)) (node (lf 1990851) (lf 1062977068226936936) (lf 1990851) (lf 1990851)) (node (lf 17249050817) (lf 8560118005998136262698) (lf 17249050817) (lf 17249050817))) (node (node (lf 15100813465) (lf 8265006119719660945432) (lf 15100813465) (lf 15100813465)) (node (lf 127557309071496) (lf 1044957720237375526) (lf 127557309071496) (lf 127557309071496)) (node (lf 8389501035) (lf 936823495189987336) (lf 8389501035) (lf 8389501035)) (node (lf 3440961) (lf 120952453791792) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 1204359) (lf 3342667) (lf 8707746006181656166450) (lf 1204359)) (node (lf 127005875314855) (lf 8264925063722461151272) (lf 127005875314855) (lf 127005875314855)) (node (lf 14832722117) (lf 1062954526829281322) (lf 14832722117) (lf 14832722117)) (node (lf 7449976913) (lf 1098959680723648524) (lf 7449976913) (lf 7449976913))) (node (node (lf 13624270987) (lf 3506557) (lf 936852082492309564) (lf 13624270987)) (node (lf 4362477609) (lf 8265123229802647207990) (lf 4362477609) (lf 4362477609)) (node (lf 7852499027) (lf 101161445818424) (lf 7852499027) (lf 7852499027)) (node (lf 2039929) (lf 828743699055116308) (lf 2039929) (lf 2039929))) (node (node (lf 10268876933) (lf 878307492936286266) (lf 1062970465587003480) (lf 10268876933)) (node (lf 66524816023577) (lf 891787499385962504) (lf 66524816023577) (lf 66524816023577)) (node (lf 139103322218715) (lf 1044946171204460618) (lf 139103322218715) (lf 139103322218715)) (node (lf 139104664395965) (lf 990883183661023270) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 120957017735316) (lf 7896071233846752313360) (lf 120957017735316) (lf 120957017735316)) (node (lf 141300197728441) (lf 105013292957716) (lf 141300197728441) (lf 141300197728441)) (node (lf 7047274567) (lf 6936723444023752441864) (lf 7047274567) (lf 7047274567)) (node (lf 3244301) (lf 936849882931986480) (lf 3244301) (lf 3244301)))) (node (node (node (lf 13221666949) (lf 3440987) (lf 8117414170323392626744) (lf 13221666949)) (node (lf 57728186064937) (lf 9298023796645367906344) (lf 57728186064937) (lf 57728186064937)) (node (lf 100949364644900102929465358) (lf 114354578513968) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 8255332435) (lf 134148203610124) (lf 8255332435) (lf 8255332435))) (node (node (lf 5301985295) (lf 981891930814890000) (lf 8707755023276515573828) (lf 5301985295)) (node (lf 133053122240658) (lf 8043708263219759530048) (lf 133053122240658) (lf 133053122240658)) (node (lf 12544308438262711205908) (lf 1099000917242314812) (lf 12544308438262711205908) (lf 12544308438262711205908)) (node (lf 141303956283625) (lf 6936804515414115024916) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 14429642887) (lf 1117005970372755534) (lf 14429642887) (lf 14429642887)) (node (lf 9150449853405433495704) (lf 1062924286098661384) (lf 9150449853405433495704) (lf 9150449853405433495704)) (node (lf 1827023) (lf 1062963868517261392) (lf 1827023) (lf 1827023)) (node (lf 2105591) (lf 8560136018197622521894) (lf 2105591) (lf 2105591))) (node (node (lf 1319067) (lf 6420223625954293252120) (lf 1319067) (lf 1319067)) (node (lf 1876165) (lf 81370236518420) (lf 1876165) (lf 1876165)) (node (lf 8121032807) (lf 6936777487219280986120) (lf 8121032807) (lf 8121032807)) (node (lf 3326247) (lf 945863679390810160) (lf 3326247) (lf 3326247)))) (node (node (node (lf 7305658333200028598407) (lf 3342691) (lf 7748569360841078079544) (lf 7305658333200028598407)) (node (lf 10994736874783047434250) (lf 8264961095818015064110) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 53331750412305) (lf 129749620613168) (lf 53331750412305) (lf 53331750412305)) (node (lf 8389566579) (lf 107758045659148) (lf 8389566579) (lf 8389566579))) (node (node (lf 44533509398541) (lf 878297596123529256) (lf 8707908145663846449220) (lf 44533509398541)) (node (lf 1499191) (lf 9150548944137946316878) (lf 1499191) (lf 1499191)) (node (lf 9076798001593970114710) (lf 1044942878508122180) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16980599027) (lf 7674728321559367811092) (lf 16980599027) (lf 16980599027))) (node (node (lf 101715094462601) (lf 7895891089861657165840) (lf 101715094462601) (lf 101715094462601)) (node (lf 9224227824150619963546) (lf 103360468844556) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 876647) (lf 127558314950744) (lf 876647) (lf 876647)) (node (lf 8658067577) (lf 8707908129171172032550) (lf 8658067577) (lf 8658067577))) (node (node (lf 2214797329) (lf 7084369463003828371480) (lf 2214797329) (lf 2214797329)) (node (lf 15638077639) (lf 860290894061338662) (lf 15638077639) (lf 15638077639)) (node (lf 7181262891) (lf 7748479262460251439112) (lf 7181262891) (lf 7181262891)) (node (lf 3359031) (lf 1098989367538040880) (lf 3359031) (lf 3359031)))) (node (node (node (lf 9731907717) (lf 3506545) (lf 8707908139066776682552) (lf 9731907717)) (node (lf 61026049810471) (lf 8265105211006091182126) (lf 61026049810471) (lf 61026049810471)) (node (lf 63228026183699) (lf 1044940128856637490) (lf 63228026183699) (lf 63228026183699)) (node (lf 8121147507) (lf 1044956066809085964) (lf 8121147507) (lf 8121147507))) (node (node (lf 5570453523) (lf 819750794189783086) (lf 990906273405534288) (lf 5570453523)) (node (lf 3825655849) (lf 12818571312) (lf 3825655849) (lf 3825655849)) (node (lf 121510733439179) (lf 1004423676470984774) (lf 121510733439179) (lf 121510733439179)) (node (lf 68727329366109) (lf 9002956945263654748180) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 1269899) (lf 7084333429808762830864) (lf 1269899) (lf 1269899)) (node (lf 1564735) (lf 6376062988) (lf 1564735) (lf 1564735)) (node (lf 7852597349) (lf 1099008059235991647) (lf 7852597349) (lf 7852597349)) (node (lf 1157563659344150720) (lf 936842186887659562) (lf 1157563659344150720) (lf 1157563659344150720))) (node (node (lf 319523) (lf 8265069170114444247064) (lf 319523) (lf 319523)) (node (lf 12175328519692063694914) (lf 105014769352746) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 1941739) (lf 9002947931467330224136) (lf 1941739) (lf 1941739)) (node (lf 3547567) (lf 1044956066809086000) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1597587) (lf 3211601) (lf 8707800049377184710706) (lf 1597587)) (node (lf 1035927981531660455) (lf 8264961092519480180776) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 15906513093) (lf 105015306240048) (lf 15906513093) (lf 15906513093)) (node (lf 7315529777) (lf 1044926379994693644) (lf 7315529777) (lf 7315529777))) (node (node (lf 909820593553129611) (lf 3506559) (lf 9002947960054632546364) (lf 909820593553129611)) (node (lf 1466419) (lf 7600923351756606799930) (lf 1466419) (lf 1466419)) (node (lf 7852417045) (lf 1062954527768805432) (lf 7852417045) (lf 7852417045)) (node (lf 66528305946681) (lf 936830091722620948) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 1677910023) (lf 1135014320964337722) (lf 1099008059235991640) (lf 1677910023)) (node (lf 136902151184567) (lf 936823495659749384) (lf 136902151184567) (lf 136902151184567)) (node (lf 16980353243) (lf 1098989372571549770) (lf 16980353243) (lf 16980353243)) (node (lf 9445872510601273245884) (lf 6789203551122010554406) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 120958896832660) (lf 9298023783451228373008) (lf 120958896832660) (lf 120958896832660)) (node (lf 1153027620231119008) (lf 828743701672427540) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 6912794663) (lf 6789167505832317108232) (lf 6912794663) (lf 6912794663)) (node (lf 3457297) (lf 1044936275599491120) (lf 3457297) (lf 3457297)))) (node (node (node (lf 2617319431) (lf 3318163) (lf 7674728341350577111096) (lf 2617319431)) (node (lf 11342766217) (lf 8265105207707556298792) (lf 11342766217) (lf 11342766217)) (node (lf 114912858267791) (lf 115461539381296) (lf 114912858267791) (lf 114912858267791)) (node (lf 16846332147) (lf 1098976173398310924) (lf 16846332147) (lf 16846332147))) (node (node (lf 13892722831) (lf 756688302966595608) (lf 8707800059272789360708) (lf 13892722831)) (node (lf 3825623061) (lf 8043744292016778559552) (lf 3825623061) (lf 3825623061)) (node (lf 65426781003847) (lf 909834889686761540) (lf 65426781003847) (lf 65426781003847)) (node (lf 1153058410315284712) (lf 7748461254658811691028) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 31337759285257) (lf 1008926176385433690) (lf 31337759285257) (lf 31337759285257)) (node (lf 67623924949035) (lf 1099000913752653832) (lf 67623924949035) (lf 67623924949035)) (node (lf 106389051217826615441096736) (lf 115455096979538) (lf 106389051217826615441096736) (lf 106389051217826615441096736)) (node (lf 2056439) (lf 8560172046994641551398) (lf 2056439) (lf 2056439))) (node (node (lf 1826977) (lf 7895963151853741735960) (lf 1826977) (lf 1826977)) (node (lf 12027664488512300269574) (lf 1044916484390510612) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 8121032745) (lf 7305739390291907379208) (lf 8121032745) (lf 8121032745)) (node (lf 3309867) (lf 1062957271447273520) (lf 3309867) (lf 3309867)))) (node (node (node (lf 13745036271621) (lf 3309929) (lf 8707800052675719594040) (lf 13745036271621)) (node (lf 15772016811) (lf 8264979110216524578862) (lf 15772016811) (lf 15772016811)) (node (lf 1712335) (lf 134155384815664) (lf 1712335) (lf 1712335)) (node (lf 991349) (lf 936857579513495564) (lf 991349) (lf 991349))) (node (node (lf 82209907429036952849072136) (lf 864783491727163427) (lf 9002947965552190685254) (lf 82209907429036952849072136)) (node (lf 93694038668630720082395158) (lf 9298140911126400680014) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 66526963769431) (lf 1062957271447494724) (lf 66526963769431) (lf 66526963769431)) (node (lf 16846315739) (lf 8560172037099036901396) (lf 16846315739) (lf 16846315739))) (node (node (lf 101715631349897) (lf 9297843639466133225488) (lf 101715631349897) (lf 101715631349897)) (node (lf 68723839311931) (lf 122608700391436) (lf 68723839311931) (lf 68723839311931)) (node (lf 1925349) (lf 134148203937855) (lf 1925349) (lf 1925349)) (node (lf 1056889) (lf 909820588183650346) (lf 1056889) (lf 1056889))) (node (node (lf 6509830161) (lf 9297978751853001097240) (lf 6509830161) (lf 6509830161)) (node (lf 14027366537) (lf 909832139229970470) (lf 14027366537) (lf 14027366537)) (node (lf 15906726059) (lf 9002857859474782650376) (lf 15906726059) (lf 15906726059)) (node (lf 3359035) (lf 1044949469739221040) (lf 3359035) (lf 3359035)))) (node (node (node (lf 92919001391241) (lf 3408249) (lf 7748515319844572790844) (lf 92919001391241)) (node (lf 131403384971431) (lf 9298140893534214635566) (lf 131403384971431) (lf 131403384971431)) (node (lf 133605092909203) (lf 1062947375842844722) (lf 133605092909203) (lf 133605092909203)) (node (lf 7986896951) (lf 1099008059235991564) (lf 7986896951) (lf 7986896951))) (node (node (lf 14161191059) (lf 927848737299611694) (lf 8707854109065387671632) (lf 14161191059)) (node (lf 66524816023607) (lf 860280996443275272) (lf 66524816023607) (lf 66524816023607)) (node (lf 9224371956933029675210) (lf 1062958370959122502) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 114852675792889672658419804) (lf 1098959680724205588) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 14698111123) (lf 9150368766067990708240) (lf 14698111123) (lf 14698111123)) (node (lf 516143) (lf 127556167467020) (lf 516143) (lf 516143)) (node (lf 7852564549) (lf 828737101985054728) (lf 7852564549) (lf 7852564549)) (node (lf 3219847) (lf 828760191729549360) (lf 3219847) (lf 3219847))) (node (node (lf 1876137) (lf 8265105198911463276568) (lf 1876137) (lf 1876137)) (node (lf 14698537163) (lf 1004403883382341674) (lf 14698537163) (lf 14698537163)) (node (lf 909419) (lf 1044909887320686600) (lf 909419) (lf 909419)) (node (lf 3293509) (lf 1099005860212703280) (lf 3293509) (lf 3293509)))))) (node (node (node (node (node (lf 90119) (lf 3260743) (lf 8560118010396182773810) (lf 90119)) (node (lf 88858040197222780681601030) (lf 9150593950447406153752) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 15772246155) (lf 1004413778987139114) (lf 15772246155) (lf 15772246155)) (node (lf 16040943823) (lf 9003056017858387312648) (lf 16040943823) (lf 16040943823))) (node (node (lf 1138699) (lf 3187075) (lf 7674737350748855124028) (lf 1138699)) (node (lf 1071961176664227982) (lf 7600923349557583544374) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1089990970752647314) (lf 882810542673657912) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 16712130743) (lf 8707610881700160389140) (lf 16712130743) (lf 16712130743))) (node (node (lf 14161436819) (lf 1135002771931029550) (lf 990907372917162066) (lf 14161436819)) (node (lf 4362543129) (lf 860288693024784392) (lf 4362543129) (lf 4362543129)) (node (lf 1810525) (lf 1004418179181199434) (lf 1810525) (lf 1810525)) (node (lf 139105067245789) (lf 8560054953404329705510) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 14832328853) (lf 9297978747454954586128) (lf 14832328853) (lf 14832328853)) (node (lf 1581121) (lf 129757338238988) (lf 1581121) (lf 1581121)) (node (lf 16443613413) (lf 666607514862911496) (lf 16443613413) (lf 16443613413)) (node (lf 3178761) (lf 1044932977064558640) (lf 3178761) (lf 3178761)))) (node (node (node (lf 4630585349) (lf 3424597) (lf 8707908135768241799218) (lf 4630585349)) (node (lf 31339370061863) (lf 9150422822457658785832) (lf 31339370061863) (lf 31339370061863)) (node (lf 129756332376260) (lf 122608163455024) (lf 129756332376260) (lf 129756332376260)) (node (lf 13577380159482652917808) (lf 107756703318028) (lf 13577380159482652917808) (lf 13577380159482652917808))) (node (node (lf 147335631970308) (lf 878297594512916496) (lf 1044938474623008828) (lf 147335631970308)) (node (lf 7717937171) (lf 9298023806540972556346) (lf 7717937171) (lf 7717937171)) (node (lf 5973254165) (lf 936852082962071612) (lf 5973254165) (lf 5973254165)) (node (lf 113643749955258445950812216) (lf 1062930883168043028) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 10268893331) (lf 981891934036115520) (lf 10268893331) (lf 10268893331)) (node (lf 136902151184553) (lf 122604674023432) (lf 136902151184553) (lf 136902151184553)) (node (lf 794719) (lf 122609505861712) (lf 794719) (lf 794719)) (node (lf 1007735) (lf 828753596807315494) (lf 1007735) (lf 1007735))) (node (node (lf 221207) (lf 8265105194513416765456) (lf 221207) (lf 221207)) (node (lf 680003) (lf 882786897200971796) (lf 680003) (lf 680003)) (node (lf 16040911047) (lf 936823494652854280) (lf 16040911047) (lf 16040911047)) (node (lf 3359007) (lf 945859281344233520) (lf 3359007) (lf 3359007)))) (node (node (node (lf 11208302727) (lf 3490145) (lf 8707746009480191049784) (lf 11208302727)) (node (lf 12416524425) (lf 9298140890235679752232) (lf 12416524425) (lf 12416524425)) (node (lf 8781650092566125297862) (lf 120959097602096) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16846315731) (lf 1098979471933243404) (lf 16846315731) (lf 16846315731))) (node (node (lf 13892968591) (lf 864774695634100248) (lf 8707809066472044118084) (lf 13892968591)) (node (lf 4094107669) (lf 9150566950839874437184) (lf 4094107669) (lf 4094107669)) (node (lf 135804116164807) (lf 945863686705791044) (lf 135804116164807) (lf 135804116164807)) (node (lf 1153058410180968632) (lf 9002839851673342902292) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 84628054144109948558278664) (lf 1135043458626453624) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 103916399648923) (lf 12818186252) (lf 103916399648923) (lf 103916399648923)) (node (lf 1013431976714698912) (lf 1062964968028889170) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 2023647) (lf 8560226090190170095654) (lf 2023647) (lf 2023647))) (node (node (lf 1237135) (lf 6715398552731947221016) (lf 1237135) (lf 1237135)) (node (lf 13893165191) (lf 1099000914557960212) (lf 13893165191) (lf 13893165191)) (node (lf 15638241449) (lf 8117396129536604045320) (lf 15638241449) (lf 15638241449)) (node (lf 3178801) (lf 1062958370958917680) (lf 3178801) (lf 3178801)))) (node (node (node (lf 9740061028098481635332) (lf 3342701) (lf 990893079266000952) (lf 9740061028098481635332)) (node (lf 1053944579064422538) (lf 8043645202929371578414) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 1843409) (lf 1004406082942500914) (lf 1843409) (lf 1843409)) (node (lf 1135043461982863588) (lf 1098992666072973324) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 114359947894926) (lf 1008898681950502947) (lf 1044946171204403274) (lf 114359947894926)) (node (lf 7010591510958326464662) (lf 9298140915524447191126) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 8120901657) (lf 909835989198389318) (lf 8120901657) (lf 8120901657)) (node (lf 9298289549712696230074) (lf 936830092259754004) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 828750302635278472) (lf 7600815242275805528080) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 139101174472891) (lf 114362027737100) (lf 139101174472891) (lf 139101174472891)) (node (lf 1892547) (lf 1062970465587028060) (lf 1892547) (lf 1892547)) (node (lf 8657838145) (lf 1098971775351783466) (lf 8657838145) (lf 8657838145))) (node (node (lf 1843361) (lf 7600923333064909127704) (lf 1843361) (lf 1843361)) (node (lf 1044949476048404616) (lf 990896932522786854) (lf 1044949476048404616) (lf 1044949476048404616)) (node (lf 15772246187) (lf 8707745983091911983112) (lf 15772246187) (lf 15772246187)) (node (lf 3350935) (lf 1044950569250865200) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1204357) (lf 3195211) (lf 8560136024794692288562) (lf 1204357)) (node (lf 96218610196615) (lf 7084333443002902364200) (lf 96218610196615) (lf 96218610196615)) (node (lf 14027415749) (lf 105014769680426) (lf 14027415749) (lf 14027415749)) (node (lf 16040714415) (lf 846758097832804364) (lf 16040714415) (lf 16040714415))) (node (node (lf 2885902347) (lf 3416479) (lf 8117477222917199183932) (lf 2885902347)) (node (lf 4362477615) (lf 8265069186607118663734) (lf 4362477615) (lf 4362477615)) (node (lf 7852466259) (lf 1004413779926663224) (lf 7852466259) (lf 7852466259)) (node (lf 16577781943) (lf 8707628896098669903892) (lf 16577781943) (lf 16577781943))) (node (node (lf 1677893637) (lf 1008913531129298998) (lf 9003002015344788996178) (lf 1677893637)) (node (lf 8120639513) (lf 882780300131205128) (lf 8120639513) (lf 8120639513)) (node (lf 8389402717) (lf 990902975072010314) (lf 8389402717) (lf 8389402717)) (node (lf 141304224719037) (lf 891803990382477350) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 14832607393) (lf 9150422809263519252496) (lf 14832607393) (lf 14832607393)) (node (lf 96718788228421268288241696) (lf 860278798225293332) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 2007269) (lf 8559955857719852957704) (lf 2007269) (lf 2007269)) (node (lf 3326217) (lf 882806686598234160) (lf 3326217) (lf 3326217)))) (node (node (node (lf 10000343173) (lf 3490135) (lf 7674692312553558081592) (lf 10000343173)) (node (lf 57728185999399) (lf 8043645199630836695080) (lf 57728185999399) (lf 57728185999399)) (node (lf 1695823) (lf 108864469516336) (lf 1695823) (lf 1695823)) (node (lf 7852679219) (lf 120952453464076) (lf 7852679219) (lf 7852679219))) (node (node (lf 3154255887) (lf 878307490117713936) (lf 8707908141265799938108) (lf 3154255887)) (node (lf 133603213598867) (lf 8265123232001670463546) (lf 133603213598867) (lf 133603213598867)) (node (lf 7852498965) (lf 1044940129527726140) (lf 7852498965) (lf 7852498965)) (node (lf 136905775554793) (lf 801722103438393364) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 12282159251) (lf 1116999922857476160) (lf 12282159251) (lf 12282159251)) (node (lf 1116998273120780456) (lf 1044909887320743944) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 1843423) (lf 1044949469739343952) (lf 1843423) (lf 1843423)) (node (lf 974943) (lf 7231970444888118886438) (lf 974943) (lf 974943))) (node (node (lf 778263) (lf 9150593946049359642640) (lf 778263) (lf 778263)) (node (lf 1728707) (lf 945837291984273428) (lf 1728707) (lf 1728707)) (node (lf 15503777959) (lf 1062924286098276360) (lf 15503777959) (lf 15503777959)) (node (lf 3211559) (lf 1062952873400696880) (lf 3211559) (lf 3211559)))) (node (node (node (lf 11208417415) (lf 3195235) (lf 909828285704781880) (lf 11208417415)) (node (lf 1044936279962468488) (lf 6863008546213539004462) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 8781650092016033906830) (lf 127550328922160) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 2007157) (lf 1062952873400696844) (lf 2007157) (lf 2007157))) (node (node (lf 18143082815497) (lf 1008913529116033048) (lf 1062957271447437380) (lf 18143082815497)) (node (lf 1387172460931514418) (lf 9298276011418640646208) (lf 1387172460931514418) (lf 1387172460931514418)) (node (lf 999917328870719638) (lf 122608700555332) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 8389615675) (lf 8560136008302017871892) (lf 8389615675) (lf 8389615675))) (node (node (lf 84628054252200188107194376) (lf 6862873421732043227152) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 7010609527555859234970) (lf 105015708942348) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 843877) (lf 122610311200856) (lf 843877) (lf 843877)) (node (lf 1827007) (lf 9002956955159259398182) (lf 1827007) (lf 1827007))) (node (node (lf 1826959) (lf 9150368770466037219352) (lf 1826959) (lf 1826959)) (node (lf 14027382981) (lf 860285396503117862) (lf 14027382981) (lf 14027382981)) (node (lf 8255283307) (lf 7231970428395444469768) (lf 8255283307) (lf 8255283307)) (node (lf 3375413) (lf 990902974870536240) (lf 3375413) (lf 3375413)))) (node (node (node (lf 92919001325703) (lf 3441009) (lf 8560280143281303289912) (lf 92919001325703)) (node (lf 15839232170) (lf 8265069182209072152622) (lf 15839232170) (lf 15839232170)) (node (lf 7718264915) (lf 936846585403932722) (lf 7718264915) (lf 7718264915)) (node (lf 138554908754148) (lf 127550328864780) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 3422724115) (lf 1134999473396146216) (lf 8117513262709334491216) (lf 3422724115)) (node (lf 9076653868811560468630) (lf 9298167939321234718810) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 104576584825608357357961290) (lf 108858027212870) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 68727732019261) (lf 945837291514511380) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 6107127827) (lf 9297915697060171284496) (lf 6107127827) (lf 6107127827)) (node (lf 16980123837) (lf 115455096930316) (lf 16980123837) (lf 16980123837)) (node (lf 1089999768121016514) (lf 1062977062656868447) (lf 1089999768121016514) (lf 1089999768121016514)) (node (lf 17249018081) (lf 8117414162626811232298) (lf 17249018081) (lf 17249018081))) (node (node (lf 12953329809) (lf 9150449835259330035736) (lf 12953329809) (lf 12953329809)) (node (lf 1663051) (lf 1062954526560845862) (lf 1663051) (lf 1663051)) (node (lf 8389501029) (lf 8117504215927661133832) (lf 8389501029) (lf 8389501029)) (node (lf 3473729) (lf 127550328864816) (lf 3473729) (lf 3473729))))) (node (node (node (node (lf 1597575) (lf 3359055) (lf 9002893911361545863218) (lf 1597575)) (node (lf 100617059360903) (lf 9150368779262130241576) (lf 100617059360903) (lf 100617059360903)) (node (lf 15906463941) (lf 1062972119015325738) (lf 15906463941) (lf 15906463941)) (node (lf 8657936489) (lf 828753594659684364) (lf 8657936489) (lf 8657936489))) (node (node (lf 11476885643) (lf 3359103) (lf 8117504244514963456060) (lf 11476885643)) (node (lf 3288670225) (lf 9298140897932261146678) (lf 3288670225) (lf 3288670225)) (node (lf 6241804309) (lf 122607895248952) (lf 6241804309) (lf 6241804309)) (node (lf 66528440295513) (lf 846758097833033748) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 83572884127876) (lf 927848738104918074) (lf 1098999263142838360) (lf 83572884127876)) (node (lf 66524279021593) (lf 909832137216704520) (lf 66524279021593) (lf 66524279021593)) (node (lf 15101305051) (lf 1044957722653294666) (lf 15101305051) (lf 15101305051)) (node (lf 9445872513900345131196) (lf 1044926379994775590) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 990895282853200020) (lf 8043645186436697161744) (lf 990895282853200020) (lf 990895282853200020)) (node (lf 869299194305118368) (lf 122605479002132) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 7047274535) (lf 7231871349203642138632) (lf 7047274535) (lf 7047274535)) (node (lf 3293453) (lf 945857082320945200) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1613957) (lf 3490139) (lf 8560136028093227171896) (lf 1613957)) (node (lf 57727649128457) (lf 8265069178910537269288) (lf 57727649128457) (lf 57727649128457)) (node (lf 100949364644900102929432590) (lf 114362027737136) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 8255332403) (lf 828760191729549324) (lf 8255332403) (lf 8255332403))) (node (node (lf 9731956875) (lf 1008913528579162128) (lf 8707773037675025088580) (lf 9731956875)) (node (lf 133053390676114) (lf 8265069192104676802624) (lf 133053390676114) (lf 133053390676114)) (node (lf 12544308438262711091220) (lf 891820491177246788) (lf 12544308438262711091220) (lf 12544308438262711091220)) (node (lf 141303956283577) (lf 7231952420594004721684) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 14429905047) (lf 1135020368882270286) (lf 14429905047) (lf 14429905047)) (node (lf 1116998273120665752) (lf 1062972116733624328) (lf 1116998273120665752) (lf 1116998273120665752)) (node (lf 1843297) (lf 1062972121565462608) (lf 1843297) (lf 1843297)) (node (lf 2105583) (lf 7674728331454972461094) (lf 2105583) (lf 2105583))) (node (node (lf 1319063) (lf 6715371531134182948888) (lf 1319063) (lf 1319063)) (node (lf 1613957) (lf 122605479329812) (lf 1613957) (lf 1613957)) (node (lf 7047274537) (lf 9002812823478508863496) (lf 7047274537) (lf 7047274537)) (node (lf 3162411) (lf 107758045659184) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1122313) (lf 3178857) (lf 936849883469054008) (lf 1122313)) (node (lf 10994736881380117200906) (lf 9150404811357684154414) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 5436465169) (lf 129757338239024) (lf 5436465169) (lf 5436465169)) (node (lf 8389599349) (lf 1044942872669356044) (lf 8389599349) (lf 8389599349))) (node (node (lf 44533509398537) (lf 837761893560287267) (lf 9003056050843736145988) (lf 44533509398537)) (node (lf 31339772796967) (lf 9298122896727891165262) (lf 31339772796967) (lf 31339772796967)) (node (lf 6510288983) (lf 1044942872669577284) (lf 6510288983) (lf 6510288983)) (node (lf 16980599019) (lf 7748515297854340235284) (lf 16980599019) (lf 16980599019))) (node (node (lf 88520954912905) (lf 8043465042451602014224) (lf 88520954912905) (lf 88520954912905)) (node (lf 9224227823600260169882) (lf 122608163454988) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 942115) (lf 129755190755416) (lf 942115) (lf 942115)) (node (lf 1056893) (lf 9003056034351061729318) (lf 1056893) (lf 1056893))) (node (node (lf 4362346521) (lf 7896026202248525037592) (lf 4362346521) (lf 4362346521)) (node (lf 14027382921) (lf 1004406082137194534) (lf 14027382921) (lf 14027382921)) (node (lf 16040960235) (lf 846751502642413576) (lf 16040960235) (lf 16040960235)) (node (lf 3424567) (lf 945870276460675120) (lf 3424567) (lf 3424567)))) (node (node (node (lf 92919001325701) (lf 3539313) (lf 9003056044246666379320) (lf 92919001325701)) (node (lf 91277957943850287122169870) (lf 9150548926545760272430) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 102158438020456222074355730) (lf 1044932977064927282) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 8121147479) (lf 1098999263142838284) (lf 8121147479) (lf 8121147479))) (node (node (lf 10134659219) (lf 864786790262095907) (lf 1044949469739286608) (lf 10134659219)) (node (lf 3825655833) (lf 105012487356424) (lf 3825655833) (lf 3825655833)) (node (lf 138003542139091) (lf 1044943978019749958) (lf 138003542139091) (lf 138003542139091)) (node (lf 68727329366077) (lf 990873288056700948) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 1532059) (lf 7895990169053459496976) (lf 1532059) (lf 1532059)) (node (lf 532543) (lf 14965997580) (lf 532543) (lf 532543)) (node (lf 7047258181) (lf 1099008066416705644) (lf 7047258181) (lf 7047258181)) (node (lf 3162371) (lf 8560226092389193351210) (lf 3162371) (lf 3162371))) (node (node (lf 352291) (lf 9150512885654113337368) (lf 352291) (lf 352291)) (node (lf 12175256455500754599946) (lf 122606955397162) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 1941733) (lf 945830694444744712) (lf 1941733) (lf 1941733)) (node (lf 3178821) (lf 1062970465587003440) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 873778601320824964) (lf 3244369) (lf 9002947954557074407474) (lf 873778601320824964)) (node (lf 1035923583082487942) (lf 9150404808059149271080) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 15906611409) (lf 122607492284464) (lf 15906611409) (lf 15906611409)) (node (lf 7047094321) (lf 93461709930508) (lf 7047094321) (lf 7047094321))) (node (node (lf 1206973497100812292) (lf 3539327) (lf 945859281747066940) (lf 1206973497100812292)) (node (lf 3959873587) (lf 7896071256936496496698) (lf 3959873587) (lf 3959873587)) (node (lf 6241853509) (lf 1062972119954849848) (lf 6241853509) (lf 6241853509)) (node (lf 70926621024345) (lf 945837291111579668) (lf 70926621024345) (lf 70926621024345))) (node (node (lf 3691192343) (lf 927847081589604387) (lf 9003074085033454960744) (lf 3691192343)) (node (lf 101717107875993) (lf 945830694914506760) (lf 101717107875993) (lf 101717107875993)) (node (lf 16980386013) (lf 1098989367538212938) (lf 16980386013) (lf 16980386013)) (node (lf 1056891) (lf 9002812839971183280166) (lf 1056891) (lf 1056891))) (node (node (lf 270363) (lf 7896134284241535614992) (lf 270363) (lf 270363)) (node (lf 1597507) (lf 1004403881905946644) (lf 1597507) (lf 1597507)) (node (lf 16040927463) (lf 828737101985349640) (lf 16040927463) (lf 16040927463)) (node (lf 3490065) (lf 1062950674377408560) (lf 3490065) (lf 3490065)))) (node (node (node (lf 4764803079) (lf 3375457) (lf 7748515317645549535288) (lf 4764803079)) (node (lf 15637749927) (lf 9150548923247225389096) (lf 15637749927) (lf 15637749927)) (node (lf 131405532717255) (lf 122609640030256) (lf 131405532717255) (lf 131405532717255)) (node (lf 16443662547) (lf 846777889042399244) (lf 16443662547) (lf 16443662547))) (node (node (lf 11745222795) (lf 756688304778575896) (lf 9002947964452679057476) (lf 11745222795)) (node (lf 7852204083) (lf 8265105220901695832128) (lf 7852204083) (lf 7852204083)) (node (lf 103367511432038939215151174) (lf 909834883244310596) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 9445854497302812360888) (lf 828743701202665492) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 48929945329673) (lf 1117012567442522202) (lf 48929945329673) (lf 48929945329673)) (node (lf 94905178124558541550665770) (lf 81370235961356) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 106390194929471084095537184) (lf 122609640079442) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 2056431) (lf 8707745999584586399782) (lf 2056431) (lf 2056431))) (node (node (lf 1269911) (lf 8043537104443686584344) (lf 1269911) (lf 1269911)) (node (lf 12027736546106338197510) (lf 1044957719029415956) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 13282196222757368004648) (lf 7453313342881852227592) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3326251) (lf 1098986069003108400) (lf 3326251) (lf 3326251)))) (node (node (node (lf 22541129293829) (lf 3342697) (lf 9002947957855609290808) (lf 22541129293829)) (node (lf 12550758539) (lf 9150422825756193669166) (lf 12550758539) (lf 12550758539)) (node (lf 15101206735) (lf 860288695843356722) (lf 15101206735) (lf 15101206735)) (node (lf 8389566565) (lf 945870276460675084) (lf 8389566565) (lf 8389566565))) (node (node (lf 82209907429036952849055752) (lf 878307491728326696) (lf 9003074066341757288518) (lf 82209907429036952849055752)) (node (lf 93696104730989123407855638) (lf 9150593980134220103758) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 53332287348761) (lf 1062972120760156228) (lf 53332287348761) (lf 53332287348761)) (node (lf 16846315707) (lf 8707745989688981749780) (lf 16846315707) (lf 16846315707))) (node (node (lf 6789122479188201341064) (lf 6420223621556246741008) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 8389107771) (lf 108864469516300) (lf 8389107771) (lf 8389107771)) (node (lf 1990885) (lf 134153237332056) (lf 1990885) (lf 1990885)) (node (lf 8658034785) (lf 936842186350526506) (lf 8658034785) (lf 8658034785))) (node (node (lf 6510092321) (lf 7084387477402337886232) (lf 6510092321) (lf 6510092321)) (node (lf 15637979273) (lf 936839988334166054) (lf 15637979273) (lf 15637979273)) (node (lf 16040943819) (lf 7674728314962298044424) (lf 16040943819) (lf 16040943819)) (node (lf 3391803) (lf 1062963868517138480) (lf 3391803) (lf 3391803)))) (node (node (node (lf 10268844169) (lf 3424633) (lf 882808886963765308) (lf 10268844169)) (node (lf 131403384971407) (lf 9150593962542034059310) (lf 131403384971407) (lf 131403384971407)) (node (lf 133605361344659) (lf 1062972119552196658) (lf 133605361344659) (lf 133605361344659)) (node (lf 7986667575) (lf 747678905225494548) (lf 7986667575) (lf 7986667575))) (node (node (lf 12013723795) (lf 963877534318641198) (lf 9003002014245277368400) (lf 12013723795)) (node (lf 31339772715033) (lf 105012487651336) (lf 31339772715033) (lf 31339772715033)) (node (lf 8191345281055680184474) (lf 1062972120894373958) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 114852675792889672658419772) (lf 9003001981259928535060) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 12550627467) (lf 9297942718657935556624) (lf 12550627467) (lf 12550627467)) (node (lf 1581247) (lf 127550328922124) (lf 1581247) (lf 1581247)) (node (lf 15906709733) (lf 846751500762972168) (lf 15906709733) (lf 15906709733)) (node (lf 3227907) (lf 846774590507466800) (lf 3227907) (lf 3227907))) (node (node (lf 15302197380) (lf 9150548914451132366872) (lf 15302197380) (lf 15302197380)) (node (lf 15772278987) (lf 882810541734133802) (lf 15772278987) (lf 15772278987)) (node (lf 909415) (lf 1062924286098604040) (lf 909415) (lf 909415)) (node (lf 3342661) (lf 1099008059235991600) (lf 3342661) (lf 3342661)))))))
set_option maxRecDepth 524288 in
private def p32334 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x49860f5839aa4bf012c92d821e8d8f011c363525d80a616bc1e6525b818602fc00f525987061a1c09582eaa4af149c3b3853ea4ab495424784a9094a3b5a92ad255093a126476c52559dde12c48604485875e1212740ce811e7612c47414e81895212947405253825a48fa91dc1df247549460b886d308da13c22a1c5270a85493e27184d91479493627384e309b227f2925c38302560b9a924c84310ff220443f52478b4a172a922c02f0109490e77090d109224322242c64b090949060ba8192a47f14cc34683c909a548f65e38d4b09363392242c107090948ee29387670a7e46bc1c85239875a179c2b75237940e292403089aea46b14bc0f6876b0a910d4e1c08352a46706d40df815ea46300c402380848f7f174c045855904aa21543f387bea45f27fc892846d15d148b607e8486a457004400b8084a45300540425227808e0882912c5310a661202911c5ad0b521d42910c29114d5487e1d780fd0909487636d8352a4370ebc24252198b2a00fc2df8067242f21743c6c83d0f1918ce2d2821c8b3702bc13c42d98b3618cc16c855904161e1442a435587020d5290ac1770331484e3aa86590e0148460f180e6850f0e14143520f86fe07941cb520da3fa4812905c5770b7d094e0fb808b04a542de2e985d5216d482614186098c1a18242b7520781a22522902c1f70116095a901c3ed07d210ec1e6520187da45041f4439d8ee60e728ffc23b05d6088a8fec7b70f2147ee8fd8d9f01a6388a8fdc0d501ae35f28fcce951b3e04fc7cc51f78e7a1ccc3624fbb8eae1c02786cf0d04623eea8fac12d09a145a61d285d522d247ba8f9c1b5037e05828f8c3810c7a19041a851ef83ee024412b47fd907a1ff28f6c1b5037e059a8f5c591006e07fa8f4c58f0cd1452e38a866a8dcf158c2b286e68f8316bc8a547bb89c614fa3cec76d0e31048e22c81dd0ec6149c301837d015e0ce441f8845113221cc3d387c1112e1e7443891e504f2036c06e86250c4e09442cb803d0116008c2e9857304ae1ef43dd883d10f21e0442887b10012156410581230cfa06cc398816b0d920d528f3c77303e60e6a8f2c60306fa0a440578276a3c702ec073437186e21db41cd51e18eb60e3a8efc5270ec611642a051dd83de0e6a8edc3a10af60eca8cfc08b233d21662bc8858a37f46fc3b48750a3b30eac29a8533079905a63b98168a3af1acc35d875081d7024412a40e581d606e407251d5806607fa2a6c28b052a25d20b4c52f03e615320b2c165036e05a2244c10709110b7e1bd82dea3a71e243fc51d1804e008c72851ad86ee46b28e7c027076547361d5804d018e0f328e5c2e12295472600f9151055a0baa8e3c7e9238b22643e051c38376073407151c1825a059a8dfc6d70daa15ba8dec5df0c2146ee1bf8771063a0e728dcc37f073946de2c086b90b9546d6301828b0c4d112e29a80c7089546ce28e83730e3546c629381df235a15048d7c7f1108f212442351ad83be0e4a8d5c12b03d60c6c0b351a98da605c41a051a78a620e043728750a34b192c08382b4833b18ec2b786830cd9066e0cd81b5033946762ac919d0be1468e2ce804107811e264448788a33346642c290688d8f014c1f446c38d8e1cd436151a18dea17c28cfc02301a602828cec861110e21328cdc1e102c546662c5906b0c363e628cbc3b30be21fec431c87910c54656348813705d5203640688870fed464e6e280d11f3146460ab815103a1463e348813709a1463640688870f21462e35786b50ea146263d288491105461e0dc81b7050e1d1417651858a5e15328c1c5a504860b8c8c0c04f044145fe2e885f0a2fb050c34e895aa2f715bc308863d0ea145ce07c80f703a145be2cb91730f5b16fc8b787ac8897183c2255179870a183c143471d870a0a1238dc71b0e661c728bbc53508951ed62c2858f21ad1e163c287b4a2eb1ecc404c83d101121ae3988627112e22644354801910e20323bcc779100145ce00280010b2e08228b8c80122df221c42b47b7910e1eda8b6c803101d45ae2e9916a90b31bdc2f8477d8efa2162401c77d100545ae43085f0a2d30fe48b3c7830f7945961e88fc0a2c71d5c31347af91121eba72ece2504da38ca140c3850501204e1ed83d11cb91e0e3c18812a2c31ebc44487b8a2bf1d74353515d910e1eb28adc5970b7d456606f9157908a4556439879ca2a704c409a801ea2a304cc097801ea29f04a4093801e87370dfc1cd514d8db205e4280514b80a608828a4c36503ca0e6a1c8c377072119c607d82b48cd719c42af866aa28f451c18482f3060a287a8a3d147151a0bd4519514785f20c3450d5145a28a451c18782f913a9451e8a28a8d05ee27ba8a2c30905e60c1c4ed49ff89ca138c26b89fea287450c245849f207d450e820849320c1450622e83cca27f187c30e9074a27b03ec32082b4a27706dc0df8198a273078489bc12b02cd402e805913720060b0c82f513785920aec80f500ba01640bc15f909ca26b06e40e08198a2671cec399817706a544a689488af052223ea898c28f225f0a644b95027a04e0aec896d12d0c3a18647d6512d9f5e187c8575027a25a3e2430f9026a25b187430c8f86a2570c1c18488d0a2530a3c14c88a6a24f0a3c14c897ca24b449427184d915c5449657684d715c9448e2b6807300f6007a890c1df071d) (ReplayFast.packedGroup 6 0x4c962ae85690cd94c8e0f08198a64302c406d52c78ed64b1a98fc49d02914bfe2c2824923a94bf697f8259073606d40dc92fca63b05cc0ba801ea63705e40cc531989e2123c37e53178b1a19b298ac7350e7a1c62989c79910cd4c468da91dea61f08fc93c530d8d121d42322c6450ea14c2e0f29214a6131c6c089866d003e1b541078719260f1cdc14353058fe2211c2a153038c7619b2980c7590a8149863b69260a5ff0964399873706aa070496c51b5908a21c48aa883f238a0a5c0578603236a166c11880dc82470a4409152fda5b21cfc1aa52fb90d21faa97cc1150226007a97bc76b08ce4b1a97ac52103ce1dcc2a452f3814a16fc3be8792a56f05e495b52f1a5261892977c45d256549d62a1927502994bb68ab8542a5d70bc48a2820d05020a1c12d874525d3454417652e7816a10da972c6e50a094b8e0f58325237107a68a882e680fb01f40f480e0a5c3116414c92a0a5bf04ac175529b8c024a6a96ec3912552036a96dc6df02f60abc1ab52d984b21c7296bc8770c494b5604080e4a5a702ec90852d18372071c0b052cf82560bb2966c047043d4b2e10f82ee8e071c0c2a052c98b4a087a963c1e7258b147c2a552c383ce4612960c1790a054afe3008434a57b17ac21652bb8d9a13ca95cc7e711294ade1fe8502a55b078c95652b588020272959c3fd089545a60f39168a563060c37285028e470f0c2244629878611343a284d28c4718a43918622a55f1d941c852ad817a039a955c46901cd4aa63cf87f0a54f1d9c1c852a5806207fa951c8470f854a863b3929d07214a7e0b2812b065d4a768d78540a53702c421a5299a526189a94bc8710c4d21de3f98876a52b00c49045293a51a150a3d2c7a50fe14a463008626a51f1504946c84710e91e6e40b879aa517183c38e52898c0a09e2943c5a5244d4a166d48da3094a36c2941c6cd09e14a060e38166a4ff14fc381c70324fb21a4420526ba3be495e8ab80dc83e70dfc0f9525183da45a2921c7fd0f5148be01992098b0a07fa8ffc12102910116021804503a1478600487a8a39f15fc2e5515988b245648ef4855836621528e4c013010946c62bf9246a3430f0c2695197816203728c3c2870c1a172a8b4c46723094506083864b056d44866d7857b1b45048e1c081228f7f07dc3df489fa3fe087a44ec3832391226e1d091969133493491742d983ea0b6244bc3852411223e92a92428f771d7c3dd488d8af24682444c3772361221e1c0926a910314a49284879812245a22cdc37d0b35153614b854c90e70ddc8f048498742473a075c5d501d520f60dd918687270ddc1c9427786fa09da12bc1f704ad09560fb82548a83149c2a043bb87460eea1e0c3a30781082e0fa820a841307d4104420783ea081a13cc37d04f10fe61d283f885bb0dec16e433f86f20cfa41bc37722410e3e1bb838e871b0ddc1c6438b86ee0e2a3fac3ab22810ece1d083b2877b0e8c1de43bf87460efa23bc3a708ed13ce29484f2886b14b421a44ef8a5213ba3d3c7f50f4d1fce3fa87f28fcb1fd43f247db8fea1f6a3e2c7f50f8906ce42481b29037212440d47e7909220da3cfc8490f3d1e9642487a48f9b1f9c3e647998fce1e623c7c7e70f1d002641e80088f2f20f43cb487190e621c240cc8731031209e44088268fa722043e9482d910220b2434c88f111920ce4478832904b223c41247df911e1f7a3e8c88f0fa1214644c88508f0322643c04831913220c2414c8991051205e44c88168fbb22643ee47d591321f5241dc8691075207e43c881e902321e440847cb90f21f2a3cac8790f292076444881c8f9322243e4484d910e21323bbc8870eed208e44388228e63227c3984855913a1cc2429c89b0e61214644b87308ab321442ac484f909e1562426c84d0ab11eae42a85588f53214c2ac41b38f5206ca3d3c7ab03651e063d381b280131e04004477f8efe00223bdc77b00111dde3bb800886870de41a1434186f20d02278c52909e112fe29584be898714ac26144c18a561302262c52b098910ce2968432886f14b421b43f7874a0fda1fdc3a507f50fd61d283f48a7f149c29f453b8a4e14ea29ec5270a7948c60ef9256873b08f491841f383e60e728fac53323e948761c0921ca45b0ebc91651cb8b5e472a8efc1dd23bd46b63b391aca3df17548f7527b83de478a244c64b091146a61bc91a8a3470e8c8d1514d8a3a45323dac5910f690a0e1c28282889f14d422744fd8a6213f2206c3ad0819112629a8448888f14d4223444d8a6a1132174c38305d10bb61c182ec85df0e0c1774481875e12021abc38106ad0d461c08350869f0e041a74483875e120a26ac53309a9134e29984d289a314cc26842e787060b9a175c38305d545261c09148879b0eac1e64487875e121a266c5330999133e29984ce87330dfc1cc439786fe0e5a2a4c52f0a91141629885048a0314c428044ff8a6213fa281c5310a05151e29785468a8b14bc2a2454b8a5e152a92ec3ab24b949661919258a44b0ebc91252798b1e47521b8c1e506e1463e299918ea32b0e0c8ca5277829249d642187a391021e8a142c21b044216a4142527388d20392938c281018602ec042526f8b02172c936c5650cd120be424882e8faf22043eb526b84b20d3a934c0611b3d499e0bb8192a4cb086c10e800b0ab607fa931c1e50735)) (q (ReplayFast.packedGroup 6 0x30a411d8c87044a326c2df869b0c36505466d4c8b991630845a7803f2849505e0af91449937326c1c183850476499264dd42b19aa15ec6b68c9b282e31d415d826d195d50ae1c183850ae615dc2ba8cdb24ca505611d8c8704da329415d9414a7bf08f49ef542981ea1dda8c4d1890291509e01f8066a84b034403254238ad219a29fdc13b27f5508631f921ea83f00ac1d9941da68e2f8aa0dc00b002a045aa0cc7130cdd4fb61c1837f27d9505e1c08383070a0acc1588565002a088aa0ac381070633845ee8c68a827022c050541187020e14a07c5e70136099a9a8d3510b7d50362e9884ca81717541fc540984764752a03c0d101a630daa01c9a912b6137c4d7540187060dfc19653ff8aea1a6490c53e1929a0bf44a851ef96fa187c5a34bf187060e145f7c5af00a6088a5f5c14300cd0eee2ca83ba97cf02442ea83fa97ab02340524bd187060e141bf8a51060627225e7c63f0ccd2f2e1c083830573041c32582b8971f218c2f84b438f8a1cc257dc73b07061d241bf93e1171e2d0c0118afb048e092c5e886c51793020c8a24b8f97922f545f78b8f27c22f2c5e7940117a12f3e1c08383057a0b2c5e74bd5971e0e041c1826d17aa0b341608bcf97e22f3c5eec64105652f265ee8bf107060e049c18bcf17922fbc1368bea97930e0c1c09383179e2f748f78bc917e2174c9ff819116862f9c045888d262602929ffcbeb17e147be5f8826917d70b0c5ea4bdd87020e145ee8beb17922d0c0528087011a4ffa5f5cb4317c7022c0524bdd87060e049c18bcf0376070c3c887b717c62f545f58bef04d62f2419d91ef17ba10640cc4beb97c61e443db8b4317aa0e0c1c09383179e2fac5f394071792148c019858f07060e049c18bcf27c20e14335866f0ad2099c00c9403022d501e19d94058ba64812a01c32b05762f425f5c1bb0386141c0cc4be384d22f243c887b71686022c1368bef0ba60954a018bd117964f840e481cd03760dfc147861b05222fac1258afb01c22f8c0b3814312a1500e5e5826d17de4f84a00c2490c362faa9ffcbdd0bce099a9fec63f26554fee34a8330a7f316549fbc03f07814fd60e481bb27e14fce2ca920aa7e3020c0b353ef81fa045a9f6d3e9065d4fae31f922ca7d31cec3a486bca7c34f845e7873b07061d241bf93e917e20b1415f8b8f17a2475419785c50d794fa69f08bcf039206ec1c1837f24f2163c5c781ff057a00c45e893e782c20cb29f2c03127c7163c0ff53e187020e0c15982b10abe003c0ff53df87060e14023821aa717180c9c553b989c24ee2439c36110e54f761bc86cf10a14f6e0dc81c103254b763b281db05324b729ecc47d09a919163248644a6af007c92d935684231c74143825d042215ba9ebc73509a54f5639b9184a6cf16cc30d936707d14f4e22e844aa7a311a421353cf8062007a9e6c095084d10d60ee80b1086a150a9e5c1e303314f260f58396a6f31d649bc53c78ede1b0205cc0b70172007a9e2c76f277d4b163b592c4a5534aa41c953c38d1e0bba9e0c7590a1615029dfc1e70a914ef61b6839aa643077422a9320a7770c9c9db53b9824219dc26147e18fae1f829dbc77123714ed63008624a7674ecc83a869d223d4ece34c86a120f14ec633b93ab1106211c4178543275f068426152918b7a4a429d6c13709a91c0e3668702a75719dc35353a982e6064a9d3c1050202074293ac75f03b213a493a53a58d9a14347dd53a383ae0d843ad8307071d4e861c0817703a14e7e0bb8354a73b05e42018502a737143c272923a9347268c22c845715bd268e4d7845313454e6630780c708994ad60ba80c125694dae092936aa67f062c8b947df8fbe1faa984d33f07654a9e0ef92a6a5d7148c38c498f86e20dcc22892c70bf2148c137871b085a10a489a809b0bce163c0fd83a924224c2433681b503c21b54320921d0e32099c39b828725d608ec11e823f23f626bc4c7912ca72f05dc90e531785e626124c7c37308a211644cd835b131e05dc2fc8523243a1c6c2168641262d4e56320866ca6231d5c0ee84590a1e4c429c9d15701b54c2629193870bf2066489a819b04de1c6c0b981750b1e00cc93c866d022e15a49848266a723030c10b8286a71f161c334538d807a082a9b7c60f26dd4e2e1488624a6ff143c9bf5389825e0b9a21ac43510332064422538786d248529c2c29f23514dee28781d926f54e0e07d82b0a70304dc269537f9f7649f48ef537d825a134a9bdc4e526f314fc9bbd27d0e0129c605880af14e11c0e3ac8702a6eb0a1c107821706654dce92d8286a6e30ebc1d684fea6df031c143536d835a03729b5c67f05bd4da620281810a054d961fe9364a6cf015c06e479b8f3603729b2c7330e6e4d8e2819361838245da558c6cf0d9a2ac29afc31923721cd439b934ea6bb1f4c169535b8aee0eca9acc03d0b2e47829abc25b0e394d5609691a0a6a7070428153518efa213a9a6c20d05060a043a2934ca69f0834143934d838e0bb297ec36325f94a2e063928aa6970ecc9a4c0a1268f1e643ff53458ffe0eca9a1c0090f794d06408877ea67f16fc99ec77d0ff14cee134871ca6731d0c38c53378786113299ac26106a94cce0178045003d4cc61e18446a65f42ac76684b120fd4cb693e853ea657160433653298256058a950c1df25414c9e090846d0981) (ReplayFast.packedGroup 6 0x34425dfc52f037a071429889ab0332143c38989ac97032f0c30d8b9696bf03ec15b4b31848e4a92244c4891a623554a3d8cd90836524a244cd551ae648946a2848909163592244c4891aaa35cca3d8cd9244a351429985351702105468b8bbf294633e492e83d317da2cc4a31803d0046034c5af9444a94712ec21894a2977f35546b992251a8a12445df54a38a5e14cc29a84e515a5524e6b28d73244a122c6a2546b808216741df4d739ae651aca498bbea9432044a1f546b9ae65174a358d44a93f0e6c19b549da4921aaaa4dc0fb28ff00cc08b5479a4ee14fa44cc04923b11226a3f84891a8a22646b9946b891e3552244c5310a6622646b9945d177e0ea42444899a8f2355444c946b039614cc0de8535097633e492e8bed07a62cc40b0803d079e34c4a31949b00462e02a4dc0670f161e54a228b8098f3107c1f64489891231e244dc57b1135526629885350bcf026c2f3840ca92f03eca4ac641056d226644c8d5498f30b1463c4899913251e4a35846d0a5e14c426b8a0291331ce43a394950d7a2efc44c945d1a89226629785330a6222646aa54959ae6524e2548d54a8e70a64a3954918a6614c4a2c548f85de0cc2a46c035022d522e07d8116a91317e438c54878c8219baa42d1b92289520e0de81c50329520617682b29477020c51d546ba8d635940de81c5032a51746a2848b1aa951aea35947f99b251eea3d8bbf28ba35142468d54a8d7106c698947f28d351a4a35547f8a5e14cc29a89f308a627f2a3ec50915cd51ee258849b1ae651e69128d44a8ef1e543c5547586e61c62a39c7650c02076c22b9297a52e0e4aa38c76308b2477ca37d28d0c4d1dfe3ca877ea8db0a3c4ca5469839e14cc0de853508a61164a34899ea8d7073c2978533037a14d45698457134e51a603f80e2a8cb1d941c65297a52e1fbaa2fd2fb0e012dde5bb946528bd519e1398208a8cb1234a2e8b70a8c7089493c54618b164752a2fcb77094e2d02a2ec5330a62516a912c63f2449516e07e8482a8b30ebc2444b638b164a925a2cb6324ba2d12382c7590e09515e372818306a951560f583292371514e293850f0cae1eeca28d2490d4d513e18f82eca89b15dc350822f0b7d512e0208208a8931694a1e54478db213f2a22c0d3014d510e04680a0811302243bb544182f21412a1fc08d0ba20fe2a1ec2e1044150ee2cb938c8f0b1e143d554378b2a16faa1ac7af0ef550ce17082b4a75b1a449d6542b879a01241f6542384be05fc1a74b4f85ae2d3aa0ac27318814f7e67386a6a3df0b5c64e4d338b0e19ba67dc13f00cd33de2e985f099d30e4c673c7f3110930263b0839297131574a114b13844e2c4a5b6cb2d17122d645e5849916d92fc631582b2965b0e041c18bdc962f0e041c19382962709cc1c4829a95f7023427683fa866b50cc57d833516262df49ef802316592c4e57d93df066a2c4c58b802319cd2c5e589861b15fd2c4e19a8afb27be2c4c58b8b1b9636009c0118b5896372c340158af6962f2bec9ef9433083a2c5c58d8b2c962f50cc0118ce896272e0c0118b3281d311a40744335962e089419a943315f62fc460493df1626335467b8b2d189a35b45be803f01a21874696840f1a260234617c0a116bf1e4c3c4806496272bec9ef823b044a2c4c0e681bb01c22bec5f88c5319f62ccc5c18595007e034403287870ef20f0425c861f1a663274a1981c90e7606ec3a4846702ce1b146ab86a128052c4e57d823b27be08948f7885d0f1a1e5c589861b15fe308401f806702863102589cafb27be2fc45898b5f185d47be57d823b044a2fc48f7861b185d47be2ca85730b7e186c61086a11881339e30d8b4699374c4c8bf4c09866a326ca19826b17ea2ffc609841d0c3e302264dcb17066a50cc57d8bf127be326c66a8cf7165a2df420e8417280e022c6968d13282610c42ea879110020fe264dd1ef083a2bec9ef82251936339a8f7cafb27be50cc5868c29282a2d64068885d0f2e504a673d43319ce33a68f78b6699cf2c6ca0380650f161e54a094c9b95f64f7c5f88ce7083a326a673cb0d007e32da64dcafb27be2fc458d803f185e187c6744b1b95fe187c58d4c03a2da0fe25e8c7bd0f2e2f8a58bcafb070a0e0c9324afd986e1864629433595f64f7c1d8943315f6326c19a8b2d15fe0ecc3fb87ff0f6e1e6430d861f16662c6c135841315fa2c5c57b85d5012202841488254866b2bec1c18385286e50d457d83b12866326c4248bf117a230bca158afb076250cc64d88490ffe1e3ca13813b007e0cd40324bd1a86a2bec1d89433193621243ff879917e22f445afcce716be300a673cafb17e209ac30d8cfa96bf2bec5f8861b0c3e33ec674841319ce2d7c048943981a202825e8d43515f60ec4a198c9b10921fe43be87ff0f1e00fc9f9942700ca04ec148829917a20cd2a1acafb076250cc64d88490ffe1e3c5f88cf7189a00fca1c943500c950e657d8383070a50de112926499170a4414c89c8866b2bec1d89433193621243fc877d17e20e0c1bf8c8b04760cd434a93f3189a50d60688b7ca8672bec1c18385047e18caa18c63f243550be31f856ea823022c0468bff282232f2a16c239004e1ffc3fc878f0efa019c181920aa8571654013838306fe1ffc3fc878f0efa509c905813b0d2a4512a12c023284950565f88cb70b2a))) (q (q (ReplayFast.packedGroup 6 0x136c574535b853e0b42303c6070add4d2e28983fd26ca152c0da81b90a061cfc8bb5345852202bc22c939323bd22263b38888a67b02c422b8601086d4bb63b486bca44f1dc4a2a520b8c0251c2691c4910952129c6918ce4a2b3077422a93c09ae70bf417d8a069aab1d7c9d54d4990961fcc8d64d27852e0372691d2251995346e32086689a2f4eac414887a99e3163c11d81fe97cb16cc2388be197c22f946784cff8abe07fa678ccf119ca12a46674cf18962129c6b04be597ca2f849128ccb094e34fa5f2cbe1093612446674be197c20f74678842119fe48945f284911a4618646a44be5981a2f9267fcbe107ba33c42108d170952349c30c8d5a99e333c49128cff1ad612a46a74be197c20ee42d98d1b244a0fac20d8cf199e235042488d4e9a3733fc68d84a91a9e2f841dc85b31a77106c1f54d3783f2478268dcd6b0842106c68bcd171aed33fe25784a31ac133c625184971a7d2f862d9847117c233c2676c49d08e12f86254849117c133160858470981b08f49f24b45968a303261dd1eb07d1305e00a82b4981b16542cb8cf0980308ec8f54be197d248945f04b458b2a165c6008b4517d130062d984a908e12d162ca85970b6648945f0849108de2d125f0c5330a6a2f8492e8cec968b14cc29a8b44848309049134bdba2ba1e1a5ecc58728312f0e3c7880a975b143c56e4b87a8560f8a5bbc59523392dae0ee9158964307dc2b9940c88e311c423784891692186c5c349f3860e05243d2838e88e311bc2388b7716ba10745b5447188de122430f8b4888df11bc2388413082e27cc244802b187527ce29885350bb610340438417082612244f98b21198927ce29885350bb610340438417091227cc590cd3b26b527ce244861f185911c62388bb708e211bc4f98bc7164212845dd4b21978e10542528ba893e711bc23889f3244a2ec420a848d175127ce23889f3244a2ec24f9c47109162eea238cbad08de11c4a4c8c168ab34cf49054471978652642388c11180251742498c0c88e32f0c244847113e630b2238c489178651745908bd90ba615cc1d0802b08e215643158bdb0926352a5edc58f19fe19ba5ecd49909121d3c3a581cf03961d1c29885350b26165c2ca8be90b1e33fc33785690c82103400991d917b61c7444f455980560e842e981f70ab111c60fb848908e235ac2c78cff0cde18ac2acc5590f2a2f8a590cbd909562c825ecc5d303ee15cc6658bd919a60e9c37a862d23392f0e5e1840f082a51742448d170c32348c24a8d2a9787164401981cb037a14c429a8d1a975b11bc24481cb037a14c429a8bc300662eb42b885770aea337c6bb8d1ba4f2105467f866f0cd615a42068019022e0cac9f84cff8e821ce4a3a4c17832209ba5d6c48908de2eb40158c16975b12242378bad0766305e66f840f182e34da66cc22523d5305e30f8c56975b1ffc3cc949917c6305a5c0c15b022d27ce30d8cde88df11bc5c08bad005627cc2108489083e30ee66c8c2c93e71224011802b13e630ec0158d549877106c30c861b187527cea2e8d1b1a92337c59b8d5b08360f4c69b8cff13e612eca344d65886251aa619c29114b52eb66198b8108de12246b284211ae62eb46164d7388de2e046198d650912108420f8bad19b3187c6624bad8aee33645d64d65a8ba122462b8d490c3e34dc20d8cdf091a356a6a2c0d1269530ce23784890ae630cc30c861b1876106c6a283b3185930ce30d8c329aab186c6164d45811a34ee3ff8d318f32029268bc6191a75301e0179229022d2efe2cb803d046208224f9d45d1a9214cc29a83d319fe356ca518431097627ca5d6c0a517c602341358c06970311bc5c08bad0912187c5cb4b818912107c5c044758eee11d4426446f88de2efc5dd8bc709422eda5dfc46f177e517468b848b0942352a68bcd61092a34fa65dc4550162077497680dc97b314cc29a85970b2a2f6492e8cba9a1b49741f44cf18a6614d45f2925d19e12fa6299853517e649746814bbf88de35aca2e8d41091e353a590c4991a8111c629985350b2e16545f4925d19e911be244922529062c845df83a5011a34346a08cd30aee00ac21584251a620ecc3fb88011a2e0fec2378471109a1ddc2ca8d4519e9345e2ea8d169a8b14cc29a925d17d20f5c01e8b2a9a6307dc68bc26b182134365df808d1a1a124c2458cce9a1b489466585771a0f00ac67cc0a519b31e649a24beda51a18925dfd2251a0e34442498cc0964348942448bbf083a0f741e78bed244a30bc590848b1ab6186c6224b219a9234fc5908ced0ae6008c01f859528c6336440283c10f16216c03384e10b7d33663ca8bd4985f35a430d8c4a977f489429785330a6a10a45f68bbf1a9e35046958c2f19b20f4c67a84bb08622b4a66ccd2b039e14bc29981bd0a62038c59580d3135611b44d34c2f9a56353c24481cf039614cc0de853509ca135c2718c2f19ea49741e98be901c62cac11880d312d225544d4832b02cd30be39c85330e8e14d41dc843107d627cc56a815b0d892efe9128489177e34fc69185391a460234299853519b210c4676925d07a62f84590803d0462008c0698c2e99b314bc0de81c50a6214d456c850d15c21c4c0cc4bbf8a5e14c429a84ed0916349c5df80d3164e0f4c678843108b22b625dfc1cf037a2efc071808124f12fb66838d0d0916) (ReplayFast.packedGroup 6 0x5426a849184a7c30a445364985ab5a260217dc2fb27c20c54181898085f7266c4ad82fb130956c61488a50ab5f1d64a5555ad851e25c2ad3c28f12fd51b6ad38977a8da25daad4d5ad2b51569e14895a6ab5b0a64ad655a785322992910d5a7224e4882645cc8b12a20a3c4a555ad852229a2ad5c5d1233956a64bd828f1331569e893899aab4b13a42708a74ab470f1c02a55a19bae0344725559f836e0bb2232c08124e507c60f880bd08ca039aacec765071d566e123823d05d956663b0838eab2f169c1e65595a136186c84c4e059c0a187c30d8df29c0b37c430e8e04ab2702f422455918af653daac7c36916bd5636835861b20d1562e08384d09e033c0430f861d223156262f08266a9bf06dca6f55838ab6560aac3c0130016084c8a88054a0030b048044eb5a0763ad41629000a257471c44e4721aaa61c82497d12b125e0c3c4655203a406169c1f4558584de0d4c13355838aba1842ac0c57b299955de3a6873f0e961cdcabb557f8c8247a2abec3e9083a0faaabdc00b001a03221a3c103068e0ac2abcc29f26d54a36946951aaaef488c111556b836e55aaaabc6cd155d1f3e3e782ceaa8319643af95409427142c509535b824219dc273830f2aad46268c486aa8fa31f449ad55758e6e45a2a71c7d3061e538aa77c11f0cf253baab9c7a5274554fe287953eaae315942b48610aa6f047c33c9536aadf06dc268413385d60ba4099821eaadb047ca3cc75928f155ae0e380e6a7bf0c549d1865927bd55a60da839aaacf1984169547983b21394088850f28f1558e0f19562aacb0f0c2665563817a1184073556183b2514aaafd2490d515506aa0853e8b3f167c2e5555d8ec6195c28794ed0d521c9c30d86fc8c0f182c3034ef39de6123476f555b9d8a3b0e30d8ec2aab33bec30d8ef8aaaf044432e9536aaab0cac39b87452a99554e1d783ab099955461d7864b0add553e1d88426a6bf0c649af820d107955362e486c481470bf4051554b8da605c42784721a2a6134a356c63f0cd91aa635687210d514b1623392c4aa9305e4243554782f20652aa1c6590ebe550aaa2c5190a05550e29d95419086210443f88690d4e1c9c909552589a65494266527783b2047c93b552d8cb254b2a9fc361246154f62c8858f21b154ee0ec94530cae1c9c9bd553982f2146c28152c18a3a4b023bfc77f014954de8c486a6aa6b13a43af8542aa67210c41384b4a4ef49dc29e532d826e0bba382d32d0e09049609284c2aa631cdc3a286bcaa5f07640ea896aaa5b1bfc39386a6aa571d64287853eaa53144c2a2552788da130aa92c131090d548e08f94ae8ef701943c4877aaa43140c27e817d24354a763b3929d106d547e33b84c4aa3b1d8c2a1551b8ec614eaa8cd1730271545e6fe861b1bfd54561388222aa270f0c30854bda97a18747aa82731ef5544637d86f720e5543e0c1817b090d54363c68064aa1704dc176544b8b3a512aa84c1b709a553ce08194f2829f11b4886414b829e06840a554dda4ba473414051e3a3c65372a83c2f91301541617b8a1aaa07540c18782f91299540e4c282f712b5259e4b3950188a625aa89fc30f1391416e89f905d0c36416aa6ed4dd01cd53fe8a082eea9fb27bc2728acaa9f7014c10f51d3a3a601aaa7cc97d129613a44bd54f7807a5332a28c65928a2150aa7ac67928a553ce1a382b6a9e307642748679023e1d7c2a1884329df1e8c3eb887f295e052416286a6a1ef1e1c0324eeb8c3642f2774ceeb1dd13c0687b861b21f13bae30f861d1e013ba6775861b1dd1538e08894e2a9db1d5432c86a690ab19e408f8854a9d71d7c0ec84e90a854d769ae87eca9d31e343de54e7a2c20822a72c7b31012468a982c1df2609538e32e82d2a9c349dc2a154df838e0382a6ec0bd0c2148c691891af106d4c163b39305106d536e0f791b8a9b300aca6bc597261153560888148a9a752742a154d1841a513aa67c3270cd5029e3ca87b0814719e43554003814e000c05154cd804e0194a65d1d31091532692485429c0f3d5c1148e06a98f21144388620a98b009c01e8bbf17b60192a61c1e30325530634a866a982f0b8460b943ca97f21ec35353098aee4c22108c60904214ec626e93b0a6eb030c9ba489d8ada2272a5ac68929690e2e0ed838aa8f700ac1d954538eaa514aa22c02328891c0e2858702886b115421a537b8eb24dea926c59f28f527fe92689fea68b07749a2544d8b2e51328bfc57b22fd4b860ee92e08f77149c3dd51c78266471aa1dc2312875513e095944ea7b31a249ec539d8a364e7295bc51b256d03ae0fb80ea906f1d9c41b534b88be4d2a8a6c531229952f67bb82731e8d52ee0da81c101cd52e62bb8848a96f022c2e98254a96b15b48a9801f0796134aa59c401018211229c0c691270152c62cf85a10ea14ef60f293bca8a7138ca2954af8cf20b7aa56c36904b2515aa55c541103210daa54c1790a01529e0f38546a9471b74a5154a5837e06dc0ca54a382f211e428d8500a927177c206547b8bae15fc2b75475809a07428e3c21305d9360e8e38d8301a6035c7164d839b0603546d451c79fb237b40688e6087170a341c591c70b354a561259294a8d349e48ea858527d9515632282b6a81b14d405e81d0a7e3075c0a448cd919a15ba6aac4dd1aa92ba6293852b15d127fe4ff8a0713fe)) (q (ReplayFast.packedGroup 6 0x59fc1ef8d7087ef02341fb567d87a259f2b3fc61f18b556c61d483b52b6159f66808c19807e0ef2410c01f0226021212bcb8b18b60354015852d0a4e116c410881d0f321fe48ed8d7504d6504c60c416d81ae316a047c7b7011e095c0b68776ac43148cb10567b8eda0e62129c33b04e6094a1fdc5d107f550b60118064a71b165c01e87f7285a45749c6560b87a2582ab3cc7630a8159de952855b25994a760ef929caceb198c3328606ace70e0c34387508ddf21443778624ace307b42a3566f8e6e1132b36c68d09a559ae330865d128d59a632386430ea1599e34487510c8e1352b32c5a50441598e31e863b0ea1598635c914aab87076c3b095c30725597e2c7866ea6ef1b3428686fc8fbf1f7c19f52898eb2143c33086cf26ee14ea64bc0b52511324e64b8c9303a1597634186810add596e30084570c495966135934ca553076c9545657a0c241b424c9040a59f0c8c967565587864684b29c1c708994636a21918d287d4aa695480dcaca30a64aef551f82421384a8f47a58f4a577ab25c7632c95593e1e19398ac9b1d7422c964b1086211443f88710d461cb4313564b83ba11642a15649862a46b2976c66325d901ae34284d280d301ac0008068ac8f44ec26956459fe63fe424f8fbe8bb7176c20656438b561d42b19c65d2c6559060698e34ac7f091c8f5563d85f22612b1dcff305863e12b1cd1f3032958deb1b8299051e257ab1bca0f05222592b1ac11502260e1492d81d102ea4be2b19c661149958c6519829912d958be1d683a9085558b618f9138ac57076c1c84b438a1a11b488746058a5a0df43028b4304f15826095815eabe718fc24055f1ac1257ccaf856298a42079cb13c4670a8d580eb018fb91ff212c47515625895a3ed296ec45725b9588e7dc8fe509363a8ab10c3730bf21c6ab0fc3610eb6517c9d154ff826e4e048c794fb29fd587611d8336ac3744b47d2561982560cda5f2cbe50911585e0f696158ede461296bc76525ae0e32791c23504563c8ab09c227046a3cd2b08c57b28f5548e1819522aa7b162ca9e52e78c0a4b9a960c6d92581542e348950aa9f716bca7d53d982624f629cec6e127394e5e1b59396a6cf18649b34475874e11d2900d5cd2401480eae69202abc35784a8e560f8ebe14fab06d5d50d3a1a847fe560b882a564ab04d5f1094a129c754560782aa0742b02c3c327013bd64479255094e123477a5603ac063aa42558e98ac0712bc2568fbeac030c4c5034bed8ec62fb4a8d55ff81760382afec121151157ee08f812115255776aee8acaa51f1d8c9478624abf3136c51e54c78ec6531c2a0529983be4a62afbc5850b3d18462d3843b0c21575e95788772bad502e048940aabeb1244251910e9de312a4250848f1de116a62d4821e8993132428254c584625312af9cff309623a82af8cfbf1f6e12a474c55ef827e3a8aaf6cda91fde08c478955ebabd60a5414588faabd7235414788deabd317447ae55e7a29e059a6fdc48d094a37ea8e9c849004e474aaf2c03f007a3c3aad9c64b2b65578e3a29553099a11e430455e18ec651baaedc3032a6d53f6a7e84e72bb5544e9d384829ae735cca89831513b1577e3b28392abbb2afc27089ecabb7138c4f655d99c621a6c71a55d78eca1892aeacf991fde1a6c7f952f18ec64bc2ae9c1df0ece150c8d792a6aba320b426055cf90ee4aba071c1b7038e038aae6c3ab07520fa2ae5c3ab07520f92ae4c25902ee0da41aa55c781fa1932a89cd73153125de39b82ab24a225daa64c5a72a2551463af9450a89f1964971c75f09ba53246aa4c33837e071c04e914e92ef119439b82ab25c648844bb944f27be1cdc97195a903ba4f8414c8c3306be56f23edc3790cf20be414f87310fb61f94a57d4af034e0d02adec6cf26f14f8614c93e092ef119439b82ab25c6513c4bb93df2b4d25de232873705564b8cae395a924420d7c36795bd0e6e4b8cae395c90ebe149c2fd874527ba19dc33c8977130a4b7c8a0918eab931b3c1af875f0a4e1cdc97185fb063e261433c93dd2b7b222c2879212a89f119439b82ab25c644a43a6873f0e961d140f0817706d24e7c0c9835304be0454089914f25f2074402580c5289e55c415a5587a442138cad453798cae138c2879378aa771964a9d93a2a4fb49f4909555d89aa2492a9dcce70d5154d672080d11b815226020820a85574f7caba84650e6e4ef464582ab244256a427481d50e6e4ef414c845927c254d4421884110fe21a4187955c85570aac9efc3730e7e1cdc29194888557119439b93bd244256b415591692b510aae39b93bd2b4e322c15583592a750aae39b93bd19164f7c4c295a70556571c1af953a85571cdc9de91290e7e05dc1a982ab05524e7c2f0825f0e8a07ec0fe801f22a215bcacd85a72b0e045c9ed53df8e6e4ef4ad3875d0e7e19e427393df29da21ec3ea95bd2a45571e8988988ab6348fc2b74e8d878613524c2d5b113093a0e74182731d192636367898cab8b187c30e911eab87339c9d54aa18d9a2a82ae0ca6d06be296aadfc1df0a8556f614e829f131256ee0bb95b986d20d4aad3d5a7133956de43486fcab630a64ad854d38ebe19dc26e94d2ab6b139c75f55b3820e121aad6d5ad13360c3c4a855ad860e0c244ad550785e6295a98bd3172a0e266a98bc309262d1bae42886eb0d45) (q (ReplayFast.packedGroup 6 0x38e228810101c654a40b680e3020259f422887350e66554cb538547036a06dc2818501247e11e456d42ff836e151a101c7370e6a59520b6c0e3020214b4295816d04061dbc9a58ad4840711440719529020105b6071810102da14b429584510406195c17f8545230a14540dc957715ad0bfe0b6865701c60404296852b0ed65a4a101c0e30202114439b952881c704040b680e304060bfc1e184230a56149c33092c115d50bfe22880e302da040410184230a56149c22384490e8a071c8d096992d35080e22d816d04060bfc1ef865e840705b4b3e810101c60ff4101845b08a2102c58f83d1088e112406080c501c60ea4080967d0c0e11fc1db801e963f354c2548bbc88170ff41d4803501fa146c9a983c7003e1b749b443f587864d543a2844685ff05b408080e307fa116c295852708a24d8417f840b091e350c1fa8b1e8817038c22d852b0a4e11446a98b2507eb0f44b0580d32ade269a17fcb6f091e2dd2101c0e3020211441e2860b07fa111a071c45104062ebc07182ff175e0f4429685272cfa116c080852b15a624cc101840b02da14a436e8b5108f215bc2e68c8919de2c941fa8d0a991304040b68203094232346448b28991b14b4293967d08b604042958ad312660bfc205816d09421b745a884790ade17345d783d10a5232346878cf307eb00fc1de880510220fd2646c10102da3226293852d0a3259fa5d7c52d08b6080c17f840b02da354c5978d150942358c2108b7f1ade034c011918c96a314140df84cf07a2197e6a9848f1a8505f60be801e88170bfc101852d0a4e24cc2958ad30202116cb3e816d08a2197c6a983eb091e0f2c1e4840b1a85197eb3e82030a5a149c499852b15a60404228865f08f2038c56dc4030add038e29585270a5a2b4c91f92530b82170c07189f515be28dc4d084e700c22c9232fd67d02020bfc1e8852d0a4e24cc2958ad3099a100c56d440b88f611e427a856f0816007c01a968b2d190bfe080816d05fe108e21184a50942123c66884f51991108e6668499095634f427a8d4c85ff14b4293816d2cfe14ac293852d15a6040417f8933040611441f283ed0b4659f423c84230add0bfe296852702da59f4080820308a20fb41f285a30a562b4c49986dd09fa14140df84d10d0a2b7c32b96a515c1080e0b6967d08b60404b50852d0a4e24cc2958ad30a4a0bfc1ec96530406133c2668baf037e06dc0e4813115b61414205933285ff448c6a942038a56149c2968ad3020205b4b3e845b2d421494228938107c62a3cb29918900f201ec01789f5146e4a1cb458e8105fe5a3410184f514de5a941c295e315c2195c32f8adf23ae3234644880d16a146260b6967d020214b4293845b2d4211441f196530a562b4c9c08a8f08f224ccb5181bf025a454c4fa96a72d22140c205856f0b822b7c1819188aca714b429389330db21b7457085c12ca55a9e28d8100ad4b146408056a382da59f422d81012d4211441f1852b0a4e14b4569893309a601ac56d8adf0cae2b84211c4030a3217cc21156a187be354c250851b1ac5594e32b8adeaaef0ff48bb481d8382110428241018a5a14a4295852708a2040440e8ae315b25a14ab7c4cf099a071c3a2844c903b14a429584512ca62074b508ae6903b594c080816d08a255dcab783c3103955beb0a86852add594e22892c6a313139c8c441018a5214ac22881012ca65a8c9638ae6ad471144080852b0a52594cb50c16d25861dbc32b8ae4aca71144080816d0a5a14a4abb83c32ca6198456e565388a24b1c080557783ce58548c287350e6e1dac26996531039448e2528cd682031144b3e816d0a4e14a42968ad92d0a4e6453d852b15c64e0454a83af29665a7c0e3810122a604d42268487076e55dc1f29123005e290c1018e80ad3f59b48d087450d12111cb4bc3ff0add2ebeb4b8cc909622ebab4bc4992d2d5a760e384d4ad331144b4c569b8cc22baab4cc51926a55a5e24e8ba6a6a7111c224873f26a54d8627e84ff0e7e4d82972c18325c95a5628c84fcad274d2c56b481d8a5a14a440e46dd8dba1b842b75691896212bc66851898e5e06940d7872523115a261819195152959fe3308ae095b71684344856e903b2b6c32b8adc9007186c615445b8c3205b422d880319ba12946ac480388b605b440184192cfd200e2ba8451084a20742528b5b197e0fdc4078803077632e428d85212d0959feb3f84a509423342b3fcccd166b12ac6a6481d999a2dd44068d0a88b7116c59a841716ea342c1fb880f10062074b448b2507a659fab44c52d0a4e5a2259acd5908b705b429685272d2212846b38415170a34641fb880f100620741dd845b19fa034c1e98b34ad23108420b816d0a5a149c2508b791a1e0fdc4078803103a0eec22d8cf301a60f4c594568f8ede1512b46cbb909523532b45c4a1095e2ed2b44c0d308b55a1e40183ba901b00ac1fb880d07655a1629685290a56149c57183c315b15a0e3b58544ad031a1435e567f877633ba62ac61f18a959f61da967d2cfe161466b567facfa18642c58cdcacfb59f40b684a50c32162c6ac43f78a5a14a41fb567d82da16142528d52903f01241f142578a5a14a42e883f482db05b4b3f8d7082db5a0459d852d0a4e095c402881f02da116a12bd6811676095c671852d0a5659f21ddc52d0a560eeab40c25719c6) (ReplayFast.packedGroup 6 0x1a1c3624bbd8522180c5ddc7632c961164a374bafaa3207422edc4250bb610b25d2c57b0aee15f488f4b9d891a12947364b7b8aee15f488d4b59a082418424d8ebe96a3158c2ae85ca963f159c2b085ca9637463c3e04b0d8a42529a574c68705d52a4e98e8192949f020c0b247b9a86a0822129cb5918520cd45a88a4f17fe094c66d8c29152652dc3dc87af066a512c65b825319b630a430d8cd507b2293c5ff825319b630a454994b70f7a1e5ca088b0d163650e2527cc2916b22ba40688b0d04d232945278c69163e0b045d24b51845208ac586929519a92cae01480a495d30e141c0940f197a094c66d8b590ba209a46528a4f18d22cac58d8ae9288633843cc886710b12cae1348ca515e62c7e58f82c319c12c7e93c82470576321a579c1bb0386064a574c3850702503c65e825319b62d64a0883a5066a07d45868b1b007a510c3c888010eee0fec07a80ef09d6331c9f58ba484a72ba4614826b17fe2a4c1298c69149f2cb458b8ce1059a2e92129cb5906b20cd41c081bb03860e0c1c2833b04a6293c3dc82d70f5e321c579946903252bce19a824704922c345df8cd495d309b46524ae585ae271a549c33504e62ffa548d173005e045c0c39190947728ec77d90cf0936442a51dcef3094e1244863499f83ae076c4ac4885933e1224442861f1895267e6a7899f19a628ec2538bba9477267c669945d091a35024cfc885133e105c51d8d68933f267c6884a3b8c3a312a4cfc3d119ea22142188451039e14bc29981bd0a6a2dec07383df1656353c069899e910b34ac44284711522334c51d849b152635aa56dc1f71557022c3bb48859522334c5558d1116f60234442857d1ad648946a0848d1a9d22165bd92951656009c4424ad785ee2612555ca9119a64a5459580272932104c6088b7b1ad2022c2bd8885910a27ea549d2251a812a4654883db09112a4620e8c2e947712c424c8bbb28ba35024fdd3491091267e4d084d7133d22160688c4a903b12ec9fc47058eb21c123e7c94d053e253a3b9d4e704a91cbe2aa87b704a9199e17c829f0d9e19643e787d50fba52ba32fd64b235e5942306c50d110114960db91b88a2b1a142664479906620aa0c0c3850c1a1d42071c0e30a421144a5380e282fb06040be41018d0a1dc436240e3820214b4294852715b2146c071445b825a102e0f0816081c7038c080852d0a52149c56c852b15a6102c23c8451126611149ce856f0d1a0edc1e487212c8e101422d842888f3038c080852d0a52149c56c840b08a210b422285f90cdd116e22294188817163c071410188160404228851b26c9102e080845b0ed6197c34a851501c6199c07185810b1a040422d87730816197c294852b08a2080c55e8479062628ec1f644c983de0e5a22dc4510202197c20585290a4e14ac57182f10e6e1cd41e193550992280cad9968888170404294852b0a4e1144205820315c5102e32f852b020214a42928773157a102c071872f0b0e160422d472f82021dac32f86950a2a199c071440b81c6193c39781a50e4a186430e840a8cbf040429285290a56149c571876f15c91496080845104051456080865f0ee61dac3b7851501c6190439a864f0e5614a40d287250a5611442928ae7157a2b9440e96710a0e27ec44282f105fa4b7c54849fb8a5214ac1ac835d22662aaa442c70125f6566240ec52b0a522b9455e8ae701c6193c397872513f611e440e85b30d4a221449ec7f32745207627380e30c9e1cbc0d287251aa61a9c30f8ce88a4b0404071863f0e6e1cd422885248cbf1454071863f02021cdc39a85290a56149c2288ae30a4b0f0c264451581c618fc08087370e6611441fe851487234bec1c84515888e20748bb44c9ad3a113223fc3fd07864d4a194c31d073104062288101258e0ca223cc5290a562af418a89fa88b731546b7432981c6530419444458c7a18fca54410186521a54071866b0a52149c295810115c6038c22885190a52149c2958ae30db20ff4a90863f26c1060e0c186e506a50ca622281010a56149c071852915c62ba422d89fd03c21454575817908f21324292866f08fe0d8455f83290731149629585270c8218f492c835315262ab41af829f18c9132608084450a4e14ac22d89fd01c614a457181e10a2a11e41ac847f0cde18f4293852b088a040429492b715c511fe071858d0b0e1604264847f1a8e126c66e44798a52149c2958ae302f22ba4071863f090a19bc92c85870b0211e437295b88a2b05e48a6851d2842065222dc101088a2ba429485270a562b8c07181110a2a2bac8a6942115e6116a28ac52b088a149c080852915c614541af8aad0dca4ada28ac6e90a561114293810101c604442948ae3099219bc31e92b68993038c2c685870b0211fc66e8bc1196250840c88d470926359a23fc61d0c32313a23cc52b0a4e2ab454982b3053e31dc30c8c7c88b714ac29389390a522b8c29286d92cea59cc3a88a930d620bdc5ce444588a24b0a0dac685234104060da8101038e038c294852708a2111449e83c32d3e16342c083e2888b04040dc84512309102e1c98ce70d4906d60da845107fa4cc20dac101038e1d1422284d28203038c2288101036a102c31f8423878655ba205c745078654920dac451266d05b61d6969682031144abb873f08a204040df83fd09921122080c7452341))))) (q (q (q (ReplayFast.packedGroup 6 0xaac57287350e8e29dc77996630cd129de791950b14ee0a44a014f23aa060a447914ae5a0b600641d592e92a060a445728f23939e358e17b8a5695cb0a4482d8f011de61a843348d1b1ac615a406a847d1e8e406cad28ae499f30e5401883d707b2012404292a50ab6163c3618f23279207ac13491b90e6e33e43da82831de628fa67cc3ab29f6335467c935701f6058a791c3d9072a4a942c786c307ae39cc779cf0120b61a849d9869d0c3a440a739ce732c613b6e0f0963502c539ce14b8295133539a63e082869a234cbc6888ec9094a3b4a688c4a7095242121cac0490062091c688808502ba056c1ca8d2d07ae0f4c1ec83ab1cd2097412d8259003e39cc213936f07560124018801f02aa056c12383d707a6103421684f5254a156c2af8edb03824734084918f05653b6e14391790e8a47d4acb4e73870a16bc13d91d9274e3bd47804e6984de0db402483952516091c952855b079a47642ae80311a2202140aa815d1a5a0f5c1e98e7305061cdc7344e73a5160eac58d84271ce6007c23d840c9ce70e1405f809903a134461ca83d725a534268969594947f285c148896c9043138c26b8a3e872b091ca7d8821048e53ec68493bd072a09ba684c247254a15742ad809b00320f5c02482691a1255aca5d91dd24f607bc07380bd0e6a1ccc1e6958b2b093426024809b001e02140ad8d0890431ed41eb809b1a22091c952855d0ab634b400c800f00920eac739826904ce342496988209ce70f5c3da80491ce61cd439b82832c6e01fc956832d29fe0f32739c04907ae0f64734807f255a0cdc19683cd0d221af2734c09b0032003c1ec87b500920eac0429637229e0a0c9458745079a1af4268832f020e334a688c247254a156c1b48e6924c63442736c73f050534461b4838100920eac007931d003209bc684825901fa03dc07d92f91a2258da734c00f226603ec68441e98032003c0f44d6ba07e123c8244d699dc2128476d4d679ace3bec2528f049acf129c258911c9abf2e7473484991ce5351e2d586850799026e04d861b0136351c2bb87b507ae0f646af8f4921f2165c6b485bf10ba1ff46b34d698d421a6482d8d2d2209359e2bb947b1cc9357e30f809a9a8f0f4c6a3809b07ae187c85e4d478c36026a696c24727c9026e1eb83d307b2357c04d804907564f3a04dc489001a3c046b1842701360264a5e8d67217634b46a384a723223ba26b3c61d01aa43542a88f7a9a8f42ec2538d469ac739e430e8e629abf0f5c1e98049075600c49e6801e9aaf0dbc9304d47822e3ba256bcad71915350e1e6856308192e0607e802f17011ed61ec83d30f6934466888333066e334c0f7940d0799344666d83cd281a07bc196868705dd1ed60188225254a163c68887b51a863cec79e8e81091e3c8c0ad93ef1e71350e113822b208a433424784a9218a357c76e47b58b1e1ed41158f409a23351c6888f571ea608d424684a71e5a3d3c6af8e889a23089c1158d111a86446c0ad848d022e03f48884d47894a12646ab8227045646646a391091abf056c9f74d579d023d447a6823501fa2e047934d519dba353e25490d69a8f12942588ef89a873c0c253911a9a830eac141928b050232f43a2959708fa496a53bca7714fe137c4e74cbd8ad232f269ec1b9050d34ae01683b288fb0eac1e4813108f9344683484a520ed11f6268847d0add342602483ab263a530c54981e101091546015808b01421e443cc87b70ffe09542a883b299f353ec3e0928b232a497267ad141232933ce7f08ce99fb212947d94ce1825a336e34284d099ab04ac8c04cd38d224cb22acc5592971332627a95b2998f2f44a024cbd84ba225a3f0c35f053e4e143f0936a996f050ca134cb1807a2faa239c03f074e1de43bb847327f12c6e58d925c97d708b45f54cab9786509a652c58d0cdd323634392ce98e313643554c41864a4f22607c55d0ad219ba591cb2312de0a6451a4b73a226186c88a4b23852a0a5c4ce4341868232ac5b98c711aae09a46078335188209cca5b87bd0f2e2f8c30d80231aa24a545914c71868209b46554bb384e652da1a0c34118e232945d94c7187020e0c9c18c7106820b0c6af434186b20d04644c1bb038606621a0c34104a647ac0e481cd0376070c1bf84210836355c5b98c890ae6354494a82490b922c8c8e18c9302ce501cad64c898682094c2108d57082a34242e883a50a460d0412991eb044a0cd40fa965f0cd618ac34a85c91aa2165c9a8434199122ecc1a08d5704da32ac6468c71165a32961668d5e991b0d046ab826d19122ecc1608caa99130d046ab826b181e0cd41c081bb03860e141bf826d162e32ac638833b188209cc52d82c306c2357c0cc871114c1321e31f866e98fb09cc5df4c7789ea4faa1a0cb7300560d04607833517c61e443db9415296d0d061a0802b16e531a601e80d129990d061c28381281e34242bd8b73011a33e219fc53326190b7614f8843107e1f5c3ee8341067e069c12882dd04020a0a632c29908ae575a265c4cb0799068e9cb83530dbe19ba06fcf591efa0cec7c640d981b2068c06f4c5586f6047c3d34c4f894612847544825837607240b044b78a7e12dc4128840989702c496e479b81621e6c99e4c2f86de59ea614c55b0aca19ba333c35f0ccd0ca63b8832898231cfc3a58737296246da5ffc31d1783) (ReplayFast.packedGroup 6 0xeb41d786cf25a502ee2309592802f005c0f180bb2555005e16d801706360b5445a8507250e0eb41d7890b0a424bf41b6839506e24ef417887330e6e1dc4a2082dd11e231040b842dda50e0b7433388c51882236a16ec94312362ac48ef835f05b9231633388c5122e246422b94f092230d948e1490b844a237a469c1d500c2349a18dc2db002e22d42838e0306e20e541b681e525fa0e6c3b892f511a6243c18d88ce91a7077422c91df108221a4469891312162444367835f2425234e178856d0ac215ac2b383ab075e4eb418d88cd11a6513c4684e0386e2158497e8507116a48740088e02a43b244c48581e525ea4ef41b6835f072e243c3b8845905e224442749542a3771724ae64fbb8e8a0a0a73bc467084d22d645a92f5116d22d694388b10a5a141c1d683af1cee22a41bd8fbb11721d7c33c860108a646ec41f88510d92510445a86cd0a4622ea8ddc75f29d614ec45184dd1bde22ca7ddc1e52776237a73bc1e51cee46ec45c4e7787560ebc9d688b30cee13743af935f114a4a1c458830d08a616f4a4e853a9c074d7c0ff49418ee24ef249bc1e5277524968ee88b4802f005c16d491d8eba1d8c4a14855a26a0a1a369c1e5276d05c648e89371282251c46989130c021d741bc81710a5a02c436981d510a9005e00e801106da005c62081170335005e9de873703ca0db41cb801d002e159c008913503360a1c110831b022d24562b685610cdd243618194f091bf158400881fe8f4f0eb41d794468e07180497843678eda0d9cab4921c868739dc70180d11ff10b6e1d783ad05b61cfc1a184fd124e22bc943892308ae17ec3a280b1075257249ef842b122a24c42f583790da605c43ab87a71252077438147a7aaea0b6a381c52d07560ebc9e0850b2b5e1c0c41f83591062214489d84f1097a55721a1c2db115e1cfc3a29287124602c429683ab075e141c290892903ba477c41f884b1062146cae48927122a0de40b8888106861e9a465c7770f0e019a32ac3ab075e19e433b890d275a249216dc2db08ce0ea41d6852108490b6e45788cb05b624a21a1c1192ab90b6e0ee88df250e248c22b80b107520eb432a82db0a0e477421589270bf2142c49842db8ec64a1c491860107520eb42a0883f108221a416d842b0a46146c49889270d9a19847dd835906be09bc12c891485b71f7494389230a5a17ac2fc841f1262477449386cd0e060d6489a92d9050e1c7448a820d04a20de40b893dd0686243416d87808cab1d8c0ee860108ae02c4450839f07520eb421384250bd617e4283851b12621504a5594c7124e20fc42085950d9a205c43486fd257e195432b857507e24d426f7c3ab075e37ae09684ce963f1a14aa948cb963e572c23388af119624c414b92871246180422b80b107520eac49481dd1bd6249c9e0850b108a4a3c905915526cd37ae28d91dc9197232c8ac892691972c7c4578297044a4a1c49183a9075637ac46592dd12520fa42d98509241537ae943892308ae02c495689290a3e0ea41d784671bbe37ac2498dee963f22bc11292871246115c058805724562c7c49892ad12524b760f692c4a55b0a5c8ac892703ba03748aa88450a12477a8acc3ad075e1b64b4a4b1f80ae0a5c943892322b224a4956822507520eac58f846707c54ab602b928712464ab496e52878c1e4a1a96ec05722b2494449452d3922a1b349728926a2b302c422b81dd01ba455442291df22b2141c967d1dd124d4ab61d683af0e661cdc3b78769250e24a4498892303ba115405880dd22aa21148ef91590a0e13f4493528787560eb4063844e919722bc465806111bd498e0ad86c2a4c3441c8658499222d47760bc9370a3b30ea41d684670849470e8999262a3430c7434382eb036e46ea8c4c65709ce54da8bcc323265144b63e0936ea24707849d0511383c2551a3efc6cf0fbd444614c8a30a2170da49335109860e5412862c96b052228522ecc3ab079250bc66d45d78bae17643a84f7b936a0a444a44d3d9a7a0e6a04dcb6301351c1633084e50e093bae7758297052a25427a7c587190d3d362fb85f50add1c1628787049e831a1c79cc7690d893cb66698107231d3c9e3b792c29e47135ca9f4ef38032045a775c949053226ea6a0c13119b533e636287690cdd2ffe31f8486943f1d1439b86c48f6b198c332856e872b0db490742ab8556187c77542aba176187486a41e98ee22ffa04dc09b010201fc1ca83d707b2416c0f486c31de61ed4155830b060e28ca3dac08100fe00c41eb83ab03de536c39a80e724f602dca7d92e90f6a287c17b89c2855727bc14a89c283d3026c04093e481370e5401883d707b201241d58cf9010608f404d82ab1e02416c0f491450d86163c79182f7028226147748d41197a03dc07e82692cba336c68486c507121dbc54484df15153c8e01883d9072a0f5c82d82ab19f2020c024823d01363c040f491450d86163c1d58c8b1a8232f413482592cba342436283890ed22b964f8835f13bd07a682d80190756542c0f492e901f616ac77483cd02824dbc6454a77a442139c64542ab99f208f41ca804907b20f5c018808301360eac15586c323ee1dc42c783990d8a09a43a285ab0d0a59741e683ff0bd10aae82d8c2f05560e5c1cc81b703721cd439b82ed050e3c8c3358ef2855730bc0fe905b1e0205a41bf82691a82)) (q (ReplayFast.packedGroup 6 0xa0439b81b92371237e271952a8adb076c2b6447988f22202292c2e905ce1cd429248db83b213942a142938ece0a4c95448d589d25502447cea1189e3a8a341c6830b610e7e92a888f1dea0e7a1c6c75b28be0e32468c4a5091e430a467c4a1093e122c864454d8a9a58da466c13d028236a2462c765252d1e960eb87a527e1005e2e481fe8023004400b467f864e30ba310c7670c41049633f81249177172412748b9851a325a45bc76f2a9922d634382ec91671d6429f48b18cba0c24ae148af804e05c2453c46d0986069c941483d8cf220f2451c75f0a7520f61819560824b11b40924837a2e250da3d3c67b27f118866a495be8acf0764a7041e383c657fa2b0c361061220da1d7c1dd24ad0eae0b79282875356dc4204011875200446f78b1f0f4d0ea61d583af0022133c0db83a92aa61cd42a4883c8023158400885668ad70a5444445618ace15842b5456d8c0231922b0c4d7075247742b68561075e19b426c8943127e48d44a3966b168515ae45396291271159e1d4856d0ac215ac2b388a30c42233449c93c509ce24ea310c3a9115e4f1431048af89b6136446848a99ad612942469064914b07840c981bf02c50ea61d488a509ae229c6f787a789ca1e9a453c4e3127522961d48b1f0022228e29b856d0ac215ac2b3862109ca2332008c561002207fc04191ba875314841d48939107b2c7c6f7894309ce233a1d4c52309b2250c310856107520ebc48a8ef5107a17248ea48a18656293a436c765051e189a41ec3a90756498c1f447a789c62342312d0a3091a4212310c4d709b6233a1d6c76f24a10bf6366875b0e0100766af8e5480371a1c1744017802e0ea400e88df0496091c7db90cd2082006c86882c905fa41fa00dc01d0752005c46f824b219a3edc00d82fd84da195200dc3a9003a005c46f824720823edc2b6907f0c420e2400d401d8ac200440ff8625075a0074846826d075a189400b824b21ce3f3430d90e8803b189400b856d075a0d643d390eb1a5a413c7e6801d05fa006e00d967b23d11e9e31283ad002e15841668ee30f4e0b2482747a7848e4752312c625002e1e9c2b6857711be092c1238b7b1fde41a413690a705fa0e2400d967b271d1e9e00b86250af615dc94a91188c4b1894377c08d1a0d1afe0bb834e8c430ea431046258ac200440ff83a90c4a395232ac61b219d189632a8e4b06e6189232ac655002e020c12383591c5a0bf4907892e8cab005c1238e428c4b15b42b083af0cde357a23bc52b0a5211da310d07f05fa3eda2edc79110022bea23ac12308b246d217ec3590712006c05dc7710731028e11f8220802f242c00b401da09e0e24846401787560ea41f485db0b92572c233891d08ba11a42d98451003a028c05d8017114e23f423a890081770eac2ed801d1f8636a401f83a91f6e0fa42e495cb08ce247422e84690b66114417e80bb116222dcac0860103be4bc217ec9351286180494c40bb81460eac2ed801d1f8636a401f83a91f6e572c22e846707d216cc310893301760bf4a39462183b6009c32f964d062a15f40b8d4cb00cd02ee4998901121e51cc10682f1062a20f489b88ce81470eac2ed801d1f8636a401f83a91f6e0fa42e495cb08ce247422e84690b661144301862710de21fc0518bbd017624cc4a1801b061251ca051c8b9299a028c2be86a2817716cc5de89430ada0924617894523d219647f9401d87560ea41f485c92b96119c48e845d08d216cc228801d225202ec45b8291120102ee05d8bbd2c96240c421887f02e219cc33b955311fd05c635586a305e230bc32c89088177149c45888b9114e18041be80a302e2546ca7580bb1146355c45d4171908620fc422887f10e2188435586eb05e230bc45d40a38ce619dcaa988b2803b0eac1d78017053222e445b81df2a3a210c43f80a311524eb400e88b302e2228a2edc3ab07520fa42d995cb08a2119c234845d11d62294470876303ba54745de8601108a235443880170532189a28fc73d0e661b0223ad64b0c0251ba230c59d29110e7e77e849b22190c6e35f82dd8e7a1c5a0b8c31529a500762b6801d063e08349a6924b04b20ada05dc5070a16249200dc2dd02e224c405d846922b2006c1d485230bb502ee1d583ad01750b760b8893105ba24a428f82dd23b224a216ec31b02e224c43d3962f124e17ac28482dc863705c4291893082e3118428d8625124e1954377962912521d6445781dd0a8221148aa883f0fba471400b88fb015e0c6c23a85790dee149c0b8837d073e44a430185ed268a46d48f280dd10a2166c011803d05b246a4663446188c20c6a377d6291252141c28592ce8cab0c6c2f583a9075a11442134475863617acb17962912521d640b88625115e07742a0884110d21c04422887122aa20fc8e2801711f602bc18d85270dd20df4450856d07520ebc89486030bde17b49a2931123ca189c37780dd0b36022c2cb8655004600f428d855917c6249cb2f90c908ea1e42312c31b0bd60ea41d693d088c317acb17431bac5224a4230850705ba0c6c00b88fb0c061d640b8851b124e22d4312928f17da21d4436819f0fce21a498c48b5ac5224a4230850705ba005c23295ea88c358a449491dd124e142c16e846907520eb4212431b87560eb422884532b26248a16ec01711f6180c457912905b7077422c928e82e3) (ReplayFast.packedGroup 6 0x137c25e40e98e7206f417891b9152e2b742c2929500fa22143a081cf039614bc29981c50e8e14c4019930f03220bb48e1835301d20aec1c48b0501c22d3406889811312265c4cc899509ae11e2074c0330b0a4c3c03e88852386073c3a5828705e21d1c0e582ed03221ce40de91b9252a2f5c63382d701d2261254bcadd15ce080454b8b9105922c2c5abc07d03222212585c739037a0bc48dc874703960bb494a81cf1616309c0708b7116ad2e4639c81bd05e22b748dc874703962b9c10082ed252a073c59e8c5d01c22e345b8c0d10d824c5a54bc2f10e8e072c573820105da2b7494a8739037a057c5b88b91167a2a5c11689b705e646e44dd4b9196e247ac299853105960afc5d48b9928b212645d84b71837a072c56e929505e2057c3a38ae704020bb439c91b90b924512573cadd00fa221457382cb05922c4454d819117ad2c462c2874b039e2e445d1823f0b4a2bc613481ff0e3a2bbe005821e95cf2b742c2874b039e2fcc54d823f0b4a2f1c0ff82c7001632d499d821e95bb12242388be105e21d1c0e5820105da331439c81bd02c61b14a424aaf8d424c2254bcca3152e2f1a54dc585047e475254bc13d16792a5654a802d004e2be254acba9004a2c42051c5a5014529f62d183cc81d3073c0de80e8940b0bdc54544bd839e072c0de81c5097922e630d8c5c8ecf12ec8d1460581a627ea29ac08d0eed12f66498b27027a2eda237c5c30add0a365ef94b8816b01c400f407d80fa141ca41407da49a0dcca2e924d021602d428687671aee0db45b8846f00fa324469f85330a5e2bac26c84a115e21ae46a5407d8a5e2b340e78747060e0bcc1828a091536292ca68807d2b5230fa05ac767249a0d6428381cf039614bc29981bd038a1d1c298853515b22b8c9c3836d06e606545578ac515de5174367875b0cc222e4178830705e60c145018a9514860bac17694d100fa525c1008a7b1356352c5f480b5051a12f430248b98a6214bc57786610eb6517408588b9140a122c6488b711a961ae42374a05821614c4297853315c6073c0e581bd038a28145018c930a6214bc557832327062a5414f8c72940b075c8bd48b98a5e14cc29891250cd635823b3d24d0a62143c28488b90ece0dcc1b68ac8917314cc298837315cd1d9e926837309ae1424287924d06b2073c2988bad260a1d9c1788307060a20fc5028a47238a01f44d688b905e62a5a45cc5350a622b743a581cb0e8e0bb49a78201117229f25d6c1cf08a248445d65257a5fe331292ac6b90cd5493628381bd038a06626bbc52f0a6614c4575846d15dd2eb628485310a6a26b422a8bac935b143c4d645678242159a665c1d9061e4b8a63fcc7f058a35da635cccb292231aa91ac30f2a7548c644a87e7112220b4453522b86ba48c2911c00d0026025c042815d2c0d487627184e5139d47868f084e309ca270a8f0c9c109ce29228eed4fb2701476627384e515bd470e9ca80fb227a323408b51bf8baa176c5ea4837a7f208e441b5085a10a04c426751bb8b021ae468d42798fde21c43ab860308b24e2c13c8626909f586417747af8f222f8a153c6850d810a8e01e80230116174c153943b05420a8c8f042a78f661ebc00482a7109d45ee09089f2a2eb1dbc8b4517187fa10a206dc1dd01b545663b1862684f317bc148860303ba02bc3b1852706fa1fc43f488470f3e4714b25854101ba036c8f282790dda008c118808b0b2e214434b92f2a2a7138433b830f29d945466328160a29f1604337513780a251d2895c5c50b8215ba894c7570cb20c2437f92fb28c9446669a8194a1d307849198192a1cf080491185a517c90316062801e829b06b40a650c983ba4de2861c4e5060e48c2851c45903ba49aa846c4572a01421626693810d120ad27a6c37303353b8e01a93ee9db753942304e558b4a160435a918b2cc6392e2f2856e9c0719042c794950566003c10681fe99f7009467d45a78b4e590a6f7d175289535ae26c86770a1211b49d787ba88f311e4092401180223b6a3dac0110f6935260088f4c9a7300449b94cbd802232f236ec0110db905f6008817c952700445494d3580224c72697c0112cb934a600892e89a4f0044af34c33802230ca303c0110c0d3496008924c9a4300449ab40b9802202e2108c0110421341600892f88c1300443044ceb80224cca663c01124bd225e0088896998700448df419d80220672653c01122f531be008915098cb00448a74c398022454a00fc011003d15be008856e83db07b4b134c1186be4e12605c4e529a90e2e301838a97db198428787009213242421348d189422342436c60310d91d363a68c1097bf08b49c6465f83be197a3b3c7672b7d132e2d584ca97571b64aa2499f83be267a5bdc1db2ca12da611e967696871a049764b1f81c62eaa58ec0e318712ac60718cc2928f038c58e494581c634ba4a1c0e31a5124fe0718bde9277038c637493981c6302a49ac0e316d124ce0718d349263038c682492f81c63482494c0e31a71249e0718cea924b038c69249238022496a48ec7552a59246e17c94ee92330bc4b0649178d1644aa48ac75f27612276345889c922712a4afa490f818a568a485d28b29b92426216851b0819240e7d58fa709263e8a480d4bb279523fe0718ca691fb4e4c2a048fb864e02ea478c1e5263523ae096806a91c3))) (q (q (ReplayFast.packedGroup 6 0x2e6609e823323a52e5e01194389727151c2a281b727ad2e4633084e30a1e445a5c6c383025607425b8d4eb235e59222eed2390bba109a5b4c04f009607425aec45312b12d5e083864b28651816013860496a715d48ad4b4d89a601ac981413189a247d40988116969353ec5f7832123292d1604b81d0968307940bb836503252cf61958164966f1a143624b2786fe468454a86451c952c46348813729fe3cb400f80b902fe074203ec07d226d2c2603e8e548b4f01f42d34b0580fa488a2ebc07d0bad2c0603e9122802301f40084af980fa2eba0c0c07d03012a4603e8a9095e301f4a894aef80fa599a573c07d28a92b7603e9668952f01f4b314a9580fa59ca4c3c07d232122e603e94b08c8b01f4322489180fa4cfa442c07d2741208603e93a68ea301f4675404580fa01123a5c07d23ad1d1e03e8cc28e8301f48c5473980fa329a38ac07d22e51c0603e875083a301f40e8466986e605e428e93228c5b139caed453393da135c4f445318a621394afc4531937a135c4e0452f8ede5a02244c55507f109160238245259111c622c8a36859f167442642a3883e0f92102c3e50b46172a0e5c55f0b95071600a9200837b09248f5407d840a07141ac925715ba01f40de8c5d095231120dec20524ae01f40e281cb0e7206f43a382cf00ae058415191eb04da092424486bd08e2186c6ad44718a5e14cc4ff42cf8546081492b807d03961ce42978533037a1d1c2c891eb166209245938161059d0a8e102925700fa0a8c299853108e23204a2c923c88e308140e2835924ae2b74151849d096231aa167c6bd13fd03a65e1876680fb071403e88850e2a03a40e7c6412cbd03a632782a301d207141ac82cf0fa62244238807d110a1c540c88205039e072c29781bd0a6231cc5a68d2d02c22c1460f80e1027e03444ae895712b21b343ac870088e3071403e88850e2a064410282a308e246ec5cc4553848651220e2c20524ae06f40e28192840b0a8c074874b0e82073c0e587390a6606f40e287470a623184a2c8c91074e154c651862d0cd232141668b9f08e24a5454d8b0905da2f4c1438c23270607d41aa949904d6323c64f871716a603842bc85d10dee03448ce8987040a25fa334c26901d219a494a8b09054631845ab8b9f004a14c42999459192203c42c28b53074e1d2c0e78bfd04da327c611871d0e9e2f4c11f85a515de07fa3a7c08b03ee00f454b466981d214c429982a318c25164648855319da328a2a9c0e90546318432087470396154c5f2820105da0ad400782b300fa221439c858f03fe19a438a86c52afd19a63a58741038a1d1c1aa8669293209ac2b7824f0b620f4c1eb84268cd31d040e293348aa703a4298853305463184a2c8c910aa619a45cf455381d20a8c5738c60854703a40e781cb0a5e14cc0de81c505460b0c160874f0aa62e7c93c8471252a324c0b385c913fd1d3e5e388211989154e23886b906b2072c39c81bd25fe34b4124855285471d3c16282a3196a489465484911959154e0b0949e85471d3c16280e9039e072c0de81c50546328c91285531921226600581fe8cd3073c0e581bd038a154e2488c928a6b093c8f542a38e9e19a42448b45058a03bc0fc874b039e0a8c1238d2d04d247ac952871d183633942ad8b8d18ba2da404583a1005a22645f98d0304e608ac02087b885471d3c334848901de07e40e781bd117248945f280e1054647ac1368af102162a540e581bd02c208ac29a861b166d0a8e0de81cf01c2072c3a7810b02c22f94912848901de07e411282a3152a2bc429a8d23164d14d603e8885007a2be42a985770ae62d746678cdf19f610643c3853519812be601e8b450a5e14cc57c8b5d199e034409f8cfb12b225543c784dd10be16fa57cc4a7093634fa578cc2d094e3112151c1cf0e96080414381bd01c201f44429225168a07e48a58421277609a45558c3f1692315c5fb83a70ae60a8c5804aab8222322a45cc66909120b1414e826d117231fa334c2c502160a743a581cf252a1614124826923d607fc136871d001619a45558b8c8cd3072c0de81610cd12aae0858a9518fe306c62e8ce5167a15ec0458d448cd301f444281cb0e8e1c5435c866906661594965474f81d21d3c5558b9f15bb11c43a581cf037a4a54124826915f22c4438e8b9316822e5c0708273045203444af4aab83f203a4a2e8cc524ae32441d380f5252a09b454d8b0904d2327c5e98b5317fa308c01e802301162a5e9a18bb290434bfc651474f974603a464292ff198a2e8a25ec821149103a654b922515ba161494a874f0e961d040e7873901d22c0461f83a7097a307c3208ae7172e0b1c01280f1184e2d246228aab21ce08fc5784aab85e2072c3a382ed179a0acc0fa803d17d60d143c38aab17ed2b9e2c28033261e470a25ec0e900fa221415e82bb172e064461340e98e7206f417891b915ba4a540e781cb0e8e03a40af80e115ce0bac5b88bb715f22d0425e814301a20bcc4a64b7183960bc43a382eb15ba4a5415e8b4d160a034409e8b0b929a0bcc4a84ae7952e2b742c2874f0e961d040e7873915ce439c11f81ff0016003c10f92d929292b9e54b8641037a2b7494a80e903960bc40af8739237216143a382ed228a0ad40078016897b2be40de81cb05e2057c39c91b9039e14bc2998b4101c203444cc899512a2) (ReplayFast.packedGroup 6 0xdb44784b11a52a32d49838b11017211040738084962302e465a833300920f4c042807524f607bca7d8b112856156c95240b9a52a02e404d8cb481730214ab18d2d010a01d494380b924214a1e1968337010a55ac9438cb507a64974a1593c3020e03ec1cf528780d6336c1e980fd2be10ab615682ee805b4a1c016802b1c1513e61f18d43170e13e42d351738c323fc2892d173224a0c1c1878a32996b47ac1f14a95952a32d2983cb6325f747ac2134b5d96ba254a042c031241247ac04252f98bca178462e52f3aa4a27fa976d1e1052e0a2ca7c512da25a4e62974d21b073d4b9628e819aa5bb3ff41658ea4a4db097493652d983a209ec45a45dd8ac615742ee52cd8d1e4b3288dcf9f1f2a18647ce481f87fe2e1a042c81f01093be68668ef90962446a94bc297252d4b4e0bb8096a59f1cf439986bca5231d1494852cb889a4ab63a2873f0c9a181a640c427190210b20e5c56503954aae249910ca53726e41ae89c4a5333e8474a84b11f1d313eb228c4f1f6e12ac7f65297852a2662948c73f0c994a3e7d884a11f55313e25284a11f7128fe627888f09523fe24b3c967147d246648c95d51f3a1a647d0508d85160a5c4bf496785160a5c4be447192ce423423852898c120a1a943ce2700523a6293fd3911a4149b610c856ea49b319c69451d3a31e56cc8e950c9a1923dfa914c00f245116bea7d85af1215459e7fe8ea5058a3e1a5f3cfa91fe60b3475040eb81d6459c5f34f3b9e7608ac8664f5d97c602940468f5ca47b06dc0c9456789be159a458c4d9116148c6286923084f30a6413c4bed8eb22fb2605c1d918150c0e3aa830298e712a46394cbd8aba32f267fc03319fd4626926923c8997115c94d405180a2132a4fdc07b00e6007a2ecc5d900d51ee60fa87b88aaf009c4fd4303860646220d1c177034511ce2ab8472811f07dc04749f383ae27ca935c75d252147261af9288a1970784b1c503f93fe0d0276ccfc31ec23f647e680911e2535a68ca82192aa10abe00691c882f705ec1574d3f893e34fa635ced918d635a25efc1e124822f7a76cd0cb21a212bc76c4ebd9d7a3adc248903e960b024c5824d3f894a34fa75ec48d094e3af2931c9ff1f3117762b485dca3bb19048ee525fa4be27b41858a30a4bf0c1c18289c0a2b731bc1755085a2b6421292dcd05185933fe67f8b5ea4af0c4c18889cea2b7456c1888317159542165188a49062a27026b9ca0713c642145044c459ae63112346c68d13b30c1c17989d8855f0abc1aa524f82060742926c335045a089c57f523d866a30841148b06a44b584c785822f1f592bbe0968aef26f9488e7908f8d045640da577c74915dd48365408a5514fe199c52e42af84c20abc1a94c399872134204bc09704cd31c633b8c70a3eb1d641d48540a3d31a1479c433f867e1c028eec63f0211475e37b8df48e331cfc38c50e7a38a325a588c38316210876100821d066a439a8e9d1dd19a546be1f58d6502c12ede0e18bb6a33706fc04e8c6ea323547c516518b890a0e7a8bdc75924fd2bbe577966d0add45ce1858305061a27ba819c38103a13596028812d0799300e2ad926c8bab40cc7f640918baa02442188c031ac9456eb0089eca26f292cae98a34a24b26ec18489c297d7142c5f5512380aa34d2864cfb1058a3a5a842c66713b141662bb85731f7940ceaf78daa9e5b319c1754eff838e06e40b14e55838e460c1434e4b884e10b428985e69aef319c1774d6385ee2a626b0c51b222533d667a830f1ac533d667a89ce9ab752d423e93d89a971b8c36f912a9a8b22e48db46ab8eba1aaa647c3570dbe323a69fcc6b1dfd34f690e89cd09ce29fa360c7450e6e1b02691c6df06ad17a639e85e89a0734bc35e4cf585f2271a2f4c5e918cd33b656e921a99d710048bb48d583b22352672c1bb039a038266fd25d199f33d48c74cc5952e47a225ed24f0979330e025822099831da454a4cb5a1ce0882653d1a5210928162728ca68d1b28144f6433f867e1a342b74bd797ae2b2a656c67905f25142654c4bf1145329e26d89a68a6714cc27284db157d1c160ec870499470774864872728a5327e2868ac497b72f6c0334c45951631145654c938a12143c56449ad8a1226b2648c1d912a120de2ba869b106d323e371856e990f0e142d391cc990b03440344c8189ea179a410c821243531fe30d8e6e98e712c425790ca98d7129c25484a321a5319e347868b0add178e2f1870098c3359c8674c5d8d621adc3804c578212248a09cc8910316061409c4c45860627b261fc0930191307e60f8c3f21621a748534c3f8d361a848554c2d83c2064a613c3970732308e0dc9306983f40ec81b86992065306e72480d501a2374a5fec2211a6a31bc0e8413982720742322c0fb0c890abe157856e97ef34bc3a3476d8eda34f2073c1ef01cd2fce69a81d097d303ec00f44c18dea1bec7d844bf908620fc4168831097e13043938be897d71b344598843107e20b441884c117d3069c2784be58b1a321a5f0d20d28252f7e632919a97af0be45454bd382fa14025e6c2610bd12f1e36e84fc97871bec37c9104976f1d0c2814bb19872133a5d7c7490e761b0204cc099012a261a56dd41315b61e42322c64505692eb682c902f0df641725d4c6dd0a052e8e8a092b128b12e7e0be8405013905fe0bf817b003d)) (q (ReplayFast.packedGroup 6 0x4f3e290819aa42b148404b4d038ede340a04bc199242a025a9e6d623092e58929e5c11701f206629e1c0070aad071613581c49753487ca2d856517514ede5f783e6a75f16bc9d753b3939a018450a53b1806650249d053af912e15944854e9fa8464302323cfad1b423e8c74f8f0a838b09b432385f9275e30a4699866b1e9e1a047dd8033022e04c40e253af84da3eec3238033022e03f41f6841f119d4e9e5c48d7706613eee63c819a98af0a040e081c718ad0ab67dd82ac9f6b122c7da4d3da9fa0a3c69e443d87da10f41f446478c8e47cc1368c2c8c8f17e42c5826d0066518411d832b0cd64e84089866b07da107c32388cea7430a0c44b82810e8a1cfc49180fb2b8d434e098874921a54e76779811718de03ec17742ad912e0a040e382ad12452b961dc933c93cb2b941ad836113c94e4e04685568c67114c22c89928437086c31986c6a723115c55b4b5d96ba115c4fa5373934a19644d140c5938a26fc28589c081830304062537198660582427c84f065d4aae9b384d0a4e3054c0e851bd831a061c0e850d1a6e2463a779c00d1de523461ae838c8c8f0fb423383ed07d244d42fc87750c8e0f2c00f8d3508260272324d3830ce219249cf46478336516c90f81790aca157c323819917524adc0dd91bd11a1430663782ee91a32b7490f48cf91a2233c86884ab2181434646792ab21a12ace938836106b62aca930c1e126e5443e670918f065d434e09684d1067f1cd419f49dfa31e27fa1a8d4572b660d42468d26111a2434c246910e86a30d441a786472a1d11e64ea89df13d611e44f4538d8b7a188a64fcc9f15990cfe39e8745067d4de60cc81751a090ad633882b5024e05829b8d3712b654dce0cd921516bd4dc6a2b914095ab1204ab88ad4a6cf1cf43a28749067d0ace15982b4a183125486045a78b4e15ba9b2c45909ae13944aa513fa27e29aa282c6dd0a0905c6013803d02e1448e8918198a6c34e74a51856ea6bf03447c5518d81a24632756d35f05960afc756535f9da60af48084bd780fa0744049801e95332f5c17983091531306e60d80d501ae35fa9abce251f4a034c6d04b4581262d128c9d1931c85448e89a9122a6a7503c13749d9aba627629a5ca3106c2292a9a4d51120f21be483843a98eb20ea445953459f623ebc37a8faaa687382c0698e9ca45725ac4b2896f2456258a99fc965260a25aa6f7cdef28d54cee9b785e6a337071c8cd5337a6764cdc4f6533b861e0c1c5654eab85860b3475553378612281a996ca2106be28d294dc87b0d45275e17989d6a13f4a6c4dd507f80360aba454c8a92cad2b5656e8480935f4cb44d384d9135d0bd6855907f0932427a157c2f5055d1156996845509c6135c56a532d89c6135c4d451f98b0a172a466d1f9265a233299ac46707d935966b283e8a66706ec0e48166a50306e494051fb87960152466cf99119a3a82276c4ed01d541268fd95351f2917962f28eb709524122998c8b90add4cbe63382e89403135c500532d828605046c35329826618ca991c5770af641d22f2c4a5094e3b1a2f0d12b0bc217943a0531da70201aa98dc1d72bbd4c6614e91949d3f165c2ac42af9d3e0aba8c0c5c5263101ae3e0918100d54c6635a86af0e8e2a5c8a745ada31e1f0426684cf0b5a4602986c41d1b954c1e30192f0a5db371c37a8dcaa5d303fc15b46078c0e111a943ca4908b225b293dcd4b06a134fe69f8c6aa4e32a8c1af8acc9db712ec76d526384ba319a4d2c9a51362115c57049a588a611644d24aeb95d6136c504524f89ca279a381c4530e05394e2478e52a0fb1294247907ca47b183cacb522993d213744f7416d878a05b2908c1bf2479063e0c7818903a102e605c8f9c82fb05f428251e388b22d728b9c6c30d0a145479c8be4a2131b7428050338c323a9a603cfd9178345cc7f745e98e8a17a23b5c2c11ef91d2e7668eaf05863bf207fc0ff249d039e3a4873b0d8901b63a58c0700da0f7407346bd8ede1dac33544f98ede2f021cdc7cb05350abe4db82f31375039e0368469055e0e6c15786bd206607cc35e92a5073a13e44b392ed01ce4662819ceeb224a39cc08895b49d3f0c2c88442af855e48a49528d2d1d3d0abe81982af0d7a026c34280310e4140ce9f286bd01360ccc9c09229254a3a7e2af92e8996b179c1374c818e2a045a5ecc7090cdd2c4674c84931d3d1d2e234806c869b53cc15b834d04dd1af603684690d790ace08180ff20660aca35ecc0727ca1af2389c4b924351af603683dd2be11ace5ea8e9a8c5334b4af842f586160c1417a89d48bbf129c2468e9e89f300c49388269184d07c63ff961083df1ae4042406da3d601b2073c30f061a3dea05ec7131e9d02e630c8f9e80eb19647d0406d80ea01b41ca408583964caa03ac4f9010a01d403681ef010a039c05e956b0c5207c403680b881cf039c27cc09b09eb4a541f1439b806207ba073c08500da01d407381efa4124a942c786c281cf021403691251f323e3c711802b16c63e7c8ed87ff0f323e3c711802b0196504c7ac8c81091a3e5a05cd12524c502de2f1866e80db02e4042927b16221dc40f7839b01ce0dfc05b806d260e47acab594bb281a13d435985c50b82177c8f1840d0dba1d2a27ac3e31a8e1af42ef840d0bc62f6421684f909ea336a2f1d571152d177e2ef85e291e3) (q (ReplayFast.packedGroup 6 0x46c40b241ed80d602fc620808308aa07b4210906102c907b613581fb00d602fc6208455010617dc2fa816525024ccc6b483ed07ca08fc2e182e126e607b435f8c4ea6e7106461991bc9ad301ac05f8c4108aa020c0b2841f20c101ae6b4806b26cf47ac0e24d6980d60c9c22a406b80d6066c4fd946080d702ec20f84210bea17dc36185c926ce09ac2e092a50d820f94158854d073e242c1418d6900d54d9e36192538b9248ba2c4d1cf0b12494c41052ab94fa0f928dfc76f0d8941860f0811522764b5c03881668123269492980911356143422c94189ed7419c7218f6b209e46fc8305291956613944f249fb8b921b0a084c9fb1a6a0422929c9e506be0d8417b8a8491ab0c3c46a522586ca4c2a59bc76f166d488e040927288eb1d8c23a46eb8eaa1baa6adc55f1ab52c9e3b88b268e9f008c3a7512986c244a28fed225244535a66b4950a817f02fc8f580bf00da17dc102841f28c2066a686cd0d049d33ae22e8cea817f58a405f91fd26f2066a8fec0bf033609ac2fa85f9006644ec89a858b08aa1dd4929841d082e3b8c08b92ab002a03ec4ff8f2d23fa1afc9488210a4a702fc0cd803327de233a8fecf9905f63f62883d1351902066a844c60f19d7494c6754aefa4ee2a22382c7050abe487a225c249048e0fb205fc421038a0e5420f8b0d03f617e43ba826b084207142fa858b083e1064225908913fe34f49b38aef1ab602fc76650898562522c80591fd05f64342225c421038a17e420f8419211250e4225910720ae4dcc83654399ede2e7c8365089a1123e62929c3c724a5506622b8ad8a3fb319c93d4c4581162f8c8fe825485f7311422c82faa76f03444d552d79a6a066226ac0f709a94a4689a86491d9a1c7400f87450e7e571a67accf50522540a947d3b7049d49ee8cd82ea96bf03048bb468b863e5822338cb5f0ce204ac58041338aca1a2c09952458522262205ac0790169441e89296592289434e39a9366a1133fcc1648fa880930f8c1f6804924893ad692381cb112d081610283ec856342241584ead9d5a3ad26b2cd6502cd43467c68fa105863df2847d0d1232942268448ea9058e3ec2844c2c905963a5a7b7d221061e322a158cf8d1f420b3474a40ff81fe0ac2799d4c90999182e39492d6812342248478f6f01223cca1e2c3c50c16111a577c56f07922bba766c1750139345e21081c4947f08c473f488f947e223c7f984af1fd91386210819a88ab0714210845504da066a262c4e10cee048468b84c497533c4c7f7943b1b512e4677b9117093a441a22ac45528c11c16a2d81791751115697f84548d7f48845c8882080ab3b3489a805488ab09b422a45899042322c38295a888ab071420e80350842162422a80fb022e056418f938705611626771815b02b20fac0cc8ecd02f20f2ca2d4455a87217d42fc81c5083a105c01a84210b123004135824724f6056419581532ce2434c83e89af03d63b3435f890f15661154a0c527b806a045c89a80f90332079c93d833107d64a446a0907d0a664a3ca1e9418a5230f148bb92910add50f61b089a4a87317e40e2841d006a10842c483b104d64ec44109435065659c49108b91972256a2a1ac8210cc2042c645811701f206640e981e72b521d8ca19c4e5285f143c25b49ad841e34824d5c9ad135550ae3448130a8473b6c7eb42239a42088aa0ccfe11fb612547eb54159b6259047f053e181fa2ec2611c5451846151a87ad0f521f6125487653d1aa621a0a9abc00f28661594a1e52db912e0a040e08d22a4f7319c9ce52538182113291fd22127a2322a8e7d5a919162084ab6898480f701ec4fd908d84b65042675c01f018233aa0e2c1c5211a46c60418b62a11b0714123806c95232a440c94fbb83724612040c08100fe01b260dd08d14320a444b74b9fa4421964410d3e12b4d15fe44b92db28210716b1481c485c30a0ca08890b0e8a11f2151c4d912a9071693981c483d7306c9ab41c5838a0b840f586bb277907ae0e282e10bf23eec2bf91b1239e167c0e585a318060f94151845d04d60a0c904800f2af607ac9c0921b119d07ae601837f066607ac9298821119d2bbe91f95250e42071c09a8b9e913344d489d80548c6718cc4cc42e1a4e60b8457781c50d721d2e97f95f0809b013406442e195de0b840e28fbb0e96153497f826b25a20a023a5c5c1064615fc44c822085c349cc13681c51f762bbc35c82e125fe57c40e2826b25fe15349ed828085c307145778fbb065a1ae42fc82e125fe09ac93d95f11dd634440888ab309ca1d2a577cfbb0bf2071493781c51f7617e48e785a307ca104c5a8857f083e16842cf91b10eea5054577884f1746233aa0ac3371f7709240e24e01ab5248842748c8a9bef380424c8df69af3002c9044c79ab0e0d020e2c26d038a31e462083ed083e518486540d59b0e03546bc4eaf9d5e42ac77e82c1204931e663c8fbaa7b3225c9ec941192460a02a06c1e5152531e663c81c526f30dfc01981e5226a3202806c91b1085366e11582371b3526ae4d8850d13553b369bc90ca9d5f3abc16682c520193abe75782c31d9941f6b1d8fa88d4f1d7c3534625a0fa1892142c285050147368e68286a80704fc64253f1959e0a644d946479b423eb478582310c8d4f760f38521270d4f2e9e5819aa68f4d1ca5c53d189c251b290ac1e72429) (ReplayFast.packedGroup 6 0x17e49f781fd098a147424084830032245a28ec51d2366111433644c586e6465497295b2889b30bc0fd912485f74a8c8f242ef8bf200ec5ce40698c12562201dc52305de10a41b9803527be00ec334811319d632d201dd6210a460bbc214803506e644d4338913b1aca4c542c693df1dc6045c883914d09a205cc0f2803b07a609bc22685e680773bcca0d9279044a148c214837312022f8c9ef913b1aca4c54085864f25ee0fac1dc8d4307fe05b436a8b43152e27fc3a985b1131e01a417582fb20d600ec721406984764dbcac2403b8b6200ec0118068807716c401d80698c3237f201dc0d3288a56b43c9878900ca01a401d84c51e021e944ca45b19e023f62177d621006a0dcc29191350ce244ec6b293150b1a4f7c5f192f7081e0f741e784d324f2448c08b910701da079417782eb1e72451433689ff20d641a4825904f1b8a18ac8028e430ae617441d18595007e02340118d3685df08ec2d882ef0e8e0cc2891d13b03c2059c11d91228ce31904338948a97c758841b98523227644d47a685f90e324c5460b826f0b9208fc124828705da44f49cb932517c543cea7584e92abd3eee4cf839285bb1cd416e46d78dae099a5cec3731739305e1b9962124f22e723b0c70d0e0e2a5c99846a58ec21a925f1c09704ce078477949f397c64c4c67b401d93e60072605c55f0ab6305a101d0f30405214e68289fe9067047c17b8c0a852b0a541888392905701b46d4420388c60f0c1018fbb089906ae33b86cd08da4ee4415882d1066214c0d59282a29f1d8c229929324d543ce23183c321e5450e1838620a1e71cdc3a29508897f11b425f442587fa10949b183c5076a1b7283fc07f25aa01b4072506780fe01b49395063a5560fb2174c2e90c8215ba821d07f2249167e360859e90db0a3cae7886c90ef0a3c4368877254d1dce2ce87728edb450c8219063091a419a38cc7370e310dbe1b7876ca1af545c6d44e5b8a2e4efa6afc6572abe54aa5cec5230335010e02180c893e72e746af8e5a8737519c139839b0f611dee078877a8df31d944f944c18df213047ff4ff99fee1bdc7fc50cd86a61cf4967948e8ef70e8c01f877a8ee709cc02087728f730e8c13980410f71423e01180291b0d1a4e2bc85731ff9190e2cb820a8b57174caf444c7898e16ac3218692a0c306149384345868a03fa75ec48b094243ca03fc07f24e52d6675e8b58a0430b9c96692de9ca73424b0d4d5f9abe394a67cccf90d853dae8a787070e8137862478de09eb700f46dc4ed9a4921aaa51fcea5147e361a712c08d07f537d6029801e9b071b64a904d69858a42c25d2cba51ad2435c2bc90d49ad315cc2ba90d88cab19548664d499a923b7a6b2c73b2671352616690d89a1b059491791d50ab635922ebc99f0bad2f1e4cf8bc703aa2662653ca0d0522258a648c00b2405321e1188ffc978f267c2eb89ec955b265c4cc850b13392a267b9808b1cb1105e7d984171fb126369c08ca69207382c71a82c51c4118ce31984592721227e3938c028baf077464845a7904a50022c4c5d70b4d14e6643828689c3056c0364417894e3a721aacaad131a26c2169c5270a5614b456942238d7249ba035c26d00d5060620e81c4826737d473380d11fc101ae2fc806a81bf1ed4697818081233ea475082c11f0901ae03582d30266024404180df0cd65554940826b0e39037e04181650cd6172445d91f723da09ac1aa949724b22fbcabe409181be04cc27085c905a602441358421226a287c38e40df826613842e482d3012201ac2c3826b03f617d406f8117002a03dc2ec8223143e0a0a111cc290b923522084c65f1511037e03582d302660244270826b03f634cc3208c291e9e4a2c2e4965918ae08f41078a1f1a1a3504111409182660b4c035858702123d3c06f83b1082e107401a8421181e19ac6998c29033a522c77981172d1e2f1c05d85c90c7a50ac48b81a3227644d400a8285286a039c50f9177113e0f3476c92911f1a02447d244e18cd601aa06fc06b02123d3c09982d30b0e17ac1358033181e19ac6998c29033a522c7798117017617248f888b7122e03dc2c485d901be111448185eb0b122acc27085391ad211644d582bb25224082270c5eb0b12104c6c1929109c1037e20f8419170e10bc06f8d831f5a3e8c7ad8e250aee507a6c1c2bb25223e1206fcf931eb2037c43c4d6985763e0229ccf9b1f3214e47ca44e19c8641040158f6a821313840358d330c8204cc33585c9181e161c0ce8c2905a609ac0fd81090036423c8e38d49847a4802084cd330cd617243208f4f24224f6c0cd841f08324a3c766807302111dae343927a850b00640bd826682670b4c035858704d64f940ff91d5001605940998385181e34cc0ce864124224f6c1758284826701ac2c391d505a630a46a4864102660e542a682af05c33e343b58e9485a701ac0e2866b26ce0c84193832b08421074b4784170b0e30a45f28bc70d720edc607819d1a660bc4327826b1a5a08ec8f883eb05c2473c0cd810b0262045c00a92d703a635a4299876507261fb43e9929105a535a66c189ab1fd9300e3aa86fc955b25644cc961f1361278e36795568bef2ab426d89e289ab300c5e7850480d717e403542b985720854aa841ed81a2384205fc11727de1352035c06b03da47aa035c06b017e07140f685f723aa)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x37de6fd8df6993f324c64f4e158d9a142c27748f18a3623c26c9c4e5239134c60ec84e511652f160f092d68b8f485c67d446f8b8e11ba56ecdad01a63f724c7c08d2816205669888148d77244c5c8455798164a921c4c9171e0a3aa477f8e151d66364c7548f1f04663b1c11282291d12263c1388585248e1aec2d28efd07123b8448b8f050af62f1406885570aa202347488ee5247209f456e8ef49e3f3acc6c98ea907123b8448b8f050af638540688f209ddb0344397c5771e410e2639781bd07111cbe1c48eb307b603941c483db1dda3acc6c98ea901ae3bf4763814302ca3c7c4a4872f0c3a3c1278fc389006e3c7a1c4c3891da6364a7a0c08d0046034c1df90f69e7308e4350814324310e261c48ea89e07015c93943899e06186c782841d00ae0e22790d3c329993c7e11292089da73aa47698ee11e3e3c1420e8eed1d66187c7814f1f9d523acc77fc61b1e053b4e7548eb31e063b4c30d8f049da73acc781857704d63a44a0f8e149d670f847768eb31e0a18747544eb384962d8a397c26b047e09b47548e151d223a2476980d101161cba661c0d329ed12265ca849b187910c60e081b903290efe4008779007e10c424483be85d7071c1758cc29d571cfca5494929d4707e4a1444c1a68a13047fc4d73848e483a6b1cd73061e358a71ec23b241d36de6db8fb51f6d381e7d38fa909163eaa6dbc493093e3f8a6cdcfa71f5212347d14d798af622ba6b2cf8d1efe0afc7d84d37a0de186c8384d29a41e25041994cb5a1a20aec16480ca99230cc419b8c8d84764e72126c24d00d931d60e48749068227fc1e984d298cb0aec60e4c3f866a30fc1398c150c36304a61fc38306fe0e144c28c03053e31ec30d8c7498070e041c2837f225e296a5ccd349207640d437a90388f5b08c43d6943a9523096c13e874503f634a24c3c033292e163ca458043272920964c6848484cb2284132834f0d6e261c1b98824831f078403c807102aa063c88c48259a5a47ac9f1965f104a116c6488a9693c7278c25684a71fd9278e750849f1d45261e0f08649a48202d60f08c2d275202d48f9438d93c60e321a7c8a104ca0ad436142659142099435c82b5a7ca0592132c8a123d60ad4132845b081620940f094a50a362bc41cf42b580f222849044265a5a23bfc03c876882f70da40bd404386d207849338265008605dc1b482b5272e0d4c36f965f259d0ad6191832b02b6078415a855f23a909960218245822a1da2021c38102ee09144c3804306d244d2122c24522720da41a7424583c20e040bb8113022a097c049c7511a4d010e08a811302ee0644122834f0c920d4c89e86c1012633ac02140938322045408981770702078449182651522349a021c191069e04540f08043110a097c632404380fe4a0404980428c930e0439f91f70a3e1b7c7b5434f82ee19241a74245822a044c0bb838103c201fc6469139171a2da449180c1187e09148fb939e96270b2c75347c99eb63c823e3c17f06a51db61b493828dab141c6014671800e00e412a8271043d0cfe19f84cc873758f491042eda33617a4176438981ca01aa065c0cb04da09a48158e3d1f163da41c48db700460344a0987910f6e2ecca5b861b1e3e09c45a190288713032c136902b1f164a543b640cb9c7a0e243388db7252a40a47c580cb0c3601ac81543898ce236dc94a90290daa40241c482351f150e263388db7252a40a480886d520121f24589823d1f163c7c1c4859707361f1a589c6711b6e404436a90091f1601b40408389279225923e4c6711b6e4044003800101421e4c3cc87c90ffe2c4c8f592a5202e15c41d94b13a52a40a436a9009047a3e2c78f8b130f8f3da430d826b20551cbe1c48233007a2c4c139839b0e5e1f1a338c6d5201219c4135902b1f16034465a90170af6186c8148d371e3e2a6c5cc8eb29a6f19c4135902b1f1632d480b86d5201208cc0689590996b3e2c06886d5201247ac30d9029047e3c7c65a878b0f2a000a65ac03d04665092338c02320223da49af94130f261f2465a901704de47ac36a90091f162c4c78f823f2052187c3384cb59ed2008c9af94130f321ffc3c987c920221b5480494b920523e2c119838916260a6c78f8271168708fc4c7cd7925912406a3b80628db7034c8cf947728591b5636d86d51b6e3e2c71e80d1120240a411b898f1802488c78f826b0b2e00f47b4839b070e11524c7c1c50db5245e911806a92031b6c12493668ed3092490446db8db636dc8158e3d1202405c2bd88490ffe1e643b44901a05647ac1248f8b0edb186c8144769a6be000a36dc247204a138475991eb094e405a36ac08100d519c620e901e8cd3366c703451da282334a262c1dd2b79113630d8f8e863710ac22e85e681bf588406f85f905de0dcc18d844d0a46066ca10876c889b2f8c8f4919906e6148c98a913b0d5a134218dc5f917c60dcc97b8523262a44ec0cd8f3913fe134410ac03327dd084675590011d8d037e61785f917c60dcc10a91450ed20c6c2fc8c2f042a0abc8a280df06e60bbc10886db0e0e4d4c2154211985e0854226914481bf198c332876906e6084489a826f0e0e097406f4481a27e0c2418389ce889b1da42fc837325d508565f18f410902463c2268c2f224a0bbc5f18b9d022e522c9c48215047a506c9004481985e44940fd8c2f224a) (ReplayFast.packedGroup 6 0x2db461f41c5838a09ba13ac25304ea0a941ba82d9182609ac6b6857b070a0e04a078d130dde2df216cc6450c0a18ec1508b1719060b64631463b8c0a19145d082a119060b646318b2d059632ca302c64507020e141bf8be310420d7c1b085a7a48a296a1bac275189a0dd497f8c2506ea308458b8c6486eb30945ca82a106e90a96152827515e50a961528275162e169c3028caf18c60a8432282d91905181619a8275054a169c139825104de0e041c2837f0c8a300c2fc882106ba57022d3cc530c8a01aa152c5eb04a20a921bac2c718410a9613782758c7609d41528645054207240dd8383070a0dfc2a6824b02be322c56b811117350b6619a8383070a0dfc16b8984854b09d45ca863b054a2cb462c82cb05423082152cc1d172a0a8415e8c20854309241ba4275866a18ec1508b4704da314c2c291d5044a2c5c60e92ff18420b5c1348bf5252a2bfc01e820704a615ec1d085d305b2022c302802b15ea0d6415280cf032209d46234207840e52da152cbe1054a2b6a150c645162e094c1d0833507060e141bf826d25fe4a5413489850ce2169c15082d705e62fe4581827301a225d2150c33518be2fec1508b068ce30cd45a78b4a8c8b020467242a185421d3a1cdc39b00fe451231dc25316fa00ac626833504da09a46b68c1317a22eca2d3c33523de31ea1bac1c903760e0c1bf92ff252a4f9a13ac33504ea07d41c0837507060dfc4368a85067a0a9443587770de245aa2a9c5a52651154634d8239286d00ee177803a82bb122c7f4403ba446154c31f863d0c760574327803b0b222cc48f5803705e2169c335832b0aa2042c09894a9278a2f1c322853325224d74ace4645a22a37fc7f893b71ce1110e22e8443085115462a9866b0d6e18fc31d86410ad215940ae85911662300401b8223033609a462b8551294a1ce448792b51a6a477400f45a7a99e47aa2abd33b281d05760ae855385de32921b7cc8528ee2e5a0aec63f0c8200dc91191eb0b22105420d8b311802088c1b7826f22960c9c19586b70322315c2a885e3085e05745558e331eca3f4c847898e8aa330fc629436f84d20d9c8f5841b0076088c193832b0cc614841b78faf25223fc21b7cf01252234221b3c2ef0cd509860608448820738cc0698fde80770bbc07682690b2200ec6528641034500ee111859116620e04076826904be05dc01d841b06de488c1308259006e040c60083672b0a1cf474f92cf06610dbe0f0925b00fa0faa1b3d48b02ba2aac7d782cd1ffd0d4e3208ca482bb3ba47534103a3d600dc1928b412916244204bd0d3187100ee91280ed04b2098401d8269242900ee07682690206164460091eb006e088c01d832b02ee44eca4581a3219900ee0768269020600ec13085910eea025c39e874518ce19140aac17706a5025e08180ed04b2098413480371922056404b410381da09a40cd40ed86d209ba04fc03d19f61a6404f40a7807a1a64a16809fa42e3bf2022c22321aa011411d82471f7a3cfc6f38e5904d2008c0688f73151231f4053809e808b088c86a8e59008a3b7c8ea826909c23ef42ad85712a7a3dcc5448de7046e0344011809f0f221e4c3db915d0efa1e2463e8f3f219e1a64a1685bf0aaa19c2022c045202a03b469682c521b103b61348de71cb200a41118a891f7a034404f87930f1243547de82372806433a022ce590052094c11190d504d23ef47b98a8906ce00c4598855700da026c2af8f3f02aa057485a81030b2e08ac0e887b90ee6011407690b7012a007a1b3c1f7005243546f3823701a2027c3c8915d18fa3cfc5ab91cb218e1dec85a4223849247ac51d83670446436425490ce844709248f583670aa2088c129836e8aa309248f5836704a628ec97f90830b4e154c2a845a79a92420a2a8c2c120290d9e94a8367147616142d386b90aa1169e94a8367147612c470445539dfe066a2a8c49b0cda18fc6fc4367947615442a98367094e408c162911c86cf4bfc12492950b4e0d9c92a836f8e1e1c246a243678d72092497f92950b4e1da4006826f0e9a19ac38c9315109e1e741b783670dad154e97f8249252a169c51d8553094e447477f8f4d2375154e2588a3a8aa328ec3b4800b049216942a985511c760b148db8e7c8aa309242c292ff23d61da40058a3b01464b242a880d1094e3fc22a8c2710aa2129c7bc8f171acd28ee1248769001647ac97f85851dbe28ec74380a3259236449368efb094a3c141c44d918ed2002c12492ff14763a1c96482711c2647ac76f92951b223a3c75380d10aa128ee94a92ff1b2200f41248e1323d6161475380d114751d362c282490d721d3251dc2291dbe53342be83890d721ab451d4f1f85860e223b0c0d101ae39923a6d26f0e9a2d443b04f17a4da3c1631f8a3a8b5f16b42d74effa3761c343838d449dfb08c45a9491389ba583a35dc5d1011a21649898b2a826704cc06980d71c690c6e18d842c895f1aec48984af092e443277ac45d273131ce6358c731a7e12b488b4ee58d323c5a770c45d21113b1e11b8eec9d671044b0142cf87460b3a102c2050b0a0fb2754c03f1e813a8e37b8b22840f45841034d5b8ad2356a322cb170c893a461d38ea2852b075c14a4d318a1e34c2744c32100d92f1e5e385d78a6e175a23acd1b274d01560f08054869b077423a410382060d326fdc38525b1)) (q (ReplayFast.packedGroup 6 0x134611580452be10e161c28225070201b4113807101ce00c40f08bdf02a234145a2826e84570e0411293e4844f08941c0804509c258fc3144045844a0e04022822709c208ac268854b0afe353c79d457f870258fc113454b844a47ac76e44d1845608941c0822709c201141d88ef909131294253838885130b548d2422b844e34b41c04227844a47ac1c08045044a2d8c1159075044e3d52115c22507022d8c9f28ba5008a08ac1138f3d1c3a3d5c01583b30fee1ffc3db8799091209a478394b70512504a244c2c91e6908ae112838116c64f945d2804500da01fc8228f291c8a41dc01583b30fee1fec3db886317663db413491fd27921bdc591917f20b61c6c2089050808b01141c2822b046a08941c0806d02b60e0a022c385045608d40228382816b0784549404581ce08941c08045070a01b403f826f160a02d21c2c22516c60e02022c26d045608d402283838c363caa022c381044a4f948f583830c3601121c1c22523d613841158e811da6129c7a9438187060e041128385046e08a42448e8524f219a42528f508913129c7a8438587060e041c284891b1e129c6fe4489844a49e433484a51bf90e161c18381044a08ac1c28d8524f219a42528d98870b129c6cc4383870208941c18237045247ac79e4383870208941c1822b23d6365a1c1c22523d637921c0c383044a47ac7868381147e129caf64381844a49e41c084a52bd90e0e11291eb1b460e0c6d89279147e129c6d443838c9e08948f59284870336c46438f1a86ff097c00f43758476302c0ff43679f660dd41b3826906fe41ea1b3cf71207a49e4112836720f609b472890bd05564c3c1258f371bbe00f4139820705aa0b5c89e901286ff0dd41b3c98706cd0dd6225927886cf404c15d903c86834984a4542d9922e3b4474b82d90c3a3b2a16cc2d91d920d041ed8ece8683245c768861b1d2d0cd634c838885b33a5c48b8ed105b20cd2142c56f04ce1b7c14242d985b24a546c643358c363b3a16cce97122e3b442bd88490ffe1e6470780d100050a962558388854308fc9234275a0fe01aa129c46900d508be2ca8aae82bf01bc0af41cd84b215fa0e4c6bd0a9507160199383291607849c341c38b2e1eb20ddc20f2821050665a8d6481cf039c0e1814127ea0cac03f838506fe1cec9288c78828307140e483df05b21d2439d86c50282039c0e683dd0e7606ec1c2837f0a9638041a041cd810207260e180e7066a08040e681bb0392093c070838306fe0cc40dd8385191608bcad484672c2908be27283408393070c0a080e70e7606ec1c2837f068215242e48d3c8387039c1c2837f0a9a01fc0368ce482830714073873b03761d240e191eb0282488c20d822f03920f7c3628083230a31d2117c38506fe1cec0dd822f06560d048c28c8b09ca56a2117c367038907260e291eb0b220cd410081c903761d2445d86ad0cd64fd426892c5207d070e21081c4828307148f5822501ce0e0c1c2837f2446105420d814103862ce41ef82d901062b5c65041c3870a0dfc0e291eb0cba48842e493e88283039c0a08b830c3a2d9a0a0c335007a039c3a1873b070a0dfc0119407285a1e2c3ca8b97282602346028d1d04d2198438b882081cf07140738c2105423134911806b18a6050420d822e8283050462c80e71842488c0358c53188e1bd41508c4d0aea0b6457f81bb038606645a38269004627cc5fa414184a605046444253838a039c61082a1189a108420d8afc845f186461b4141866a039c61082a105b22bfc01e81c523d608941348b4717ea1b6c61b841b188e0cd40738c2105420b6457f803d168e07141348bf523d608941a086db186e07243a483cf081e134c5db95f3091630f2073c0e704a62e52073c1c501ce31341ef8aff045e050462c82f1066a0e0c58b83412666307434e814305ae276a129c0e7189a08bc085838306fe07240e283df03760bc4a0b422f82820bc45d7414181ce31340a08341038a0bc419a820107060f7c596918915fe4ccc60e814305ae22ec4db414181ce313417881c507060dfc1ef93332289039e1c0838301ce30745ee80e7183a2c5c1ba8b9481cf16cc17880e7045e05042d982f1066a08041c1837f24f22f241274141866a0b5c0a08b94845f0afc62c41418b660bc40e4873b03760e0c3a486c50682058c350814113b507160e28b4704ea0cd40e282a51842094c117828d15fd08be0e2848918b2181493c8253005609d419a82a5184208bc2cb838306fe020c8a28695261118160e282a51842122462c8b2d183a0af45ca448984a607141528c21057e30745e58b1709110dd61658c58854b09d42d982d9038a0cd413a859704a615dc1c1837f15fe00f4118855927f622ba0e2c375054a02041c281c504d609d41ba838306fe18141c2837f0a9a0dd404182a48c7719e4353437584ea16cc16c81c504ea0cd411582530aee09ac1ba8b8318d22cca1bac61b04e907160e282a5010207141ba837f054a09d41c18385010601ac302cad70c3632721bac38506fe1532152c2750b660cd4100838506fe093c672854c838b09d42d982d919ca071430d806b1829071613a85b305b20a9413681c485b3091c69693ec854b09d419a82730b2e094c2bb83a107020e0c1c2837f19ca300c4c2829f054a2bdc5998b0317e21efa152c2750b66094c19a94c501a2) (ReplayFast.packedGroup 6 0x14a40d287250a4e133428a84cf1bd61cf40df850115da18b450142d388ce019215cc5290a56149c16983fd15c5095e20880648363117403240e3a92e19041a0948b06d6010c3354065803e0194499857b057206c458f8257005603ac8ed880d0fee24c4411841312760cec071441383622c7c1fbc98701d5038e63b892e80cb01941fb892e80cb06c415c80eb0e22161c58f863f27d6038c5e784f700ca25121fbc01f091a249215cc943003e124c49780eb0c7e0ae449985f92cbd0ae600f83b1257906c600f84a71249038e00f857704ae1064406893080cb349435c401f80ca11741fb801f05722e9c071852d0a5206940d887250a4e2b640bc84451342146c0cd9113032a0d644fa81e5156e0a64b1587f10f3e104c06e4445803e0ae429383f70a5a2e9c03f808113ea2c3c209c13f19990fde23380648777145c0bc81e703290ae6032801f0572141c1dd8507294a03ac1e783f708ba0b4a1fbc58d16990eeea52852d0a5214ac0f3819502f20f3c23193bf27ae2b4215cc01f00ca106c12b8bb90052103c15c8d0e80cb007c5588925163e03ac0328943092224bc2918be480cb128c58f401f84ae019400f8ab107a6251c1dd80eb294e0bbcb4284452cbd0eee0118421082a24cc24c893086a31e645ea401f84ae01941a880eb079e00cc2c78469003e01ac215435184ae0f3c1eb8b0f0046104465f82b9811a20541fb401f8872119c208968505a610141e483cb0dba007a032c0eb0a5a14a42938065124e32e4207841b08ce117456c82d325624e04a4b8aa9151e0a7c636406580ca2ac41a889450776201c402883b10220fdc498841512860ae4492435187be24944a3898f100e201441d881107ee24c420a8943057303ac29485270a22122c3748be5125d01961a882b900ca0f845874065857203ac011803f131e202c3c78c2b01a2518c03243518572335c1dd880510220fdc65f84131006337215cc41d081e0f6c1ee82b9100a20441fb8d151a32186c61842b98776263c5974257926a0ae45ad841d170a103c1e783db16ca2d845bf835104ad0ae65ba82b9167e03ac24f848d16f22dbc28d93ea867718e407a847685730ae45bc84a316e90ae649a82b908362d6a15cc4a716e903ae075833b057222e420d8b7909422dd2075c0eb05722d6c15c88b909562de2075c33b057203ac45c8411170a2d6c5b285d104ae200443084b1167e0ae40758b851172064442c8b54867724d415cc8b905720cec4a184a112490cee15c88b901d624cc19d892486a35a1c407433b86761294558433b8a5a105449885d1287e2004430885911fe06442548b1e857303ac15c833b19ba356425288b8867703ac45c83cf07b633f46b78d59077616542ba86990ef2215c66c85be857322e415c83cf07b60f741a8833b1aa50d4625083510a5a2c545978b290776105440294a116310d46250802306a21266296943f077b20043c88bd486a3106c2078d0e857322e4296852b05720f841ea8499199a2c3c65c803f077a2014408943f06a232fa24cc2b907aa22e424c84a519dd126601591db0fee1de445c82b907c2263c2528b248573126415c8cd689330ae4401435189421044668433b8c36310a15cc8b90afa203445c84a50572104468542b9894a2cd2075c0eb083a09d2075c929117203ac558841f117224a40758cd109423332075c4a509563534075841f04d624e2075c0eb04da107c47f40eb893212c42c5835904a214b4294841f163e24bc1a885f5083224c443c80eb067609cc49d893f057233fa494c8b9163a107461584ab083e312245cc8b91aea094c49448b998b624a445c861b135922e668088b9167626dc3bc87f712520f746719611171526de49483bb07c235c245ccb8b0a5a14ac01f83bd0ef21fdc40288111252008ca1f8d1f23b622e24d6c3d51ae1263e296852b183122e62078ce291231b3c550486d8af64f0cac043bf811a0efa0cbc17706ca065a0c9d2d3032521ae94f840a82a304540a884d080df01dc03784d0909f117c961421d843a01123dfc08307d511ee2d98044803f007c23d8bd28f73417c8298ea9209912be3dc84af1de20e223dcc4af17220e2424a8eee81cf039c640409381ce024a0c7c0e7031d026607380988f5b039c5a2433f81ce0cfa3cec0e720c10d1607383448f27039c56a40ff81ce03fa2c4c0e70b111e2607391bc8ef7039c5eb477381ce46023a8c0e719d91d3607392e88e93039c97c45e381ce178a3a3c0e715291d0e0738cc48273039c09c474181ce317239dc0e717ed1ce60738b688e33039c5fe407d81ce01f238bc0e715f11c560738af08e1f039c573470981ce2a5a380c0e711711bc607388908db7039c3a846d781ce1d1a35cc0e70e811a6e07387148ce3039c38041d181ce0742334c29908b2574a13ec0e704fa2c222f0c0e70bc10a9625682a48c8b19741c4462981ce2d1413340c981ce506c0648c808c0b0b0478f457f801a00641c04385801a0e122a5c23b03fa07ec0e644d181ce07845f94385803242321c0c9ad1a710aa657496648457003c154915a816f039c05b42279f1e3e842528f98808b08948f5822b044e0e04022822500da0e14134826d09a21b0c2a5924b0afe0e548a3457f974a3e747848fa11f1e388c7be8f9f1eb207d42cb83a100560ecc31785d32485152e112836919fd))) (q (q (ReplayFast.packedGroup 6 0x16440198e2b00464754112869d0ec23c4401e82cf1fc21e049f7813b00ce1e3c42f82bf16a61ff23c0c2cf1fc2200c7c08e2b0002369c3b08f11007a07d47eb83a701ea0fe40458f5f04d21e02401c6430b2200cc8ea82cf1fc200047ec948b2c5a46942478fd68d3b0b3c7f08fd90d3a1a643fecf9525fe3f723b0c6430b220b3c7f0800128123e548ea82bf05923e047d2803329160644b1681c48c8733cc167c0011b4e09d47ef8fd924f208941678fdd25fe4c3c7ca8f11028600f43218d791f65190e1678fdd261e3c4497f8f9524f208947ec89871f020f4440143f980461dfa167c2cf1f66261c7c087c51fae03d431c83a70002369c715802303f216cc1f582751fbe15cc2c780331fb2122c7ed84151f96174404693591e22190c217881507f1190e029925d285604c46a3866c859f00041d8876080033f6494a8fdd0fb63e541679279044a08f478888051f66513442b915d0ffa000432182d505ae44f47c047fd9fb21f6c7ca82cf24f208f478892951fba20147d9944d10ba1ff413a91db1fbd20161679279047a3c4411287db1f2a3f644c383d31f02200e3e28fc105ae508a167c7db1f2a4a547ee8fe1057e3e0467491eb047a3c4413a8fdf05923e941348f5f0ba607dc1128fd90d3215cc1e98b531f82563c42b862b059d1f6e12384e08f8b18fc27b47b5985e19aa3c0c2c31f491d862d983ec8e930af47c046eb8b1e4e521a9c6eb0e920ae41a947498216105a375c2470dd50e76040839c8e634ab45af472b916a0aba392c66b0be50d361a6964a8e230b2416383888993132405d8c2719e9094e48b906b1f3217ac1298dc50c3a56341f0905684a71c4483582750e22094c835471180ae464c7cc8e430e2241a430e905707b641042bd88490ffe1e6400147119f32245c30d906a8ca319d436586510eaa0b4ca5f470fa3c62d722cfc9ff03e648fa03ac9a500ea268a172c2b90cd504be11f922f0b4a013c11082e5025e04dc9649183038e47ac2cf943116b1167e2c282111d5a09a42cf871c8e1b06140c581d087eb0ff41fa470b87d6103c1f447078b9213e2074c04101d233ea375cf9505963f82322d22115561912370c1052a910d2633883490e1d1b6675e90ef091e43fa35cc4e7134513f627e8e928ccb1bd484b4151a44e01b205ac1510169181e3038dcd083a41e41ef90770c363e82303c5f920da0f3c826803f08360f6c83b860719f61e1c3bc881d27f2419425c8665207608442078ba28ccb09b47d0862d8c3641e2303c2371f4117e630385f91d7618b420d8eb68c5b181c3168ec50bf2107c75d462d9c1a3a54761802b0c0e17e475d862d1b16476c3ff87991d2a034420894431d7118b62fc83e11d750cee3e2833a8c0f3a542fc8ebb0c5a181c1ed955a8c0f181c316ceb71d82127c75f46078bf2107475d45f98bf23b1422882748bf3187474a45f5aaa23cb20cbc1e5032d17ce33083888b1719cc169458989c6357a266d1b9073206e42664587861e2ae22bbd0fd0dee43fa296d0ed21f61274773452b8242549a294c9e705ee2a1a293c7070e1a19c2288c4852a16469227ec4911f05027e118809e89f7187c30e8e7889ef0ae4b2f44df8c82148c65244cfa51a4562266c2690501126628a863f2a49124e4f18e9909463eda23bccbd249907b614f80ca82071d8408140d7a686035c0f644698cca198c3048cc0882719b43438321082633e2231c3ff0c0d11167cb84911d2910664d183090c65104e2e4932a8807455cb2540138016004c00a809328350fde299868d060e135c4eb41ababba48a426f84e91581007e00f81aa8797007c3754371803e31521b5c01f0fb506ce00f81b28683007c3c0433b803e1cc2169c01f10a10ae615c80df2c420dc45ce80690066163c992819d192101a6b1082b901be2e74332940905722e74b1080df1de6198c33285f906e6261c9cb826f00d21d243a082670e0e215215cc5f903c20bbc1b985230336305c9ef938704de10ac08981150702503a13dcbe922b501be0f08195294a0704037923284af52940f08161032a070403741b184f61c620d7c739044106969e68b112c45055e69f8c6b18e60a9477b40eb8b2a3c3a05ece630c363992032c5810e1215ba00fc2d3036202f407580650822007c0ab8bb9093e2ed20abc01f095a129c6a640eb8a52149c2968ad902f2007c1d880eb2582146c27f8f4f085502f615c80eb04ae18fc90f81a502ae007c1d88179035e10ac2818587017a4e3c370913b0bb10ae607582570c7e487c0d28157003e0ec436c8bab0a3206fc21585870e1617cc869856f0b1259b212bc157034a007c1d880eb035e511c27e842b0c7a34ca0d7c51b034b14a429382d30a5a06c456c415785a6055c29381b10a5a14a456c840505720f2c682852d0362149c12b806502ae0ae41e483d506822a3c2948ad90806042c00f80eb13ea06943da8ae105ee0cec0d78ab7064e1f040228a36835f03ac327872b035e587c1b0849f0df10cee64a849f1931055e29381b10a5a0d04547852915b2095c20184050572042c00f83b101d60cec31f80fd09f6055c4fa81a50d0a44ac390802f07d1055e9be90d30b020fa40ab86da834b149c2968adf01d6193c0d2872523b2576a1a0c2b927020ae40d883f719a6463c07e85290a4e14b456c8405006637d219dc0eb0c9e) (ReplayFast.packedGroup 6 0x1120cccac517fe06620e8d62905722b340b081d106560c7c5658a8b0cce0da455141d18a3658a415c8acd0cc20bc456281d115160cbc0218aa3053e1f840658abf2b6633820e8c16106b258a415c8acd158a1b3428383231596484c44a87e706d22a8c440954b157e11ac88741c595160d1c0f6419999c21f8455f4161857258a40098c2d03c2499c55988a523e60d4c6968d1082b30ae456641538e56449208ac2b91851044e36c90f4814b37dc402409980324f82049ce470f72373203fc4dd27564924489407d859a3a4a03ac605219101ae00981e106da192202ac05507120b641618eb080ab015480782cd019501561608d68808f004c0f0921102c1004e02a801302260454b1481e1245e07fca3092790ab6157403a8395008e01ac0958cd5025a1b0c02284bd228e094a023c115002607fc2af855d28c247ac02a8113008e01f40c281750dc209bc1338d3926de3aac215407d802601d408a946123d6044c0f080930856100404c8814808f01d408a801303fe156c08981e119aa331c0e884d102ea011c693407583c20454089805500fe004ca3081ff0aba054c035855f24f247ac62788cf0dc2121c38088f112461532035c1910f1209bc491862880ab004c089811503c205dc1b4806b02b6054c8f5922f28c20154137406b80ea0e54035407586d205dc089811503c2248cae48887171a1b7c159406b80fe01ac1b4826f00860ae433581770026044c0f0807f04be341436d807d0e720254b19854d00e90256917804480eb04ec7d08db11e363f248a3822d05aa060423087b30f1a47ac91794271f7e00ac22940558ef60fa2009c113022a01d40a98055030e02540ad801303c2345c137877b0721015603a832b057219ac0528095064a056c0f0807f08aa08ec137819900aa05e41e7831a814b025403a81e104ea4e1c0cc8429047605e42ab826e812b01d40ac818502b6004c0f080a5012a341403e870a814b01d419582b90cd608ec0c8831f038a09b403f8113022a0564491832502b6004c1129629027610a42158269079e1afc05281f7048a0e6e6d484a11b550916af2824483ef0d6472e8e1f1c5e38a471081f70ba61bd43178e31074615d45bb424580463d74a3b8066814b38d46d88f671f92022c01180a528ee509a0b3c6610a1e514c39383a880eb01d40418013022a07840b383e907d6103c20d8c3304d244ea060c1df03ba266a03ac08303c2470404180132c5a093c089811524ba3b845f7401380260c941ca40138106044c08a81e100fe004c03a91ed0126090c03580c084870f6c1e894b28183100422e842680eb020c0a982430181004e08a8769048a01d408a83db0b920ae433580832c5a16cc08981e123da024c8e0801303221012009d62905721dd40f0811500fe47b4009866b178a141c28d879311520e6c98b8a990ffa180ca384245822a020c08981e1048a47b420c8092880b233c24184050e0901d6041962d022604540f08075048a47b4049801310a1106611f838480eb1724041962d022a1da415c866b2c5201fc03a95870736094a03ac001083201d2060c113022a030448784d090a3028c1c246e38dc62f321fac45d07e914ae26d852a9077008c8c64135826a47ea0afc12902bd06ee00581ba8aa315d42a842118e220842411c6891ab508ae00c822a8543161415042958eca0a5240ad1eb1a19015689d805490230db4694401f8a1a007a212c45d08491d163a28f32901f0bc4821479d825640820acc1590f39203614c89e888a7576471141e3836e071c3a64181830258a45244181830228cc0f1845305722934406828f8a1e4a820c0c45303c6000415c8a4d06da0e54833896d03ba0a3c50b88f10302291413793c104a20bea0f1c1e320ce259c147c2b9149a4bf451386cf06be0a3c03f896d149a58cc9bf428f8572293497e8a2708a6364c4e141e3946639cc147807f142e01b40f1480d901a28ca229c537250e114cab18a38901b0d8452645a98c1216a2405c253094e17e2403cdb71fca3fb42468fb8900b378c6f08de890070ee499e89f88247048c8ef47fd8ffa0c24a8347fd94a20be453547a592c60a6451042198ab6158c10c932e8f030a6455f4761876a0f8a2f2c5e504a51d266308d671dbe12a486c470182a605640e846bd8572303a356c5850e02172a328c7c124fe53ea315c1210f49185e328884c8bd312947c745118fe2211c46f43919a760fa217ec75b07220bf2263c36522920a74899444f837259ba071c4df01c50d4e040806b06a5105e2f4927a86a70f741ef8e5286771af4963870919490b3e1918e88856b1d14263844e81cb00c40198164816749e415a4001882e47ac1678fe1082e16340008e9d01662cc47ca83530e9102ce20b85111fba1d84788859703ea08941678fe10b1a000474e8fd9186a369c012803d19f61e1c3c780e500d6457442f8fdf177e15cc2df86130c2e1a5434b93950d5a19b47c08fd70c560e9c748884d164202cc2e7833b04ed1d861678fe100023a7411d8f950e921a7632084f68c87190415c866e8a23105c28883df1b4d14460008e9d0d3a190c7ca8749082e3f6411f8f110ec21e1c3bc85111fae1d9c8b247618d3a08fc78880011d3a190c7ca802519623f6234ed1eb082d190e0de84178002105a167c0011d3a12a47ec400190063e040008da70c86)) (q (ReplayFast.packedGroup 6 0x2e43618037122e02041e98157254a08f43df8219042a522c08b8ef304de2ec41778b0d06d24e242a2421987be02e448b85471e023ba425482192b8a08d22a3c54707be02e448b800125ba186458982188a8f16441ef8b31122e09ee82d911a82af02e42c88b3104d20d4c1e9827b02ea1c44412815684f716441e9803707be2cc405c86c304f60e74a458395022e2c349c48099228a07da13dc08323d502e62c88b310172020c05940b98b22245c04083d316620f7c1ce827b161a190c177866b181e287c8b9801b02d60a0c2fa854700020fdc05c45f584a616c456b8bc08a8f2b5c82d427b961a1644036826906a6245c1ef83d3166209ec47d82ef039e068c94882531e02409c000427b80da09a459886ef0cd627fcb3d827a8a8b15144ff864d04a515164ff85b0889f151422785468be70c244fb45e186c227122d3c0af0522428a22fce271cae186c72c427ba64a07f49ca824703fa0e743248252839304ec019811729163bcc15c80f71042072413d946d0242117ca3c95a90ede079c42780c888bf0bc45748ad684f7072409d8033022e03dc10a8cda839304ec779803304f6074c5e380c90a42072213dc13b0572208491087550066522c088830326b62614a3691952c3a334a0afc15f057220820afc11102be4f1408895a909ca143c77b41c98572208408881c902be1dbc42741c982760ae441086610066079c9e58369054e3bcca45941b0a9a117c42781c90e6a032c14f8985191a09ea175c50f0cc254cc69842a7a262169a0abc2530bf21244254906481c3245c36185c50b821b041cf80e102ae4692070c5e502ca27ec07082a7232a1dc415740e1873e17940b286c30d8227ec07082af0ee21d44007920881c3059436185c10a3e1b044fd91a10d0e3304574801b05d606dcaf880e11dd62c8c2d4c1110be5055e0ab839f231604dc66785f519921b8a29ec8e1050506561f081ef032a126e00981648693172493c419587b60f841ea84510e021c140f785c90b0206544a082530c86203a0cac5c90b0207bc129855303fe002c2e086af0d6a4c740518349234206521a4c1ff001e002c32085a9069106560f785c904a6154c1348b430b021704357866303fe002c051800f06b20bac574871d037e06dca6f86092862348c0ca85072c52146c92f8bc70a7a210443485e11f6e3a8424d8fe28bc33bac59190c311222fb22a9c9170b921abc0f780bb04de1784320880f04fa154a380c1ef04a649e42e487008e0b07bc1298701854216040f78701272a149415c86e08e0307bc3da91448ddf19b4992863f067d0a8e151895a8dc3346c5c486488dbf136c27389a88db715142a387352b3d1b5e0f784fb04a604fc2fc46638cc6182436b46a58d4a339c60441ef849207ba36cc249066d1afe4ae89b109d226ca126c24d07c91936a8184591ac506968a581a48c934cbc8a2462f8a9a0002314cddf027a3b52313c4a304a513ee48b8dcb09f63704312c61d1b3d13ee1ed8dbb1afa13ec20f84111b9636fc2bd86ee89f713ec2abc9171b9513ee1ed85eb09f5144e1e88b9289f710ac26ec40f1b7610446e3849f04a513460ee88fc892704b40da41018b920c9c08044878e3e1ca43134483807a232a23bc0131dc51186287917a82bf1ba43924077802607840af90e900ee2a4a205c083081502d622b919680f3004c865407180e201e405a4455840211ea229c01308b505ae3b8816a8833278c2498fb884af004c12b440b80262cf2202c01311490b3e655876684832cc4167855b0481054600081510a990dd633086cf06be4dea1a7c84110d22fb2154c013069d02f670280d1017904be09782a8868f1a04326432f8c021d8c21a432580660c7e009948a86374d3c931934c85eb2a449a642b38026102a0d2d3fd034909d622b8ad284cb1cfc399874284bf189417a42458026099211ad103045f186c000422da69a096c23b4219843208b486c4219a52a09143ed90791ffe39f4015911f046a086488283d7223a08bc86f42458e9208b61ef83dd220a0866ae28ffe842f1b0c0c04211876e208cad841f793fe094a0f6c1ed1cc639bc20d8e750942122c73d87c51cd507b6718845104ea13ea0e8c37500164d5a0e2c6cf11a1058e0f08013025a058a0d7d36d24e906661b0939a8313144c9e241778d0a55920bac2111d5905ae69786c482c30c3c0c04159802643a2037c0132c5205841ac815910721f940378043154605ac6b08ac482d746a49c2829d24b22a2a037c15910721f94b14818902c20d6400981e102d60654889806f038205dc0ba9233158a2a8c8d49385053a2a2c925879d0432085c03c871882d758a456581591062222c0b083590a0e148c56692130d9a06620acd62902b258a40b58507035e010c55181991102552c55f846b19c106be0b5851b2c522b2c0b0816b0a0e06241ac8ac5035e2a8c1b48160835f1b34909888b0fba199c44091a915164c6455f416bac5219843748189002607840ca911300de05ac0bb8ac5193e224451884f1154622042358abf19c22b2c335830d20e5066628d8ac4831358a40b083590026078415c8acd0cc206240ca911302e605dc5628c9f11222a8c0cc81c506462b2c90988950fce552c23584ae83332b34178866b064606645454189ac520ae40b081e1031207443358c292cc20c8c1958a31035e) (q (ReplayFast.packedGroup 6 0x12e4138859e87b3394401b9208823b00dc08e404b9ca20f9c0278e390096392411781ef07b10f9e7338e611ca211dc2478e5e87b30aec720422f922e39941178e6287a7009405c8d8081933bcc06443ab8026444a1d1c5dd12110dbe1b782a887330f7405c43978e12303c614856e8237046c1b7c32b23d504762e492088237004c20d80b902c9002608d811d00110d9e12c8e6d2b910bce14f82f306b61f7c43942ef83f607f4106822c85d7141c12b42dda9d62104434884310fe0c3c274835f0cb2247430d90f2859f1244247838885933be42448d508557195c9d242738aca1694a40423589ca0baa119c4e513e108a689483610c15086666f8bee83db58444248d7c836f4d1c00140a78462029a0aac5d10bb6510a07ac6010c0629ca071caeb09ca2802049c6850931013e01a80e2802f245c00b82191ca5005e817801706a6374c72983d1212a421c0a181eb20fe25bc11f8f3106a6374c724847700460b3c8494017802e394c0278093049240ba049c3531ba642540a180930e361054724908b011a0dbc000409386a60f4484a858325ee488c0f586ef135d013e84a927907a21c6c16e851903964bdca9284bc802f00d42c880171ca500e601c86e90096018c48b8093009e19ac01c968f00c6012c48b8093036e013c2c686e90cde190431e86fb0c9e49e40aa846511f603d20dbc9170126013c84b90950f8a122c849404f809e199484e4093a136013c4c3803b203a0aec5d640398096018c0a884210072024c87c84151cca438c04681ed036e44120f6c4212136137c01d901d057641720dbce65017237cc2c8800102060dbc05381431e92502482e409380c60544025809281eb1ba408586f3156603d400985d7096d03d60099290812708bc01cc421012606dc07a803904520f4c1e88df081eb03d41e890870dee437207ac233213100e602b8421012606dc374803509be10540f683eb1cc6406c87081f9074a0234b2f87c50aca50ac87880f507f200e41e6842f107600020f6c05703d906de88083d121b5024e21086e9012644041ef81b703da44120dbd09b04460b2482e4093877210840498229036e0d4c1ef82338dee440a114c6e9017207b469d409387721ba402b83eb082a08a4049908b0dee07b4872422980ae1ba472486f71cce07b60f781ec81270ee402b83eb082a1ba497f809303db4c3c93c88bb0cd5024e97f808d0046015c1dc8093045207b465b4229a12a1bdc87d4093a05e1bdc04941ed8f161e545cb8000822717442ca83a30ae6213401f83a310021ddc23983ab07f5013e5e18576809709b4031815103da012c54d85b08097300413680b90096004c02780350322045c07e8112809f00d42c6914b0cd619b423b96832856004c4ff404b80961634321847715360fac8fb804f19c2496492e826925162fba027c47703221af4a4694a91de610a437884410819012e36186c10a3e16942e483d1263a08a4027804b0e1908a63a3876f002614c2103c6dd17a507b60a88063046608a410380b904da09a423b8001046a09cc6f881ed22023ddc5d9808b0f7a1e5c5cb4273800202e430d91051be6040c0538e64846b3d2c2478f428453081c11a82291e8e3c9413682728453081c05c83eb006a16348e1823505de08a480d82ab20050bbe23b905521e20aae48b8273845e00ea114c3d3074e03d4103826d04d208a4000803b0c3637c40f6874f1eed08d617882288467018c0a88207122e16c2114c0b90a69081e009922f0432081c0c880350b06000483f83df04d208a428988bb07a24f641ca8e00845341fc00088bb0b3e308c4ff4207800239841ef847721da0e9c7a28ded04da09a401e90f91eea09cc3a7820701ea0b543b69018843300d43b441b79be6475c6e9415199b2018e0a8800100c6026c1028917217a018c0db81510452168c83f80010b8a0864896936f2516183c12e827d04d21cec59390bf1d4641ea10cc22902a206dc11a8a7d043200cc54d8385197a208c895421980020544031809b1bbe08a410c800102a2018c04d8ddf21723b5409f907f207a059411992071ca108d60a880530469091e0198be880c708a40318249207908d648b81b7197a0e1448441b7845205441ec8ddf036e40f41248218836f054411483d91bbe16142d1907f000208cc03185cb0a9a42e491381431ef5018e000815104520f646ef8233122e42f411f8f37007a06dc85c907b028609a472891d11ee203445d994e900c506de16482c7217e0d9c76a41518002245c15583e5000208d483f81b70a9a01b40a88d5712ce49bc60d8659217d06de0db8001046a41fc1f2808319162aac0e48ed4836f0f940db8247207906de1f282ef07ce0bc41f2823520fe000447d8399072e33d439a81b72b350f9e04183e485df0004136824b217a186c85d4235800208d448b82ef04920aaa177c2ef09ea377a177c91700020aac11a821983de42fc97f8ed51ca2245c85e82c5059a404c83d81d104d208647b84235a0fe000481e82351ca20bbc6ef823301a20f9c81e922f0c5205944a442ef846a0004018920916c60aaa11ad03d04e242cc1128229047e092c79b8ddf007a512c3d987b10f1a1f2c0008e5123a203440318307053508a685d80010c36245c85e42199e6e00f4011800101a208a45d9950d0f79055e265881923bd02e61ef85911662) (ReplayFast.packedGroup 6 0x4413740a386be0d843d282970c15019612c80ec801703840518065025e1c4c088800b0bf200cc9f7831f2836045c15c80f718522ba43e0936f19b60f32005c12f01461c4c061806500160c2c157830708d21c440a984f91461054e1ba95c90f4904be070800b0ee246e40dc8a1f03d239a2070c0a300da002c61d40c3801647da059c51b0335028e059806580161b0a008c815042d002e00580110ee21332008c06505721c440058367197a1b04141828704a207040dc81c7018637ec00887130b8a34bc9e380a3012a16a2051c7b50e261e9405183751461028e17982990c51019605186b50b020ae40058cbd0b8244ac1548065290e18fc389880f0dae09fc08882530bf2136c272803301ce50ac0f38a3c8147002c14081c70552054c389811124f217e2005c0e1252a47ac904826900164a2c051839506d20aa438988211c06333c097906306160c1c0ca84db145920861ca82a90e260ae4388922f0b5109f62d4871281c3245c94a91eb245e09bc13e80e0903344442a94489857216c2135c2b91431085e13591eb04d2020430d90831c9e085c7768040842f47ac040861b21064f9410b90a90fb6122240ac041046e020236bc04500da1c4c04a82690dae05d21fdc08d0a160ef41fd481384b24b6a402c385112e07ec41147fd93da0a6429a47e5a06600023f0c2a70ea21b7c33386fa866b3a9419a8ea08fbf182c99e8a9c8c5f488c31740c9a446032235fd2230d7d1f769118b0a8393488c0e442a7a4460a9a2cfd2230b3d057e911815e8f9f488c53b404da4460132060d22301811f2e9118b9e8f4b488c3d24645a446191235cd2230d711ef69118fba8f73488c56b47b5a4462f1a3d8d2231559175e91185d686ab488c1aa479da446329a3cad223245518ce91186328093488c0244793a44633d23c6d22313551e2e9118a048ef7488c7b74751a44620823a7d2231ef51d1e9118c1a8e87488c862470fa4461c3a39dd22326c91ce691193f08e57488c99f420ba446082a394d22313491c9691192968e3f488c4b34471a44611c238dd22315551c669118e728e27488c7754711a4462c8a382d223133d1c0691187ce8a9b488c2a646fba446261237ad2232b591bce911946c8de3488c64546e3a44656a236fd22324411abe911952e8cfb488ca814665a446268a331d223246d1936911917c8c97488c8934649a44625ca321d223115918de91188aa8c6b488c4b44631a446257a314d22312c1185e91189648c17488c4c44609a44626422fad22312c51776911894e8bb7488c4bc45cba44625c22d8d22312fd169691189748b47488c4bd459da446254a2c3d223132515de911895c8acb488c4d3455fa446260a2a9d22312d5151e911894a8a8b488c4be4535a446256228fd22312a91466911894c8a27488c4ad44f5a44625ba26fd223130112f691189508953488c4ca449fa446266224ed22313351266911899c8923488c4ab4473a446262a232d223132d0b5e1f78e1485470c1c2c34289a7ba427a105c6df05450106232820b1b9e010420e8dda80833684020861b0101082e6eb848d094a37543e28ddc808311cc1248db9047e365411284651bae12440208ddd0f8a0f546ea8dd11db60b5416b913d1b6901062328d7f1bae11cc1248db9047e365411282bf1b6a0f6c1ea89171b9e37446ed96110b3a01043fb877922ba1d9c10582891ba9124623282d91bae0f6c2538dce88e711cc6bf922f05b247ac6e79209001e11941ea89171ba2376cb0887f70ef212446ee82c51b6a263424c8d9503a20b2c6dc44999bae1d9c6ea864b243512460f780b30aa636e2239cd7f23d6373c904800f0b0a11941ea92470b96072c6e88d95122e164c6eb80411bb658443fb87790ece0f043898dd488cb374c6d0861d122e376a00bc3b1002d11061828309030106bea75884522aa06ba210c31124d1107e93e930087f3136c8ff43d39ff63ff437a8ff486a7047c33e82d30c6e0b7a117c6310c6a0b4a116c1130f21055664d9442820f17b430b4081810240dc1e981551a5a041a0aacdd9122e42bc7268155210258443ff8799083e393411690ad07a602341fc41078fb6041c858422d845e05567d683d3081e424420d90ad1c9a0d4c6ec8023122e42bc06881548103020416c822d2102129c85343d9811a03c49a08afa845b020485382d907a6106c25190ac810302041ec822d215e37647268023044a0f4c7d680d1084242b40aa9091081e21b484041559c9a1744a2181550f32428443387c5111a42c2210ce4d07a6108420d90808843376406883d30af610449c99090845b0f4c11683d3083a08be1179080883f2e5c7d643d9a4f20f64858422d883e42b2040c4211f5a35cc009839d06a642040178081214e08b43e2848d214108b617886c3183e48840fe822d22891086009806c87cf24048cf43d387a617ac729410787ce40dc598855f07ae0b6424e90a1058a403c083898d24350fe6208909087b30f641f3c2cb05b10f6615f8325201d0f4e48b90ae810302047818dd8845f127c8534217983e085a00bc039002d012e730804b045e0f4c73341d1847607421e9c7c5091a397a117c4a50097012c708822f1cce12a4730422f845e394405c8d81009638441e98e6102a207bc7208165000241fc4098cb70f0e1de48ae811d07b208fc70d91a32896))))) (q (q (q (ReplayFast.packedGroup 6 0x36bc0b28ea7027a041436182b9039e0dc2082c3551b5e040c289403f9d4e050c66c81051ff60d546d7803f077205947538f9f027a33ec3c3877906fa4fdc8d185931e3208fc150931d13790df625c84bb1fd23e7c753848506e30af47c4410587723a9c1aa8daf1f3e04f401285b31e7208e4a1393ff0ae241643c38fff0ef24fe440e84b91fd218fca1895f31a761c2c08285031b0647dc26a435587323a9c0a18ff084133ef42538ea68367020c9f24143894e3ef2079c4a5091a3ffc63b8fe8804f3fec7f88fbd004e03cc7ff857d07661ffc3c7803f115e04fc65b8ea725fe3e7a079c03f004e07bc7cf8ff1028632dc45787870a9e1de49fb84bb0f8a3fa2067c1031e3238cc23d8089081e3f4c2d9805723d6093c01d8fff0aea165c01180cd0b7e21743cb8bd4819b1a647f840898b2e033406780d3004600f40fa8c5120b23ef41d09309109222bc3ae87f722ba50ec104811f271621bc43a87d70366548c0798088815f02bc81c43418dba140420a8504864f516c916868926f90a8e283878d02f244220a5c70909ed03764058062815b02b406e41158a3a463a075c65d0c0a032a070c59701d502ee198914504a501be03789ec81730eac3da4097854617cc4f3402f805e004c13a845107da0faca468ef328361af407b8211022a0f32017c02f00ae004c387810b08a2245c05c82f11702138477986bd12120ae42c6866b0e52025c193814b2ae618ca05cc01308a2245c05c855d0b1a3bcc48440b9802600bc13a806d01720d241a091f701c202ec31980130e1e025c18382528693062c06440b9868209d450f8451122e15fc05c86bd12110d06009870f0d720b0c332427580261c3c13a834903de094c387830f0cc90b0e187825284eb0d2435c40e1a8424fac9b0851b07924da407040979de61c3c35e84e509b6025c13a85648127245c12980570106018c1d8842707ae024c4ff880b01330264a3f40938106245c02b80630762109c1eb84510a0e094c15c86c323ee193c04980e30da614cc14c8361253a1b8cae483548127146c049406385860d040318917208d018e7c7861d00c50d0606d82c306810d16869872086830f848228917089a411a161c39901b70b0c6dd83711b824c346be8341095636fc06d85f9005217ac1b88dc1058636ec2bc86bb0082106c97689f304d2367206dc2c31b760dc46e080db058636ec1b88dc10836371c129837d0ba20e946be83711b820b0c6dd8345079e261c3e28dc91b7a12c46d98dc30ae616543c181f90c721ea2258c2c31b760dc46e0841b08ee103c6e38dc315f636fa255c37109ba37021bec4a11b990dc648b86251b950b0e2ab83b105860d066e6834506823722161cdbb0956371c1b882c30bf10dc62588dba85870c940c88db3058601021a0c61b1b3d036e2078dbe815f186420d902e811f023c1299035091611dc818408fa06a189c2fc401f8eaa19dc295801f24624ddc41486132535002630180af06fa0774a8e8193260e2ef406d883f1096016402e91c523ca166c2e9808b0012023c3d7400986e20d04a1d80090f6511fe1b4818288fb2eeca8e872d1db111a6450800a88c71cb4462415f82be1bc210bc21708c9116e2fb84d709ca2782072c08301ca07fa03fc75f00fd056e0ad807088074ecc2d14139802604e21dad0d308f90ebe3928818846b044411a436788ba11fa1a5c3210e0d0d160f784fa8133003c04c40798aba01e20ddc015037500ee48b803a8677002c38c4223922e088a18ac9770021087e233833a836306c410f4285802621aa0c7c0190509056e0ad818e85d3203428f41338f021592094c0570265049e0358810803f1d5400f411b98ce0ba203cc56908c5014603c82af02360cac03c811b0a4658a43ba831503c201e428d801325a2116c38a852305664844094812b024e1efc1f683b5082a0edc9b883450e6201448d795970ce20d2c373431583c201e428d801325a2116c38a841b073d046e0f0851b00264b4422d871510d6046c1cf42af855e0cac005801303de0b1e1b795f0855f004c94a824910d50a2e16380c284fb0c84177424187de13ba06dc4590806036a10bc46d095107a601992d6832711641d7964a82a7199418a870e825f1f7418382f709bd0386342872081873ba43f28ea4814718f45ec401181460a2c07080110a9a479c005871f025e245c3a1874f0572030c3a386590cd65712097c0ed122e0044005854d16a2079497f819304dd03b6051829101da04bc1ca8616825f0a2c05140ed870e1532051c0a3002215348f380ed052e168a076c0a3052e0384005871f0146151c2de831703b20ae42c4874681c301ac2a640a38a9a01ac0518a150a9a18c422c874f0187002c0c094eb108221a4421887f09d20c3c00882b90e8e196416e94ed0d521e74393861b0daa4c2a051c01123ce1532008c36d0a99002e00589410a99002e061894105721c44005801104d2028c97f929501c20a04968827c81c30ae43889183056609f2051c01104d2250400580c305721c448f5953105061c7412081c707d20acc2d78713042a16a2008c91704de002c8f5894101860ae438880e1014603b410b801104820112076d2ff1a21038606195c91a964b3a061c00b03de250415c871123d6245c93c8d2d0b1e0fa403280a3018609a49d7845b065a04dc60785d88187) (ReplayFast.packedGroup 6 0x19aca0d8ef3122e0bc41908035032206340c387170206013c01780c704ce09ba027c1910a0e508400982b902160004027841b1b35013e55989e50ec62224272856715dd00d615c866b064244f4a108917004e001c35b80132836042c32782f1100e16343378709006a000422e83dd081e02dc138804f1c0e04e413f85ab01ee38b46d48f610046311207bc7b501c614cc9ae8872809f0ec400987b50216193c1ac804f156627943b184e50ace50bc3108ac2806b0ae42c6866f0c7a004ca4680f7283600d469a86bd1de600bc30784430e1a5612013c2b90cd61ac4009941b0216002c019893706424fbc098802706b2064409c93c506d2041401780c70213072437841058cd6002c19087b503de193c178810502661ff4afd84db07f21be43d08a8b0fa22a8a082c91705e2041417484d716e64c1428789f0820b1d8c48b82f109ca159c5b993050a1e2b0a013c0130066045c07b93ef057219ac358813100160c8449b86b70d7a30a4a0d810b03de193c48b82f1020607f411d826f031e1f6c0a5936f04a209fc91e869b0f120fa40e981e7040e0ec40178105021227945598763004e50bc2b3947c82134294ad082a2820b038c299845b05320bcc3c5851882070ae42c794870345013e2c6804f0345029e7168e31094e389c2518e2f014e033a07dc0fb092e38ba07dc4971f9e03ec01280f10732042c48b85d5085202341d383db020630040228f1503ea120a081c917000e3fd42b98fed1f363ce41e78fc481f70e6424b8daa81e7245c00386931ffa38c46d6802301e63a944f98f6304d20b3404040f39b5a38c40118917000e1a4c079841b15ba10540aa8fd081e711dc7f38ffd092a3fd2077c26100f24e641e2818e81d33ff437b8080819b03a406680e9083a001c349841b079e103c48c80ef1f42094c2508f9a81df03bc71a8e2d094238ba077c007073203cc11c802301de3fcc7f68fc31f9a20dc2a892190ba212e442b88cd1002389457d84eb28b63f8a077c0ef1f9212847e240f3873636c2077c0231e7103a61cc8dad1f3a3fbc3618ffd1c6203a420d8add0c9a059419282bf1f0d03a67fe8fef09423fd2010c00706b200fc15885790dee0b3470580211d4a03a41cc908f0c32000407785f110ca103c3cb86b281df17442078e9a81d300fc166835905620084752806703a239fc2cb8045005a0cd49848e98804309248f58020819f106c000408b81163a2a010c03f04461da401092951d32361c70596110ffe1fec3cc886301163a2c13482d910b217440018e9b1d66035a045d41d2c2100feaf8838901160f7c6d88025006e47ac3b48225047e0ac47d08f1b1c6a09b4134813d057a00f47b380cb007e103c000812907cd00fe2c183df1b623e8401f8f670ba63c6c01e81f51c6a00941768fd5234a0e947f580f107b22b6c1a1841b0251033600080a7922e027e30c800681170e241cc8db1004a47ac1128ffd122e3fcc0458007027e1a4c90c8fc9013e3c6c60081650d86144c1e78128813f165c01e85c70b7d022e48c963f180236c40458ffd1fe60e24022803d19f61e1c8ae943b05aa245c00386190002027c8d28feb01d20f3c7e4409f8116011419a8919122e001c8b38067013e0d647f980cb0d3e57c4b1f89031b6209a401e8f6719f6184c3c387b722ba5014a1d833d06d5027e16286991f09022e7898ee51e35022655382990c1101d603a875080fb027c785407586be0a9a033d0c900ea01f4065405398de0b9a01dc6610cba1ce2013c7b50ec614fc42187a3004e11e438789e52539009e0a4811f024204242af40079fe2001c6d783991f7a12342528fe90f8a3ffa003c0890116001c01d80ef1f3d001e003808b0b1e014c0138ffb00ce50247cf86a11fe1022e02980271ff603347ff4089864a001a033c027008a3c647198ffb1f7a416404494f680a7001c02983251f11014e0298fff014e0afc7cf4053804e3fec0338fbd014e3e7c1468f1929721fe43be823927e63f1c02980071c66008c98485550fee1edc019872f0206022c1348faf05763e2407d837f292d022e003858f1c6600cc7b2808b04aa4814138833917de0864a4b8439082d029e0338fbd000e38cc0118033004e3fec0538fff24f233c411294d71e31029e7f88067094a3ef2033ce33004e3fec0338f9f180200ec78c8fff1fe2033c0534067800e0c947c4806701df001c2c88033004e3fc417280a188ee0bc415c8a1f06de303c337821f1de606740b5942b22b60fda033c2bf1ffd00fe178802700ae001c12791d4804f00fc7de85b300ce0f547f88fc7004e08940039279094a3ffa033c03f085a00fc7f88427000e03cc7de403f87a20f6c7e38001007e105471981031fa6008c1df808d0f22028201fc3db1fee2c341ed8001000e3fc401f806704ea12847ff40678b0603f41ed83d1006a09841fe83ff04860d14a2d403f82ba3fc2003c03f000e088c7fd4007820a41641aa8fbd1d4e34ac3fb8143074200fc6d78025000e11ec02d81d11c66040c7c484ad03f203bc7fb8777011a10447e94007820a41641aa8fbd1d4e34ac3ff87990f1e36bc0128e33036e019c0038b2a836f3a9c1aa8daf027e3fc20a1ce3306aa36bc08281b71f79041601f8ea706aa36bc111803b18023fec7ff8f19013e3fc201fcff1041200fc7e383d1079e3e7c7fd86a106aa)) (q (ReplayFast.packedGroup 6 0x220c43d8331105e1f54092936b09220a7404e8700809b138c32e82b9026e013442182f910fe18ea031c063026e03ac34a815d057202fa0aec0eb0a3e018c34a802b0216138c3af865d029e4eac441882f1ad6124415c866b0a3612ba0a7c2f10729018e34a80eb0056245c271865d108620fc43f814f0a3e19dc6aa82f105721bd4335857702ba44746ae8062829f1a54015810b09c6116415c814e82d31aa42de89bc82bb042c617814f8cd60e7c296841b095d03ae15c816901d656cc8a0802b0216053c28d8196829f1a5432e84e3005619ac0b4817f026e210c07595b3104e11ac0ae84b30a1e053a0aec10b09c60a9428d911681d71974271817f026e210c43f815d009a212c3f981dd0d2a19ac015810b0ebe032c0759195057a328c1c786a913e216f418c89c482ff05a434a866b0056042c271857702fe210442588690fe6158425e818302f214dc38791c9168217720c1d5b3092203ac155417f8aee143c0b4846b0d2a19ac015810b09c61d7c29b88b30a76067c38781792b661244075928325720aaa0bcc51b06cd05a6015810b09c614dc32e918f009a0be431d8883108e04dc2bb866729ea17745a087b4826f138cb25404d89c6146446088c313ba11640b591c913aa274c1b281688057138c32e82b902f201342eb87bb108620fc425882710fe205c3f984b502ba11ac01581370aee158425e413782fe15844ea8691026e4eb41dc933d1d1a279a0bfc17f13b9053e0b589f080571a5415c804d017e138c32e866b02f2175c3dd8843104e12d4235875f096e0ec44678459005502fe2bb84bd0dea3c8c28f404d8cba1a5415c866b0712138c0c1804d0a3e23c4248945b029d013615c81830aee05e432e86950cd60e24271875f009a146433e86670cf218eca7a85dd10f606843ea84c705bd01360f28ef3026e02fc29d91c9108617744138885096a11ac9d692fd0786013205fc6910a6e1c3c1e18033017d05a61a68168830705e422c865d09c607743dd8843104e12d4235875f096e1a5415c866b222e00ae1d88917223a007487d802b082243ac1a881f082ff1a4409b93ad1d1a200a0bcc2b909c6141c287857702d602b44f8416b8612197a0b4d2fd138d057617c863a80b302c430087650532076c1bb87f10fd21fbc3cf881b10e202d421b965b00b216542f785ed26a216fc365885705a61de433d83c082ab574441a41538036093a0a6c45d02a104ce099826e821b04343bf40ad83ca01ac1b6819b00664f2a02dc05b0159052e12c826e82930d8c62041438cf20c042de86aa827b173c36686d1233904e61e18dea826707ec1bf41318a3605e40cd84ff08ee10aa072c0830935037600d80da813b0d940c14093848a004c1634075836a071c3914073836a108c1e181c708d60b5c22440638c3218541e5403d977e00f45ed405384d23d6201ac17905722b3c24e96291596146c287803502ae0fbc27f846b075608d44f740358a362ae495b873f084900c600591870021006e02b81311a5a163c00d803101ca0374992866b033a00d497b81f6806304c4099805300ae34b400d80630b1e00c49f28c0d252a039403991f7013a09a43e3813127ca00c41cc8d2d0b1e006c02b806300a604cc15c8c0d252a0394039809d04d223ec48b8695027a287c99180450272020403a936f0afe0a1c1d19175226a10440494139827200ac70b8e3f22de09c403a4139a9ae0e0a04ec695027a011404e91f700f604e209ec0451f3a3c24a6c8e228273287c1418139143e0a0c12982a703e6040422d4139853e0e5437d409d9c6e3c74a6c900680f705fc1ab40538262163c029864108264f92029c1311a5a163c018807b073a014a03dc1b30261006e09c801b0d2a04c42c78d2d006230340728053072a4512029c2e7265e014c0df81c70ac615a4131807b013904e600d86950dd604c200dc01b02671a74098401b826200c400d93e280f7101c2b7401b8262163c6968083047a092c099807b0036451450f82b90ede0e5a00dc01b027101ee099807b047a020c11281310b1e34b41cc805705721b8400d812f0d1a116400083d7025e597c31f8db70a2a428c2d383f701623c4c6f78fc282734c949974133826234b41ca407b847a020c0988d2d00f604cc29284c90f2609a429e41338dbe0bbc8a2407b849608f404181310b1e34b41cc8a1f23ee006c03d83d7026605a43b78b370a721ee2099c917085a141c21383ef026604e40b581010ac610245c341398f7204bc346936f0532055c294413382661ee465e936f070a1032099c16b0202158c40f407b826234b41258a1f047a020c03d826905060e543dc407b8732092c1f18451047a04c46968a1f0d0647dc03980830b1e00c402b88fb0f7204bc03d8cbd039a0a1c1c28299068a15bc69781c10372071c31f91bf23ba1ed4299868d021607a4208951d2882141c42184790f460bdcafe814682634a540988399122e0b243a4861b2be104c6009839d064a0e6401887db00da085477989fb072a014c8a288a8813f187c04f4129861e457a090c1530c65047e0eb83930fda1e8c0a692a8822f00cc10a8130820b044418384db0c55040e1e980f281ef3c04603404f880a037a024c225008a012422e8b1a804f0ae43359175057219ac4a082b90cd61ac4013803580661f140984027a4f2009c00986bd0572) (ReplayFast.packedGroup 6 0x188a059c51b0755026e04d8005001638b204dc09b2c52245c05980350ec602fc28d80b9018211448b88632818316943018035000a002c031862f0a86578422e883f0462439c2c340bf800a002c04d80b3004613ac01a806301a618bc3b181dd0a8646d405f845d14c502ce04d805709d600d43b18005001658a403180b301821ed43218637093252b430583790d9e4bbc00186330b0e1e442a186010e061de4400883f2bc20b4c2f785ed1c4a205c2db884d0f4e10ca060c02309d61d8c03080bf25de279a05fc1dd0c0210d438183bd1c4902ce002805185520914028409b800a002c00d8da880df115464b4035806a58a4002849f00de075403180610276002c92f80dd065a026c3198ab70f360ee49c08532813758a4037813b093e018c030925f01ba0cb401a96050a6500d6b148005001601bc24f806300c204ec4154005ac5202cc0808063000a00d42de83170cba43ca01ac101000a0764b14813b29fa5474422915510861e8c031833b125624b424e805b00c2234c06c81ad015602fc0a340058ec60404031810f000a0cec01a892b125a12740608ac70a12477c41f91b5102e20c4535809b0b7616dc092812b02862b044408aa5027a2ae40638b00827b11b428491df108a455402d8871107e20c43b191972642055cb2d805f011a04f4278816f0efd050e24e960527022b9455c412580c604040878005067603043b1849d006a2b1c28491df236a29ac04d85b70b762114438883f102e210c416892d12562a341bd8125158204b40a18ab90c024cf41dc84d32cb604f42c541438202053204dc49d006a2b1c28491df108a21c441f8831108620b490584871572031c04d8a8d02862b04092c4d70249050e9aa8139056a11ac120409b806a2b1c0959605158222045808aa4800b043c002809b0a1e0ae424c409b82ba161c30084e300c616f43b181011146133c421887f0286137c03185bd02c212a49c0809b050905861868c7082bb138c080845d026e053431783b909524bbc23282170a1232a2002c063020200120a6c3c3026d00160ee82970b7a138cb25914f1776593442285fd0bfe195c32d865310e24e34098919d000a247c44d814c82630e840a68920821f0404b14806329fa27bc02688c70e262324b2585bd108a2eecb2688710bfa17fc32986570cb646749c6410180c6040422c849d0b7a043c271865d0d5221f443482b9093216240e985d70026442c30581138d9e0d7c5f6410f8202116424e830d00c5043600d8204820358a4059c0b3027601ba059d629093e018c84289ed00c202ca05fc10f021902ce19b80dc803f195c00f40718a2e245c2339169085a0eec39984772951018e03196291461018e29b810100c6141c0388a350a1628bc1d58169265901c6031850702020d6405f86950226066a031c2b90c2e477c421882d08b202fc03883ef02ae28ac03180131376057409b40638c2e01c41f78157145628d48ef883f1062210c416810106b2116405f80b3026e28bc1e1806280e328d430b91df107e20c4421882d02020d6405f8131145e05e49ed816100e2114c031c063145905e60098161817e26ec27481610c2e477c42188270cae007c41e84b5145a286c0bbc46b231d04c60808359122e04c20b0c10b173a04444dd81e10202442c996415d87720f0c8c8411380260cdc06f410182ba245c30b80bf04de04040898a208203094405f861704b2283c271810082bb0da45108617017e044e15c84c5146902fe0c09175146205744dd81131442139415c8a350302472430b8459017e28c2089c11302ba05840b4ca310dca26ec30b92b72a7228ac1f784e5065d05860c0818902270ae451a861727ba28c422c833b000205744dd8617146211643b188db107e20c440b8a2f0a1213940ea833b11ba117451581570e0632ec905933d07e615cc02e94370226215a0aec16102ba28b40c0861705520bc41918a1b00862884abc87d9108e135cb25416182c206020aec18102ba05861d68a3082bb060447583b9025a0cec30b81dd08b20f0c515879b00ae0aca09bcef508ba18ba080c2fb2c9503ae063860f0d3633aa04ec30b02c1018e33b84d9114d0136b148535026e013415c857702d212f41b0806325de1c3c04e871304fa04bc287929c813b018cb148169057215dc25e83610139018e15c857702d258a4031404d81d61244080815d0d9a58a429a81690f6a01341a793c082d3250409b415d826e18744a086612c5214d428584bd0f6a013417e410189220404b14870f08a214d428586cd026e1d8c3309377112a1f9c039851f0e7611b41d4819f2505040624886612c5214d428586cd026e1d8c37e91f5112a224c0cf87b5108e1f9c438853b250611ac0ae851f020205dc00593b50b390576b1484d70a6904de2899629005614d2075c2b90aed02fe2288f26813b14d428792a124761144387964f0e75018e378804d097a14d428792a1254e48ec228870f0fe2138c39d81790fce144c0398490809b0d8425e402b8cba1a5429b84e3005603ac026806308d6121405f81f7013a04dcb25816b108627a443f831902d104de32e80eb00c611ac34a802b090a02fc04e84591229027604e851e817f0af415c866b0195027633b84e30d4e220c41784c305720684a298576809b03ac271875f0a6e197434a804d0a3e146433e93ab03ee))) (q (q (ReplayFast.packedGroup 6 0xae404985b11a62013206dc0d90006010c22c83050cbe15ac272850f0572036c4e840d98006010c06c80f101f6151422c862f08ba29c40148043000603ec2a284590526015c14240fb83be16f418984e30b12197c24440f1800603640219257243a0cdc12940d980061d9405980430022168c53f81db0b7a0c4c60494730fda29bc43f8c7114ea03c403680d9139903c622e83c300f252cc9aa83f5027204b4339832704221a9432795f081b7004404940d9866e1082059c467008600440599617278a01b406c80db01df013c0f7874a81b70114a7d839081b31dbc00684f923ee0872059d1eb08ce043202dc91708ce47ac02d4043808658a450a404384d6004406c80030c621164021818116e226d401480b31426222206cc26b00d626d469888430f4603644788181107a282c31881dd0ec64d6c8e98a1081b301ac4da836d065220cc50540438c621164008894100060ae450c850f01b24a844da835d0086283206cc0110572066450c40bf8c02458a058d29104bd003600d85c90016494c46685c90016494c04c800d0b8a059402682b90b82245c02785b32cbe1dcca438c0f0c7e17ec05f845107aa11740ca833f01c6458c43a881b01b210ac283947113ea27f427e8445016210dc25d85df057a3b5a06cc04f0822106205fc00107ca109c21f870e801b17142e481ff001a1ad42e08917009e396c2338e770ee60f9421f9492813357c4027c1bd072a0f7c0de849b23d617241e883db0132013c37a877b0002115c22c8097017e4cda027c1bd04a602648f585c90b86013c1e883db0b060f7c05c826908ee064415080d927021b6c4ff40d9830a094c3b68c8f01b23e6c2458f9681b31f8497b8d3c813306f48f585c907be160c069914507a20f6c12980b92092026410540d385ea0c6a027c11d009d031e2478fa0809f245c150803704de06f41e883db0b060f7c027849b072a2c3406385c30cd6034c20a80ef01b205d4158898d13fe191417780ba81b30c7c04c900b024207da069d135033622642148477063e081c96585e6818f245c0de804f072a0f6c586877507be126c1e886ad0052072c39e826504a6412497986bf0a362e62060cc67218102fe22784150892111c0dc93d4817b3f8c07d8ea08173094c06d85f9027e412402640ab8b42078c13940a98ec612da04dc65913e502262d883610b4901ce2658a3680df29a453f88b114e900e600b87290cc2571200bc3b1003600e400b808906b602f424c40638c5a41da02fc4630d49016e290842c8097161475a403580064c14395933d146d008e014806d066e036c01186e908a2000c38288730fe2211c0258659006a53ac1d7404b8eb6236c331402380da000c3ad84510e0a245c0148713009a1ef400387f1108e206c19b80db1c46008c025845d13ee281c26583fb0a81012e38986e900520cdc32c80358cd63e82014c4410005001619d84e90e25000e01a804b2c52001400580030572016c28491df108a21c48aa883f1062205c26b84e508b207743b1806300be14cc4f888c7029a493c99e815724164c848cb80292cb5017e021805f2a962a7c249807280b700d400182b90152012c22c81dd0ec60014031850f2622135c2a0883f108a205c8aa805b0156026c03740ab800a0dbc009800b0a361062054cac9016608ca037cab5157a01bc99e409b806a012c22c814d08ba2af49598a6480e71f7c54f806f877223aa02dd629000614cc01a804b08b20014005814d249e180428782db006a012c0ee84590ec6150441f881700c60014005805b2c52000c29984b9029a493c265932124164cf471285b722da0f02025c0350006012c272804d01661192025c003006a0014b14804b0572126436680350a16000c002806f0fc601cc272804c80e7010c00981e10c1645e460884de80df211c3f39679033e175c278805f80260914167404b8c66139426b804d092612a2001c2b9000500a61f9805f017d000e04d8035000a002cb14800308a218cc22c842f0ec6126423287b10d9a00a42d280930c061ed429f883f238a20c403984a9042e1834277928310f206a413b402988ca1b349e993992c9e0fbc1dc84a9042e2fac27781a102a9000e04d80350ec600140059629122e018c014849908ca1ec429d883f108a471440b883110e202e402583ef00a2161c30083f122b216cc2db80a900de02ac41886370c86019430583792a9608bc3d58799000638bc20d845e80df0014005806300de1692055c02900c658a4002800b006a1d8c24c809b08ca1ec429d883f102e20c402583ef00a2161c1f9884510e202e46838e2c8153553c0a8405188ba4f4c317404ba57606a495f800108ba161a014c09b00522b2401a964b000a002c0318c9300962aec09b814d077212fc561404bac9621148aa8763016232ec469805700a227c2014c09b006a324c0318005001600d4b25884510e202e404d8029015202ac0588ab508ba0544683804a8153592c42291550326234c02b805113d500a601a8763006a018c002800b03ba592c422915500b620fc418800108ba030405481a9035a02ac05892830262247c01489e70552056c0284029ac96210c3d181dd00c2051c5b5802901e21dfa060d64b108a455441f8831102e07740c984d111a6015c02f8051118e279c197870324164cf41f980bf845a2f5205cc5bb0bde) (ReplayFast.packedGroup 6 0x14c434a800303ae4abc3f78871029a01c4525855311d2239c0728a3680e3075c95787f1108e1d9446d406f80ae0c1c001405780e2015c15c89c525fa26e436780750302013403789c108b202d447880c506be107a03ac94100e3000c03882b90bc101c615c806f13821c4c026845900064a8428789c480df4bd4001804d0e264bdc4e2875700ea58ac3f5886922ea01c4037818080eb4bdc144406f855626fa02fc45101ae035202bc06b05720db402b92f500be00aa034c1070f21017e05689c5009a270445f88bd0a0e477c0918841137221a40894057809a4bd401582b905220db447d801b03f6015c5048a070cb219aca0a803f08ba079406440578056013448b826f04a247943e1884723be141c056402bac5200aa021c253027e0372015c0830056010c1b98074808701a404180f10057020c03c86e900be00ac48b8057008601bc3438321011101be04180790056015c02188fb010601e403b806f1392294417b956c80ef020c03c802b00ae010c19580768113471c115813280f301bc03c82b914d901e602b804311f6020c03c80d8810701bc534808901b6020a044c08d00de29a404a85a300ae010c0a4808911f6273418c80d903aa04441818a54811b01bc534836301290226037839514d101be0498765070e01bc09d80b701ea0a64371864b25ee1f2c3a8808927461fac43493dd011a1b3c37f861b0f9e48d207ad629012601bc183931b01ea1fb4049806f29c6036207ac3610105036605b8a7e80df024c06c962900de020e15c8075150101beb148093070e015c021802b0b461b8c041845300dd03660498387090201345bd87eb10d202dc4e692f713a20d8404980b7139a4bdc4e889cf00e20aac4e540b7857201d2049c0d9012602dc287836125c102de05b82b9012603644e884e501f502de02b840b0085024e02b80430816024c8ba89cc8127036414c82b900ae010c1838111020a2dec3f687eb0fa621a405b8a8114ea0d8433082d1274a0a7453d847f011a024c14f8a54816f03641838b7b0fda1f4c14c810502220ae405b8a7906c2559a05bc05700860d2c3b780d9060e2dec3f788710fe2206c3f687d70fd20a6415c85c90eca0ddc59b82030a5e02dc32785712b061d043648101120e241452c8a7301ea596c99e84cb06a60b4c2cc95aa8203587c28393c481f719a432f8361060e274206cc2b922ea168c2d880570086102c06c804c81e30da402f40e580b202fa06ccd31127a212a02fc095011a017c536835b00be025453685b100ea015c0218669081613944e8405f811a1b3c03a809500ae010c06c85a506ba017c205804c80bf017c072939b09ca187423040e58a1e0d3c98040d9811a143c06c835d25c1036628791df108221a404686cf012a57045f640938642333a03ac0750125025606c809505724bd454040db80ae010c97a867f1501025604a80790572024a06cd2f50dd2015c02181e501b60e549dd80d881b7079402b8043277600aa06cc05700860c64906408d81b2297c04680752c522972046c0d914be192497b8a5d00f2023452d40d9a2ea0ae4530864914ba116404a8a5b054e0d84147409580ae24dc021409380562a0a03ac07900ea00ac536808d89c605aa03cc02b057201e403589d080f301d401582b908b21d7c0ee8057008613a4a75884300f20c6448d8a5880f313a41614075891200ae015854500ea169402f85110ac101d63ac807500ae010c02f806b072a013418c84e90b964034b07405f83be02d403585a48057015c021802b00be01ac4e7839505e20c64ab68a5680bf00ac02b804314d6017c1b082eb25c1017e90e802b139e29ac183865e805701e4015808d03ba1ba422c805f11f223dc4e484e929d6210c41f887f102e120432c9153035e11f4a288a650b7216d4396867525e217b43d4880927ee4cf4531845d078619ac86e405f80f200ac046848100bd01e6015808d012611640ee805700860bc432c92e300be2994041845280bf196422c81dd0eb20ddc604865f111208a402f87e90dda1a5c03c402b80d600aa049c05701ca010a015c08d03ba116432c802b09d253ac1878ccb121a43cca28883f035e16e42da872d0cea205c97885ed00ae010c1ca8001063223d447987a908ba202452993f7267902360ee80570086116414c80931086210443f8869011a186c271809501b21bc437485370eea0c543e582dd010e04a4153850b0ce6469c53340d983c2004c041868b195a1bea04ac093108621fc04684e303ba186c1ca82f102cd024e0ee88de811b138c3ac86e9011a1f2c04686a30d5219dc17886f302c61202046c659029e1aa2043c659113e04a203cc61305a501d628588f10bb5018603a840100c1015e112805680c30f0c1f180790ec20edc1a240578126010c043805700c2355c046804523564992046c093244e010c008804f24de026404a91ab043501860438043011a0ae4030408d8126004437492f51282100c335921d0cc23fca030c5b100c22742043c09306da024c48b826f002201ac03691eb1af644846d18d071af601ac043808d1b4a503c5a089112836091a05ac1dd03b20132059c66b2be1024e06c80b30006010c00880db0b46076c04989cd08060c4414a87ed0fe21e8c3cf81050222051405a8a75023206d453740db81b2000c021801101b60c148d687f1108e)) (q (ReplayFast.packedGroup 6 0x840168917003609a4466804d008e006c466804d143e1b0c10f83b70b1a0ae4a438009000a08041e7841b081e45cc218876b017a14cc03483f7071500862c8801b076200b401182b90042193ca43819b279e068c283841b0f6a010494889e515660444054404185b207ac02f4021804200a401182b9180200b4a98803fa7b601e404985a901d1008601182b91802164400d802d122e0084a438091007e4f3c0d192911ca500fe20d819a8043001c010803f17ce015c16c807d0081008e60080370b2200b40148269004600f435b86b105720024a438c0f014619c407d80f3017e024c04a84db1d0500f6a988075017e024c74185a909ca03a497b808c804709a41ac8c01006e164400d8029005a0bc448b803d0c9e1adc35882b90012521c3378c0f014619c407d80d901e611741f58023087e0f1c214817d00f6141c02d80f6807b245c00d802d026e030c053803d00bf0444026403d807a0002023c00100be029c01ec09f15b900ee1299291010202bc047402d802600a44508469048a47acaf84029807600f401480f1007600f401482f1000a080400d86030dea166c3e1881b008e0b940664029802600ec48b803d005203c4003802d05e2037c335404787d20fb41dc845125ce117404b402d85e2033401f82b1005a0b2c1348e0b01163a6201ec03b007a004c023405381a231fc7384047807600a401ec2f1000a44940309144805300ec1788a4f005100160a98004807700f4023805301be00ea01ec053008e0cc419b961d03fa07ec01e8027064a3bcc08480c100e2039201ec047066e07f4029806302520274089803d0cd5018e48b804700a60cc4b0e833703fa07ec031826f021a01c4037811501824e540cd918b2c52106c4ff80f680c709a407181292296044a029c04700c6014c01993ef04a6037c7cb866b018d014e48b8063000e3e742b9801b008e026c7c781ed0ff6218c94c866b0b1e19b4374864119ee014c170409b819a1644327812b04f5018e023806306620cdc00d961d03f6026c9f7941b273a112c1f4918f0d1e1fd204dc2b90166018e15c8917000e011c198866b05aa1a4c00d961d0b2200dc03193ef064a3bccb1489df1fc63e140608fef1e262ea41d3863903f217342cb878480c7006c3358917000e1a4c023803f2c52018c02b819b0c32033a031c01b05aa09a41b4811513fe3d847168fef1b523c4c847809b038500ee48b866b0076018a023c013008e006c0b2403da606149a012c04101020b64012803d1c323b1c7974047825a07ec00d81e10026095c023915125a209a47668411082a112a09cc61900ad04de20d888e826317a47d0412d80360a12095c46704a60f3c4ff86ef0c0d00ae0a5802a8097012c01540eb81d600aa069c0d3005504261388108825309c40af412784e20d22092c81300550046138801081db09c40764123900a00aa090c2710fc1047e177802a819309c4064411d84e20a9a08cc2710b3d044e1388644821f0e04015410d8a9600aa083c1bb005504161c2802a820709c43dc410184e234f207dcc57005503d68e6802a81e709c43a240f184e21dea074c2710ea103969d8802a81c70ab401540dba74200aa06cc2710bc5035e944802a81ab395401540c584e22d2205fc2710e3502de65e802a816b4dbc01540ad84e2184204ec2710629025613886f2812709c4378408d84e21b8a044c2712b09021e485802a81073484015407fa6ea00aa03cc287005501de140802a80eb0a0c0154073841e00aa038c25d005501be12d802a80d31c74015406584e2099a030c20d0055010e02185f880bb10a4a54816d1a85016e3da853301c6577c17e838d038a09e4239405986c20d6c3044057809e03a40794035809e040a011cf2725ee16348a582ff08e9007e00681ca80130ae45f24005808a000e02b8003000a1abc011801f006a016402d88f1002200ac1b6818109d2027432c80ad0a0e583c46a807f108621041af887f10d21aa404386190012474c31a88e311ca048a004c5f511b2235c004405b8046015c0018005003e00d402c8181072a196417892fd0d5e02b428388d500fe0d7c5118177046901663b8831d0d0e00343624035806a000c1998394806b2504001401f80062504001800500460ae402b818106da139c32b801f144a19ac1af90aa803f060497e84e70d5e23c45a08a430216007c1818a3d23a62872011c2b9000613d447788ed000a292c01a802300b228a48ef883f1062049c4788a472a9611ac236918f148101660918051a5fa00aa01ac36d0005008e28380ad0005001697a800380b6245c00182b9006a002c008871105320ebc002802300520cdc032905b0f2a013c283842c806b0ae401a934b00ae014422884e50006450c02b4051800200d400182b908b20d8427a403580060ae402b803500a211649cd84f480a300d4238845100a2478429880610786013c126800c80a300d4238845124be0ae4525800300ae075c95787eb10d21fc43f387ed0f46245c97d83ef07fa290c36693a50a1a13cc27781a7263d00d6001805703ae4abc3f6882d057201bc03895d3226e00d4028814d026e0ff451e83b9264e290a01ac72b00061d9408f805d2ba6239c47481d7255e1fbc43887f110360ddc01a8a3700e615b462580bf0c022f542f780590b2a01a2039c0730aa501c615c805723c2) (q (ReplayFast.packedGroup 6 0xc002800d0022002c2c282a1245e170c004800f0016000c002800d00124ff491782250542245c129801501ba013c0038f8f1c463c247cb857b198607b400087f707aa1de43b38f908013002c001922f000a00342c280090022004c8a286f501a60a44a4d8140802700141298013002b002c00881090016000c9178005001a0a840198917001209bc008804f016e041405a846f104627fc2338e4a802700141298003009e04c2005c0110006001400685850542004c00a85c30016003e8a293250235002e48b8003000a00240088013002a089400682a1009e03742fc804300160134007809301a20b0408f802b17ba38da00ac00d0109004e0018005001a16140048011013205d400a8013009e179200ac003000a003448b801f23f203b401580aa802300140048158801f40e43e48d792059002e0038f8f1e1215ec0b84009800600140068009001e00cc2c2920900160044009d14501e2034a008c0330006482413485851536001400682530022040408c92f72a160da409040118066000c002800d00ee01d406d812303721cdc8a5854913fd003e0018005001a013c00793fd2296201a007c009000609a42c28a9b00660d64002800d009e16cc06d800b044e451437a950b0c0658a499b8bbb08b221dc0d5400b800a126a004c00f001209a40058003000a00341508585009e004408f8123016a041c05d89ff08ce418a008c09301e2010a007c00904d2002c0028a4e8017000c002800d01da012a004c003000a003402781a50131001600d80030012172400240098012000c97f82490b0a4824afb82a101de2d440e580110062003c06a8051056e35dc96883328013000c15782490db2001600580ee8007006c0028395001200140f2836d0026245c9de894100664bd439a941b1de6039c08b93cb10a603dc20d8003087a0322001c9170012009c019800506da004c0f293cb128209bc00193bd0e6a045c77992f52836214c18f80f708362e9483e8225070e435c32a88490ffe1f34029829a8007004c001833323d6475402282e30ab61b1c3d681b0801300141ca8005122e01ac97a82b912820db40f2826f0cd6002400b80110632006c71e81fb16824f6ca0680ff026a005200bc36d03ca49040338b4127b601942b4874c801300144a082b90cd64ef439b81e506da01ac03f801700364f6c549807903f607440048002802f019c0e893db00f100564ff8eae8013015440a82370c0a032c1668d88800b00a40168009002a00cc00b800505721b0c36393ef28fe30a46a0801b2401005e00a8033001200b40148917004e4b3c00b8225064207f410a947f28363bcc18f8d4101f2006c11d844b07d2006422e87f5024e158c044401988a2006c01392cf00660c7cadd947f042a350415c953105e2042c07280b700f203d41348d03226a164c283801901620074052825f01a22794559805924ee137a00cc6950c8e4a449428fb70ab23fba00bc029002a009ca988033001200b4001806d008a0fa432880fd0091005601482b9002a002c0168017000a245c00c80bf012603a42fc810304261a1c27c808d06ea04741158369026500660148019002a002c00d858f03f600b400b800500520054005807300320ae46148c0f0012287c1f49201076a020a00cc029002e1b0a00ac0170052005401680090b1e0ae4607866f0c7e521c614801b000a0fa450f86c7240216b41da80c503f6043a00bc009005a00a448b80170016089400d823b03f6006435b82b9039e303cb2f844b07d218fc38480ad021a03ec13493350042044416c92912ab100660148017001608ec0168018804327940124019aa6200f413482b9007d005e004802d00521a5400d80150d6e0ae40e78c0f2cbe163c1f483ed0c7e1c24056843b002e0114092800303f603ec23382690c8e4a44048401784762c6a00ad5f1001300b40148917001200cc23b8021000a0ae436191f7143e1634a46831f0cde30a40bd8019002a350410f889d044254541128023005e006c1f5808704d200ec8138016805f523400a80190b1a19bc44e8c29000a545418f8001005e03ac0c590270075008e014800900421b0c2c68477005a523407c82b918520d0400a8033003219bc44e8a1f043e350418f891708a2106c2078023006a02840978b730532327a01ac2531a6e14cc14c82a280471b0ca4680330572163461491f702f60c7c011803b01423e1415d8fa880471b0ca4680150066006415c858d0cde227461480052a2a11dc07c8341063e0d64134802301423fb44ec8c9e80473e4c7cd8f9709da3d62010c009006600b40148917004e4b3c010800b044a0ae418f81092b76008c79385912812039405a82690071008e0048027005211dc9678033063e0d1c016802102121644a04841b01ca035c1349134804300240148027259e11dc019802d122e001ca3f941b1de60c7c6a083470042000400d859107d601740c8813880430024013802908ee4b3c019831f068e00b448b80070d261a541ee83cf23d61644a048d3b044a4f4422e80350ade03842e680b70b7e049c42d84c1171d00260168021122e002400d819b083602e41458040801300a401086c30b1a193c50f82b9005a00141d88009001619bc3408709116e1d4c3da8037004602fc04980e928660232011c26900e6020c0348173038e4772004c3590052) (ReplayFast.packedGroup 0 0x283950036)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32334 : (runProg 6 (evenMask 217) (s32334,get4 s32334 0) p32334).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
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
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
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
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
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
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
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
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z733 := (m.upC 14 0 [12, 30] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z739 := (m.upC 14 0 [6, 46] (by decide))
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
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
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
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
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
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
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
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2148 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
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
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2512 := (m.upC 48 0 [49, 32] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2522 := (m.upC 48 0 [56, 16] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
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
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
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
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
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
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2982 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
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
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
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
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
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
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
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
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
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
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3930 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4005 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4053 := (m.poolC true [11, 19] [16] 0 0 (by decide))
  have Z4055 := (m.poolC true [11, 19] [32] 0 0 (by decide))
  have Z4069 := (m.poolC true [11, 26] [16] 0 0 (by decide))
  have Z4071 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4205 := (m.poolC true [19, 28] [16] 0 0 (by decide))
  have Z4207 := (m.poolC true [19, 28] [32] 0 0 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4209 := (m.poolC true [19, 31] [16] 0 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4229 := (m.poolC true [19, 42] [16] 0 0 (by decide))
  have Z4231 := (m.poolC true [19, 42] [32] 0 0 (by decide))
  have Z4237 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4239 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4249 := (m.poolC true [19, 61] [16] 0 0 (by decide))
  have Z4251 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4317 := (m.poolC true [22, 26] [16] 0 0 (by decide))
  have Z4319 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4325 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4327 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4365 := (m.poolC true [22, 61] [16] 0 0 (by decide))
  have Z4367 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4521 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4545 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4547 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5899 := (m.poolC false [23] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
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
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6267 := (m.poolC false [18, 39] [46] 0 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6296 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6360 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6373 := (m.poolC false [23, 39] [30] 0 0 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6376 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6382 := (m.poolC false [23, 43] [30] 1 0 (by decide))
  have Z6383 := (m.poolC false [23, 43] [46] 0 0 (by decide))
  have Z6384 := (m.poolC false [23, 43] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6393 := (m.poolC false [23, 53] [30] 0 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6407 := (m.poolC false [24, 29] [46] 0 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6415 := (m.poolC false [24, 34] [46] 0 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6443 := (m.poolC false [24, 53] [46] 0 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6463 := (m.poolC false [27, 36] [46] 0 0 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6475 := (m.poolC false [27, 43] [46] 0 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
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
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6646 := (m.poolC false [39, 53] [30] 1 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6685 := (m.poolC false [43, 57] [30] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [18, 39, 40] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [18, 40, 43] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [23, 24, 40] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [23, 40, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h26 h42 h56 h78 h82 h86 h88 h90 h100 h102 h106 h108
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u70 := (R u102 (R u86 (R u78 Z293 78) 86) 102)
  have u14 := (R u78 Z671 78)
  have u15 := Z724
  have u79 := Z725
  have u18 := (R u82 Z864 82)
  have u22 := (R u86 Z1076 86)
  have u36 := (R u100 Z1818 100)
  have u38 := (R u102 Z1924 102)
  have u49 := Z2507
  have u113 := Z2508
  have u120 := (R u56 Z2859 56)
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have good : Claims4 f s32334 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3642,Z7567,(R u1 Z3 1)⟩,⟨Z917,Z5046,Z917,Z917⟩,⟨(R u102 Z1901 102),Z6312,(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R u63 (R u56 Z2814 56) 63),(R Z6877 u108 108),(R u63 (R u56 Z2814 56) 63),(R u63 (R u56 Z2814 56) 63)⟩⟩,⟨⟨(R u100 Z186 100),Z3861,Z7694,(R u100 Z186 100)⟩,⟨(R Z1176 u88 88),Z5505,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R Z2130 u106 106),Z6448,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u127 Z3045 127),Z7058,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u65 Z447 65),Z4356,Z7830,(R u65 Z447 65)⟩,⟨Z1403,(R Z5976 u88 88),Z1403,Z1403⟩,⟨Z2344,Z6599,Z2344,Z2344⟩,⟨Z3200,Z7170,Z3200,Z3200⟩⟩,⟨⟨(R u79 Z659 79),Z4827,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z6092 u70 70),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2569 113),(R Z6724 u70 70),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3325,(R Z7494 u88 88),Z3325,Z3325⟩⟩⟩,⟨⟨⟨Z35,Z3696,(R Z7623 u108 108),Z35⟩,⟨(R Z967 u81 81),Z5247,(R Z967 u81 81),(R Z967 u81 81)⟩,⟨(R u102 Z1967 102),(R Z6354 u88 88),(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨(R u56 Z2880 56),(R (R Z6946 u70 70) u88 88),(R u56 Z2880 56),(R u56 Z2880 56)⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),Z3930,Z7720,(R (R Z270 u22 22) u38 38)⟩,⟨(R u26 Z1238 26),Z5658,(R u26 Z1238 26),(R u26 Z1238 26)⟩,⟨(R u42 Z2148 42),Z6490,(R u42 Z2148 42),(R u42 Z2148 42)⟩,⟨Z3091,(R (R Z7090 u88 88) u108 108),Z3091,Z3091⟩⟩,⟨⟨(R u15 Z519 15),Z4523,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1429,Z6008,Z1429,Z1429⟩,⟨(R u102 (R u78 Z2389 78) 102),Z6631,(R u102 (R u78 Z2389 78) 102),(R u102 (R u78 Z2389 78) 102)⟩,⟨(R u63 Z3233 63),Z7332,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u15 Z727 15),Z4879,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6126,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2622 113),(R Z6795 u88 88),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3433,(R Z7511 u88 88),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3759,(R Z7647 u108 108),(R u1 Z104 1)⟩,⟨Z1004,Z5302,Z1004,Z1004⟩,⟨Z2016,(R (R Z6382 u88 88) u108 108),Z2016,Z2016⟩,⟨(R u113 Z2947 113),(R Z6975 u70 70),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u79 Z341 79),Z4069,(R Z7754 u108 108),(R u79 Z341 79)⟩,⟨(R u26 Z1294 26),Z5741,(R u26 Z1294 26),(R u26 Z1294 26)⟩,⟨Z2211,Z6540,Z2211,Z2211⟩,⟨(R Z3120 u108 108),Z7114,(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨Z581,Z4708,Z581,Z581⟩,⟨Z1470,(R Z6032 u70 70),Z1470,Z1470⟩,⟨Z2478,Z6660,Z2478,Z2478⟩,⟨(R u127 Z3255 127),Z7361,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u79 Z748 79),Z4933,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R Z1789 u36 36),Z6163,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u100 Z2681 100),Z6822,(R u100 Z2681 100),(R u100 Z2681 100)⟩,⟨Z3536,(R Z7532 u88 88),Z3536,Z3536⟩⟩⟩,⟨⟨⟨Z158,Z3810,(R Z7673 u108 108),Z158⟩,⟨(R u86 Z1058 86),Z5453,(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨(R u102 Z2060 102),Z6404,(R u102 Z2060 102),(R u102 Z2060 102)⟩,⟨(R u42 (R u26 Z2984 26) 42),(R (R Z7017 u70 70) u108 108),(R u42 (R u26 Z2984 26) 42),(R u42 (R u26 Z2984 26) 42)⟩⟩,⟨⟨(R (R Z400 u70 70) u88 88),Z4224,Z7800,(R (R Z400 u70 70) u88 88)⟩,⟨Z1369,Z5834,Z1369,Z1369⟩,⟨Z2252,Z6566,Z2252,Z2252⟩,⟨(R u127 Z3164 127),Z7136,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R Z613 u108 108),Z4771,(R Z613 u108 108),(R Z613 u108 108)⟩,⟨(R u26 Z1513 26),(R Z6067 u70 70),(R u26 Z1513 26),(R u26 Z1513 26)⟩,⟨(R u113 Z2528 113),(R Z6688 u108 108),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u63 Z3271 63),(R (R Z7406 u88 88) u108 108),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u79 (R u78 Z785 78) 79),Z4996,(R u79 (R u78 Z785 78) 79),(R u79 (R u78 Z785 78) 79)⟩,⟨(R u100 Z1863 100),Z6272,(R u100 Z1863 100),(R u100 Z1863 100)⟩,⟨(R u113 Z2739 113),Z6842,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3593,(R Z7551 u88 88),Z3593,Z3593⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3649,Z7577,(R u1 Z18 1)⟩,⟨Z940,Z5053,Z940,Z940⟩,⟨Z1911,Z6322,Z1911,Z1911⟩,⟨(R u127 Z2847 127),Z6883,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u1 Z199 1),Z3868,Z7701,(R u1 Z199 1)⟩,⟨Z1188,Z5602,Z1188,Z1188⟩,⟨Z2135,Z6455,Z2135,Z2135⟩,⟨(R u127 Z3056 127),Z7067,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z455,Z4368,(R Z7834 u108 108),Z455⟩,⟨(R u26 Z1407 26),Z5984,(R u26 Z1407 26),(R u26 Z1407 26)⟩,⟨(R u42 Z2349 42),(R Z6610 u108 108),(R u42 Z2349 42),(R u42 Z2349 42)⟩,⟨Z3210,(R Z7308 u88 88),Z3210,Z3210⟩⟩,⟨⟨(R u78 Z707 78),Z4838,(R u78 Z707 78),(R u78 Z707 78)⟩,⟨Z1617,(R Z6098 u70 70),Z1617,Z1617⟩,⟨(R u113 Z2573 113),Z6735,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3352,(R Z7499 u88 88),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3716,Z7631,(R u1 Z40 1)⟩,⟨Z976,Z5257,Z976,Z976⟩,⟨(R u102 (R Z1974 u70 70) 102),(R Z6362 u88 88),(R u102 (R Z1974 u70 70) 102),(R u102 (R Z1974 u70 70) 102)⟩,⟨(R u56 Z2885 56),(R (R Z6950 u70 70) u88 88),(R u56 Z2885 56),(R u56 Z2885 56)⟩⟩,⟨⟨Z300,Z4000,(R Z7725 u108 108),Z300⟩,⟨Z1273,Z5683,Z1273,Z1273⟩,⟨(R u42 Z2152 42),Z6512,(R u42 Z2152 42),(R u42 Z2152 42)⟩,⟨Z3095,(R Z7094 u88 88),Z3095,Z3095⟩⟩,⟨⟨(R u79 Z543 79),Z4540,(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z1439,Z6015,Z1439,Z1439⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6639,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3238 63),Z7340,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u15 Z732 15),Z4892,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6132,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2633 113),(R (R Z6801 u88 88) u108 108),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3465,(R (R Z7517 u88 88) u108 108),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3763,Z7651,(R u65 Z118 65)⟩,⟨(R u82 Z1011 82),Z5308,(R u82 Z1011 82),(R u82 Z1011 82)⟩,⟨Z2025,(R Z6387 u88 88),Z2025,Z2025⟩,⟨(R u113 Z2956 113),(R Z6985 u70 70),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z349,Z4079,Z7758,Z349⟩,⟨(R u26 Z1301 26),Z5746,(R u26 Z1301 26),(R u26 Z1301 26)⟩,⟨Z2230,Z6547,Z2230,Z2230⟩,⟨Z3124,Z7118,Z3124,Z3124⟩⟩,⟨⟨Z588,Z4734,Z588,Z588⟩,⟨Z1480,(R (R Z6048 u70 70) u88 88),Z1480,Z1480⟩,⟨(R Z2503 u108 108),Z6668,(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨(R u127 Z3259 127),Z7381,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u79 Z752 79),Z4955,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u100 Z1799 100),Z6234,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u100 Z2693 100),Z6826,(R u100 Z2693 100),(R u100 Z2693 100)⟩,⟨Z3546,(R Z7538 u88 88),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R Z166 u36 36),Z3823,(R Z7679 u108 108),(R Z166 u36 36)⟩,⟨(R u86 (R u82 Z1107 82) 86),Z5460,(R u86 (R u82 Z1107 82) 86),(R u86 (R u82 Z1107 82) 86)⟩,⟨(R u102 (R u100 Z2069 100) 102),Z6410,(R u102 (R u100 Z2069 100) 102),(R u102 (R u100 Z2069 100) 102)⟩,⟨(R Z3013 u90 90),(R (R Z7022 u70 70) u108 108),(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨(R Z404 u88 88),Z4239,(R Z7810 u108 108),(R Z404 u88 88)⟩,⟨Z1389,Z5858,Z1389,Z1389⟩,⟨Z2261,Z6574,Z2261,Z2261⟩,⟨Z3177,Z7155,Z3177,Z3177⟩⟩,⟨⟨(R Z617 u108 108),Z4778,(R Z617 u108 108),(R Z617 u108 108)⟩,⟨(R u86 (R u78 Z1534 78) 86),(R Z6075 u70 70),(R u86 (R u78 Z1534 78) 86),(R u86 (R u78 Z1534 78) 86)⟩,⟨(R u113 Z2534 113),Z6696,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u127 Z3291 127),Z7422,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u79 Z789 79),Z5006,(R u79 Z789 79),(R u79 Z789 79)⟩,⟨(R (R u100 Z1868 100) u108 108),Z6280,(R (R u100 Z1868 100) u108 108),(R (R u100 Z1868 100) u108 108)⟩,⟨Z2750,Z6847,Z2750,Z2750⟩,⟨Z3614,(R Z7555 u88 88),Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3665,Z7587,(R u65 Z23 65)⟩,⟨Z950,Z5216,Z950,Z950⟩,⟨(R u102 Z1952 102),Z6336,(R u102 Z1952 102),(R u102 Z1952 102)⟩,⟨(R Z2855 u120 120),(R Z6894 u70 70),(R Z2855 u120 120),(R Z2855 u120 120)⟩⟩,⟨⟨(R u1 Z213 1),Z3876,Z7709,(R u1 Z213 1)⟩,⟨(R u56 Z1192 56),Z5638,(R u56 Z1192 56),(R u56 Z1192 56)⟩,⟨(R u42 Z2140 42),Z6472,(R u42 Z2140 42),(R u42 Z2140 42)⟩,⟨(R u127 Z3063 127),Z7081,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u42 (R u26 Z475 26) 42),Z4464,Z7841,(R u42 (R u26 Z475 26) 42)⟩,⟨Z1411,Z5992,Z1411,Z1411⟩,⟨(R (R Z2372 u14 14) u38 38),Z6616,(R (R Z2372 u14 14) u38 38),(R (R Z2372 u14 14) u38 38)⟩,⟨Z3220,(R Z7313 u88 88),Z3220,Z3220⟩⟩,⟨⟨(R u78 Z716 78),Z4848,(R u78 Z716 78),(R u78 Z716 78)⟩,⟨Z1630,Z6108,Z1630,Z1630⟩,⟨(R u113 (R u82 Z2577 82) 113),Z6746,(R u113 (R u82 Z2577 82) 113),(R u113 (R u82 Z2577 82) 113)⟩,⟨Z3372,(R Z7503 u88 88),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z3733,Z7637,(R u82 (R u65 Z64 65) 82)⟩,⟨Z980,Z5264,Z980,Z980⟩,⟨Z1978,(R Z6371 u88 88),Z1978,Z1978⟩,⟨(R u49 Z2926 49),(R (R Z6956 u70 70) u88 88),(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R u15 Z309 15),Z4020,Z7731,(R u15 Z309 15)⟩,⟨(R (R Z1282 u81 81) u90 90),Z5700,(R (R Z1282 u81 81) u90 90),(R (R Z1282 u81 81) u90 90)⟩,⟨(R u42 Z2156 42),Z6527,(R u42 Z2156 42),(R u42 Z2156 42)⟩,⟨Z3101,Z7104,Z3101,Z3101⟩⟩,⟨⟨(R u79 Z551 79),Z4552,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R Z1443 u90 90),Z6020,(R Z1443 u90 90),(R Z1443 u90 90)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6644,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3247 63),Z7346,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u15 Z739 15),Z4900,(R u15 Z739 15),(R u15 Z739 15)⟩,⟨Z1712,Z6148,Z1712,Z1712⟩,⟨Z2645,(R Z6805 u88 88),Z2645,Z2645⟩,⟨Z3501,(R Z7521 u88 88),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3769,Z7664,(R u65 Z129 65)⟩,⟨Z1023,Z5432,Z1023,Z1023⟩,⟨Z2030,(R Z6393 u88 88),Z2030,Z2030⟩,⟨Z2966,(R Z6994 u70 70),Z2966,Z2966⟩⟩,⟨⟨Z365,Z4116,(R Z7762 u108 108),Z365⟩,⟨(R u26 Z1311 26),Z5823,(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨(R Z2238 u108 108),Z6555,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u63 Z3136 63),Z7126,(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨Z593,Z4740,Z593,Z593⟩,⟨Z1495,(R Z6055 u70 70),Z1495,Z1495⟩,⟨(R u49 Z2510 49),(R Z6678 u108 108),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3263 127),(R Z7389 u108 108),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u79 Z757 79),Z4965,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u100 Z1847 100),Z6246,(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨(R u49 Z2706 49),Z6830,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3564,(R Z7543 u88 88),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u100 Z176 100),Z3829,Z7683,(R u100 Z176 100)⟩,⟨Z1129,Z5486,Z1129,Z1129⟩,⟨(R u42 Z2090 42),(R Z6430 u108 108),(R u42 Z2090 42),(R u42 Z2090 42)⟩,⟨(R (R Z3017 u90 90) u106 106),(R (R Z7029 u70 70) u108 108),(R (R Z3017 u90 90) u106 106),(R (R Z3017 u90 90) u106 106)⟩⟩,⟨⟨(R u1 Z415 1),Z4252,Z7820,(R u1 Z415 1)⟩,⟨Z1394,Z5871,Z1394,Z1394⟩,⟨Z2318,(R Z6584 u108 108),Z2318,Z2318⟩,⟨Z3191,Z7159,Z3191,Z3191⟩⟩,⟨⟨(R u15 Z634 15),Z4800,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u78 Z1542 78),(R Z6080 u70 70),(R u78 Z1542 78),(R u78 Z1542 78)⟩,⟨Z2541,Z6707,Z2541,Z2541⟩,⟨(R u127 Z3297 127),Z7446,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R u79 Z793 79),Z5011,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1885,Z6290,Z1885,Z1885⟩,⟨(R (R Z2778 u22 22) u38 38),Z6866,(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩,⟨Z3618,(R (R Z7559 u88 88) u108 108),Z3618,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3684,(R Z7613 u108 108),(R u65 Z28 65)⟩,⟨Z961,Z5221,Z961,Z961⟩,⟨(R u102 Z1958 102),Z6347,(R u102 Z1958 102),(R u102 Z1958 102)⟩,⟨(R u56 Z2871 56),(R Z6921 u70 70),(R u56 Z2871 56),(R u56 Z2871 56)⟩⟩,⟨⟨(R u65 Z238 65),Z3881,Z7715,(R u65 Z238 65)⟩,⟨(R u56 Z1202 56),Z5648,(R u56 Z1202 56),(R u56 Z1202 56)⟩,⟨(R u42 Z2144 42),Z6479,(R u42 Z2144 42),(R u42 Z2144 42)⟩,⟨Z3085,(R Z7085 u88 88),Z3085,Z3085⟩⟩,⟨⟨Z512,Z4500,(R Z7846 u108 108),Z512⟩,⟨Z1425,Z5999,Z1425,Z1425⟩,⟨(R u102 Z2382 102),Z6623,(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨Z3227,(R Z7318 u88 88),Z3227,Z3227⟩⟩,⟨⟨(R u78 (R Z721 u70 70) 78),Z4855,(R u78 (R Z721 u70 70) 78),(R u78 (R Z721 u70 70) 78)⟩,⟨(R Z1654 u88 88),Z6120,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u49 Z2608 49),(R Z6774 u108 108),(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3380,(R (R Z7507 u88 88) u108 108),Z3380,Z3380⟩⟩⟩,⟨⟨⟨Z88,Z3741,Z7641,Z88⟩,⟨Z990,Z5290,Z990,Z990⟩,⟨Z2004,(R Z6375 u88 88),Z2004,Z2004⟩,⟨(R u49 Z2932 49),(R Z6964 u70 70),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u79 Z331 79),Z4044,(R Z7749 u108 108),(R u79 Z331 79)⟩,⟨(R Z1287 u81 81),Z5730,(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨Z2189,Z6535,Z2189,Z2189⟩,⟨Z3112,Z7110,Z3112,Z3112⟩⟩,⟨⟨Z562,Z4680,Z562,Z562⟩,⟨Z1447,Z6026,Z1447,Z1447⟩,⟨Z2465,Z6651,Z2465,Z2465⟩,⟨(R u127 Z3251 127),Z7356,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u79 Z744 79),Z4925,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1765,Z6155,Z1765,Z1765⟩,⟨(R u56 Z2658 56),Z6818,(R u56 Z2658 56),(R u56 Z2658 56)⟩,⟨Z3519,(R Z7527 u88 88),Z3519,Z3519⟩⟩⟩,⟨⟨⟨Z146,Z3794,Z7669,Z146⟩,⟨(R u86 Z1051 86),Z5442,(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨(R u56 Z2050 56),(R Z6398 u88 88),(R u56 Z2050 56),(R u56 Z2050 56)⟩,⟨(R u26 Z2978 26),(R Z6999 u70 70),(R u26 Z2978 26),(R u26 Z2978 26)⟩⟩,⟨⟨Z376,Z4207,Z7768,Z376⟩,⟨Z1356,Z5828,Z1356,Z1356⟩,⟨(R u42 Z2245 42),Z6560,(R u42 Z2245 42),(R u42 Z2245 42)⟩,⟨(R u127 Z3153 127),(R Z7132 u108 108),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z603,Z4747,Z603,Z603⟩,⟨Z1500,(R Z6062 u70 70),Z1500,Z1500⟩,⟨(R u49 Z2524 49),(R Z6683 u108 108),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u63 Z3267 63),(R Z7399 u88 88),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u15 Z765 15),Z4987,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u100 Z1854 100),Z6256,(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R u113 Z2731 113),Z6836,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3578,(R (R Z7547 u88 88) u108 108),Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u100 Z182 100),Z3854,Z7687,(R u100 Z182 100)⟩,⟨Z1154,Z5498,Z1154,Z1154⟩,⟨Z2121,Z6440,Z2121,Z2121⟩,⟨(R u63 Z3025 63),(R Z7034 u70 70),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u65 Z437 65),Z4327,(R Z7825 u108 108),(R u65 Z437 65)⟩,⟨(R u26 Z1398 26),Z5960,(R u26 Z1398 26),(R u26 Z1398 26)⟩,⟨Z2329,Z6592,Z2329,Z2329⟩,⟨Z3196,(R Z7164 u108 108),Z3196,Z3196⟩⟩,⟨⟨(R u79 (R u78 Z648 78) 79),Z4808,(R u79 (R u78 Z648 78) 79),(R u79 (R u78 Z648 78) 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z6087 u70 70),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2546 49),(R Z6713 u70 70),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3318,(R Z7481 u108 108),Z3318,Z3318⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z5035,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R Z1894 u38 38),Z6298,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u102 (R u86 Z2799 86) 102),Z6872,(R u102 (R u86 Z2799 86) 102),(R u102 (R u86 Z2799 86) 102)⟩,⟨Z3633,(R Z7563 u88 88),Z3633,Z3633⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3644,Z7571,(R u1 Z4 1)⟩,⟨Z922,Z5047,Z922,Z922⟩,⟨(R u102 Z1905 102),Z6314,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u63 (R u56 Z2815 56) 63),Z6880,(R u63 (R u56 Z2815 56) 63),(R u63 (R u56 Z2815 56) 63)⟩⟩,⟨⟨(R u100 Z187 100),Z3863,Z7695,(R u100 Z187 100)⟩,⟨(R Z1177 u88 88),Z5508,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R Z2131 u106 106),Z6450,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u127 Z3049 127),(R Z7063 u108 108),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u65 Z449 65),Z4364,Z7831,(R u65 Z449 65)⟩,⟨Z1404,Z5978,Z1404,Z1404⟩,⟨Z2345,Z6600,Z2345,Z2345⟩,⟨Z3201,Z7171,Z3201,Z3201⟩⟩,⟨⟨(R u79 Z660 79),Z4832,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z6094 u70 70),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2570 113),(R (R Z6726 u70 70) u108 108),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3326,(R Z7495 u88 88),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3697,(R Z7625 u108 108),(R u1 Z36 1)⟩,⟨(R Z969 u81 81),Z5252,(R Z969 u81 81),(R Z969 u81 81)⟩,⟨(R u102 Z1971 102),(R Z6356 u88 88),(R u102 Z1971 102),(R u102 Z1971 102)⟩,⟨(R u56 Z2882 56),(R (R Z6947 u70 70) u88 88),(R u56 Z2882 56),(R u56 Z2882 56)⟩⟩,⟨⟨(R (R (R Z271 u14 14) u22 22) u38 38),Z3976,Z7722,(R (R (R Z271 u14 14) u22 22) u38 38)⟩,⟨(R u26 Z1239 26),Z5659,(R u26 Z1239 26),(R u26 Z1239 26)⟩,⟨(R u42 Z2149 42),Z6492,(R u42 Z2149 42),(R u42 Z2149 42)⟩,⟨Z3092,(R Z7091 u88 88),Z3092,Z3092⟩⟩,⟨⟨(R u15 Z524 15),Z4524,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1430,(R Z6010 u108 108),Z1430,Z1430⟩,⟨(R u102 (R u78 Z2394 78) 102),Z6632,(R u102 (R u78 Z2394 78) 102),(R u102 (R u78 Z2394 78) 102)⟩,⟨(R u63 Z3234 63),Z7333,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u15 Z728 15),Z4881,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6128,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2623 113),(R Z6796 u88 88),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3434,(R Z7512 u88 88),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3760,Z7648,(R u65 Z115 65)⟩,⟨Z1005,Z5303,Z1005,Z1005⟩,⟨Z2019,(R (R Z6383 u88 88) u108 108),Z2019,Z2019⟩,⟨(R u113 Z2952 113),(R (R Z6977 u70 70) u108 108),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u79 Z343 79),Z4071,Z7755,(R u79 Z343 79)⟩,⟨(R u26 Z1295 26),Z5742,(R u26 Z1295 26),(R u26 Z1295 26)⟩,⟨Z2212,Z6543,Z2212,Z2212⟩,⟨(R Z3121 u108 108),Z7115,(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨Z585,Z4716,Z585,Z585⟩,⟨Z1473,(R Z6038 u70 70),Z1473,Z1473⟩,⟨Z2479,Z6663,Z2479,Z2479⟩,⟨(R u127 Z3256 127),Z7377,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u79 Z749 79),Z4935,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u100 Z1796 100),Z6164,(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R u100 Z2683 100),Z6823,(R u100 Z2683 100),(R u100 Z2683 100)⟩,⟨Z3542,(R (R Z7534 u88 88) u108 108),Z3542,Z3542⟩⟩⟩,⟨⟨⟨Z162,Z3813,Z7674,Z162⟩,⟨(R u86 Z1059 86),Z5456,(R u86 Z1059 86),(R u86 Z1059 86)⟩,⟨(R u100 Z2061 100),Z6406,(R u100 Z2061 100),(R u100 Z2061 100)⟩,⟨Z2992,(R Z7019 u70 70),Z2992,Z2992⟩⟩,⟨⟨(R Z401 u70 70),Z4229,Z7801,(R Z401 u70 70)⟩,⟨Z1375,Z5853,Z1375,Z1375⟩,⟨(R u42 Z2254 42),Z6567,(R u42 Z2254 42),(R u42 Z2254 42)⟩,⟨(R u127 Z3165 127),(R Z7147 u108 108),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R Z614 u108 108),Z4772,(R Z614 u108 108),(R Z614 u108 108)⟩,⟨(R u86 Z1528 86),(R Z6068 u70 70),(R u86 Z1528 86),(R u86 Z1528 86)⟩,⟨(R u113 Z2530 113),Z6691,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u63 (R u56 Z3272 56) 63),(R Z7408 u88 88),(R u63 (R u56 Z3272 56) 63),(R u63 (R u56 Z3272 56) 63)⟩⟩,⟨⟨(R u79 (R u78 Z786 78) 79),Z4998,(R u79 (R u78 Z786 78) 79),(R u79 (R u78 Z786 78) 79)⟩,⟨(R (R u100 Z1865 100) u108 108),(R Z6274 u108 108),(R (R u100 Z1865 100) u108 108),(R (R u100 Z1865 100) u108 108)⟩,⟨(R u113 Z2743 113),(R Z6843 u108 108),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3595,(R (R Z7552 u88 88) u108 108),Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3651,Z7581,(R u65 Z19 65)⟩,⟨Z941,Z5209,Z941,Z941⟩,⟨Z1917,Z6323,Z1917,Z1917⟩,⟨(R u127 Z2849 127),(R (R Z6887 u70 70) u88 88),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u1 Z200 1),Z3873,Z7705,(R u1 Z200 1)⟩,⟨(R u56 Z1189 56),Z5604,(R u56 Z1189 56),(R u56 Z1189 56)⟩,⟨(R u42 Z2137 42),Z6458,(R u42 Z2137 42),(R u42 Z2137 42)⟩,⟨(R u127 Z3057 127),(R Z7068 u88 88),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z459,Z4424,(R Z7835 u108 108),Z459⟩,⟨(R u26 Z1408 26),Z5988,(R u26 Z1408 26),(R u26 Z1408 26)⟩,⟨Z2351,(R Z6611 u108 108),Z2351,Z2351⟩,⟨Z3214,(R Z7309 u88 88),Z3214,Z3214⟩⟩,⟨⟨(R u78 Z709 78),Z4844,(R u78 Z709 78),(R u78 Z709 78)⟩,⟨Z1627,(R Z6099 u70 70),Z1627,Z1627⟩,⟨(R u113 (R u82 Z2574 82) 113),Z6736,(R u113 (R u82 Z2574 82) 113),(R u113 (R u82 Z2574 82) 113)⟩,⟨Z3353,(R Z7500 u88 88),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3718,Z7632,(R u1 Z42 1)⟩,⟨Z977,Z5260,Z977,Z977⟩,⟨(R u102 (R Z1975 u70 70) 102),(R Z6363 u88 88),(R u102 (R Z1975 u70 70) 102),(R u102 (R Z1975 u70 70) 102)⟩,⟨Z2912,(R (R Z6952 u70 70) u88 88),Z2912,Z2912⟩⟩,⟨⟨(R u15 Z302 15),Z4005,(R Z7726 u108 108),(R u15 Z302 15)⟩,⟨Z1274,Z5693,Z1274,Z1274⟩,⟨(R u42 Z2153 42),(R Z6514 u108 108),(R u42 Z2153 42),(R u42 Z2153 42)⟩,⟨Z3096,Z7095,Z3096,Z3096⟩⟩,⟨⟨(R u79 Z544 79),Z4545,(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z1440,Z6016,Z1440,Z1440⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6640,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3239 63),Z7341,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u15 Z733 15),Z4894,(R u15 Z733 15),(R u15 Z733 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6143,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2634 113),(R Z6802 u88 88),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3467,(R Z7518 u88 88),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3764,(R Z7655 u108 108),(R u65 Z126 65)⟩,⟨(R u82 Z1012 82),Z5309,(R u82 Z1012 82),(R u82 Z1012 82)⟩,⟨Z2027,(R Z6388 u88 88),Z2027,Z2027⟩,⟨(R u113 Z2958 113),(R (R Z6987 u70 70) u108 108),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z353,Z4080,(R Z7759 u108 108),Z353⟩,⟨(R u26 Z1304 26),Z5748,(R u26 Z1304 26),(R u26 Z1304 26)⟩,⟨Z2235,Z6548,Z2235,Z2235⟩,⟨(R u63 Z3125 63),Z7121,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨Z589,Z4736,Z589,Z589⟩,⟨Z1482,(R Z6050 u70 70),Z1482,Z1482⟩,⟨Z2504,Z6672,Z2504,Z2504⟩,⟨(R u127 Z3260 127),Z7382,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u79 Z753 79),Z4961,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u100 Z1800 100),(R Z6238 u88 88),(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R Z2695 u120 120),Z6827,(R Z2695 u120 120),(R Z2695 u120 120)⟩,⟨Z3547,(R Z7539 u88 88),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R Z167 u36 36),Z3826,(R Z7680 u108 108),(R Z167 u36 36)⟩,⟨(R u86 (R u82 Z1109 82) 86),Z5462,(R u86 (R u82 Z1109 82) 86),(R u86 (R u82 Z1109 82) 86)⟩,⟨Z2083,Z6412,Z2083,Z2083⟩,⟨(R (R Z3014 u90 90) u106 106),(R Z7024 u70 70),(R (R Z3014 u90 90) u106 106),(R (R Z3014 u90 90) u106 106)⟩⟩,⟨⟨(R (R Z405 u70 70) u88 88),Z4240,(R Z7811 u108 108),(R (R Z405 u70 70) u88 88)⟩,⟨Z1390,Z5859,Z1390,Z1390⟩,⟨Z2295,Z6575,Z2295,Z2295⟩,⟨Z3182,Z7156,Z3182,Z3182⟩⟩,⟨⟨Z618,Z4780,Z618,Z618⟩,⟨(R u78 Z1536 78),(R Z6076 u70 70),(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨(R u113 Z2535 113),Z6700,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u127 Z3293 127),(R Z7429 u108 108),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u79 Z790 79),Z5007,(R u79 Z790 79),(R u79 Z790 79)⟩,⟨(R (R u100 Z1869 100) u108 108),Z6282,(R (R u100 Z1869 100) u108 108),(R (R u100 Z1869 100) u108 108)⟩,⟨Z2753,Z6863,Z2753,Z2753⟩,⟨Z3615,(R Z7556 u88 88),Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3668,Z7590,(R u65 Z24 65)⟩,⟨Z951,Z5217,Z951,Z951⟩,⟨(R u102 Z1953 102),Z6338,(R u102 Z1953 102),(R u102 Z1953 102)⟩,⟨(R u56 Z2860 56),(R Z6899 u70 70),(R u56 Z2860 56),(R u56 Z2860 56)⟩⟩,⟨⟨(R u65 Z232 65),Z3877,Z7712,(R u65 Z232 65)⟩,⟨Z1199,Z5639,Z1199,Z1199⟩,⟨(R u42 Z2141 42),(R Z6474 u108 108),(R u42 Z2141 42),(R u42 Z2141 42)⟩,⟨Z3068,(R Z7082 u88 88),Z3068,Z3068⟩⟩,⟨⟨(R u78 Z486 78),Z4468,(R Z7843 u108 108),(R u78 Z486 78)⟩,⟨Z1412,Z5994,Z1412,Z1412⟩,⟨(R u102 Z2376 102),Z6618,(R u102 Z2376 102),(R u102 Z2376 102)⟩,⟨Z3221,(R (R Z7315 u88 88) u108 108),Z3221,Z3221⟩⟩,⟨⟨(R u78 (R Z718 u70 70) 78),Z4851,(R u78 (R Z718 u70 70) 78),(R u78 (R Z718 u70 70) 78)⟩,⟨Z1631,Z6112,Z1631,Z1631⟩,⟨Z2594,Z6747,Z2594,Z2594⟩,⟨Z3373,(R Z7504 u88 88),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z3735,(R Z7638 u108 108),(R u82 (R u65 Z69 65) 82)⟩,⟨Z987,Z5266,Z987,Z987⟩,⟨Z1998,(R Z6372 u88 88),Z1998,Z1998⟩,⟨(R u49 Z2927 49),(R (R Z6957 u70 70) u88 88),(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u15 Z314 15),Z4028,Z7734,(R u15 Z314 15)⟩,⟨(R (R Z1283 u81 81) u90 90),Z5704,(R (R Z1283 u81 81) u90 90),(R (R Z1283 u81 81) u90 90)⟩,⟨(R u42 Z2157 42),Z6530,(R u42 Z2157 42),(R u42 Z2157 42)⟩,⟨Z3106,Z7106,Z3106,Z3106⟩⟩,⟨⟨(R u79 Z555 79),Z4636,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R Z1444 u90 90),Z6022,(R Z1444 u90 90),(R Z1444 u90 90)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6646,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3248 127),Z7349,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u15 Z741 15),Z4903,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R (R Z1735 u36 36) u38 38),(R Z6150 u108 108),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨Z2647,Z6806,Z2647,Z2647⟩,⟨Z3505,(R Z7524 u88 88),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3773,Z7666,(R u65 Z130 65)⟩,⟨(R Z1044 u22 22),Z5435,(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨(R u56 Z2038 56),(R Z6394 u88 88),(R u56 Z2038 56),(R u56 Z2038 56)⟩,⟨(R u42 Z2968 42),(R Z6995 u70 70),(R u42 Z2968 42),(R u42 Z2968 42)⟩⟩,⟨⟨Z366,Z4120,Z7765,Z366⟩,⟨(R u26 (R Z1314 u18 18) 26),Z5824,(R u26 (R Z1314 u18 18) 26),(R u26 (R Z1314 u18 18) 26)⟩,⟨(R Z2240 u108 108),Z6556,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u63 Z3140 63),Z7127,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z594,Z4743,Z594,Z594⟩,⟨Z1496,(R Z6056 u70 70),Z1496,Z1496⟩,⟨(R u49 Z2512 49),(R Z6679 u108 108),(R u49 Z2512 49),(R u49 Z2512 49)⟩,⟨Z3264,(R Z7391 u108 108),Z3264,Z3264⟩⟩,⟨⟨Z758,Z4979,Z758,Z758⟩,⟨(R u100 Z1848 100),Z6248,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u49 Z2707 49),Z6832,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3566,(R Z7544 u88 88),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u100 Z177 100),Z3830,Z7684,(R u100 Z177 100)⟩,⟨Z1130,Z5487,Z1130,Z1130⟩,⟨Z2099,(R Z6432 u108 108),Z2099,Z2099⟩,⟨Z3018,(R (R Z7030 u70 70) u108 108),Z3018,Z3018⟩⟩,⟨⟨(R u1 Z423 1),Z4317,Z7822,(R u1 Z423 1)⟩,⟨(R u26 Z1395 26),Z5883,(R u26 Z1395 26),(R u26 Z1395 26)⟩,⟨Z2319,Z6587,Z2319,Z2319⟩,⟨Z3192,Z7161,Z3192,Z3192⟩⟩,⟨⟨(R u79 (R u78 Z645 78) 79),Z4801,(R u79 (R u78 Z645 78) 79),(R u79 (R u78 Z645 78) 79)⟩,⟨(R u86 (R u78 Z1546 78) 86),(R (R Z6082 u70 70) u108 108),(R u86 (R u78 Z1546 78) 86),(R u86 (R u78 Z1546 78) 86)⟩,⟨(R u49 Z2542 49),Z6708,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u127 Z3300 127),Z7451,(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨(R u79 Z794 79),Z5030,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z1886,Z6292,Z1886,Z1886⟩,⟨(R u102 Z2787 102),Z6867,(R u102 Z2787 102),(R u102 Z2787 102)⟩,⟨Z3619,(R (R Z7560 u88 88) u108 108),Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3686,Z7615,(R u65 Z30 65)⟩,⟨(R Z964 u81 81),Z5236,(R Z964 u81 81),(R Z964 u81 81)⟩,⟨(R u102 Z1961 102),Z6348,(R u102 Z1961 102),(R u102 Z1961 102)⟩,⟨(R u56 Z2872 56),(R Z6925 u70 70),(R u56 Z2872 56),(R u56 Z2872 56)⟩⟩,⟨⟨(R u65 Z239 65),Z3883,Z7716,(R u65 Z239 65)⟩,⟨(R Z1203 u22 22),Z5649,(R Z1203 u22 22),(R Z1203 u22 22)⟩,⟨(R u42 Z2145 42),Z6482,(R u42 Z2145 42),(R u42 Z2145 42)⟩,⟨Z3086,(R Z7087 u88 88),Z3086,Z3086⟩⟩,⟨⟨(R u15 Z513 15),Z4508,(R Z7847 u108 108),(R u15 Z513 15)⟩,⟨Z1426,Z6002,Z1426,Z1426⟩,⟨(R u102 (R u78 Z2383 78) 102),Z6624,(R u102 (R u78 Z2383 78) 102),(R u102 (R u78 Z2383 78) 102)⟩,⟨Z3228,(R Z7319 u88 88),Z3228,Z3228⟩⟩,⟨⟨(R u78 (R Z722 u70 70) 78),Z4857,(R u78 (R Z722 u70 70) 78),(R u78 (R Z722 u70 70) 78)⟩,⟨(R Z1656 u88 88),Z6122,(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u49 Z2609 49),Z6778,(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3392,(R Z7508 u88 88),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3746,Z7642,(R u1 Z90 1)⟩,⟨(R u82 Z998 82),Z5298,(R u82 Z998 82),(R u82 Z998 82)⟩,⟨Z2009,(R Z6376 u88 88),Z2009,Z2009⟩,⟨(R u113 Z2940 113),(R Z6969 u70 70),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u79 Z334 79),Z4048,Z7751,(R u79 Z334 79)⟩,⟨(R u26 Z1289 26),Z5731,(R u26 Z1289 26),(R u26 Z1289 26)⟩,⟨Z2191,Z6536,Z2191,Z2191⟩,⟨Z3115,Z7111,Z3115,Z3115⟩⟩,⟨⟨Z565,Z4688,Z565,Z565⟩,⟨Z1452,Z6027,Z1452,Z1452⟩,⟨Z2475,Z6652,Z2475,Z2475⟩,⟨(R u127 Z3252 127),(R Z7357 u108 108),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u79 Z745 79),Z4926,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R Z1786 u36 36),Z6156,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u56 Z2660 56),Z6819,(R u56 Z2660 56),(R u56 Z2660 56)⟩,⟨Z3521,(R Z7528 u88 88),Z3521,Z3521⟩⟩⟩,⟨⟨⟨Z147,Z3795,Z7670,Z147⟩,⟨(R u86 Z1052 86),Z5443,(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨(R (R Z2052 u36 36) u38 38),(R Z6399 u88 88),(R (R Z2052 u36 36) u38 38),(R (R Z2052 u36 36) u38 38)⟩,⟨(R u42 Z2979 42),(R Z7000 u70 70),(R u42 Z2979 42),(R u42 Z2979 42)⟩⟩,⟨⟨Z377,Z4208,Z7780,Z377⟩,⟨Z1357,Z5830,Z1357,Z1357⟩,⟨(R u42 Z2246 42),Z6562,(R u42 Z2246 42),(R u42 Z2246 42)⟩,⟨(R u127 Z3154 127),Z7133,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z605,Z4749,Z605,Z605⟩,⟨(R u26 Z1501 26),(R Z6063 u70 70),(R u26 Z1501 26),(R u26 Z1501 26)⟩,⟨(R u113 Z2525 113),(R Z6684 u108 108),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u63 Z3268 63),(R Z7400 u88 88),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u15 Z766 15),Z4989,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u100 Z1856 100),Z6260,(R u100 Z1856 100),(R u100 Z1856 100)⟩,⟨(R u113 Z2732 113),Z6837,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3579,(R Z7548 u88 88),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u100 Z183 100),Z3858,Z7690,(R u100 Z183 100)⟩,⟨Z1167,Z5499,Z1167,Z1167⟩,⟨Z2122,Z6442,Z2122,Z2122⟩,⟨(R u63 Z3030 63),(R Z7035 u70 70),(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨(R u65 Z440 65),Z4328,(R Z7826 u108 108),(R u65 Z440 65)⟩,⟨Z1400,Z5966,Z1400,Z1400⟩,⟨Z2339,Z6594,Z2339,Z2339⟩,⟨Z3197,(R Z7165 u108 108),Z3197,Z3197⟩⟩,⟨⟨(R u79 Z656 79),Z4809,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z6088 u70 70),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2547 49),(R (R Z6717 u70 70) u88 88),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3319,Z7486,Z3319,Z3319⟩⟩,⟨⟨(R u86 (R u82 Z902 82) 86),Z5042,(R u86 (R u82 Z902 82) 86),(R u86 (R u82 Z902 82) 86)⟩,⟨(R Z1896 u38 38),Z6302,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨Z2806,Z6873,Z2806,Z2806⟩,⟨Z3635,(R Z7564 u88 88),Z3635,Z3635⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3645,(R Z7573 u108 108),(R u1 Z6 1)⟩,⟨Z935,Z5050,Z935,Z935⟩,⟨(R u102 Z1906 102),Z6318,(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u63 Z2826 63),Z6881,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨Z188,Z3864,Z7696,Z188⟩,⟨(R Z1179 u88 88),Z5587,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R Z2133 u106 106),Z6452,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u127 Z3050 127),Z7065,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u65 Z450 65),Z4365,Z7832,(R u65 Z450 65)⟩,⟨(R u26 Z1405 26),Z5980,(R u26 Z1405 26),(R u26 Z1405 26)⟩,⟨Z2347,Z6603,Z2347,Z2347⟩,⟨Z3203,Z7172,Z3203,Z3203⟩⟩,⟨⟨(R u78 Z703 78),Z4836,(R u78 Z703 78),(R u78 Z703 78)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z6095 u70 70),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 (R u82 Z2571 82) 113),Z6732,(R u113 (R u82 Z2571 82) 113),(R u113 (R u82 Z2571 82) 113)⟩,⟨Z3328,(R (R Z7496 u88 88) u108 108),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3708,(R Z7626 u108 108),(R u1 Z37 1)⟩,⟨Z970,Z5254,Z970,Z970⟩,⟨(R u102 (R Z1972 u70 70) 102),(R Z6358 u88 88),(R u102 (R Z1972 u70 70) 102),(R u102 (R Z1972 u70 70) 102)⟩,⟨(R u56 Z2883 56),(R (R Z6948 u70 70) u88 88),(R u56 Z2883 56),(R u56 Z2883 56)⟩⟩,⟨⟨(R (R (R Z272 u14 14) u22 22) u38 38),Z3984,(R Z7723 u108 108),(R (R (R Z272 u14 14) u22 22) u38 38)⟩,⟨(R u26 Z1241 26),Z5661,(R u26 Z1241 26),(R u26 Z1241 26)⟩,⟨(R u42 Z2150 42),Z6494,(R u42 Z2150 42),(R u42 Z2150 42)⟩,⟨Z3093,(R Z7092 u88 88),Z3093,Z3093⟩⟩,⟨⟨(R u15 Z531 15),Z4532,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1437,(R Z6011 u108 108),Z1437,Z1437⟩,⟨Z2401,(R Z6635 u108 108),Z2401,Z2401⟩,⟨(R u63 Z3235 63),Z7336,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u15 Z730 15),Z4882,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6130,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2624 113),(R Z6798 u88 88),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3437,(R Z7515 u88 88),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3761,Z7649,(R u65 Z116 65)⟩,⟨Z1006,Z5305,Z1006,Z1006⟩,⟨Z2022,(R (R Z6384 u88 88) u108 108),Z2022,Z2022⟩,⟨(R u113 Z2953 113),(R Z6979 u70 70),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u79 Z344 79),Z4076,Z7756,(R u79 Z344 79)⟩,⟨(R u26 Z1298 26),Z5743,(R u26 Z1298 26),(R u26 Z1298 26)⟩,⟨Z2214,Z6544,Z2214,Z2214⟩,⟨(R Z3122 u108 108),Z7116,(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨Z586,Z4720,Z586,Z586⟩,⟨Z1478,(R Z6040 u70 70),Z1478,Z1478⟩,⟨(R Z2501 u108 108),Z6664,(R Z2501 u108 108),(R Z2501 u108 108)⟩,⟨(R u127 Z3257 127),(R Z7378 u108 108),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z750 79),Z4936,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u100 Z1797 100),Z6166,(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R u100 Z2687 100),(R Z6824 u108 108),(R u100 Z2687 100),(R u100 Z2687 100)⟩,⟨Z3543,(R Z7535 u88 88),Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3816,Z7677,(R Z164 u36 36)⟩,⟨Z1063,Z5458,Z1063,Z1063⟩,⟨Z2065,Z6407,Z2065,Z2065⟩,⟨Z3002,(R Z7020 u70 70),Z3002,Z3002⟩⟩,⟨⟨(R (R Z402 u70 70) u88 88),Z4231,Z7802,(R (R Z402 u70 70) u88 88)⟩,⟨Z1381,Z5855,Z1381,Z1381⟩,⟨(R u42 Z2255 42),Z6568,(R u42 Z2255 42),(R u42 Z2255 42)⟩,⟨(R u127 Z3166 127),Z7151,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R Z615 u108 108),Z4773,(R Z615 u108 108),(R Z615 u108 108)⟩,⟨(R u78 Z1529 78),(R Z6071 u70 70),(R u78 Z1529 78),(R u78 Z1529 78)⟩,⟨(R u113 Z2531 113),Z6692,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u63 (R u56 Z3273 56) 63),(R Z7409 u88 88),(R u63 (R u56 Z3273 56) 63),(R u63 (R u56 Z3273 56) 63)⟩⟩,⟨⟨(R u79 (R u78 Z787 78) 79),Z5001,(R u79 (R u78 Z787 78) 79),(R u79 (R u78 Z787 78) 79)⟩,⟨(R (R u100 Z1866 100) u108 108),(R Z6276 u108 108),(R (R u100 Z1866 100) u108 108),(R (R u100 Z1866 100) u108 108)⟩,⟨(R u113 Z2744 113),Z6845,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3596,(R Z7553 u88 88),Z3596,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3661,(R Z7583 u108 108),(R u65 Z20 65)⟩,⟨Z948,Z5210,Z948,Z948⟩,⟨Z1923,Z6328,Z1923,Z1923⟩,⟨(R u127 Z2850 127),(R Z6889 u70 70),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u1 Z201 1),Z3874,(R Z7707 u108 108),(R u1 Z201 1)⟩,⟨Z1190,Z5606,Z1190,Z1190⟩,⟨(R u42 Z2138 42),Z6463,(R u42 Z2138 42),(R u42 Z2138 42)⟩,⟨(R u127 Z3061 127),(R Z7077 u108 108),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u42 Z463 42),Z4428,(R Z7836 u108 108),(R u42 Z463 42)⟩,⟨(R u26 Z1409 26),Z5990,(R u26 Z1409 26),(R u26 Z1409 26)⟩,⟨(R u42 Z2354 42),(R Z6612 u108 108),(R u42 Z2354 42),(R u42 Z2354 42)⟩,⟨Z3215,(R Z7310 u88 88),Z3215,Z3215⟩⟩,⟨⟨(R u78 Z710 78),Z4845,(R u78 Z710 78),(R u78 Z710 78)⟩,⟨Z1628,(R Z6100 u70 70),Z1628,Z1628⟩,⟨(R u113 Z2575 113),Z6737,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3357,(R Z7501 u88 88),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3719,Z7633,(R u1 Z44 1)⟩,⟨Z978,Z5262,Z978,Z978⟩,⟨(R u102 (R Z1976 u70 70) 102),(R Z6364 u88 88),(R u102 (R Z1976 u70 70) 102),(R u102 (R Z1976 u70 70) 102)⟩,⟨(R u49 Z2920 49),(R (R (R Z6954 u70 70) u88 88) u108 108),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u15 Z305 15),Z4007,Z7727,(R u15 Z305 15)⟩,⟨Z1277,Z5694,Z1277,Z1277⟩,⟨(R u42 Z2154 42),(R Z6516 u108 108),(R u42 Z2154 42),(R u42 Z2154 42)⟩,⟨Z3097,Z7096,Z3097,Z3097⟩⟩,⟨⟨(R u79 Z545 79),Z4547,(R u79 Z545 79),(R u79 Z545 79)⟩,⟨(R Z1441 u90 90),Z6018,(R Z1441 u90 90),(R Z1441 u90 90)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6642,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3241 63),Z7342,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u15 Z735 15),Z4897,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6144,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2635 113),(R Z6803 u88 88),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3498,(R Z7519 u88 88),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3765,Z7659,(R u65 Z127 65)⟩,⟨Z1016,Z5312,Z1016,Z1016⟩,⟨Z2028,(R Z6390 u88 88),Z2028,Z2028⟩,⟨Z2961,(R Z6989 u70 70),Z2961,Z2961⟩⟩,⟨⟨Z354,Z4100,(R Z7760 u108 108),Z354⟩,⟨(R u26 Z1307 26),Z5749,(R u26 Z1307 26),(R u26 Z1307 26)⟩,⟨(R Z2236 u108 108),(R Z6551 u108 108),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u63 Z3127 63),(R Z7123 u108 108),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z590,Z4738,Z590,Z590⟩,⟨Z1490,(R Z6052 u70 70),Z1490,Z1490⟩,⟨(R Z2505 u108 108),(R Z6675 u108 108),(R Z2505 u108 108),(R Z2505 u108 108)⟩,⟨(R u127 Z3261 127),(R Z7383 u108 108),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u79 Z754 79),Z4962,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1817,(R Z6240 u88 88),Z1817,Z1817⟩,⟨Z2700,Z6828,Z2700,Z2700⟩,⟨Z3551,(R (R Z7541 u88 88) u108 108),Z3551,Z3551⟩⟩⟩,⟨⟨⟨(R u100 Z174 100),Z3827,(R Z7681 u108 108),(R u100 Z174 100)⟩,⟨(R u86 (R u82 Z1120 82) 86),Z5463,(R u86 (R u82 Z1120 82) 86),(R u86 (R u82 Z1120 82) 86)⟩,⟨(R u42 Z2084 42),Z6415,(R u42 Z2084 42),(R u42 Z2084 42)⟩,⟨(R (R Z3015 u90 90) u106 106),(R Z7026 u70 70),(R (R Z3015 u90 90) u106 106),(R (R Z3015 u90 90) u106 106)⟩⟩,⟨⟨Z406,Z4249,(R Z7818 u108 108),Z406⟩,⟨Z1392,Z5864,Z1392,Z1392⟩,⟨Z2300,Z6580,Z2300,Z2300⟩,⟨Z3185,Z7157,Z3185,Z3185⟩⟩,⟨⟨(R u15 Z630 15),Z4782,(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R u86 (R u78 Z1540 78) 86),(R Z6078 u70 70),(R u86 (R u78 Z1540 78) 86),(R u86 (R u78 Z1540 78) 86)⟩,⟨(R u113 Z2537 113),Z6702,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u127 Z3294 127),Z7431,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u79 Z791 79),Z5008,(R u79 Z791 79),(R u79 Z791 79)⟩,⟨(R (R u100 Z1870 100) u108 108),Z6284,(R (R u100 Z1870 100) u108 108),(R (R u100 Z1870 100) u108 108)⟩,⟨(R u56 Z2755 56),(R Z6864 u108 108),(R u56 Z2755 56),(R u56 Z2755 56)⟩,⟨Z3616,(R (R Z7557 u88 88) u108 108),Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3670,Z7595,(R u65 Z25 65)⟩,⟨Z952,Z5218,Z952,Z952⟩,⟨(R u102 Z1955 102),Z6342,(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R u56 Z2862 56),(R Z6900 u70 70),(R u56 Z2862 56),(R u56 Z2862 56)⟩⟩,⟨⟨(R u65 Z233 65),Z3878,(R Z7713 u108 108),(R u65 Z233 65)⟩,⟨(R u56 Z1200 56),Z5643,(R u56 Z1200 56),(R u56 Z1200 56)⟩,⟨(R u42 Z2142 42),(R Z6475 u108 108),(R u42 Z2142 42),(R u42 Z2142 42)⟩,⟨Z3071,(R Z7083 u88 88),Z3071,Z3071⟩⟩,⟨⟨(R u78 Z496 78),Z4472,(R Z7844 u108 108),(R u78 Z496 78)⟩,⟨Z1413,Z5995,Z1413,Z1413⟩,⟨Z2377,Z6619,Z2377,Z2377⟩,⟨Z3222,(R Z7316 u88 88),Z3222,Z3222⟩⟩,⟨⟨(R u78 (R Z719 u70 70) 78),Z4853,(R u78 (R Z719 u70 70) 78),(R u78 (R Z719 u70 70) 78)⟩,⟨Z1645,(R Z6114 u88 88),Z1645,Z1645⟩,⟨(R u49 Z2597 49),Z6768,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3375,(R Z7505 u88 88),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3737,Z7639,(R u65 Z70 65)⟩,⟨Z988,Z5267,Z988,Z988⟩,⟨Z2001,(R Z6373 u88 88),Z2001,Z2001⟩,⟨(R u49 Z2929 49),(R (R Z6958 u70 70) u88 88),(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R u15 Z320 15),Z4032,Z7739,(R u15 Z320 15)⟩,⟨(R (R Z1285 u81 81) u90 90),Z5727,(R (R Z1285 u81 81) u90 90),(R (R Z1285 u81 81) u90 90)⟩,⟨(R u42 Z2159 42),Z6532,(R u42 Z2159 42),(R u42 Z2159 42)⟩,⟨Z3108,Z7107,Z3108,Z3108⟩⟩,⟨⟨(R u79 Z556 79),Z4644,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1445,Z6023,Z1445,Z1445⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6647,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3249 127),Z7350,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z742 79),Z4922,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u102 (R u100 Z1750 100) 102),(R Z6151 u108 108),(R u102 (R u100 Z1750 100) 102),(R u102 (R u100 Z1750 100) 102)⟩,⟨(R u56 Z2652 56),Z6807,(R u56 Z2652 56),(R u56 Z2652 56)⟩,⟨Z3506,(R Z7525 u88 88),Z3506,Z3506⟩⟩⟩,⟨⟨⟨Z139,Z3774,Z7667,Z139⟩,⟨(R Z1046 u22 22),Z5439,(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2039,(R Z6395 u88 88),Z2039,Z2039⟩,⟨(R u42 Z2971 42),(R (R Z6996 u70 70) u108 108),(R u42 Z2971 42),(R u42 Z2971 42)⟩⟩,⟨⟨Z369,Z4196,Z7766,Z369⟩,⟨Z1341,Z5826,Z1341,Z1341⟩,⟨Z2241,Z6558,Z2241,Z2241⟩,⟨(R u127 Z3151 127),Z7130,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z599,Z4745,Z599,Z599⟩,⟨Z1497,(R Z6059 u70 70),Z1497,Z1497⟩,⟨(R u49 Z2514 49),(R Z6680 u108 108),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u63 Z3265 63),Z7395,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u15 Z763 15),Z4980,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u100 Z1850 100),Z6250,(R u100 Z1850 100),(R u100 Z1850 100)⟩,⟨(R u49 Z2719 49),Z6833,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3572,(R Z7545 u88 88),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u100 Z180 100),Z3831,Z7685,(R u100 Z180 100)⟩,⟨Z1142,Z5495,Z1142,Z1142⟩,⟨Z2102,Z6438,Z2102,Z2102⟩,⟨(R u63 Z3019 63),(R Z7031 u70 70),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u1 Z426 1),Z4319,(R Z7823 u108 108),(R u1 Z426 1)⟩,⟨(R u26 Z1396 26),(R Z5899 u88 88),(R u26 Z1396 26),(R u26 Z1396 26)⟩,⟨Z2326,Z6588,Z2326,Z2326⟩,⟨Z3194,Z7162,Z3194,Z3194⟩⟩,⟨⟨(R u79 (R u78 Z646 78) 79),Z4802,(R u79 (R u78 Z646 78) 79),(R u79 (R u78 Z646 78) 79)⟩,⟨Z1553,(R (R Z6083 u70 70) u108 108),Z1553,Z1553⟩,⟨(R u49 Z2543 49),Z6711,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R Z3316 u120 120),(R Z7469 u108 108),(R Z3316 u120 120),(R Z3316 u120 120)⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z5032,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z1892 u38 38),(R Z6294 u88 88),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u102 (R u86 Z2789 86) 102),Z6868,(R u102 (R u86 Z2789 86) 102),(R u102 (R u86 Z2789 86) 102)⟩,⟨Z3620,(R Z7561 u88 88),Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3690,Z7616,(R u65 Z32 65)⟩,⟨(R Z965 u81 81),Z5243,(R Z965 u81 81),(R Z965 u81 81)⟩,⟨(R u102 Z1962 102),(R Z6350 u88 88),(R u102 Z1962 102),(R u102 Z1962 102)⟩,⟨(R u56 Z2875 56),(R Z6929 u70 70),(R u56 Z2875 56),(R u56 Z2875 56)⟩⟩,⟨⟨(R Z244 u70 70),Z3885,Z7717,(R Z244 u70 70)⟩,⟨Z1235,Z5655,Z1235,Z1235⟩,⟨(R u42 Z2146 42),Z6486,(R u42 Z2146 42),(R u42 Z2146 42)⟩,⟨Z3087,(R Z7088 u88 88),Z3087,Z3087⟩⟩,⟨⟨(R u15 Z517 15),Z4512,(R Z7848 u108 108),(R u15 Z517 15)⟩,⟨Z1427,Z6003,Z1427,Z1427⟩,⟨(R u78 Z2384 78),Z6626,(R u78 Z2384 78),(R u78 Z2384 78)⟩,⟨Z3229,Z7320,Z3229,Z3229⟩⟩,⟨⟨(R u78 (R Z723 u70 70) 78),Z4858,(R u78 (R Z723 u70 70) 78),(R u78 (R Z723 u70 70) 78)⟩,⟨(R Z1657 u88 88),Z6123,(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u49 Z2610 49),Z6781,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3395,(R Z7509 u88 88),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3756,Z7645,(R u1 Z91 1)⟩,⟨(R u82 Z999 82),Z5299,(R u82 Z999 82),(R u82 Z999 82)⟩,⟨Z2010,(R Z6378 u88 88),Z2010,Z2010⟩,⟨(R u113 Z2943 113),(R Z6970 u70 70),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u79 Z335 79),Z4053,Z7752,(R u79 Z335 79)⟩,⟨(R u26 Z1291 26),Z5738,(R u26 Z1291 26),(R u26 Z1291 26)⟩,⟨Z2203,Z6538,Z2203,Z2203⟩,⟨(R Z3118 u108 108),Z7112,(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨Z579,Z4696,Z579,Z579⟩,⟨Z1465,Z6028,Z1465,Z1465⟩,⟨Z2476,(R Z6655 u108 108),Z2476,Z2476⟩,⟨(R u127 Z3253 127),Z7359,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z746 79),Z4931,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R Z1787 u36 36),Z6159,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u56 Z2665 56),Z6820,(R u56 Z2665 56),(R u56 Z2665 56)⟩,⟨Z3524,(R Z7529 u88 88),Z3524,Z3524⟩⟩⟩,⟨⟨⟨Z152,Z3799,Z7671,Z152⟩,⟨(R u86 Z1053 86),Z5450,(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨(R u102 (R u100 Z2057 100) 102),(R Z6400 u88 88),(R u102 (R u100 Z2057 100) 102),(R u102 (R u100 Z2057 100) 102)⟩,⟨(R u42 (R u26 Z2981 26) 42),(R Z7002 u70 70),(R u42 (R u26 Z2981 26) 42),(R u42 (R u26 Z2981 26) 42)⟩⟩,⟨⟨Z378,Z4209,Z7781,Z378⟩,⟨Z1362,Z5831,Z1362,Z1362⟩,⟨Z2248,Z6563,Z2248,Z2248⟩,⟨(R u127 Z3162 127),Z7134,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z608,Z4750,Z608,Z608⟩,⟨Z1504,(R Z6064 u70 70),Z1504,Z1504⟩,⟨(R u113 Z2526 113),(R Z6685 u108 108),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u63 (R u56 Z3269 56) 63),(R Z7403 u88 88),(R u63 (R u56 Z3269 56) 63),(R u63 (R u56 Z3269 56) 63)⟩⟩,⟨⟨(R u15 Z767 15),Z4990,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u100 Z1857 100),Z6262,(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨(R u113 Z2733 113),Z6838,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3589,(R Z7549 u88 88),Z3589,Z3589⟩⟩⟩,⟨⟨⟨Z184,Z3859,Z7691,Z184⟩,⟨Z1168,Z5502,Z1168,Z1168⟩,⟨Z2125,Z6443,Z2125,Z2125⟩,⟨(R u63 Z3031 63),(R Z7036 u70 70),(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u65 Z441 65),Z4340,Z7828,(R u65 Z441 65)⟩,⟨Z1401,Z5970,Z1401,Z1401⟩,⟨Z2342,Z6595,Z2342,Z2342⟩,⟨Z3198,(R Z7166 u108 108),Z3198,Z3198⟩⟩,⟨⟨(R u79 Z657 79),Z4811,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z6090 u70 70),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2549 49),(R Z6719 u70 70),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3320,(R Z7489 u88 88),Z3320,Z3320⟩⟩,⟨⟨(R u86 (R u82 Z903 82) 86),Z5043,(R u86 (R u82 Z903 82) 86),(R u86 (R u82 Z903 82) 86)⟩,⟨(R u102 Z1899 102),Z6304,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u63 (R u56 Z2808 56) 63),(R Z6875 u108 108),(R u63 (R u56 Z2808 56) 63),(R u63 (R u56 Z2808 56) 63)⟩,⟨Z3639,(R Z7565 u88 88),Z3639,Z3639⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3647,Z7575,(R u1 Z8 1)⟩,⟨Z938,Z5052,Z938,Z938⟩,⟨(R u102 Z1907 102),Z6320,(R u102 Z1907 102),(R u102 Z1907 102)⟩,⟨(R u127 Z2846 127),Z6882,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨Z194,Z3866,Z7698,Z194⟩,⟨(R Z1180 u88 88),Z5600,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R Z2134 u106 106),Z6454,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u127 Z3051 127),Z7066,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u65 Z452 65),Z4367,(R Z7833 u108 108),(R u65 Z452 65)⟩,⟨(R u26 Z1406 26),Z5982,(R u26 Z1406 26),(R u26 Z1406 26)⟩,⟨Z2348,Z6608,Z2348,Z2348⟩,⟨Z3209,Z7304,Z3209,Z3209⟩⟩,⟨⟨(R u78 Z704 78),Z4837,(R u78 Z704 78),(R u78 Z704 78)⟩,⟨Z1606,(R Z6096 u70 70),Z1606,Z1606⟩,⟨(R u113 Z2572 113),(R Z6734 u88 88),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3351,(R Z7498 u88 88),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3710,Z7630,(R u1 Z39 1)⟩,⟨Z975,Z5256,Z975,Z975⟩,⟨(R u102 (R Z1973 u70 70) 102),(R Z6360 u88 88),(R u102 (R Z1973 u70 70) 102),(R u102 (R Z1973 u70 70) 102)⟩,⟨(R u56 Z2884 56),(R (R Z6949 u70 70) u88 88),(R u56 Z2884 56),(R u56 Z2884 56)⟩⟩,⟨⟨(R (R (R Z273 u14 14) u22 22) u38 38),Z3992,(R Z7724 u108 108),(R (R (R Z273 u14 14) u22 22) u38 38)⟩,⟨(R u26 Z1245 26),Z5662,(R u26 Z1245 26),(R u26 Z1245 26)⟩,⟨(R u42 Z2151 42),Z6507,(R u42 Z2151 42),(R u42 Z2151 42)⟩,⟨Z3094,(R Z7093 u88 88),Z3094,Z3094⟩⟩,⟨⟨(R u79 Z539 79),Z4536,(R u79 Z539 79),(R u79 Z539 79)⟩,⟨Z1438,(R Z6012 u108 108),Z1438,Z1438⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6636 u108 108),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3237 63),(R Z7338 u108 108),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u15 Z731 15),Z4890,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6131,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2632 113),(R Z6799 u88 88),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3460,(R Z7516 u88 88),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3762,Z7650,(R u65 Z117 65)⟩,⟨(R u82 Z1010 82),Z5306,(R u82 Z1010 82),(R u82 Z1010 82)⟩,⟨Z2024,(R Z6386 u88 88),Z2024,Z2024⟩,⟨(R u113 Z2955 113),(R Z6981 u70 70),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u79 Z346 79),Z4077,Z7757,(R u79 Z346 79)⟩,⟨(R u26 Z1300 26),Z5745,(R u26 Z1300 26),(R u26 Z1300 26)⟩,⟨Z2229,Z6546,Z2229,Z2229⟩,⟨(R Z3123 u108 108),Z7117,(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨Z587,Z4732,Z587,Z587⟩,⟨Z1479,(R (R Z6046 u70 70) u88 88),Z1479,Z1479⟩,⟨(R Z2502 u108 108),Z6667,(R Z2502 u108 108),(R Z2502 u108 108)⟩,⟨(R u127 Z3258 127),Z7380,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u79 Z751 79),Z4953,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u100 Z1798 100),Z6168,(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨(R u100 Z2689 100),Z6825,(R u100 Z2689 100),(R u100 Z2689 100)⟩,⟨Z3545,(R Z7537 u88 88),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R Z165 u36 36),Z3817,(R Z7678 u108 108),(R Z165 u36 36)⟩,⟨(R Z1075 u81 81),Z5459,(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨(R u102 (R u100 Z2067 100) 102),Z6408,(R u102 (R u100 Z2067 100) 102),(R u102 (R u100 Z2067 100) 102)⟩,⟨(R Z3012 u106 106),(R Z7021 u70 70),(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨(R (R Z403 u70 70) u88 88),Z4237,(R Z7809 u108 108),(R (R Z403 u70 70) u88 88)⟩,⟨Z1388,Z5856,Z1388,Z1388⟩,⟨(R u42 Z2258 42),Z6570,(R u42 Z2258 42),(R u42 Z2258 42)⟩,⟨Z3175,(R Z7153 u108 108),Z3175,Z3175⟩⟩,⟨⟨(R Z616 u108 108),Z4776,(R Z616 u108 108),(R Z616 u108 108)⟩,⟨Z1530,(R Z6074 u70 70),Z1530,Z1530⟩,⟨(R u113 Z2532 113),Z6695,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u63 Z3274 63),(R Z7410 u88 88),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u79 (R u78 Z788 78) 79),Z5004,(R u79 (R u78 Z788 78) 79),(R u79 (R u78 Z788 78) 79)⟩,⟨(R u100 Z1867 100),Z6278,(R u100 Z1867 100),(R u100 Z1867 100)⟩,⟨(R u113 Z2745 113),Z6846,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3613,(R Z7554 u88 88),Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3663,Z7585,(R u65 Z21 65)⟩,⟨Z949,Z5211,Z949,Z949⟩,⟨(R u102 Z1951 102),(R Z6330 u108 108),(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨(R u127 Z2852 127),(R Z6890 u70 70),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u1 Z211 1),Z3875,Z7708,(R u1 Z211 1)⟩,⟨(R u56 Z1191 56),Z5628,(R u56 Z1191 56),(R u56 Z1191 56)⟩,⟨(R u42 Z2139 42),Z6464,(R u42 Z2139 42),(R u42 Z2139 42)⟩,⟨(R u127 Z3062 127),Z7080,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u42 Z474 42),Z4456,Z7839,(R u42 Z474 42)⟩,⟨(R u26 Z1410 26),Z5991,(R u26 Z1410 26),(R u26 Z1410 26)⟩,⟨(R u42 Z2360 42),Z6615,(R u42 Z2360 42),(R u42 Z2360 42)⟩,⟨Z3216,(R Z7311 u88 88),Z3216,Z3216⟩⟩,⟨⟨(R u78 Z713 78),Z4847,(R u78 Z713 78),(R u78 Z713 78)⟩,⟨Z1629,Z6106,Z1629,Z1629⟩,⟨(R u113 (R u82 Z2576 82) 113),Z6745,(R u113 (R u82 Z2576 82) 113),(R u113 (R u82 Z2576 82) 113)⟩,⟨Z3359,(R Z7502 u88 88),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3722,Z7636,(R u65 Z63 65)⟩,⟨Z979,Z5263,Z979,Z979⟩,⟨Z1977,(R Z6366 u88 88),Z1977,Z1977⟩,⟨(R u49 Z2921 49),(R (R Z6955 u70 70) u88 88),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u15 Z308 15),Z4008,Z7730,(R u15 Z308 15)⟩,⟨Z1280,Z5698,Z1280,Z1280⟩,⟨(R u42 Z2155 42),Z6522,(R u42 Z2155 42),(R u42 Z2155 42)⟩,⟨Z3099,(R Z7102 u108 108),Z3099,Z3099⟩⟩,⟨⟨(R u79 Z550 79),Z4548,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R Z1442 u90 90),Z6019,(R Z1442 u90 90),(R Z1442 u90 90)⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6643,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u63 Z3242 63),Z7343,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u15 Z737 15),Z4899,(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6147,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2636 113),(R Z6804 u88 88),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3500,(R Z7520 u88 88),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3767,(R Z7662 u108 108),(R u65 Z128 65)⟩,⟨(R Z1021 u88 88),Z5431,(R Z1021 u88 88),(R Z1021 u88 88)⟩,⟨Z2029,(R Z6391 u88 88),Z2029,Z2029⟩,⟨Z2965,(R Z6990 u70 70),Z2965,Z2965⟩⟩,⟨⟨Z364,Z4108,(R Z7761 u108 108),Z364⟩,⟨(R u26 (R Z1310 u18 18) 26),Z5752,(R u26 (R Z1310 u18 18) 26),(R u26 (R Z1310 u18 18) 26)⟩,⟨(R Z2237 u108 108),(R Z6552 u108 108),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u63 Z3128 63),Z7125,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z591,Z4739,Z591,Z591⟩,⟨Z1494,(R Z6054 u70 70),Z1494,Z1494⟩,⟨(R u49 Z2509 49),(R Z6676 u108 108),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3262 127),Z7387,(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩,⟨⟨(R u79 Z755 79),Z4964,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u100 Z1845 100),Z6242,(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨(R u49 Z2705 49),Z6829,(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3563,(R Z7542 u88 88),Z3563,Z3563⟩⟩⟩,⟨⟨⟨Z175,Z3828,Z7682,Z175⟩,⟨(R (R u86 (R Z1126 u70 70) 86) u88 88),Z5484,(R (R u86 (R Z1126 u70 70) 86) u88 88),(R (R u86 (R Z1126 u70 70) 86) u88 88)⟩,⟨(R u42 Z2089 42),Z6423,(R u42 Z2089 42),(R u42 Z2089 42)⟩,⟨(R (R Z3016 u90 90) u106 106),(R (R Z7028 u70 70) u108 108),(R (R Z3016 u90 90) u106 106),(R (R Z3016 u90 90) u106 106)⟩⟩,⟨⟨(R u1 Z414 1),Z4251,Z7819,(R u1 Z414 1)⟩,⟨Z1393,Z5865,Z1393,Z1393⟩,⟨Z2316,(R Z6583 u108 108),Z2316,Z2316⟩,⟨Z3186,(R Z7158 u108 108),Z3186,Z3186⟩⟩,⟨⟨(R u15 Z631 15),Z4783,(R u15 Z631 15),(R u15 Z631 15)⟩,⟨(R u86 Z1541 86),(R Z6079 u70 70),(R u86 Z1541 86),(R u86 Z1541 86)⟩,⟨(R u113 (R Z2540 u81 81) 113),Z6703,(R u113 (R Z2540 u81 81) 113),(R u113 (R Z2540 u81 81) 113)⟩,⟨(R u127 Z3296 127),Z7440,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R u79 Z792 79),Z5010,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z1871,Z6286,Z1871,Z1871⟩,⟨(R u56 Z2764 56),Z6865,(R u56 Z2764 56),(R u56 Z2764 56)⟩,⟨Z3617,(R (R Z7558 u88 88) u108 108),Z3617,Z3617⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3680,Z7596,(R u65 Z27 65)⟩,⟨Z960,Z5220,Z960,Z960⟩,⟨(R u102 Z1956 102),Z6344,(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R u56 Z2870 56),(R Z6920 u70 70),(R u56 Z2870 56),(R u56 Z2870 56)⟩⟩,⟨⟨(R u65 Z237 65),Z3880,Z7714,(R u65 Z237 65)⟩,⟨(R u56 Z1201 56),Z5646,(R u56 Z1201 56),(R u56 Z1201 56)⟩,⟨(R u42 Z2143 42),(R Z6476 u108 108),(R u42 Z2143 42),(R u42 Z2143 42)⟩,⟨Z3079,(R Z7084 u88 88),Z3079,Z3079⟩⟩,⟨⟨(R (R Z509 u90 90) u106 106),Z4484,(R Z7845 u108 108),(R (R Z509 u90 90) u106 106)⟩,⟨Z1414,Z5998,Z1414,Z1414⟩,⟨(R u78 Z2378 78),Z6620,(R u78 Z2378 78),(R u78 Z2378 78)⟩,⟨Z3225,(R Z7317 u88 88),Z3225,Z3225⟩⟩,⟨⟨(R u78 Z720 78),Z4854,(R u78 Z720 78),(R u78 Z720 78)⟩,⟨(R Z1653 u88 88),(R Z6116 u88 88),(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R u49 Z2598 49),Z6769,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3378,(R Z7506 u88 88),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z3739,Z7640,(R u82 (R u65 Z71 65) 82)⟩,⟨Z989,Z5288,Z989,Z989⟩,⟨Z2002,(R Z6374 u88 88),Z2002,Z2002⟩,⟨(R u49 Z2930 49),(R Z6959 u70 70),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u79 Z328 79),Z4036,Z7746,(R u79 Z328 79)⟩,⟨(R (R Z1286 u81 81) u90 90),Z5728,(R (R Z1286 u81 81) u90 90),(R (R Z1286 u81 81) u90 90)⟩,⟨(R u42 Z2162 42),Z6534,(R u42 Z2162 42),(R u42 Z2162 42)⟩,⟨Z3110,Z7108,Z3110,Z3110⟩⟩,⟨⟨(R u79 Z557 79),Z4648,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R Z1446 u90 90),Z6024,(R Z1446 u90 90),(R Z1446 u90 90)⟩,⟨Z2454,Z6648,Z2454,Z2454⟩,⟨(R u127 Z3250 127),Z7355,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z743 79),Z4924,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u102 (R u100 Z1751 100) 102),(R Z6152 u108 108),(R u102 (R u100 Z1751 100) 102),(R u102 (R u100 Z1751 100) 102)⟩,⟨(R u56 Z2654 56),Z6817,(R u56 Z2654 56),(R u56 Z2654 56)⟩,⟨Z3517,(R (R Z7526 u88 88) u108 108),Z3517,Z3517⟩⟩⟩,⟨⟨⟨Z141,Z3793,(R Z7668 u108 108),Z141⟩,⟨(R Z1048 u22 22),Z5441,(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R u56 Z2040 56),(R Z6396 u88 88),(R u56 Z2040 56),(R u56 Z2040 56)⟩,⟨(R u42 Z2977 42),(R Z6998 u70 70),(R u42 Z2977 42),(R u42 Z2977 42)⟩⟩,⟨⟨Z372,Z4205,Z7767,Z372⟩,⟨Z1343,Z5827,Z1343,Z1343⟩,⟨(R u42 Z2243 42),Z6559,(R u42 Z2243 42),(R u42 Z2243 42)⟩,⟨(R u127 Z3152 127),Z7131,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z602,Z4746,Z602,Z602⟩,⟨Z1499,(R Z6060 u70 70),Z1499,Z1499⟩,⟨(R u49 Z2522 49),(R Z6682 u108 108),(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨(R u63 (R u56 Z3266 56) 63),Z7396,(R u63 (R u56 Z3266 56) 63),(R u63 (R u56 Z3266 56) 63)⟩⟩,⟨⟨(R u15 Z764 15),Z4985,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u100 Z1851 100),Z6252,(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨(R u113 Z2727 113),(R Z6834 u108 108),(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3575,(R Z7546 u88 88),Z3575,Z3575⟩⟩⟩,⟨⟨⟨Z181,Z3832,Z7686,Z181⟩,⟨Z1153,Z5497,Z1153,Z1153⟩,⟨Z2109,Z6439,Z2109,Z2109⟩,⟨(R u63 Z3024 63),(R Z7033 u70 70),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u65 Z434 65),Z4325,(R Z7824 u108 108),(R u65 Z434 65)⟩,⟨(R u26 Z1397 26),(R Z5954 u70 70),(R u26 Z1397 26),(R u26 Z1397 26)⟩,⟨Z2327,Z6590,Z2327,Z2327⟩,⟨Z3195,(R Z7163 u108 108),Z3195,Z3195⟩⟩,⟨⟨(R u79 (R u78 Z647 78) 79),Z4807,(R u79 (R u78 Z647 78) 79),(R u79 (R u78 Z647 78) 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z6084 u70 70) u108 108),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2544 49),Z6712,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3317,Z7471,Z3317,Z3317⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z5034,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z1893 u38 38),(R Z6296 u88 88),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u102 (R u86 Z2798 86) 102),(R Z6869 u108 108),(R u102 (R u86 Z2798 86) 102),(R u102 (R u86 Z2798 86) 102)⟩,⟨Z3632,(R Z7562 u88 88),Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u81 81),Z3691,Z7617,(R (R u65 Z34 65) u81 81)⟩,⟨(R Z966 u81 81),Z5245,(R Z966 u81 81),(R Z966 u81 81)⟩,⟨(R u102 Z1964 102),(R Z6352 u88 88),(R u102 Z1964 102),(R u102 Z1964 102)⟩,⟨(R u56 Z2878 56),(R (R Z6932 u70 70) u88 88),(R u56 Z2878 56),(R u56 Z2878 56)⟩⟩,⟨⟨(R (R Z268 u14 14) u22 22),Z3886,(R Z7718 u108 108),(R (R Z268 u14 14) u22 22)⟩,⟨(R u26 Z1236 26),Z5657,(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨(R u42 Z2147 42),Z6488,(R u42 Z2147 42),(R u42 Z2147 42)⟩,⟨Z3088,(R Z7089 u88 88),Z3088,Z3088⟩⟩,⟨⟨(R u15 Z518 15),Z4521,Z7852,(R u15 Z518 15)⟩,⟨Z1428,Z6007,Z1428,Z1428⟩,⟨(R u102 Z2388 102),Z6627,(R u102 Z2388 102),(R u102 Z2388 102)⟩,⟨(R u63 Z3232 63),Z7331,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u15 Z726 15),Z4877,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1659,Z6124,Z1659,Z1659⟩,⟨(R u113 Z2621 113),(R Z6794 u88 88),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3397,(R Z7510 u88 88),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3758,Z7646,(R u1 Z92 1)⟩,⟨(R u82 Z1000 82),Z5301,(R u82 Z1000 82),(R u82 Z1000 82)⟩,⟨Z2015,(R Z6380 u88 88),Z2015,Z2015⟩,⟨(R u113 Z2946 113),(R Z6971 u70 70),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u79 Z340 79),Z4055,Z7753,(R u79 Z340 79)⟩,⟨(R u26 Z1292 26),Z5739,(R u26 Z1292 26),(R u26 Z1292 26)⟩,⟨Z2210,Z6539,Z2210,Z2210⟩,⟨Z3119,(R Z7113 u108 108),Z3119,Z3119⟩⟩,⟨⟨Z580,Z4704,Z580,Z580⟩,⟨Z1469,(R Z6031 u70 70),Z1469,Z1469⟩,⟨Z2477,(R Z6656 u108 108),Z2477,Z2477⟩,⟨(R u127 Z3254 127),Z7360,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 Z747 79),Z4932,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R Z1788 u36 36),Z6160,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R Z2671 u36 36),Z6821,(R Z2671 u36 36),(R Z2671 u36 36)⟩,⟨Z3525,(R Z7530 u88 88),Z3525,Z3525⟩⟩⟩,⟨⟨⟨Z153,Z3800,Z7672,Z153⟩,⟨(R u86 Z1057 86),Z5452,(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨(R u102 Z2058 102),Z6402,(R u102 Z2058 102),(R u102 Z2058 102)⟩,⟨(R u42 Z2982 42),(R Z7016 u70 70),(R u42 Z2982 42),(R u42 Z2982 42)⟩⟩,⟨⟨Z379,Z4212,Z7796,Z379⟩,⟨Z1364,Z5833,Z1364,Z1364⟩,⟨Z2249,Z6564,Z2249,Z2249⟩,⟨(R u127 Z3163 127),Z7135,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z612,Z4769,Z612,Z612⟩,⟨(R u26 Z1507 26),(R Z6066 u70 70),(R u26 Z1507 26),(R u26 Z1507 26)⟩,⟨(R u113 Z2527 113),(R Z6686 u108 108),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u63 Z3270 63),(R Z7404 u88 88),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u15 Z768 15),Z4991,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u100 Z1860 100),Z6267,(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨(R u113 Z2738 113),Z6841,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3591,(R Z7550 u88 88),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u100 Z185 100),Z3860,(R Z7692 u108 108),(R u100 Z185 100)⟩,⟨Z1171,Z5504,Z1171,Z1171⟩,⟨Z2128,Z6444,Z2128,Z2128⟩,⟨(R u63 Z3037 63),(R Z7054 u88 88),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u65 Z446 65),Z4348,Z7829,(R u65 Z446 65)⟩,⟨Z1402,(R Z5974 u88 88),Z1402,Z1402⟩,⟨Z2343,Z6596,Z2343,Z2343⟩,⟨Z3199,Z7169,Z3199,Z3199⟩⟩,⟨⟨(R u79 Z658 79),Z4812,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z6091 u70 70),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2568 113),(R Z6720 u70 70),(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3321,(R Z7490 u88 88),Z3321,Z3321⟩⟩,⟨⟨(R (R u82 (R Z914 u81 81) 82) u90 90),Z5045,(R (R u82 (R Z914 u81 81) 82) u90 90),(R (R u82 (R Z914 u81 81) 82) u90 90)⟩,⟨(R u102 Z1900 102),Z6310,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u63 (R u56 Z2811 56) 63),(R Z6876 u108 108),(R u63 (R u56 Z2811 56) 63),(R u63 (R u56 Z2811 56) 63)⟩,⟨Z3641,(R Z7566 u88 88),Z3641,Z3641⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32334 ok32334)
