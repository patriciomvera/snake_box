import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1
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
private def s25356 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 119857706909712) (lf 57349) (lf 57349)) (node (lf 1368227) (lf 85769423536156) (lf 1368227) (lf 1368227)) (node (lf 15101190345) (lf 105015709433912) (lf 15101190345) (lf 15101190345)) (node (lf 66528440295481) (lf 115456506216484) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 9740205143287027277828) (lf 138549404860462) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 133602945163411) (lf 837769590544482358) (lf 133602945163411) (lf 133602945163411)) (node (lf 8120967193) (lf 8117197971152999383048) (lf 8120967193) (lf 8120967193)) (node (lf 2023615) (lf 8117450199120411656248) (lf 2023615) (lf 2023615))) (node (node (lf 14161240211) (lf 1008923977362178134) (lf 14161240211) (lf 14161240211)) (node (lf 9224227824150620029082) (lf 9298167929425630068808) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1990887) (lf 8560280116893024223240) (lf 1990887) (lf 1990887)) (node (lf 3326245) (lf 1062960570519355466) (lf 3326245) (lf 3326245))) (node (node (lf 14698111115) (lf 1008923970718318608) (lf 14698111115) (lf 14698111115)) (node (lf 4899528773) (lf 122605479559188) (lf 4899528773) (lf 4899528773)) (node (lf 16846250155) (lf 7231871355800711905300) (lf 16846250155) (lf 16846250155)) (lf 3375457))) (node (node (node (lf 1335435) (lf 900809545872900120) (lf 1335435) (lf 1335435)) (node (lf 15503515783) (lf 8265042150715703230492) (lf 15503515783) (lf 15503515783)) (node (lf 679957) (lf 1062957277017636932) (lf 679957) (lf 679957)) (node (lf 8255332411) (lf 8117414160427787976742) (lf 8255332411) (lf 8255332411))) (node (node (lf 11476787339) (lf 1008908582051905594) (lf 11476787339) (lf 11476787339)) (node (lf 65424767508519) (lf 9150512902146787754038) (lf 65424767508519) (lf 65424767508519)) (node (lf 9224371956933029609626) (lf 882780298319003656) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 17249050849) (lf 990893080876646456) (lf 17249050849) (lf 17249050849))) (node (node (lf 1237015) (lf 136352529055856) (lf 1237015) (lf 1237015)) (node (lf 16980091067) (lf 860264503768612872) (lf 16980091067) (lf 16980091067)) (node (lf 7852564549) (lf 882782497342259212) (lf 7852564549) (lf 7852564549)) (lf 3522863)) (node (node (lf 121506572230805) (lf 837753097467314200) (lf 121506572230805) (lf 121506572230805)) (node (lf 15638012101) (lf 127556167467044) (lf 15638012101) (lf 15638012101)) (node (lf 1941733) (lf 846758101591228436) (lf 1941733) (lf 1941733)) (lf 3195245))) (node (node (node (lf 10000343173) (lf 89620667023388) (lf 10000343173) (lf 10000343173)) (node (lf 15772115115) (lf 1116992771199516718) (lf 15772115115) (lf 15772115115)) (node (lf 7852302357) (lf 1004423676739420234) (lf 7852302357) (lf 7852302357)) (node (lf 68727732019261) (lf 8560136020396645777450) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 1155211) (lf 123158389325888) (lf 1155211) (lf 1155211)) (node (lf 35737953558553) (lf 1116994970223247418) (lf 35737953558553) (lf 35737953558553)) (node (lf 16980353243) (lf 8707664918298619166728) (lf 16980353243) (lf 16980353243)) (node (lf 3227913) (lf 990895279899902012) (lf 3227913) (lf 3227913))) (node (node (lf 14429905047) (lf 1134990677302771728) (lf 14429905047) (lf 14429905047)) (node (lf 11806492703664705568800) (lf 105012755988492) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 16040911047) (lf 828739305035202572) (lf 16040911047) (lf 16040911047)) (lf 3277117)) (node (node (lf 1319067) (lf 9297978751853001097240) (lf 1319067) (lf 1319067)) (node (lf 14698504331) (lf 1044940128051331110) (lf 14698504331) (lf 14698504331)) (node (lf 7986896947) (lf 846767993437601828) (lf 7986896947) (lf 7986896947)) (lf 3375485))) (node (node (node (lf 11208302727) (lf 10939269166) (lf 11208302727) (lf 11208302727)) (node (lf 11142328850567594852366) (lf 963880277192015918) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 991319) (lf 120959097798748) (lf 991319) (lf 991319)) (node (lf 1007735) (lf 8707746006181656166450) (lf 1007735) (lf 1007735))) (node (node (lf 18143082815497) (lf 109958679560259) (lf 18143082815497) (lf 18143082815497)) (node (lf 16711622809) (lf 1117015860944044096) (lf 16711622809) (lf 16711622809)) (node (lf 12987084341976450695200) (lf 7453367386077380771848) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3375389) (lf 990899677946413124) (lf 3375389) (lf 3375389))) (node (node (lf 828750302635262088) (lf 100059853537296) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 47834058006599) (lf 76973599350796) (lf 47834058006599) (lf 47834058006599)) (node (lf 15638257865) (lf 8707908114877520871436) (lf 15638257865) (lf 15638257865)) (lf 3293511)) (node (node (lf 6509830173) (lf 900803495874592792) (lf 6509830173) (lf 6509830173)) (node (lf 1810573) (lf 860288695843356722) (lf 1810573) (lf 1810573)) (node (lf 7986896983) (lf 891816085010481188) (lf 7986896983) (lf 7986896983)) (lf 10939662403)))) (node (node (node (node (lf 155655) (lf 136350381572112) (lf 155655) (lf 155655)) (node (lf 160535408844834) (lf 7379517370382741323804) (lf 160535408844834) (lf 160535408844834)) (node (lf 6107619411) (lf 105015977869372) (lf 6107619411) (lf 6107619411)) (node (lf 8121032761) (lf 127551134302244) (lf 8121032761) (lf 8121032761))) (node (node (lf 13490004101) (lf 900827140072210486) (lf 13490004101) (lf 13490004101)) (node (lf 12685041813) (lf 900819985864589366) (lf 12685041813) (lf 12685041813)) (node (lf 67626206978123) (lf 666607514057605128) (lf 67626206978123) (lf 67626206978123)) (node (lf 2105473) (lf 7453376419664914595896) (lf 2105473) (lf 2105473))) (node (node (lf 1946329107) (lf 1135024766928781398) (lf 1946329107) (lf 1946329107)) (node (lf 35738222026781) (lf 8265123247394833252438) (lf 35738222026781) (lf 35738222026781)) (node (lf 1925283) (lf 1044909888126124040) (lf 1925283) (lf 1925283)) (node (lf 3309863) (lf 1062964968565866578) (lf 3309863) (lf 3309863))) (node (node (lf 15944730714125) (lf 136347495825424) (lf 15944730714125) (lf 15944730714125)) (node (lf 4899528713) (lf 105015708942372) (lf 4899528713) (lf 4899528713)) (node (lf 68727060930667) (lf 6936804515414115024916) (lf 68727060930667) (lf 68727060930667)) (lf 3514795))) (node (node (node (lf 1089541) (lf 963859940656201752) (lf 1089541) (lf 1089541)) (node (lf 1908903) (lf 9150512887853136592924) (lf 1908903) (lf 1908903)) (node (lf 7852417093) (lf 107759924928580) (lf 7852417093) (lf 7852417093)) (node (lf 16980599019) (lf 8707745999584586399782) (lf 16980599019) (lf 16980599019))) (node (node (lf 13624500363) (lf 1135009371618508858) (lf 13624500363) (lf 13624500363)) (node (lf 65424633159703) (lf 9298276005921082507318) (lf 65424633159703) (lf 65424633159703)) (node (lf 68725987057755) (lf 1062924286098178056) (lf 68725987057755) (lf 68725987057755)) (node (lf 3187075) (lf 7748515319844572790844) (lf 3187075) (lf 3187075))) (node (node (lf 5838675991) (lf 702645106632753168) (lf 5838675991) (lf 5838675991)) (node (lf 16980091037) (lf 860290892048072712) (lf 16980091037) (lf 16980091037)) (node (lf 15638241477) (lf 6936723446222775697420) (lf 15638241477) (lf 15638241477)) (lf 3277107)) (node (node (lf 6936696433977169445004) (lf 1008889885857529880) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 1044945627757707400) (lf 7785406500) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 7449927727) (lf 8560172037099036901396) (lf 7449927727) (lf 7449927727)) (lf 3285391))) (node (node (node (lf 13221666949) (lf 900809546141335580) (lf 13221666949) (lf 13221666949)) (node (lf 1400973) (lf 1008908577555300398) (lf 1400973) (lf 1400973)) (node (lf 5839052823) (lf 111058459811914) (lf 5839052823) (lf 5839052823)) (node (lf 68727329366077) (lf 8117459198623085019178) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 1286285) (lf 136350381572160) (lf 1286285) (lf 1286285)) (node (lf 1405158271937331224) (lf 963880277192015936) (lf 1405158271937331224) (lf 1405158271937331224)) (node (lf 139103322218653) (lf 7453313342881852227592) (lf 139103322218653) (lf 139103322218653)) (node (lf 3195149) (lf 7453376426261984362564) (lf 3195149) (lf 3195149))) (node (node (lf 31337759285257) (lf 900805692213133328) (lf 31337759285257) (lf 31337759285257)) (node (lf 614467) (lf 860288693293219852) (lf 614467) (lf 614467)) (node (lf 15503777959) (lf 7748515293456293724172) (lf 15503777959) (lf 15503777959)) (lf 3440961)) (node (node (lf 1826977) (lf 9150422813661565763608) (lf 1826977) (lf 1826977)) (node (lf 1663173) (lf 860285396771553322) (lf 1663173) (lf 1663173)) (node (lf 16577880243) (lf 846774590507466788) (lf 16577880243) (lf 16577880243)) (lf 3359103))) (node (node (node (lf 11208417415) (lf 109955995164718) (lf 11208417415) (lf 11208417415)) (node (lf 63225878470707) (lf 981897974504865838) (lf 63225878470707) (lf 63225878470707)) (node (lf 6510272537) (lf 127556167565416) (lf 6510272537) (lf 6510272537)) (node (lf 115457138689183988937637950) (lf 945853786067976242) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 1204243) (lf 1135017065582231587) (lf 1204243) (lf 1204243)) (node (lf 32439015923739) (lf 1135043453861691456) (lf 32439015923739) (lf 32439015923739)) (node (lf 876645) (lf 8707745983091911983112) (lf 876645) (lf 876645)) (node (lf 3522845) (lf 7748542346939895201862) (lf 3522845) (lf 3522845))) (node (node (lf 3959660571) (lf 102262098051088) (lf 3959660571) (lf 3959660571)) (node (lf 118211393167559) (lf 1004396185324437524) (lf 118211393167559) (lf 118211393167559)) (node (lf 1117020816129425608) (lf 765693303332306964) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3293515)) (node (node (lf 4362346513) (lf 8265105198911463276568) (lf 4362346513) (lf 4362346513)) (node (lf 15906414733) (lf 990896933328093234) (lf 15906414733) (lf 15906414733)) (node (lf 16712130803) (lf 103361878130724) (lf 16712130803) (lf 16712130803)) (lf 83567380201488)))) (node (node (node (node (lf 1106053) (lf 819744752580083736) (lf 1106053) (lf 1106053)) (node (lf 1368103) (lf 837755300114546716) (lf 1368103) (lf 1368103)) (node (lf 1089990970954113218) (lf 909834883244310596) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 136905708339384) (lf 6936777503711955402790) (lf 136905708339384) (lf 136905708339384))) (node (node (lf 1006739467) (lf 100066497790006) (lf 1006739467) (lf 1006739467)) (node (lf 12349489300) (lf 100063074844726) (lf 12349489300) (lf 12349489300)) (node (lf 121510733439179) (lf 7231790284410349322248) (lf 121510733439179) (lf 121510733439179)) (node (lf 8658067521) (lf 891813889074315320) (lf 8658067521) (lf 8658067521))) (node (node (lf 86321931657363) (lf 123156241973344) (lf 86321931657363) (lf 86321931657363)) (node (lf 1423172670715281436) (lf 9150593986731289870426) (lf 1423172670715281436) (lf 1423172670715281436)) (node (lf 1876069) (lf 6789068428839538032652) (lf 1876069) (lf 1876069)) (node (lf 3244331) (lf 1062977063193772136) (lf 3244331) (lf 3244331))) (node (node (lf 33537050976269) (lf 6862891440528599253016) (lf 33537050976269) (lf 33537050976269)) (node (lf 57729259970569) (lf 122608700391460) (lf 57729259970569) (lf 57729259970569)) (node (lf 1639378441600868458) (lf 8560117993903508357140) (lf 1639378441600868458) (lf 1639378441600868458)) (lf 3228003))) (node (node (node (lf 4630585349) (lf 1008913529116033048) (lf 4630585349) (lf 4630585349)) (node (lf 1908873) (lf 9298167905236374257692) (lf 1908873) (lf 1908873)) (node (lf 958557) (lf 1004423676470984774) (lf 958557) (lf 958557)) (node (lf 16846315707) (lf 990883185271996454) (lf 16846315707) (lf 16846315707))) (node (node (lf 15944059559941) (lf 109964249595968) (lf 15944059559941) (lf 15944059559941)) (node (lf 100617327796375) (lf 1008908577555349562) (lf 100617327796375) (lf 100617327796375)) (node (lf 68725718605853) (lf 747672312719130632) (lf 68725718605853) (lf 68725718605853)) (node (lf 3260675) (lf 882808888842813500) (lf 3260675) (lf 3260675))) (node (node (lf 10268893331) (lf 83567178874896) (lf 10268893331) (lf 10268893331)) (node (lf 516151) (lf 945860934235734024) (lf 516151) (lf 516151)) (node (lf 7449944167) (lf 7231889365801174908940) (lf 7449944167) (lf 7449944167)) (lf 3211577)) (node (node (lf 8117414155484147122316) (lf 6863008534118911098904) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 12175328519692063694914) (lf 860288695038050342) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 62129856946281) (lf 8117513229723985657876) (lf 62129856946281) (lf 62129856946281)) (lf 3482023))) (node (node (node (lf 1543577607) (lf 981874339434151964) (lf 1543577607) (lf 1543577607)) (node (lf 1941693) (lf 109955995140142) (lf 1941693) (lf 1941693)) (node (lf 135804116066455) (lf 1044957723190165586) (lf 135804116066455) (lf 135804116066455)) (node (lf 114852675792889672121417788) (lf 909820591002435626) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 3154239499) (lf 138551552344128) (lf 3154239499) (lf 3154239499)) (node (lf 1515703) (lf 1117002666804314176) (lf 1515703) (lf 1515703)) (node (lf 778331) (lf 7231970428395444469768) (lf 778331) (lf 778331)) (node (lf 3326221) (lf 891820486144081988) (lf 3326221) (lf 3326221))) (node (node (lf 84122774184073) (lf 102258474074128) (lf 84122774184073) (lf 84122774184073)) (node (lf 1663171) (lf 909832137485139980) (lf 1663171) (lf 1663171)) (node (lf 62129454227529) (lf 7453376395475658784780) (lf 62129454227529) (lf 62129454227529)) (lf 3547567)) (node (node (lf 1826971) (lf 981868287690801176) (lf 1826971) (lf 1826971)) (node (lf 14832722117) (lf 1004410480452206634) (lf 14832722117) (lf 14832722117)) (node (lf 1126035163082014898) (lf 891813885987192868) (lf 1126035163082014898) (lf 1126035163082014898)) (lf 3506559))) (node (node (node (lf 1122313) (lf 123156241842222) (lf 1122313) (lf 1122313)) (node (lf 11289920813158002606098) (lf 1117010363385823278) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 794697) (lf 129750157590623) (lf 794697) (lf 794697)) (node (lf 2105567) (lf 7231970454783723536440) (lf 2105567) (lf 2105567))) (node (node (lf 3422773267) (lf 963883583041880142) (lf 3422773267) (lf 3422773267)) (node (lf 94905178124558541550600218) (lf 963880278936961096) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 942187) (lf 8707754990291166740488) (lf 942187) (lf 942187)) (node (lf 3473695) (lf 8707854103567829532742) (lf 3473695) (lf 3473695))) (node (node (lf 6107389979) (lf 136347495432208) (lf 6107389979) (lf 6107389979)) (node (lf 118211393151111) (lf 1004411578487455764) (lf 118211393151111) (lf 118211393151111)) (node (lf 7449960491) (lf 882786895388770324) (lf 7449960491) (lf 7449960491)) (lf 3490127)) (node (node (lf 15100813469) (lf 1116976278525575192) (lf 15100813469) (lf 15100813469)) (node (lf 12322920488879339913230) (lf 860290895269298232) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 16577880279) (lf 1062957271447273508) (lf 16577880279) (lf 16577880279)) (lf 102265520603152)))) (node (node (node (node (lf 1597573) (lf 89620398735384) (lf 1597573) (lf 1597573)) (node (lf 10847144907794593103878) (lf 1008892084880932892) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 8929206034056095482002) (lf 990899676537126980) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 8389615731) (lf 7231952430489609371686) (lf 8389615731) (lf 8389615731))) (node (node (lf 5033517067) (lf 107214866481210) (lf 5033517067) (lf 5033517067)) (node (lf 31339772796967) (lf 8265042165009354391606) (lf 31339772796967) (lf 31339772796967)) (node (lf 138003407855771) (lf 8707529810309797806088) (lf 138003407855771) (lf 138003407855771)) (node (lf 8657969249) (lf 8117513249515194957880) (lf 8657969249) (lf 8657969249))) (node (node (lf 10537345173) (lf 1135030262339436640) (lf 10537345173) (lf 10537345173)) (node (lf 1548475) (lf 9298276029010826690656) (lf 1548475) (lf 1548475)) (node (lf 7047258149) (lf 8117234002149041668108) (lf 7047258149) (lf 7047258149)) (lf 3408175)) (node (node (lf 85837127537679366701088780) (lf 702645112269930520) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 110514274869385) (lf 122609640030244) (lf 110514274869385) (lf 110514274869385)) (node (lf 16980484331) (lf 7453331363877431509012) (lf 16980484331) (lf 16980484331)) (lf 3211625))) (node (node (node (lf 2483200005) (lf 1116976278525206552) (lf 2483200005) (lf 2483200005)) (node (lf 10994520702000933650442) (lf 100059853537326) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 958485) (lf 108859436556358) (lf 958485) (lf 958485)) (node (lf 9298289549712696230074) (lf 7231925411090868355114) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 1206980094170578948) (lf 117660831105088) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 9076653869361651925142) (lf 9150485882748046737466) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 8389369885) (lf 8707628889501600137224) (lf 8389369885) (lf 8389369885)) (node (lf 3326211) (lf 909830486607085628) (lf 3326211) (lf 3326211))) (node (node (lf 12282159251) (lf 981868287690473488) (lf 12282159251) (lf 12282159251)) (node (lf 11806208975238779568160) (lf 1062954524547579912) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 6912794663) (lf 7305739392490930634764) (lf 6912794663) (lf 6912794663)) (lf 3391803)) (node (node (lf 221207) (lf 8043600154838469885976) (lf 221207) (lf 221207)) (node (lf 99740291233317385788735498) (lf 909832139229970470) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1990771) (lf 8707908119275567382548) (lf 1990771) (lf 1990771)) (lf 3252619))) (node (node (node (lf 2617434119) (lf 1116999920441557020) (lf 2617434119) (lf 2617434119)) (node (lf 61026049810471) (lf 7516717102) (lf 61026049810471) (lf 61026049810471)) (node (lf 1108007568553853078) (lf 122609640308818) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 9445872513899808129212) (lf 828760195756130354) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 13892706443) (lf 1008916278633300040) (lf 13892706443) (lf 13892706443)) (node (lf 16711622839) (lf 1008923970718318656) (lf 16711622839) (lf 16711622839)) (node (lf 1827035) (lf 8560136001704948105224) (lf 1827035) (lf 1827035)) (node (lf 3490065) (lf 8560235113882099269700) (lf 3490065) (lf 3490065))) (node (node (lf 720660063086346376) (lf 123151745138704) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 15369576645) (lf 1004423672578670604) (lf 15369576645) (lf 15369576645)) (node (lf 13282196222757368004680) (lf 891789699818504204) (lf 13282196222757368004680) (lf 13282196222757368004680)) (lf 3293509)) (node (node (lf 8191210140627507527822) (lf 1134990677303099416) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 1810629) (lf 990885382885965866) (lf 1810629) (lf 1810629)) (node (lf 2023543) (lf 1044936275599491108) (lf 2023543) (lf 2023543)) (lf 13086752803))) (node (node (node (lf 9739988966106397196292) (lf 10939662382) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 12282388627) (lf 1135030259721961518) (lf 12282388627) (lf 12282388627)) (node (lf 598041) (lf 6789032397843495747592) (lf 598041) (lf 598041)) (node (lf 2056415) (lf 846777892800528440) (lf 2056415) (lf 2056415))) (node (node (lf 14161191059) (lf 1117005970372755534) (lf 14161191059) (lf 14161191059)) (node (lf 102816351084699) (lf 9150566955237920948296) (lf 102816351084699) (lf 102816351084699)) (node (lf 1990885) (lf 909801899304763400) (lf 1990885) (lf 1990885)) (node (lf 3195173) (lf 8560280153176907939914) (lf 3195173) (lf 3195173))) (node (node (lf 14698127515) (lf 1117002666804314128) (lf 14698127515) (lf 14698127515)) (node (lf 8486430125394151096454) (lf 1004423673115541524) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16846266603) (lf 1044916484390027284) (lf 16846266603) (lf 16846266603)) (lf 3473755)) (node (node (lf 303139) (lf 85766202310684) (lf 303139) (lf 303139)) (node (lf 131405532717255) (lf 945860937456959544) (lf 131405532717255) (lf 131405532717255)) (node (lf 16577650871) (lf 1062958370958917668) (lf 16577650871) (lf 16577650871)) (lf 109964249595920))))) (node (node (node (node (node (lf 90117) (lf 123156241842192) (lf 90117) (lf 90117)) (node (lf 1400995) (lf 1116978477548290076) (lf 1400995) (lf 1400995)) (node (lf 1843401) (lf 882810542942093372) (lf 1843401) (lf 1843401)) (node (lf 8121131113) (lf 1044956066809085988) (lf 8121131113) (lf 8121131113))) (node (node (lf 10268778631) (lf 837769597188259894) (lf 10268778631) (lf 10268778631)) (node (lf 8929061901273685835922) (lf 7379535399074901999670) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 8120770585) (lf 8559919828922833928200) (lf 8120770585) (lf 8120770585)) (node (lf 1958111) (lf 8560172056890246201400) (lf 1958111) (lf 1958111))) (node (node (lf 14161436819) (lf 117658683834454) (lf 14161436819) (lf 14161436819)) (node (lf 9224227824150619963546) (lf 1117002666804641864) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1892547) (lf 8707854069482969071624) (lf 1892547) (lf 1892547)) (node (lf 3162407) (lf 8560280157574954451026) (lf 3162407) (lf 3162407))) (node (node (lf 14698373275) (lf 1117012562409111568) (lf 14698373275) (lf 14698373275)) (node (lf 57729259987013) (lf 105014500835364) (lf 57729259987013) (lf 57729259987013)) (node (lf 15772246187) (lf 8117315071340380995604) (lf 15772246187) (lf 15772246187)) (lf 3408225))) (node (node (node (lf 1335443) (lf 900803493190197272) (lf 1335443) (lf 1335443)) (node (lf 1035927981061849222) (lf 900805694897848348) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 6241804357) (lf 1062957271447494724) (lf 6241804357) (lf 6241804357)) (node (lf 8255266875) (lf 8707709970787567370278) (lf 8255266875) (lf 8255266875))) (node (node (lf 13624270987) (lf 1008913531397734458) (lf 13624270987) (lf 13624270987)) (node (lf 30239992635415) (lf 9150566945342316298294) (lf 30239992635415) (lf 30239992635415)) (node (lf 9224371956382669815962) (lf 891787497707962376) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 17249018081) (lf 8707908139066776682552) (lf 17249018081) (lf 17249018081))) (node (node (lf 1677910035) (lf 138549404860528) (lf 1677910035) (lf 1677910035)) (node (lf 1548445) (lf 1004384089891045384) (lf 1548445) (lf 1548445)) (node (lf 7852564517) (lf 990868890009763852) (lf 7852564517) (lf 7852564517)) (lf 3162419)) (node (node (lf 103914654638229) (lf 83567179055128) (lf 103914654638229) (lf 103914654638229)) (node (lf 13490495625) (lf 129755190755364) (lf 13490495625) (lf 13490495625)) (node (lf 2072813) (lf 7453367392674450538516) (lf 2072813) (lf 2072813)) (lf 3244397))) (node (node (node (lf 13221568645) (lf 837759151358033948) (lf 13221568645) (lf 13221568645)) (node (lf 15771984011) (lf 102258876825646) (lf 15771984011) (lf 15771984011)) (node (lf 1761367) (lf 1044946177043005514) (lf 1761367) (lf 1761367)) (node (lf 70926889558125) (lf 8560172049193664806954) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 10537246853) (lf 10939662400) (lf 10537246853) (lf 10537246853)) (node (lf 66524816023607) (lf 1135009369001164858) (lf 66524816023607) (lf 66524816023607)) (node (lf 14832853149) (lf 801715508247674888) (lf 14832853149) (lf 14832853149)) (node (lf 3293449) (lf 8707908141265799938108) (lf 3293449) (lf 3293449))) (node (node (lf 7896026202252887867526) (lf 85764994203664) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1597507) (lf 860278797688422412) (lf 1597507) (lf 1597507)) (node (lf 16040911015) (lf 8560136003903971360780) (lf 16040911015) (lf 16040911015)) (lf 3350935)) (node (node (lf 1319063) (lf 837753097870065688) (lf 1319063) (lf 1319063)) (node (lf 120410416439435) (lf 1062954526560845862) (lf 120410416439435) (lf 120410416439435)) (node (lf 8255332435) (lf 828755793682972708) (lf 8255332435) (lf 8255332435)) (lf 3391869))) (node (node (node (lf 13355786375) (lf 4496818222) (lf 13355786375) (lf 13355786375)) (node (lf 11142328850567594819598) (lf 1008916274136809518) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 712729) (lf 120954064461916) (lf 712729) (lf 712729)) (node (lf 1007727) (lf 882803391284674610) (lf 1007727) (lf 1007727))) (node (node (lf 1224996691971784716) (lf 1117002669690388552) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 16711622809) (lf 1135030259721961536) (lf 16711622809) (lf 16711622809)) (node (lf 17248821469) (lf 7748515291257270468616) (lf 17248821469) (lf 17248821469)) (node (lf 3391773) (lf 8707908145663846449220) (lf 3391773) (lf 3391773))) (node (node (lf 1269787) (lf 900819985864507408) (lf 1269787) (lf 1269787)) (node (lf 98531217785703672605851654) (lf 105013292859412) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16712016101) (lf 1044912087149379596) (lf 16712016101) (lf 16712016101)) (lf 3342663)) (node (node (lf 2214797329) (lf 9150485864056349065240) (lf 2214797329) (lf 2214797329)) (node (lf 1941645) (lf 882810542271004722) (lf 1941645) (lf 1941645)) (node (lf 7986896951) (lf 990895278289027108) (lf 7986896951) (lf 7986896951)) (lf 138549404860483)))) (node (node (node (node (lf 155659) (lf 138549404860432) (lf 155659) (lf 155659)) (node (lf 1315106069256880132) (lf 9150404801462079504412) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 63227757748243) (lf 891820491177246788) (lf 63227757748243) (lf 63227757748243)) (node (lf 140754200477928) (lf 129750157590564) (lf 140754200477928) (lf 140754200477928))) (node (node (lf 13490135177) (lf 927841589735833654) (lf 13490135177) (lf 13490135177)) (node (lf 12685090965) (lf 927841584031465526) (lf 12685090965) (lf 12685090965)) (node (lf 51133398212635) (lf 6124985639985762959368) (lf 51133398212635) (lf 51133398212635)) (node (lf 8658067577) (lf 8117459206319666413624) (lf 8658067577) (lf 8658067577))) (node (node (lf 15944596496389) (lf 1008926176385433690) (lf 15944596496389) (lf 15944596496389)) (node (lf 68723839311931) (lf 9150566962934502342742) (lf 68723839311931) (lf 68723839311931)) (node (lf 1990851) (lf 1062924286635638792) (lf 1990851) (lf 1990851)) (node (lf 3326247) (lf 8707908158857985982556) (lf 3326247) (lf 3326247))) (node (node (lf 33537051025421) (lf 1135043453861691408) (lf 33537051025421) (lf 33537051025421)) (node (lf 57729259986953) (lf 105015977410596) (lf 57729259986953) (lf 57729259986953)) (node (lf 68727060930661) (lf 7231952420594004721684) (lf 68727060930661) (lf 68727060930661)) (lf 3539297))) (node (node (node (lf 872488965) (lf 963877532842246168) (lf 872488965) (lf 872488965)) (node (lf 15637733513) (lf 8265123215508996046876) (lf 15637733513) (lf 15637733513)) (node (lf 5570600981) (lf 122608700784708) (lf 5570600981) (lf 5570600981)) (node (lf 16980599003) (lf 882796794214907942) (lf 16980599003) (lf 16980599003))) (node (node (lf 7453250302387237781643) (lf 109955995140131) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 93696104730989123407855654) (lf 900822184887844922) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 53332555816989) (lf 74774575611912) (lf 53332555816989) (lf 53332555816989)) (node (lf 3195139) (lf 8117450201319434911804) (lf 3195139) (lf 3195139))) (node (node (lf 3691175955) (lf 83565970915344) (lf 3691175955) (lf 3691175955)) (node (lf 1564735) (lf 882810539452432392) (lf 1564735) (lf 1564735)) (node (lf 15906676933) (lf 7231871351402665394188) (lf 15906676933) (lf 15906676933)) (lf 3424567)) (node (node (lf 8117288054694580748428) (lf 83570400280600) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1663051) (lf 14966226980) (lf 1663051) (lf 1663051)) (node (lf 7449731119) (lf 882786898610257940) (lf 7449731119) (lf 7449731119)) (lf 3375473))) (node (node (node (lf 882786900221427845) (lf 900827138327379996) (lf 882786900221427845) (lf 882786900221427845)) (node (lf 1941675) (lf 102262098051118) (lf 1941675) (lf 1941675)) (node (lf 65426780905495) (lf 122609103437898) (lf 65426780905495) (lf 65426780905495)) (node (lf 68727329235005) (lf 891806192492920874) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 1140973575) (lf 136347495456832) (lf 1140973575) (lf 1140973575)) (node (lf 1405189058732695606) (lf 981894675969933376) (lf 1405189058732695606) (lf 1405189058732695606)) (node (lf 16980353181) (lf 8117396129536604045320) (lf 16980353181) (lf 16980353181)) (node (lf 3244301) (lf 8117459212916736180292) (lf 3244301) (lf 3244301))) (node (node (lf 1677893641) (lf 1008892084880637968) (lf 1677893641) (lf 1677893641)) (node (lf 680003) (lf 882810539720867852) (lf 680003) (lf 680003)) (node (lf 1908841) (lf 8560172032700990390284) (lf 1908841) (lf 1908841)) (lf 3473729)) (node (node (lf 1269911) (lf 9297996766251510611992) (lf 1269911) (lf 1269911)) (node (lf 1810635) (lf 860288695306485802) (lf 1810635) (lf 1810635)) (node (lf 16846315731) (lf 97864319909924) (lf 16846315731) (lf 16846315731)) (lf 3383707))) (node (node (node (lf 13355901063) (lf 113260637044782) (lf 13355901063) (lf 13355901063)) (node (lf 63225878437907) (lf 1008919572671741998) (lf 63225878437907) (lf 63225878437907)) (node (lf 8120885321) (lf 127551134302303) (lf 8120885321) (lf 8120885321)) (node (lf 2105595) (lf 990889782341763122) (lf 2105595) (lf 2105595))) (node (node (lf 3422724115) (lf 1135017068199903304) (lf 3422724115) (lf 3422724115)) (node (lf 67623924949035) (lf 927851481917931592) (lf 67623924949035) (lf 67623924949035)) (node (lf 942181) (lf 882780301540491272) (lf 942181) (lf 942181)) (node (lf 3359007) (lf 909835984165224518) (lf 3359007) (lf 3359007))) (node (node (lf 6107144219) (lf 1135009369000722448) (lf 6107144219) (lf 6107144219)) (node (lf 127008023060679) (lf 860285395295158292) (lf 127008023060679) (lf 127008023060679)) (node (lf 1925227) (lf 801722100888141844) (lf 1925227) (lf 1925227)) (lf 3342667)) (node (node (lf 6509830161) (lf 9150548914451132366872) (lf 6509830161) (lf 6509830161)) (node (lf 1062970471896088716) (lf 1004423675128807474) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 16712130791) (lf 891820483057057828) (lf 16712130791) (lf 16712130791)) (lf 89620666875920)))) (node (node (node (node (lf 1138821) (lf 878301993096364056) (lf 1138821) (lf 1138821)) (node (lf 30239724199943) (lf 9150422815860589019164) (lf 30239724199943) (lf 30239724199943)) (node (lf 981902380672499858) (lf 1004413780731969604) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 1153058410315186360) (lf 8707664934791293583398) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 2885787659) (lf 1116999922186387510) (lf 2885787659) (lf 2885787659)) (node (lf 12617924756) (lf 1116992771199598646) (lf 12617924756) (lf 12617924756)) (node (lf 138003542139091) (lf 7305577260705321746440) (lf 138003542139091) (lf 138003542139091)) (node (lf 8658034801) (lf 8117477220718175928376) (lf 8658034801) (lf 8658034801))) (node (node (lf 10268876947) (lf 123158389456992) (lf 10268876947) (lf 10268876947)) (node (lf 1423205656265465914) (lf 9298167939321234718810) (lf 1423205656265465914) (lf 1423205656265465914)) (node (lf 7315726437) (lf 6936642381429482881036) (lf 7315726437) (lf 7315726437)) (lf 3309867)) (node (node (lf 51129237020685) (lf 702645109048705048) (lf 51129237020685) (lf 51129237020685)) (node (lf 7047028745) (lf 108864469516324) (lf 7047028745) (lf 7047028745)) (node (lf 1639378441399517284) (lf 8707691946493453205524) (lf 1639378441399517284) (lf 1639378441399517284)) (lf 3309923))) (node (node (node (lf 1409392645) (lf 89620399128600) (lf 1409392645) (lf 1409392645)) (node (lf 127555698213000) (lf 1116978477548830748) (lf 127555698213000) (lf 127555698213000)) (node (lf 761877) (lf 1044943978019749958) (lf 761877) (lf 761877)) (node (lf 16846250203) (lf 1044926380800540710) (lf 16846250203) (lf 16846250203))) (node (node (lf 9887580933094851559428) (lf 113260637044800) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 135801968418983) (lf 102262098100282) (lf 135801968418983) (lf 135801968418983)) (node (lf 8389402717) (lf 6936741458422261956616) (lf 8389402717) (lf 8389402717)) (node (lf 3285391) (lf 7748524327043827548220) (lf 3285391) (lf 3285391))) (node (node (lf 10268893319) (lf 900803493189845008) (lf 10268893319) (lf 10268893319)) (node (lf 516143) (lf 990896930509520904) (lf 516143) (lf 516143)) (node (lf 7047274567) (lf 7231925394598193938444) (lf 7047274567) (lf 7047274567)) (lf 3277113)) (node (node (lf 8117414157133615890572) (lf 819738699360550936) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 12175256455500754599946) (lf 860290894061338662) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 70926084186217) (lf 945837293393559572) (lf 70926084186217) (lf 70926084186217)) (lf 3506545))) (node (node (node (lf 2617319431) (lf 1008895937198424092) (lf 2617319431) (lf 2617319431)) (node (lf 1941645) (lf 113254932676654) (lf 1941645) (lf 1941645)) (node (lf 1108007568553951430) (lf 1062964973599031378) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 1153060609606910172) (lf 1062942978333311018) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 5301723147) (lf 927851487487967304) (lf 5301723147) (lf 5301723147)) (node (lf 12416639129) (lf 1135017065582231616) (lf 12416639129) (lf 12416639129)) (node (lf 778327) (lf 7305757404690416893960) (lf 778327) (lf 778327)) (node (lf 3375377) (lf 8560199085085080240196) (lf 3375377) (lf 3375377))) (node (node (lf 88520954912905) (lf 4295344144) (lf 88520954912905) (lf 88520954912905)) (node (lf 1728707) (lf 945860934504169484) (lf 1728707) (lf 1728707)) (node (lf 66528037642313) (lf 8117459182130410602508) (lf 66528037642313) (lf 66528037642313)) (lf 3178821)) (node (node (lf 1237135) (lf 1008889885857677336) (lf 1237135) (lf 1237135)) (node (lf 13624713357) (lf 909832139498405930) (lf 13624713357) (lf 13624713357)) (node (lf 8389599349) (lf 909828284765110308) (lf 8389599349) (lf 8389599349)) (lf 3539327))) (node (node (node (lf 13745036271623) (lf 123151745310766) (lf 13745036271623) (lf 13745036271623)) (node (lf 11289920815357025861650) (lf 1008926169741606958) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 991329) (lf 129757338304620) (lf 991329) (lf 991329)) (node (lf 2105535) (lf 8117414170323392626744) (lf 2105535) (lf 2105535))) (node (node (lf 10134659219) (lf 1008919577168183374) (lf 10134659219) (lf 10134659219)) (node (lf 103916399648939) (lf 9150548940839411433544) (lf 103916399648939) (lf 103916399648939)) (node (lf 106994141370981130044981282) (lf 891787500795248648) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3490079) (lf 8707908146763358076998) (lf 3490079) (lf 3490079))) (node (node (lf 10537361555) (lf 138546787123216) (lf 10537361555) (lf 10537361555)) (node (lf 127008023044231) (lf 909832138022010900) (lf 127008023044231) (lf 127008023044231)) (node (lf 8255266859) (lf 891794094777729044) (lf 8255266859) (lf 8255266859)) (lf 3539279)) (node (node (lf 15100813465) (lf 1134990677303492632) (lf 15100813465) (lf 15100813465)) (node (lf 13893198023) (lf 882806686598291512) (lf 13893198023) (lf 13893198023)) (node (lf 16577880247) (lf 107759924707364) (lf 16577880247) (lf 16577880247)) (lf 10939269136)))) (node (node (node (node (lf 1138823) (lf 83567380529176) (lf 1138823) (lf 1138823)) (node (lf 10847144912192639614982) (lf 85769423683612) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 761939) (lf 1004423676336767044) (lf 761939) (lf 761939)) (node (lf 8389615707) (lf 8117396146029278461990) (lf 8389615707) (lf 8389615707))) (node (node (lf 9597722763) (lf 927843788759089210) (lf 9597722763) (lf 9597722763)) (node (lf 31339772796951) (lf 900819988549009462) (lf 31339772796951) (lf 31339772796951)) (node (lf 9224371956933029675210) (lf 666607519426314248) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 8657969217) (lf 945857084602859576) (lf 8657969217) (lf 8657969217))) (node (node (lf 10268876933) (lf 1135030264486920288) (lf 10268876933) (lf 10268876933)) (node (lf 12685107357) (lf 1135043453861691504) (lf 12685107357) (lf 12685107357)) (node (lf 7852630117) (lf 666609718449569804) (lf 7852630117) (lf 7852630117)) (lf 3440943)) (node (node (lf 85837127663781805736280084) (lf 9150287705672744402968) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 15638012103) (lf 120959097602084) (lf 15638012103) (lf 15638012103)) (node (lf 1941739) (lf 8117414150532183326740) (lf 1941739) (lf 1941739)) (lf 3309929))) (node (node (node (lf 4630683653) (lf 1116999920173121560) (lf 4630683653) (lf 4630683653)) (node (lf 10994736874783047434250) (lf 900819985864507438) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 7852499013) (lf 1004418179181199434) (lf 7852499013) (lf 7852499013)) (node (lf 2072701) (lf 6936804527508742930474) (lf 2072701) (lf 2072701))) (node (node (lf 1206980094371930116) (lf 119857706909760) (lf 1206980094371930116) (lf 1206980094371930116)) (node (lf 9076653869361651826838) (lf 9298059835337991585850) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 15101305051) (lf 6936777487219280986120) (lf 15101305051) (lf 15101305051)) (node (lf 3350935) (lf 8560235109484052758588) (lf 3350935) (lf 3350935))) (node (node (lf 14429642899) (lf 1008889885857349648) (lf 14429642899) (lf 14429642899)) (node (lf 11806492703664705601592) (lf 105012488208392) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 16040927463) (lf 8117396131735627300876) (lf 16040927463) (lf 16040927463)) (lf 3473723)) (node (node (lf 221199) (lf 8264961083723387158552) (lf 221199) (lf 221199)) (node (lf 14698537163) (lf 945860936248999974) (lf 14698537163) (lf 14698537163)) (node (lf 7986913395) (lf 1044916485195890708) (lf 7986913395) (lf 7986913395)) (lf 3449251))) (node (node (node (lf 4765048839) (lf 1134996726765027356) (lf 4765048839) (lf 4765048839)) (node (lf 61026049810447) (lf 136347495432238) (lf 61026049810447) (lf 61026049810447)) (node (lf 9076798001593970114710) (lf 1044956072647655516) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1139548160517701820) (lf 8560136024794692288562) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 13892706439) (lf 1008916280780783688) (lf 13892706439) (lf 13892706439)) (node (lf 136901614297241) (lf 1117010363385823296) (lf 136901614297241) (lf 136901614297241)) (node (lf 1827031) (lf 8707709954294892953608) (lf 1827031) (lf 1827031)) (node (lf 3522833) (lf 8707809066472044118084) (lf 3522833) (lf 3522833))) (node (node (lf 828750302635278484) (lf 7516569616) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 13490495621) (lf 1044940126306500620) (lf 13490495621) (lf 13490495621)) (node (lf 13282196226605860044872) (lf 945832895347048460) (lf 13282196226605860044872) (lf 13282196226605860044872)) (lf 3342661)) (node (node (lf 2214830105) (lf 7896107267041817853976) (lf 2214830105) (lf 2214830105)) (node (lf 1941701) (lf 1004423674591936554) (lf 1941701) (lf 1941701)) (node (lf 8121147507) (lf 1062950674377408548) (lf 8121147507) (lf 8121147507)) (lf 10939293760))) (node (node (node (lf 9740205138888510980100) (lf 7516741678) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 16308953267) (lf 136347495825454) (lf 16308953267) (lf 16308953267)) (node (lf 991257) (lf 6936606350433440595976) (lf 991257) (lf 991257)) (node (lf 2056383) (lf 7305793459875714990136) (lf 2056383) (lf 2056383))) (node (node (lf 12013723795) (lf 1135020366734786638) (lf 12013723795) (lf 12013723795)) (node (lf 138001260109995) (lf 9298140907827865796680) (lf 138001260109995) (lf 138001260109995)) (node (lf 1876163) (lf 8117513223126915891208) (lf 1876163) (lf 1876163)) (node (lf 3227941) (lf 990902976481296458) (lf 3227941) (lf 3227941))) (node (node (lf 12550627475) (lf 1135017065582231568) (lf 12550627475) (lf 12550627475)) (node (lf 8486466154191170060422) (lf 1044940126843371540) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15906726059) (lf 1062930883167944724) (lf 15906726059) (lf 15906726059)) (lf 3490139)) (node (node (lf 319523) (lf 900805692213280796) (lf 319523) (lf 319523)) (node (lf 8781650092016033906830) (lf 990893079265796152) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 9150697582724241866934) (lf 108859436351524) (lf 9150697582724241866934) (lf 9150697582724241866934)) (lf 113260637044752))))) (node (node (node (node (node (lf 155653) (lf 123158389325840) (lf 155653) (lf 155653)) (node (lf 1466531) (lf 1134992876326207516) (lf 1466531) (lf 1466531)) (node (lf 15034073288) (lf 990896933999181884) (lf 15034073288) (lf 15034073288)) (node (lf 66528306077753) (lf 120954064437284) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 13490004103) (lf 100066497396790) (lf 13490004103) (lf 13490004103)) (node (lf 12685090995) (lf 8043618185729653817398) (lf 12685090995) (lf 12685090995)) (node (lf 1794139) (lf 8707493781512778776584) (lf 1794139) (lf 1794139)) (node (lf 1958079) (lf 8707746009480191049784) (lf 1958079) (lf 1958079))) (node (node (lf 1220629) (lf 117660831318102) (lf 1220629) (lf 1220629)) (node (lf 9224227823600260169882) (lf 1135017065582559304) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1990891) (lf 990866692597579784) (lf 1990891) (lf 1990891)) (node (lf 3211559) (lf 990907374527807570) (lf 3211559) (lf 3211559))) (node (node (lf 8043618171440365453450) (lf 1117015860944044048) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 40136939708425) (lf 105014769303588) (lf 40136939708425) (lf 40136939708425)) (node (lf 9224444023324234301610) (lf 8707610881700160389140) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3473761))) (node (node (node (lf 1597587) (lf 900827138058944536) (lf 1597587) (lf 1597587)) (node (lf 1515687) (lf 9150485866255372320796) (lf 1515687) (lf 1515687)) (node (lf 7852499027) (lf 1062972120760156228) (lf 7852499027) (lf 7852499027)) (node (lf 8255135803) (lf 846767997195878438) (lf 8255135803) (lf 8255135803))) (node (node (lf 11476885643) (lf 102265521045562) (lf 11476885643) (lf 11476885643)) (node (lf 65424633258023) (lf 9150593966940080570422) (lf 65424633258023) (lf 65424633258023)) (node (lf 1810525) (lf 990866690986508296) (lf 1810525) (lf 1810525)) (node (lf 141304157634784) (lf 1062950674914705464) (lf 141304157634784) (lf 141304157634784))) (node (node (lf 1677910023) (lf 1135043456478969976) (lf 1677910023) (lf 1677910023)) (node (lf 2072765) (lf 105012487553032) (lf 2072765) (lf 2072765)) (node (lf 6778560549) (lf 1044912086343516172) (lf 6778560549) (lf 6778560549)) (lf 3195187)) (node (node (lf 121506840682645) (lf 900803493190025240) (lf 121506840682645) (lf 121506840682645)) (node (lf 128106595131529) (lf 129757338239012) (lf 128106595131529) (lf 128106595131529)) (node (lf 7584211023) (lf 7748515297854340235284) (lf 7584211023) (lf 7584211023)) (lf 3309933))) (node (node (node (lf 10000375941) (lf 89620667170844) (lf 10000375941) (lf 10000375941)) (node (lf 1053944578863022218) (lf 900822184887795758) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 5839151175) (lf 1062960575552520266) (lf 5839151175) (lf 5839151175)) (node (lf 70926889558077) (lf 882798993238163498) (lf 70926889558077) (lf 70926889558077))) (node (node (lf 10537246853) (lf 13087146048) (lf 10537246853) (lf 10537246853)) (node (lf 66524279136281) (lf 9298276008120105762874) (lf 66524279136281) (lf 66524279136281)) (node (lf 16980386013) (lf 7231952413996934955016) (lf 16980386013) (lf 16980386013)) (node (lf 3326217) (lf 1044938475428446268) (lf 3326217) (lf 3326217))) (node (node (lf 1253401) (lf 837755296490422288) (lf 1253401) (lf 1253401)) (node (lf 565315) (lf 860280996711710732) (lf 565315) (lf 565315)) (node (lf 16577781959) (lf 846753703544717324) (lf 16577781959) (lf 16577781959)) (lf 3375425)) (node (node (lf 1319055) (lf 7379535382582227583000) (lf 1319055) (lf 1319055)) (node (lf 129207314768011) (lf 105014501474342) (lf 129207314768011) (lf 129207314768011)) (node (lf 7718199347) (lf 846770192460890148) (lf 7718199347) (lf 7718199347)) (lf 3416479))) (node (node (node (lf 11208351879) (lf 13086752814) (lf 11208351879) (lf 11208351879)) (node (lf 1466419) (lf 1117002666804314158) (lf 1466419) (lf 1466419)) (node (lf 6510272585) (lf 122610311397468) (lf 6510272585) (lf 6510272585)) (node (lf 974959) (lf 891810590539431986) (lf 974959) (lf 974959))) (node (node (lf 1224996691971784712) (lf 1117002666804314179) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 1531963) (lf 136347495825472) (lf 1531963) (lf 1531963)) (node (lf 1153045214564941984) (lf 8117450172732132589576) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3473693) (lf 1044942873474957380) (lf 3473693) (lf 3473693))) (node (node (lf 1946378259) (lf 1116992771199516688) (lf 1946378259) (lf 1946378259)) (node (lf 98531217821732469624815622) (lf 860278798225293332) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15638241481) (lf 1062926485658894348) (lf 15638241481) (lf 15638241481)) (lf 3162443)) (node (node (lf 4362346521) (lf 9298059816646293913624) (lf 4362346521) (lf 4362346521)) (node (lf 15906611397) (lf 1004410480989077554) (lf 15906611397) (lf 15906611397)) (node (lf 7986798647) (lf 1044938474622779428) (lf 7986798647) (lf 7986798647)) (lf 83565232717840)))) (node (node (node (node (lf 548883) (lf 878287699444989976) (lf 548883) (lf 548883)) (node (lf 1315106069256880132) (lf 7379535384781250838556) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 63228026183699) (lf 1004411581708681284) (lf 63228026183699) (lf 63228026183699)) (node (lf 1153058410315186360) (lf 6936741474914936373286) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 900803497552822404) (lf 963870386754863158) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 103366442500244) (lf 981884780365217846) (lf 103366442500244) (lf 103366442500244)) (node (lf 104576584825608357357961242) (lf 6272559592575707807752) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 8658067569) (lf 8560181064089500958776) (lf 8658067569) (lf 8658067569))) (node (node (lf 1946361877) (lf 119857707090010) (lf 1946361877) (lf 1946361877)) (node (lf 68723570860061) (lf 1008923971792142422) (lf 68723570860061) (lf 68723570860061)) (node (lf 1990819) (lf 666609713080860684) (lf 1990819) (lf 1990819)) (node (lf 3162411) (lf 1044956067614490716) (lf 3162411) (lf 3162411))) (node (node (lf 18143888187405) (lf 702645107840745496) (lf 18143888187405) (lf 18143888187405)) (node (lf 7047028805) (lf 107764957872164) (lf 7047028805) (lf 7047028805)) (node (lf 13429788193594314408036) (lf 7453313349478921994260) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3162467))) (node (node (node (lf 1409359877) (lf 981891931351760920) (lf 1409359877) (lf 1409359877)) (node (lf 1515657) (lf 9298140883638609985564) (lf 1515657) (lf 1515657)) (node (lf 7852417045) (lf 909835989198389318) (lf 7852417045) (lf 7852417045)) (node (lf 16980598971) (lf 891803993469665318) (lf 16980598971) (lf 16980598971))) (node (node (lf 1155085) (lf 109962102112320) (lf 1155085) (lf 1155085)) (node (lf 93696104730989123407855638) (lf 927843783054721082) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 8389369947) (lf 7231871349203642138632) (lf 8389369947) (lf 8389369947)) (node (lf 3219847) (lf 8560172059089269456956) (lf 3219847) (lf 3219847))) (node (node (lf 3691175943) (lf 819738698689216528) (lf 3691175943) (lf 3691175943)) (node (lf 532543) (lf 891817738707189768) (lf 532543) (lf 532543)) (node (lf 129757943210180) (lf 8117315066942334484492) (lf 129757943210180) (lf 129757943210180)) (lf 3473719)) (node (node (lf 8117414157133615939732) (lf 1116976278525034520) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 58829979639883) (lf 860280998456541222) (lf 58829979639883) (lf 58829979639883)) (node (lf 16040943823) (lf 8707754996888236507156) (lf 16040943823) (lf 16040943823)) (lf 3408241))) (node (node (node (lf 1105927) (lf 927831143905607708) (lf 1105927) (lf 1105927)) (node (lf 15906201741) (lf 1116994970222805038) (lf 15906201741) (lf 15906201741)) (node (lf 135804116164807) (lf 990907379560972370) (lf 135804116164807) (lf 135804116164807)) (node (lf 68726792364093) (lf 8560199070791429079082) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 3154255887) (lf 136352529055808) (lf 3154255887) (lf 3154255887)) (node (lf 1405189058262908952) (lf 1008916274136809536) (lf 1405189058262908952) (lf 1405189058262908952)) (node (lf 1135030266232520860) (lf 8707691939896383438856) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 3260685) (lf 8560181070686570725444) (lf 3260685) (lf 3260685))) (node (node (lf 3825410069) (lf 1116978477548142608) (lf 3825410069) (lf 3825410069)) (node (lf 1614019) (lf 882782499154460684) (lf 1614019) (lf 1614019)) (node (lf 66528037642343) (lf 8707745985290935238668) (lf 66528037642343) (lf 66528037642343)) (lf 3506497)) (node (node (lf 1269903) (lf 900803493190172696) (lf 1269903) (lf 1269903)) (node (lf 1941707) (lf 882810541734133802) (lf 1941707) (lf 1941707)) (node (lf 16846315699) (lf 846777889042399268) (lf 16846315699) (lf 16846315699)) (lf 3408255))) (node (node (node (lf 13356032135) (lf 119857706909742) (lf 13356032135) (lf 13356032135)) (node (lf 11289668611578869858322) (lf 1117005965339246638) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 5839069209) (lf 127558315049064) (lf 5839069209) (lf 5839069209)) (node (lf 2105591) (lf 1044932977870307378) (lf 2105591) (lf 2105591))) (node (node (lf 5570207763) (lf 1135017065582231619) (lf 5570207763) (lf 5570207763)) (node (lf 67623924883483) (lf 9298086864632337252424) (lf 67623924883483) (lf 67623924883483)) (node (lf 876647) (lf 8117459179931387346952) (lf 876647) (lf 876647)) (node (lf 3408159) (lf 8117513257211776352326) (lf 3408159) (lf 3408159))) (node (node (lf 3959644179) (lf 109955995140112) (lf 3959644179) (lf 3959644179)) (node (lf 118210990497927) (lf 882810540257738772) (lf 118210990497927) (lf 118210990497927)) (node (lf 7315742795) (lf 828743699055018004) (lf 7315742795) (lf 7315742795)) (lf 3359055)) (node (node (lf 6510092321) (lf 1008889886931681304) (lf 6510092321) (lf 6510092321)) (node (lf 1695823) (lf 1044940128856637490) (lf 1695823) (lf 1695823)) (node (lf 16712130775) (lf 945863679390810148) (lf 16712130775) (lf 16712130775)) (lf 4496670736)))) (node (node (node (node (lf 1204357) (lf 837759151089598488) (lf 1204357) (lf 1204357)) (node (lf 56628540203047) (lf 900805692213428252) (lf 56628540203047) (lf 56628540203047)) (node (lf 1089988771729391762) (lf 945863686705791044) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 140754200363192) (lf 801732000922091558) (lf 140754200363192) (lf 140754200363192))) (node (node (lf 5033271307) (lf 1135007172595253302) (lf 5033271307) (lf 5033271307)) (node (lf 12617973908) (lf 1135007169977516086) (lf 12617973908) (lf 12617973908)) (node (lf 121510733439131) (lf 7453151213295266594824) (lf 121510733439131) (lf 121510733439131)) (node (lf 8658034785) (lf 8707773031077955321912) (lf 8658034785) (lf 8658034785))) (node (node (lf 10537312403) (lf 1117015863829921888) (lf 10537312403) (lf 10537312403)) (node (lf 1423205656064114716) (lf 9298276025712291807322) (lf 1423205656064114716) (lf 1423205656064114716)) (node (lf 7852597349) (lf 7231790286609372577804) (lf 7852597349) (lf 7852597349)) (lf 3326251)) (node (node (lf 51131384569869) (lf 7379400274593406222360) (lf 51131384569869) (lf 51131384569869)) (node (lf 13490512069) (lf 111063492804644) (lf 13490512069) (lf 13490512069)) (node (lf 1639378441600868452) (lf 828743703081713684) (lf 1639378441600868452) (lf 1639378441600868452)) (lf 3342691))) (node (node (node (lf 2483134469) (lf 107212585173016) (lf 2483134469) (lf 2483134469)) (node (lf 1400875) (lf 1134992876326748188) (lf 1400875) (lf 1400875)) (node (lf 958533) (lf 1062958376529264710) (lf 958533) (lf 958533)) (node (lf 16846250171) (lf 1062940779310055462) (lf 16846250171) (lf 16846250171))) (node (node (lf 1206973497100812292) (lf 113262784528448) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 7010591510958326464662) (lf 1116994970222854202) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 6510321693) (lf 7305676339897124077576) (lf 6510321693) (lf 6510321693)) (node (lf 3293443) (lf 8560181066288524214332) (lf 3293443) (lf 3293443))) (node (node (lf 12282175639) (lf 927825091356721168) (lf 12282175639) (lf 12282175639)) (node (lf 1564859) (lf 1004423672310235144) (lf 1564859) (lf 1564859)) (node (lf 7047274535) (lf 801717707270930444) (lf 7047274535) (lf 7047274535)) (lf 3326265)) (node (node (lf 270363) (lf 7379517368183718068248) (lf 270363) (lf 270363)) (node (lf 12175328513094792527882) (lf 882810541465698342) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 1657395039200723052) (lf 8560280123490093989908) (lf 1657395039200723052) (lf 1657395039200723052)) (lf 3539313))) (node (node (node (lf 4764803079) (lf 1008913529384468508) (lf 4764803079) (lf 4764803079)) (node (lf 129754989936780) (lf 117653516058670) (lf 129754989936780) (lf 129754989936780)) (node (lf 999917328870719638) (lf 1062972121699680338) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 1153060609606910140) (lf 6936804531906789441586) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 3154239495) (lf 963880284506996808) (lf 3154239495) (lf 3154239495)) (node (lf 16711622839) (lf 1117005965339246656) (lf 16711622839) (lf 16711622839)) (node (lf 778319) (lf 7453331357280361742344) (lf 778319) (lf 778319)) (node (lf 3408145) (lf 909834884653596740) (lf 3408145) (lf 3408145))) (node (node (lf 101715094446217) (lf 109955994992656) (lf 101715094446217) (lf 101715094446217)) (node (lf 1613893) (lf 990896930777956364) (lf 1613893) (lf 1613893)) (node (lf 13282196226605860044900) (lf 8560181039900245147660) (lf 13282196226605860044900) (lf 13282196226605860044900)) (lf 3195205)) (node (node (lf 1564823) (lf 83570400428056) (lf 1564823) (lf 1564823)) (node (lf 15906611403) (lf 1004418177033715754) (lf 15906611403) (lf 15906611403)) (node (lf 8389566565) (lf 945857082320945188) (lf 8389566565) (lf 8389566565)) (lf 10939293712))) (node (node (node (lf 40133315338247) (lf 123158389325870) (lf 40133315338247) (lf 40133315338247)) (node (lf 92487031319406406267060242) (lf 123152819290158) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 794649) (lf 5460866824533992112136) (lf 794649) (lf 794649)) (node (lf 2056439) (lf 8560136028093227171896) (lf 2056439) (lf 2056439))) (node (node (lf 10403094675) (lf 1008919579315667022) (lf 10403094675) (lf 10403094675)) (node (lf 103916399648923) (lf 9298122893429356281928) (lf 103916399648923) (lf 103916399648923)) (node (lf 1892581) (lf 8560199052099731406856) (lf 1892581) (lf 1892581)) (node (lf 3522847) (lf 1044943972986585158) (lf 3522847) (lf 3522847))) (node (node (lf 10537361547) (lf 1008916274136809488) (lf 10537361547) (lf 10537361547)) (node (lf 8486466157489772093634) (lf 945860935041040404) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 7181262891) (lf 945837291111481364) (lf 7181262891) (lf 7181262891)) (lf 3359067)) (node (node (lf 123156108116120) (lf 9298275989428408090648) (lf 123156108116120) (lf 123156108116120)) (node (lf 16040714439) (lf 882810542673657912) (lf 16040714439) (lf 16040714439)) (node (lf 16577781975) (lf 990900775847247908) (lf 16577781975) (lf 16577781975)) (lf 13086752784)))) (node (node (node (node (lf 1204359) (lf 107212584779800) (lf 1204359) (lf 1204359)) (node (lf 12282290311) (lf 1116978477548437532) (lf 12282290311) (lf 12282290311)) (node (lf 680005) (lf 1044942878508122180) (lf 680005) (lf 680005)) (node (lf 8389615675) (lf 7231970444888118886438) (lf 8389615675) (lf 8389615675))) (node (node (lf 10403029131) (lf 963877535123947578) (lf 10403029131) (lf 10403029131)) (node (lf 65424767508531) (lf 9150485880549023481910) (lf 65424767508531) (lf 65424767508531)) (node (lf 8191345281055680184474) (lf 828737101985251336) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 8657838145) (lf 8560280143281303289912) (lf 8657838145) (lf 8657838145))) (node (node (lf 10537312389) (lf 136350381572208) (lf 10537312389) (lf 10537312389)) (node (lf 16980091067) (lf 107764958093380) (lf 16980091067) (lf 16980091067)) (node (lf 7315693637) (lf 828739301008506892) (lf 7315693637) (lf 7315693637)) (lf 3457327)) (node (node (lf 85837127663781805736280076) (lf 9297861658262689251352) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 13490512009) (lf 120952655151140) (lf 13490512009) (lf 13490512009)) (node (lf 16980484325) (lf 8560136008302017871892) (lf 16980484325) (lf 16980484325)) (lf 3342697))) (node (node (node (lf 4630814725) (lf 1134996726496591896) (lf 4630814725) (lf 4630814725)) (node (lf 10994736881380117200906) (lf 1008906378532012078) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 6241689621) (lf 990902981514461258) (lf 6241689621) (lf 6241689621)) (node (lf 68727732084845) (lf 7231952432688632627242) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 10537246859) (lf 119859854393408) (lf 10537246859) (lf 10537246859)) (node (lf 9076653868811560468630) (lf 9150566947541339553850) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 139103322218715) (lf 7231925392399170682888) (lf 139103322218715) (lf 139103322218715)) (node (lf 3178761) (lf 945859283626115132) (lf 3178761) (lf 3178761))) (node (node (lf 12282159239) (lf 83570400100368) (lf 12282159239) (lf 12282159239)) (node (lf 96718788228421268288241696) (lf 74774576095240) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 16577798375) (lf 8560117989505461846028) (lf 16577798375) (lf 16577798375)) (lf 3506491)) (node (node (lf 778267) (lf 819738702581776408) (lf 778267) (lf 778267)) (node (lf 15772278987) (lf 990896932522786854) (lf 15772278987) (lf 15772278987)) (node (lf 7852679251) (lf 1062930883705405460) (lf 7852679251) (lf 7852679251)) (lf 3187075))) (node (node (node (lf 9597689991) (lf 102265520603182) (lf 9597689991) (lf 9597689991)) (node (lf 11142112669538808283150) (lf 138546787123246) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 794711) (lf 1062970471157170268) (lf 794711) (lf 794711)) (node (lf 1153060608667254972) (lf 8707709977384637136946) (lf 1153060608667254972) (lf 1153060608667254972))) (node (node (lf 113259295359110) (lf 109958679560227) (lf 113259295359110) (lf 113259295359110)) (node (lf 1515673) (lf 1117012562409111616) (lf 1515673) (lf 1515673)) (node (lf 1827023) (lf 846751504521461768) (lf 1827023) (lf 1827023)) (node (lf 3277077) (lf 945863681672626244) (lf 3277077) (lf 3277077))) (node (node (lf 828746454143238280) (lf 136347495284752) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1026930679425286276) (lf 1062954524816015372) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 13282196226605860028488) (lf 8560280119092047478796) (lf 13282196226605860028488) (lf 13282196226605860028488)) (lf 3162439)) (node (node (lf 2214830097) (lf 8043681219631762702360) (lf 2214830097) (lf 2214830097)) (node (lf 1613965) (lf 1044940128319766570) (lf 1613965) (lf 1613965)) (node (lf 8121147479) (lf 101162854842404) (lf 8121147479) (lf 8121147479)) (lf 113260637044803))) (node (node (node (lf 9740205143286557491204) (lf 136347495456814) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 12550824083) (lf 138546787516462) (lf 12550824083) (lf 12550824083)) (node (lf 8120967241) (lf 7231754255613330292744) (lf 8120967241) (lf 8120967241)) (node (lf 2023663) (lf 7453367412465659838520) (lf 2023663) (lf 2023663))) (node (node (lf 14161207443) (lf 981902379597906006) (lf 14161207443) (lf 14161207443)) (node (lf 7010609527555859234970) (lf 1008916275210747976) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1876131) (lf 8560235080896750436360) (lf 1876131) (lf 1876131)) (node (lf 3260709) (lf 8707908148962381332554) (lf 3260709) (lf 3260709))) (node (node (lf 14698111123) (lf 1008919572671741968) (lf 14698111123) (lf 14698111123)) (node (lf 8486466157489704943750) (lf 1044957719029415956) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16040943819) (lf 81371645378580) (lf 16040943819) (lf 16040943819)) (lf 3539291)) (node (node (lf 352291) (lf 927827290380156956) (lf 352291) (lf 352291)) (node (lf 1695945) (lf 990896933730746424) (lf 1695945) (lf 1695945)) (node (lf 2039929) (lf 990902974870536228) (lf 2039929) (lf 2039929)) (lf 117658683621392))))) (node (node (node (node (node (lf 90119) (lf 10939662352) (lf 90119) (lf 90119)) (node (lf 160531180961796) (lf 819740898383806492) (lf 160531180961796) (lf 160531180961796)) (node (lf 1728595) (lf 1044940129527726140) (lf 1728595) (lf 1728595)) (node (lf 8121131065) (lf 1062977062656868388) (lf 8121131065) (lf 8121131065))) (node (node (lf 10268778629) (lf 107214598045750) (lf 10268778629) (lf 10268778629)) (node (lf 12416606357) (lf 9150422830154240180278) (lf 12416606357) (lf 12416606357)) (node (lf 51133398278219) (lf 630578722407284744) (lf 51133398278219) (lf 51133398278219)) (node (lf 9445859000902036996286) (lf 882806689819557944) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 15944596496403) (lf 1117010368419266646) (lf 15944596496403) (lf 15944596496403)) (node (lf 1548349) (lf 9298276015816687157320) (lf 1548349) (lf 1548349)) (node (lf 1925315) (lf 8707908112678497615880) (lf 1925315) (lf 1925315)) (node (lf 3227943) (lf 1044950570056351826) (lf 3227943) (lf 3227943))) (node (node (lf 1286173) (lf 1135030259721961488) (lf 1286173) (lf 1286173)) (node (lf 7047028807) (lf 105015306240036) (lf 7047028807) (lf 7047028807)) (node (lf 1941613) (lf 747678909788897300) (lf 1941613) (lf 1941613)) (lf 3490145))) (node (node (node (lf 7158066364012550996100) (lf 927848735823216664) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1368201) (lf 9298059818845317169180) (lf 1368201) (lf 1368201)) (node (lf 6241804309) (lf 107764958265412) (lf 6241804309) (lf 6241804309)) (node (lf 16980599027) (lf 7305793449980110340134) (lf 16980599027) (lf 16980599027))) (node (node (lf 13624369291) (lf 1116994973108994106) (lf 13624369291) (lf 13624369291)) (node (lf 65424633258007) (lf 1116992771199991862) (lf 65424633258007) (lf 65424633258007)) (node (lf 6510321755) (lf 1044909887320260616) (lf 6510321755) (lf 6510321755)) (node (lf 3162371) (lf 7305793462074738245692) (lf 3162371) (lf 3162371))) (node (node (lf 3691192343) (lf 1135043458626453624) (lf 3691192343) (lf 3691192343)) (node (lf 16980091037) (lf 860280996443275272) (lf 16980091037) (lf 16980091037)) (node (lf 15906709733) (lf 1062926485121433612) (lf 15906709733) (lf 15906709733)) (lf 3227955)) (node (node (lf 121506572181645) (lf 927825091356901400) (lf 121506572181645) (lf 121506572181645)) (node (lf 15638012041) (lf 12818743332) (lf 15638012041) (lf 15638012041)) (node (lf 7584210991) (lf 8117450179329202356244) (lf 7584210991) (lf 7584210991)) (lf 3342701))) (node (node (node (lf 13221601413) (lf 107212853215260) (lf 13221601413) (lf 13221601413)) (node (lf 1548459) (lf 927843783054671918) (lf 1548459) (lf 1548459)) (node (lf 7986667591) (lf 111063493148746) (lf 7986667591) (lf 7986667591)) (node (lf 68727329366109) (lf 7453376411968333201450) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 1155205) (lf 136347495432227) (lf 1155205) (lf 1155205)) (node (lf 66524816023577) (lf 927851479636181056) (lf 66524816023577) (lf 66524816023577)) (node (lf 15101304989) (lf 7305739390291907379208) (lf 15101304989) (lf 15101304989)) (node (lf 3178765) (lf 1062952873937961020) (lf 3178765) (lf 3178765))) (node (node (lf 13745439023113) (lf 85766202163216) (lf 13745439023113) (lf 13745439023113)) (node (lf 581699) (lf 860285394758287372) (lf 581699) (lf 581699)) (node (lf 16577781927) (lf 7305793435686459179020) (lf 16577781927) (lf 16577781927)) (lf 3408193)) (node (node (lf 1564833) (lf 837753101091291160) (lf 1564833) (lf 1564833)) (node (lf 8634058124478159274122) (lf 91267250511910) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16577880275) (lf 93466273333284) (lf 16577880275) (lf 16577880275)) (lf 3539325))) (node (node (node (lf 13355835527) (lf 109955994992675) (lf 13355835527) (lf 13355835527)) (node (lf 32439284424723) (lf 1135017065582231598) (lf 32439284424723) (lf 32439284424723)) (node (lf 8120967255) (lf 1062977068226936936) (lf 8120967255) (lf 8120967255)) (node (lf 909407) (lf 909824989048946738) (lf 909407) (lf 909407))) (node (node (lf 1224996691971768328) (lf 1117002671837872200) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 33539064487979) (lf 138546787516480) (lf 33539064487979) (lf 33539064487979)) (node (lf 843877) (lf 8560172030501967134728) (lf 843877) (lf 843877)) (node (lf 3490077) (lf 1062957271984472132) (lf 3490077) (lf 3490077))) (node (node (lf 1946378251) (lf 102258876825616) (lf 1946378251) (lf 1946378251)) (node (lf 98531217821735768159698950) (lf 860280997248581652) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16712016073) (lf 747678904554389524) (lf 16712016073) (lf 16712016073)) (lf 3195211)) (node (node (lf 6509830169) (lf 9150512885654113337368) (lf 6509830169) (lf 6509830169)) (node (lf 14832672909) (lf 945860937054306354) (lf 14832672909) (lf 14832672909)) (node (lf 7986667575) (lf 1062952873400696868) (lf 7986667575) (lf 7986667575)) (lf 89620398407696)))) (node (node (node (node (lf 77978150488493595035746308) (lf 89620398587928) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1315106069256880132) (lf 8264979100320919928860) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 133605361377491) (lf 909834889686761540) (lf 133605361377491) (lf 133605361377491)) (node (lf 140754200477880) (lf 7231889380094826070054) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 1138699) (lf 1008913531129298998) (lf 1138699) (lf 1138699)) (node (lf 12617973938) (lf 1008906378532094006) (lf 12617973938) (lf 12617973938)) (node (lf 104576584825608357357895706) (lf 6936642379230459625480) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 8658067553) (lf 8707755016679445807160) (lf 8658067553) (lf 8658067553))) (node (node (lf 10182728842672787832836) (lf 1117012567442522202) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 68723839311901) (lf 9150593984532266614870) (lf 68723839311901) (lf 68723839311901)) (node (lf 8929278100447367282850) (lf 6124985642184786214924) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3195179) (lf 1062970466124005468) (lf 3195179) (lf 3195179))) (node (node (lf 33537319477261) (lf 6715317487938654404632) (lf 33537319477261) (lf 33537319477261)) (node (lf 4899512329) (lf 107758515421220) (lf 4899512329) (lf 4899512329)) (node (lf 1639371844329750628) (lf 8117396136133673811988) (lf 1639371844329750628) (lf 1639371844329750628)) (lf 3195235))) (node (node (node (lf 2483101701) (lf 1008895936929988632) (lf 2483101701) (lf 2483101701)) (node (lf 1908921) (lf 9150593952646429409308) (lf 1908921) (lf 1908921)) (node (lf 761925) (lf 990900782491205702) (lf 761925) (lf 761925)) (node (lf 16846315739) (lf 8707854085975643488294) (lf 16846315739) (lf 16846315739))) (node (node (lf 15944059559947) (lf 109955995164736) (lf 15944059559947) (lf 15944059559947)) (node (lf 93696104730989123407757334) (lf 981886979388473402) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 6241869853) (lf 8560036922513145774088) (lf 6241869853) (lf 6241869853)) (node (lf 3227907) (lf 8707746011679214305340) (lf 3227907) (lf 3227907))) (node (node (lf 5838921751) (lf 837753097467133968) (lf 5838921751) (lf 5838921751)) (node (lf 516155) (lf 909832137216704520) (lf 516155) (lf 516155)) (node (lf 1892455) (lf 747674511742386188) (lf 1892455) (lf 1892455)) (lf 3506487)) (node (node (lf 8117414157133615939724) (lf 1134990677302951960) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 50033081278475) (lf 860285396503117862) (lf 50033081278475) (lf 50033081278475)) (node (lf 131407344877774) (lf 909808496374530068) (lf 131407344877774) (lf 131407344877774)) (lf 3457393))) (node (node (node (lf 1006706695) (lf 963877533110681628) (lf 1006706695) (lf 1006706695)) (node (lf 1548429) (lf 1135009369000722478) (lf 1548429) (lf 1548429)) (node (lf 118211661586583) (lf 1004423677276291154) (lf 118211661586583) (lf 118211661586583)) (node (lf 114852675792889672658288700) (lf 8707773023381373927466) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 5301739535) (lf 138549404860480) (lf 5301739535) (lf 5301739535)) (node (lf 1405189058732695576) (lf 109958679560256) (lf 1405189058732695576) (lf 1405189058732695576)) (node (lf 794719) (lf 828737106011947016) (lf 794719) (lf 794719)) (node (lf 3293453) (lf 8707755023276515573828) (lf 3293453) (lf 3293453))) (node (node (lf 3825410057) (lf 1134992876326060048) (lf 3825410057) (lf 3825410057)) (node (lf 1630403) (lf 891817738975625228) (lf 1630403) (lf 1630403)) (node (lf 62129454243913) (lf 882782500563746828) (lf 62129454243913) (lf 62129454243913)) (lf 3522881)) (node (node (lf 1564827) (lf 927825091357048856) (lf 1564827) (lf 1564827)) (node (lf 1663117) (lf 882798991828877354) (lf 1663117) (lf 1663117)) (node (lf 16309182643) (lf 882806686598234148) (lf 16309182643) (lf 16309182643)) (lf 3473791))) (node (node (node (lf 7305658333200028598407) (lf 123151745138723) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 11289920815357227327522) (lf 117655261069358) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 8120885273) (lf 129755190820972) (lf 8120885273) (lf 8120885273)) (node (lf 2105583) (lf 1062947376379822130) (lf 2105583) (lf 2105583))) (node (node (lf 3422740499) (lf 1135017070347386952) (lf 3422740499) (lf 3422740499)) (node (lf 94905178124558541550665754) (lf 8265105225299742343240) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 942183) (lf 8560181037701221892104) (lf 942183) (lf 942183)) (node (lf 3440927) (lf 8560280150977884684358) (lf 3440927) (lf 3440927))) (node (node (lf 3959644171) (lf 123151745286160) (lf 3959644171) (lf 3959644171)) (node (lf 127008023109831) (lf 1004410478975811604) (lf 127008023109831) (lf 127008023109831)) (node (lf 7315742763) (lf 846758097832935444) (lf 7315742763) (lf 7315742763)) (lf 3457359)) (node (node (lf 10805813401) (lf 9150593950447406153752) (lf 10805813401) (lf 10805813401)) (node (lf 12322920488879339945998) (lf 1062954527366152242) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 16712130743) (lf 1044942872669356068) (lf 16712130743) (lf 16712130743)) (lf 100066497314832)))) (node (node (node (node (lf 1335429) (lf 83567178965016) (lf 1335429) (lf 1335429)) (node (lf 10846928735012479320070) (lf 927827290380304412) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 1089990970752647314) (lf 1004418178778546244) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 2056315) (lf 6936804525309719674918) (lf 2056315) (lf 2056315))) (node (node (lf 2885902347) (lf 102265520652346) (lf 2885902347) (lf 2885902347)) (node (lf 1499191) (lf 8043681236124437119030) (lf 1499191) (lf 1499191)) (node (lf 138003407855819) (lf 8117233999950018412552) (lf 138003407855819) (lf 138003407855819)) (node (lf 8658034753) (lf 909828287583830072) (lf 8658034753) (lf 8658034753))) (node (node (lf 86321931657349) (lf 1117015865977405536) (lf 86321931657349) (lf 86321931657349)) (node (lf 1423205656265465884) (lf 1117015860944175200) (lf 1423205656265465884) (lf 1423205656265465884)) (node (lf 7047258181) (lf 7305577262904345001996) (lf 7047258181) (lf 7047258181)) (lf 3359023)) (node (node (lf 85835946946058649289785356) (lf 8264843990133075312664) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 128106595147973) (lf 115461539381284) (lf 128106595147973) (lf 128106595147973)) (node (lf 16980484331) (lf 7231970434992514236436) (lf 16980484331) (lf 16980484331)) (lf 3178857))) (node (node (node (lf 4630618117) (lf 1116982327987077144) (lf 4630618117) (lf 4630618117)) (node (lf 58827831894059) (lf 9298275991627431346204) (lf 58827831894059) (lf 58827831894059)) (node (lf 565269) (lf 1062972120894373958) (lf 565269) (lf 565269)) (node (lf 16846119099) (lf 6936777505910978658346) (lf 16846119099) (lf 16846119099))) (node (node (lf 1206980094371930122) (lf 117658683621440) (lf 1206980094371930122) (lf 1206980094371930122)) (node (lf 9076653869361651925158) (lf 900822187572265018) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 68725987057693) (lf 8117333079141820743688) (lf 68725987057693) (lf 68725987057693)) (node (lf 3318163) (lf 8560199080687033729084) (lf 3318163) (lf 3318163))) (node (node (lf 14429659287) (lf 963853888912556048) (lf 14429659287) (lf 14429659287)) (node (lf 1564855) (lf 1044940126038065160) (lf 1564855) (lf 1564855)) (node (lf 7986798631) (lf 7231952416195958210572) (lf 7986798631) (lf 7986798631)) (lf 3359035)) (node (node (lf 270351) (lf 7600878297068635340824) (lf 270351) (lf 270351)) (node (lf 12175328519691862294538) (lf 1004410480183771174) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 1657395039200723048) (lf 990873289667346452) (lf 1657395039200723048) (lf 1657395039200723048)) (lf 3277173))) (node (node (node (lf 2617368583) (lf 89620667564060) (lf 2617368583) (lf 2617368583)) (node (lf 25841409253391) (lf 123151745286190) (lf 25841409253391) (lf 25841409253391)) (node (lf 1108007568553951382) (lf 115461539659858) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 1153060609606779068) (lf 7231952437086679138354) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 5301985295) (lf 981894683016511560) (lf 5301985295) (lf 5301985295)) (node (lf 12416639129) (lf 1135020364117164096) (lf 12416639129) (lf 12416639129)) (node (lf 1843423) (lf 8117414143935113560072) (lf 1843423) (lf 1843423)) (node (lf 3457297) (lf 8117513256112264724548) (lf 3457297) (lf 3457297))) (node (node (lf 6789122479188201341064) (lf 113254932529168) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 11953940559313576148996) (lf 990868890211549196) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 13282160193960349040712) (lf 8707754992490189996044) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 3227973)) (node (node (lf 1826967) (lf 1116976278525181976) (lf 1826967) (lf 1826967)) (node (lf 14832722061) (lf 990896932791222314) (lf 14832722061) (lf 14832722061)) (node (lf 13724936103172250681444) (lf 990893079265738788) (lf 13724936103172250681444) (lf 13724936103172250681444)) (lf 89620667195420))) (node (node (node (lf 40133852274697) (lf 7516569635) (lf 40133852274697) (lf 40133852274697)) (node (lf 12550856883) (lf 1117015860944044078) (lf 12550856883) (lf 12550856883)) (node (lf 991305) (lf 630578717038575624) (lf 991305) (lf 991305)) (node (lf 2056431) (lf 8707709980683172020280) (lf 2056431) (lf 2056431))) (node (node (lf 12013707411) (lf 113260637323342) (lf 12013707411) (lf 12013707411)) (node (lf 138001394393259) (lf 981894677446475848) (lf 138001394393259) (lf 138001394393259)) (node (lf 1925349) (lf 8707773004689676255240) (lf 1925349) (lf 1925349)) (node (lf 3178789) (lf 1062958371496099910) (lf 3178789) (lf 3178789))) (node (node (lf 12550643867) (lf 109958679560208) (lf 12550643867) (lf 12550643867)) (node (lf 7896134315035445444742) (lf 990896931314827284) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 16040960235) (lf 990873288056274964) (lf 16040960235) (lf 16040960235)) (lf 3391835)) (node (node (lf 1335331) (lf 837755296490569756) (lf 1335331) (lf 1335331)) (node (lf 13893165199) (lf 909832140437930040) (lf 13893165199) (lf 13893165199)) (node (lf 16577781943) (lf 1044943972181000228) (lf 16577781943) (lf 16577781943)) (lf 109962102112272)))) (node (node (node (node (lf 1204363) (lf 900803493189935128) (lf 1204363) (lf 1204363)) (node (lf 15503646887) (lf 7600959364060951412764) (lf 15503646887) (lf 15503646887)) (node (lf 958547) (lf 1044957722250641476) (lf 958547) (lf 958547)) (node (lf 8255332443) (lf 7453331373773036159014) (lf 8255332443) (lf 8255332443))) (node (node (lf 13624254603) (lf 981886984287633466) (lf 13624254603) (lf 13624254603)) (node (lf 31339772698647) (lf 9298059833138968330294) (lf 31339772698647) (lf 31339772698647)) (node (lf 9224371956933029675162) (lf 846751500763168776) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 17249050873) (lf 8707854095871248138296) (lf 17249050873) (lf 17249050873))) (node (node (lf 702645114753925252) (lf 136347495825475) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 12685107357) (lf 120959097626716) (lf 12685107357) (lf 12685107357)) (node (lf 7315693605) (lf 846753699786424332) (lf 7315693605) (lf 7315693605)) (lf 3506479)) (node (node (lf 103914386186389) (lf 819738698689396760) (lf 103914386186389) (lf 103914386186389)) (node (lf 128106595147913) (lf 122610311200804) (lf 128106595147913) (lf 128106595147913)) (node (lf 16980484325) (lf 8707709960891962720276) (lf 16980484325) (lf 16980484325)) (lf 3178861))) (node (node (node (lf 9463472261) (lf 1135014318682636312) (lf 9463472261) (lf 9463472261)) (node (lf 12550758539) (lf 100063074762798) (lf 12550758539) (lf 12550758539)) (node (lf 7852498965) (lf 990902975072010314) (lf 7852498965) (lf 7852498965)) (node (lf 68727732019293) (lf 7231970447087142141994) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 10537246859) (lf 123156241842240) (lf 10537246859) (lf 10537246859)) (node (lf 1515577) (lf 9298167921729048674362) (lf 1515577) (lf 1515577)) (node (lf 123709890977949) (lf 8560090965708674318344) (lf 123709890977949) (lf 123709890977949)) (node (lf 3211529) (lf 8560280145480326545468) (lf 3211529) (lf 3211529))) (node (node (lf 14429642887) (lf 1116976278524854288) (lf 14429642887) (lf 14429642887)) (node (lf 11806492703664705601568) (lf 860268902083624972) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 15638257863) (lf 8707691942095406694412) (lf 15638257863) (lf 15638257863)) (lf 3522875)) (node (node (lf 86441664369572614215221262) (lf 9150404799263056248856) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 13893197963) (lf 1004423674323501094) (lf 13893197963) (lf 13893197963)) (node (lf 7852679219) (lf 828753594659684388) (lf 7852679219) (lf 7852679219)) (lf 3219847))) (node (node (node (lf 10134560903) (lf 4295344163) (lf 10134560903) (lf 10134560903)) (node (lf 11142328850567594852390) (lf 927851479636181038) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 712777) (lf 1062970465587028060) (lf 712777) (lf 712777)) (node (lf 1056879) (lf 7748515314347014651954) (lf 1056879) (lf 1056879))) (node (node (lf 9346855575561) (lf 109962102440008) (lf 9346855575561) (lf 9346855575561)) (node (lf 2039993) (lf 123152819290176) (lf 2039993) (lf 2039993)) (node (lf 1843297) (lf 7305793433487435923464) (lf 1843297) (lf 1843297)) (node (lf 3293461) (lf 8560280149878373056580) (lf 3293461) (lf 3293461))) (node (node (lf 828750302635278472) (lf 138546786975760) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 1630279) (lf 105012756643852) (lf 1630279) (lf 1630279)) (node (lf 16712016103) (lf 990868891620835340) (lf 16712016103) (lf 16712016103)) (lf 3211591)) (node (node (lf 4362346525) (lf 8265042148516679974936) (lf 4362346525) (lf 4362346525)) (node (lf 1941725) (lf 105014769909802) (lf 1941725) (lf 1941725)) (node (lf 8121147447) (lf 882808885621522468) (lf 8121147447) (lf 8121147447)) (lf 123156241842243))) (node (node (node (lf 9740205143287027277830) (lf 136352529055790) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 16308986035) (lf 1135043453861691438) (lf 16308986035) (lf 16308986035)) (node (lf 6510157849) (lf 7305541231908302716936) (lf 6510157849) (lf 6510157849)) (node (lf 2023647) (lf 7748515317645549535288) (lf 2023647) (lf 2023647))) (node (node (lf 12013756563) (lf 1008923975214694486) (lf 12013756563) (lf 12013756563)) (node (lf 9224227824150620029098) (lf 9150593976835685220424) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1925351) (lf 945830696323792904) (lf 1925351) (lf 1925351)) (node (lf 3309861) (lf 1044946172009840714) (lf 3309861) (lf 3309861))) (node (node (lf 12550627467) (lf 113257214492688) (lf 12550627467) (lf 12550627467)) (node (lf 1646665) (lf 1062954525352886292) (lf 1646665) (lf 1646665)) (node (lf 16040943787) (lf 6936723450620822208532) (lf 16040943787) (lf 16040943787)) (lf 3318163)) (node (node (lf 417827) (lf 1008892084880785436) (lf 417827) (lf 417827)) (node (lf 1843407) (lf 1044940129259290680) (lf 1843407) (lf 1843407)) (node (lf 8121147497) (lf 990907372917112868) (lf 8121147497) (lf 8121147497)) (lf 117660831105040))))))
set_option maxRecDepth 524288 in
private def p25356 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1e563e686688f271f4433447918f9219a2279c79109e51e3e3c784f28f1b1e3427946f58f2a13ca379c79309e506fe37981be8de31bc40df46ef8dea06fa375c6ef037d1ae637581be801f1ae400746b58d6a003a358c6b1001d1abe357800e8d571aac00746a78d4e003a107c1f90a36083a177c32f05dd0bc619782f0891b134424643f189aa0fc21d9c34907650ede1a483b687630d241d84f15886e3c527ebc3351fad0d761a6835c9f87135c7e14fa189b63e827e3c2031f8d3ee619a8fb89f7f0d4c7df4fe983d63e627bac69d1ee933ee2ba8cfa9f23173c7c84fe78a3e3d827b2c0631ec906ce19781b29ee70d1c7b943fb89ba0fea24dc4d909350f1e1a883c6856f0cdc15b42bb866e0aea15ec337057910461a98410860b0cd418242ff866a0bfa17ec33505f9088e100822288330d4c20c441386a6104a1bdc34f06f5116e26d845a88b3136c22c445789b6115a15ac33705690ae619b82b8850708141414245840609121bec34f06f90de61a7837886eb0d3c1ba4377869e0dda20bc353082d114e26d845288ab136c22a44e589ae1392251c4d90945127e26c849e893b136424e44a189b212827f1c34f1fd13d3e16d8fe68a8f0d4c2a34f4989b63d226c3c3371e9d1bb637681be8f773f8c6c384371c551cae3dd872a9fdb05dc0d44feb83e6057a030c06100da0ea27f4c06d0a920df27f3c3370bde04d415c4f1782fe3c5a7f2c41f087210d46d2441586a610527f1c439086a36027f0c1371f953f7e0ef83091fbb05a40cd4fdb83c21e2c0cd86e98ea21ba27ecc1710c4a10242464fd78c5a0bfa1aec04306b93f5623d847308c227a27e9c337026a0ad27e8cdab08423b727e7c66d0cea194a20ac5cf08293f360ba80bd03513f2e26d85f506d6116220ac10308293f261d483f306f93f1e1a885830a1d0c0619a83009f8b07040e581569f8707cc2724fc18ade024c279823b0f2a1c563a187149f7b3ef40f781cb03592c267908b0908122c3a7dfc0f9082d151e26c84db0821150e2a385430d0d09c60ff82709f7b07bc0ab4fbb86a603e420a4fb98c5a0c027dbc35308291e6e29980550ab201f43cd86c38efe1b0a7a2c5b70e2f3d1438b4fb5819a098a35dc5370b820a94279821b0d761e52181c33506053ece19a862d06053ec60bb81ae9f5f145c2ac4fad83fa024c11e4fab9e3a0ea27d4c48315dd11b6237846908da2bfa7d3c14f029634427d2c6750cd6184a7d1c68d0c9d3e8609b84569e7f0d242ba8f3f19f53e7e0e081cb02b133ee0fe809904791d663bf875899cb07040e5815e8dbf1dfc36f471199f634142148ce48e0f13fc28086388daf07ac34c84cf0b4e0ccc06682e50f021e143e587b10dd61c5c3e486d70f5e3e7413180e301ca16d42db82350a6a014c049802b0ade144c11e87130e221dfc3dc86b50f221c1c00784f3043604ac2f181bf0cd2058c30b83029f3b169c19980cd04c11eb63e187c50f593e6e348833c9f33133c34c84e09ecf146c7b34f978a3e15bc0fe80931ec208ec7a186f69f2b053c0a58d8a9f27026411d47238f7a1c8a0b0c1610a46147c77341619be2146c6f9415d82ba070c0b04f9182061062156c33105593e3e30a87549eeb0cb47ba4f8d80620d5a140c0271e520a0415c4f8b8e8a3e263e587169f0f133c27081991f0b1e0c371c7c50dc53e0e09b815e9f0318a4313850e8afb15f42d74f7f82d6123a7bec5a70b6d3dee194865a9ef3133c0f68f7509c23dde3a687878f121e1a7bac1ed068106ce312817105dd06c60d881c103653d8e2798f630b25083628c820c9ee714e402d83649ee3082c03d86bf8df218563df86be8c23185433686109edf082c7b6c5911ed71e8c37d4f698c8e164a7b3c6490b253d9627d84f5073a0de27b1c79f0f7a1e32104c1f904113d860fc8035041d3d7e2b6858e9ebb15bc2c74f5b8c9216427acc1ef02b53d5e1ab85931eab1d5c3d1c7b90f451ade3ac86b71ea71bfc1054f4f8bf2050415c4765813a3d3a3a9c7650f7a1d4a7a8c7650f7a1bda7a7c01b0026026c0468f4d82a605440ec4f4b8a46083a7a4c5f90282115a36ec6fd0cbb1ea436e459581721d943de86c68b231654274859081eb15b42c940f381ea03cc0ec465b8cb619ac32e4f3b9e4e057a385c13505a6055a35dc6bb0e151d863bf87608e1b3cec3864f478cd216dc3e48f458f961eaa3aec7bd0ec91aa6354875c9e871ef43864f418ebe1d9a3ccc56f1e811cd635d87348e531564356c6ad0f311ace35987288ebf1ab43af4725869a0d72382c7050f7e1c927a0c79f0b253cfe1da87690e253cce018802f005600a47998d211a4a0d341d0835c9e7b164c3b28f3b8f7a1e7a79cc68d0b6d3cde3df87048ed31adc3b44f359ae2373c1458dde9e6734842948d248e071ef438147278e4e3cc63dc87109e5f14d42ac4f2d8f0a3cae3d886d6827704ec09f80269e5304f409c80269e4f04cc09880269e4b0334072433f865a0cfa791c431083e37fa790c47508e611744f54f1f883610bc73f4f1d86f60ff41be4f1b8386072c0d74f19838a07340d7420b83f2082a78bc6730cd608fc1814b118ce619ac0bb83009617019403481d896132c2c239846116112c2e588845d16153c5620e842f1b613c4e7898f15005600bc6864f159e26322401a8c749e2700b4019803918ed) (q (ReplayFast.packedGroup 6 0x2e0a873c56f21ce2eb2877c20721db438405a47278006001411e872704e543ae132822f051d2a4657282c5152143a604980b8a1cf0cd42b5856d048a02a45dc50e585ce438e2b78faca1c31b2c37d50df8ce61a0430550dd871614cc02a8364a1b7022c0af50d98ce61a0430650d7870614cc7d750d58a7e0dea869c3a50a520d72868c5a70b69433e197861d0f21416634d902783d2409a2e6c5cd20b1433630e8650a19700e410350c983e604dc272866d08b1416e06b905aa18f00bc29190c580fa430e35f820a893f060c31b849ea1831a8c30750bf8d4642d2800d001068142f60b490bb8c3a0bba85cc3211f65196626286a10b460c8432c50b78d1e12a427050b583e21392092c1eb02491bd638086f49f533ca4013827905713a8e2d285b48dcb1ebc37249e9824e177c157446d88da3a8c3038f1088db180c3048ea488d711b44f789df08d627a2236c46d1f522c3a232c47308e2278a080c10108c942ce23f847d1335040623f8100a16316943c850af8282116a7cdc61b1f3511962328af30902276a232c46708d2278a080c47d08ca27aa07ec10101fa0762856c4b1076d42ae0bb8302a01f05d406c900ea1530bc4853c7390e8d41f683e83569fff07b47ff50a583d23e7434d8f890e8a0d02834c79120d13cb679680e2a0d741ac07150a380a6086a823c1e1208d422e845819aa1430104046509f82720ad284ec76f0f09426e064831f1f6142660a08458a12f04dc22c5095819e03345364f9b8d1e3e6a849c35306a21272848c3c103021282836c5a50da61b643b687b320d9423e09785e71f0d423603880e49fb33f640724fc981ca3f240cd508b8dce1cf238cc7390e31422602985351f19421e0b5848ca0a31ab43c743ef87e20fbc2999051076d42160b682eea10702d4368875aa10308f4029907f8d6a1c4a83ec55920f71ab43aa41b5836a123283cc63504820c0a83bc54506f5405e3159016a0eb04d40ad507382f212fc0d75071867e0674358c6e70e99049606780e28247049409182710d661ac2820c169208141be0b98175004d41061869040a0db0fc41c385b6a0d73cac37850698f5616d2833c5a30cb5419611a8254a0c719b433a8658a0c31b443d3505f848a095282ec5f10d0d416e2d583eea0b3172434350578b56098282ac55920a71ab437c50518ed21bca827c0370171413631584bd0cb1412e35386f704153dfe06685a71efd4076187901c8bcb0c342f25049819a038a823c4b70d1e1382822c62d0d42131432c502f861e40ba821c1dd096a3dda820c61d05e140fe348833f0ca2045e3db87468223045c0888026a07b01dc07246c98172156435686c8a07705e480b503983da3dda81bc1ed060e3dda81ac5a7204b1a6c81250339f121b4a818c0d707e140be0ef84b71eed3da631b84a28bcb18740b4832f096e1a3c0f084cf0f021e0c39b86e30f6e0bc4177819b033a19443278f69012615bc2df80eb0b1e1e7c7a187230f1a08ec13885e50b521e42816c13505713ff62d28ffca057033c1f8838b0b6d40a60669027867e40040715025a00a3fdc2da50238dd21f1a810c19d1f92038a80fc13505753e6e7cd84e0a03b1a4419f501b8b4a0fba80cc54906f5123e0b584b10c36123a80bc3bb0941405628f90139fce40467b585929f0b07847c2500f877e02aa806c7b30b6d402e0c1863709414026086819aa00f19f422c500583be400e34d833ea0031b643a64fff8d3a0cfa7c2cfe91f0a06727bbc69d067e3ddc2704ffd819e0fba7fdc7af0b6d3fe62d2836107e13fde3a787b49feb05ac30d840909193fce2708ff18f0e1eca7f7cf7901c93f663b686d29fa316ac13140e7833a039c7e4cf2b0dc93f0630d848c9f6b074c0af4f9b8ca21edc3c14f939fd23cb407247158e2a1bd27c6c6b50de53e1e0df87929eff038c2da8f798db61ed27b8c0cf01c91cfe39f878a9ed3193c28d86508daf0cd436b4f5786a23f227a5c1fd1f810a0619b82809e7f0d147ab4b099faa2c2235dc1fb0d751e6e1c5879a9e3b07847c347d3805e3dc23e8cfe51fa11f3e28d8f688f9b0cb47bc47cb89a23f623e2c0991e7d1f0e1998fb48f7f0cb47cd47bd868a3e323dcc5751f251ec62688f7e8f1300e47a5477f8a46082a106c1f9041909b60ff826c840f07e41034341865a0d02130c33304c108f60fe823c847707f411d43b986920ee23bdc1e91e49138626784e086cb0d1c1b242af86620aba10dc1fb043508660fd8218842f07ec10b42638666098a12ec33304b90ed61a483b485570cc4155425f8666097a11cc1fd047109d60ff827484e707fc139426f83fe09ba19ec32d06790cee196833a86730cb419c4751869e3c721abc34506ad0d8e1a3836286cf0d1c1b3448f89a2123a1f7c4d507dd1bbe3a886ee8e9f1d443a7473f8ea21cfa390c7510e411b6e3a886da837f1e240df46e78f121b9a3b8c7890ee11d0e3c4877a8db31e2436c400f8e86003a380c7430e011b463a186d08d8b1d0c36246b58efe1ad2367c77f0d9d1ebe3d887ae8edf1ec43b7471d8f621c723dbc7c50f851dde3e287768e731f1439c47918f961e4235cc7cb0d711dd63e587748edb1f2c3b647378f961cda3d4c7a90f6d1d063d487408e671ea439946cb8f721b2a398c7bf0e611e363de878c8d4f1ef435346698f9e19a23e4c7d30cd1) (ReplayFast.packedGroup 6 0xd8a8aac5352145454e299838b0ab145461c08356a29f19d43368654a15f17e48574f3d812a15b479e83b4a28f00d40178c7c8e4f08fc0bf82fc8d671acc27582090dee3d0c39191468d6709bc39386b30dfa081a8a6cf370df1452e2488fbea28f09bc13684f1001608f288ac483145d444e8899115228d452629185bf041609c439186f6a28f093c5a55115a226093c88a5143a03a1ae43a2507183be41c289fc701223f149401e820aa23343d43c95115967e11045af5113982a0a4a886c2990599442e0a5807ca20f43cc88c5105974e447c5c650fd8e06086262bc323052930ce28084f90ad130be29f8568985b149c2b44c15a1e630b460a841f184d30b68798c2c933f0b0c163899e985b10d420e8c569817093410882329803014c03e4bf9a1e630042148bf8978b005400e808c970715bc3e74b4f9ed6163a126cc0b07ba0932596d10f0f4d09366198c0b22162cb487e8519049a2f141e483d90416441437b86ff0df62d3c6168c2f0eba1b3c3d18b82a20b09341138c3322162cb487e85190416441459086fb0f461bfc36786f70eba302c1ec83c922162cb487e851916662cbc5c1c0f50ada2e0a882cb2d221643f428c820b0df21ab437f86c30dee1aa461ac533071601548824c339866442c59690fd0a3209345e28c350a66089c59c838b00aa4434883820a98670f6c605d10b165a43f428c824d178a444c038820b0dee1bfc37c86a90d861d643568c331816450c89f85332209444e8858b2d21fa1464105910b165a43f428c824d178a1bfc3ac9113222a093289cc6090ab1444e8898356a21709341138b2d005e00d401e8b2b07ba2c8287ec24d044e43f459b910b228e452460e8c330eb61c0489c8b2ca2930f748855147965a43f4896851f07d2319a885d0fd2216319c8a390fd07b644b28a3d0fd2216319c5968b37005e082c87e86ff0eb230cc1ed8c1c98672cb40178c32a21743f45ad8b2d166e00bc28f912b2216310c04a91470dee1bfc37d875d0d9e1d643d183b70172164c2588c5b07b23074619cc3306ad451e596851f227300bc105510ba1fa44ac5968b5b0a3e2cdc017910b17ba082c04986f70dfe1bec7a186cf0f4608ec05a858f0b26169c3468f450f8544ae2b7856d17ba442c6214b2d849a089c8958b2d164a00ac5a0512ba2562cb489c9146a2834504018802b16954506595803716412cb68a08b2d228f0f745c64b45968a442c5a851458a66155a8a0d14116822e8c5968b8d21fa2e841268bc5172645145c2856f07922e540e7867b07b212845cd809303fa144c2998337044e08945928b8900aa0e2c8a386bd0d8e1e5c3cf911d21d2156407a82c7058a12c45465147868e1aa43c686a706ca16e420580e9088610645cb5145a1fa2e842898b2d171a442c5ca809507b22e6c1238b8b032a1934830c0b920c203d28a1cb2b00aa302a8a0cb2d07b62e3289fcb2b0716302a86bc7130d9e43a2596d0fd1742145c1268bc5044e2cb41ab87550d5a08945c98b890c12435a619d0fd049a2f141c88385186544f63238bb4a18f053c863513b8c9a2ed289cc03d00622c9289bca89058a2b4289ac505048944ce07580ed22632e1c8798b96a25f024c04a8bcd2216303a596c38307222cb2896d12d0a32145c5c6512d983a14945d046eb8e561baa3cec3911f5d155635685548af715ec3ce512b844e0932894d0f31899449e19a8337224b03dc1415123a1a21c5c3e15121971a10d45d3511f88822d8a88dc03d2236082a88ec05500f9446e37c86ad21ad44662148b96a2270e0c1c89112a22f024c05a5115844e2caa889c2271659444635b8356a21f1c04105510d805e1bdc106510b866a44262c180a90489441e37f86f90d521b0c356910586ca01f42378558a20716fc828d0510ab144068298556a1ff15bc3c650fd8452093287dc575076943e616f8612a0ab146482a820ca1ef1454301879aa1eb135406b81be925b24b41618930a1cf148c63450ad8d6a1bfa5e2c337178715240368222977b2ef4304860718d12ef65ff860318012ee600d8222976b147c1058f6b01e92e0e04a90ad017109365e2824d08622ef25a1c58f0f4e15ee3808208849b12942bd824d17060f641ef83e107962ed45e18b431772149401e90e71fce025437b86ff0df61d7436787a3076e02e42c9816b03be0c3c875d01d17831ac40cd4bbb829e01f25d9c09517631bfc36780b8975f018c1bd4bad813215d41db4b65812a02e2126c24d0af710e45e2424da1d62f045e28603170643ac5e0851904121bf43d486ff0d9e2d945d882df178a2eec1438baf05162ecc19a8ab50bae0b9c1868649175a2f0c2bd824d048a2d0c04780350171432e37e87a90bad28e651c82c513452ec65c190eb178214645d882090dfa1ccc3398681178a18343028a5b059e08cc0388ae512e2169c06687c303c61c7c36c80e48cbb197437e90caa1d72f1421c90ea977716fc5dd8baea1e70cd419b90f18206173c1414bbb866a0cdc2dc85bd0506040c5dd50eb96ca43ac878824f168543c65b290eb21e62f0c8738b83178a148c1448baf060e3f9c87886fb0c8e1e8c2c790f5048e2eb287acfe70dfe1b3c37b8f43006a3e5c7d6809321d20ba42d380b503ba1f0c0cd86e70e3d43ce12890eba1d62ebc19a833701ee0a0c2e78bbb083e2f12878d0e72026))) (q (q (ReplayFast.packedGroup 6 0x40b28e8c13b08b1473e0bc81aaa39b174c32751cb83c2251a811c61b02d6193c811819aa2eb45d405c51c9803e007406e51c782820af27edcfdb09c12e6602a90dd173201ea8e2c2830521470e13b8292a38311ec23c8b02a333466457e8483162d2a9e16382c1154d461e0e582bc8d57049c8c346158c2a1aaa8dfc4a1093605f47db51bd8a6641528b8c02f22e146ee1b485aea37319343248ea0a36f18f43c851b5830605ec20b51b382820aea87ed0fd0ded46c601780351909444601e9110a35f0c3c3df51ad8eee1d1a8d5c3c907b212828d4c0351ea6445a8d3c0351ea6000a678d1a719e20e0467451a7871e0e2476751a59ea20eda179c2f30521468e33b866f0ca9155e03b8556a3431304329519ba33627c423a8b16a33f275c23a8ae0a33b060c1824f8f9f1e02028cdc47b08e627b28ccc47f09022c0a232c47508c9465e2ef81271f0d1d8638487611ee546468c88ca10702328a8c8c389071e37aa05dc013232102de0168ca0800702ec00180b6a32b00c48ca439f873e018c8ae519580f6464e7c787bca323006c046518f80c60de28b0d16106ad01e6017807897a3145c5e84b438a3e2d0a140c50b05013cfe28e8f3ea31317c48c4517f81262c8a8a8c03722a13e6e2548f9aa247169c891511b8a2e446a814c1e920513f5629d917e9e433f54790507b83d641ea8afc53522bd463628e80f4a1eb0ccc87a504983d241227bbc1eb1eed3fd62578ff496e314945b850c3827a430a8b1c13522c5451e01e9146a17b0c3485e46598c5a196280ec1df203941ce0f89072a02f130480b4f8383e63e0a81dc4c320751ee60fe87b88f1307e43c44c138a2e304a8c5c0930ade08ea8c4c50d0a1604ec013836d08b142662fc9098a30f177c156509d89c242741f8518580d60dda8c1c1cb038606aa8bfc5770a4e143a887c54106f1440603381d8a187087415d4ed188e211d44994ecb88e211d44f2482b9d9e3b443238eca80f3430c03c4829905220ac28750ff83be07a40f289289e433c844f78f2108c62c3a815c5a5019e1d343a586d90ee21ebc81580e4a0f703347968fe88f9b1a743e64fc9819e16941f8460b8d3e182a7d7c5a522ed31ce170815a98db07840cd4c5583c20672625c2c3058227ba61bcc37187710dc21c8c2a986f0f64219843918c93096017820c981b44041054ba589b613748b54b998d8a1d8a5c8c02f00a643125b8c03d06ad2da602387248eaf07f428990fe8b8b17141e687569647065405c47578b8a075c5d28b7117222df45b4851307a22dbc01b8b230eae0d5a5c8cb710b8a2de45c0843b07922dba5b8cb710b8a0f2c5cf8b9907922e425ccd16f08462e625f2c6e90f911d5e2b78093006e1d5a5ead07b1f5d2f461c6907c976f00ac3cd4ba5974a2dc62e281d7176e2f4428c8b71006a082c37f875906ae0f246124b7186fe45fc1c38c368fa7014c3e94b2396460e0c5b84bd18b8a2f4401a81d70a32135c26e83cb07922f545f286ff0eb210141bf835718362e0c6154bd5806a14645964bd18b8a2df45b48b7d07960f245ed8bd1084645bc5ea4be5806a30ea5dbc3cd0b892eae391826e8eaf135c26c8756961307747e445c5981a31b42e28bab17ca2edc04a856d03ae144c639863b0b261e943ac8b0918963152639cc0d18da17145d581d70a262edc5f280950ada2c2462584d709b213340c380b90da21d6c62ac3d923062e42584c4d709b21bfc37d86cf1611312e0eb8bab176e30ee289820a98270e443de4be5989645bc20f8c3a8eaf1d6c3ab86d116131e8c05c8593030e2c225dbc035006e0f645c84baba2de315420f8c728b8b303463685c507ca45bc5d545c5a2de171235bc519221d171601a81d70a32171435b91848b8b075c28c81f9230e0f946098c17176e2f941a485c50cfe1bdc3c6857504962f428c3c3e503ae46041258bab03f2146401a867f0dee1bfc3ac9185182630ac60b8bb717a20d242de85750f1946168c181d697572e445d584291731460e1c683568a8f151c1ab440d8d4e10343c64c6d98da3032591c4db09ba0dfc1c8837700c62c8a636cc6d07b22dba636c435170130366068b79183f10c45c04c0d983e45bc20d843118b12ede26d84dd0a6a14cc5db8fe3181931468b78c16983f31948b7841f189d2efe5df8fe3186119fe28c8f608b2b16541db45478eb61b4405c41d7983e31b48b7867f03ae136c0e484d90826151c00a84f90e4a0e8c0ac4b7d89b213742c1c0a90b060f1a584c63b099919fe338867f2306182c5be8b0922de3142584c4d709b613645844c6d98a2107c6365183887231b28c0c4db09b23e428bfc4db09b213741ba837709fe006c1e3517d85720aec13d821f0a1d415e06b9056983f307c8be916f18a210a46364ff19fe213828becb7d088231b28bdc6cb0d8145e634d85a503d245cc1a051778d323fa47f8cff10b6d45d636586aea2e73fec3a54117822e193a8b8d0c3010145be26d84d922db03e42094f9186a63e428b5c06306ed45a635084c92169459e31b818306054596187830d138540660369018a2c70b5c15d5161a0f6155a8afc38d0a2e44e22e1c5c30b8a0bba8aec53f06f13d4e3678f529edf191c7b75157808601242109156a2b718ac24d5159812a02d28abc41f1935086629a805304310ed604a856d07690d8e299838b00aa) (ReplayFast.packedGroup 6 0x4a22945c183251318dc18047c78f8e1d3c19f4f6989723f7a0bec17d004d1ac6358833c8c67060c7b4462f8c5e18cc287402380921c9200bc0170046047a8fbc01323ed0ece01b83b30ea60d5a1dcc4d509a202642ba83b8a50f007408f52858e023f9a808c56f20210ece26a84d1012a0eca941c0f9004d48561a6835924294a0635490dca4ff3d0c04b823d02da1a9a923c4cb248d49f62b683b6a4f71d8c3808c24a4a7035c9294bab8532081c35986f709e22eaa38ac1fd0e2949e63c886410b6949de036927696172c2c11152778a920de293ac5f508b1171e2e585c70d0d49ce2f886870b96116a7e8c0d71fa1277e18789dea4e317ac2f4850e9ef31a6c3bd8f791ef9167e2d387c28b3316642cf500183d2400216dc5ef05b64302937c2db203d400680080e4a4db08c430840818bda116203fc081000201fa855c31b215549ae2948724a4d3047406281b095670dd455985450d0d06ae7cf81aaa4cf16942d38a5ea4cb14ac392520ba4163a42931c6a309c93c1e211843b1e0d49860f49240a4b7131c064925aa4bf0e4c1c78ee4a4bb07a419f525b864604640d850e19fce4384874525983d21a6c815833ea4af169c1318717154949562d385b50e2e098a552c6931549494e2d5905b15ae098a928d00101c51b7601c820b0dba043a927c231045e055a926c5a52481492e0679058a48f0ca4833523585ae40b2909c3250cb542b682b905b15af1dc438f4ab183f2014c556d0ad040d285e50b8aad061a2b5a51ac30b1469283e5078ab0a2a314748a851d5847e491a8e9c525246945ce2c3917295c71a5457151b383c6484a553c693154d443e2f991d48d570b1435550318b5640c2877c5f323a53eae2fc91b2881b0d2c2064123824e048a579cabf1f552bbe5778aff08ba2bca1fac3f5221d36ce01a90ee95df11cc5774185892a06122d7c0a505f203fc0c2453b8a7616ba1b4c36921311f463e88fe5086e10746d952498a560d72923c17f242110ae923842b1af9491e21484411ae91c562ba87150f713fce34c8ff30b693fde7fb922aa48b09dc7eb52438a820fd42d75241a0063fde7fb921ca1f7026487d523f884210cc7824db1887210c420f8db099ff10ec2118cfe9bff37fc6bb842d1c091afe35f8206a47b1074700523b8a42382291cc295244e0a3a91bc5191e2148d628e85171c0d48ce28c851f0a4a3b8a215c42b1c0148c66f68d71085a37ca577c46115dd48be02980789fe31a647f849b7858626da1fcc3f90af948b620e843519fd3e3e3de80311f1d3b6e9168ee7083e3b6a916c41d086a3c22907c5cf241d43be04990eea40700e464851f58a3e082a8cfc525235145ce28e816093b727ac4ed50418d3645cc8024c6d96060b0c54d4a8b858a2a2a4c7c98f2081312e8cf847b24052b1607e8412931f0b1c4c74aa58aa616da4edc9db08f6118c57949bb98962a9416389ba93df47d456249df82d612ac636446588ca47e44ef847713dd48ae34d8340a4531494888520388e6274a8fad203058e47d2155c5df05552a160b581691509489e07b811ea44b47e423289d2a44719bc33e860ca44314d482a521f9fee400a8bec2d123d645f290ec69b0b69486e510848113292afe1a7834d0751283e55f830b061e283a55fcabf061228c2820ca0b0582266a39fd0470e7e4102552cc4b154948064e482c1150d2b16900883a94272b14185830f14252b1651b8309158947168e28294a43327d41608aa8a37715048dd4973928a25ca90bc1cb03a602ac79350098e7242f24b3c05b0435251e25c9008928b25144a3830d12cd48567e5850e95c71a5c571472d8e3a1cb2564cac902012516185830f1289484e0f281db128d484618c83028b3f167c287520f8206105a906c4bd0ca5482e66783851d0d47c609a91f0a413041414851c586324712903c323240b046414a496586460a3a4b0c105052924b64b2892d058e0b144b0496592e224fc160896486e30dc403751f988f647e24c7c9930586263a4d8c9c3058626c2901d1f50586204a571c68b15c5480646682c1112547fe18c82770e4d47ee11f80aa91c7120424188d8906f238c48a847f106d2ac650c8ab1061a2b8a56fc0f9023d28361858a0c954f1a5434b8ade937b26f416189d495232a9c54851f180d202728f4d0c31f51474626991f099b333641c6839319a13366756838f19b1276e4ed846113c527ae23c847708be27aa573c57f04892ace2a0837488d72b9c50d830d15650406080846a8503430c1404ac9a3b2474255ecac908c247ea342c16b02d22af2341c51d2329027634286770d0619bc8f4409b813a026c0ec51fd8022004c06e51fb88be2b42564cadb08ee2b228f4c54304453ef646888b51172211c44c868b0ba613542ee91e882e707bc08c82dd1f7a06b4043808302e605d40138205051947e623a847915fd47de00f811ea33b080c10288bb233a225a8fac81d058a221a8e9c2d323a5103e20785d0a3e7140428285aea3e3177486751ef82ee0c6c8f6c277060147ae1008205056d47a6867861d061a1f0432751e789a63fd430d87770f29479625c908ba17a0c340b4908aa3c714ec2b451e184fe0c028efc2df2181463e84b918f1f054776022811ea3b719bc33e90f8a3b30d4c1a78452a3af08141a985cf0a1d01ee027807aa3ab09ec15c51d384f6)) (q (ReplayFast.packedGroup 6 0x21942d392950fe91ba6225884710ca1bb492d86e9103a231434687390b0e1fd486887b308061b6481e88b08e73112c42384c701924a5a376c44b108e496c40e81e30fe9112e22581dd0fe9112e3e2844b119a1a2c3bb876f10ca0ccc93d86ed11823ba43ca8739217a09943e481690dd20d441a986ef0ef222e4094812f103a221c7de88bd0976126c33a92349f7b2194199844b119a49ec34587770ede1bb44608ee90f921f140b486e90dde424c3bc82e5030e18ec2588fbca1271bb41ff88c09dd313541ff88b48f8b1f140ed881d1dd247ec45c4ee988962334345876f10ca0ccc93d835306a2226431991e711791f163bb835306a2226431988bd02d6112c466868b24f62194199876f09a21f2437486ef0ef2479c45c477982424a3a3bbc35106a618748e346ed88961bb4466476f90ca169c46246ed88ce120445c91fb10391ba643280cd0fe9112e22588c108ba473c45c444b918a473c45c86e9117a112c3fa46e98976424c0e09262889712c430d816b09a2077443280cd0b4e1a34199834f06a20d4c7fa840923ce1de43bb86e90dda1c743b7830d08963e747e487c51dd112f625e915aa52f0d341a883eaa52b07ac7f94abf8ace2afa949c34f06a6134c26a882723c223c2947c34f06a61152941d283122e1a6449052838d261a54489515b86a20d4c8ad45e58bca411a3e0c4b909662152374c34d06a61df43ba86e90f82066c7d181051fc949ee1a783530bbe177444390af117149be89788bca47709dc14752339d763afc2118eaca3f70d3c1a991e1826e11528e9c1f324c53fe67fc88b8a39f17b48ec50cd861a43328e3c8990c3618cc45e41ad8396070c0d6518186a611c423c847708be20c448b8e5f120144be0bc9092a2230494819905685e70bcc14a50e583de473a639c13718e5125e343849718393fb618f8feca1b742a415d50d787ee47f2854c5450bf22eba838c17f23f52b0e0f084ab1fb50f1e05383c68af315142f68bae8aef15dc2bc8686946b16842cd850e94230c8c0d8446b88d628d4508830f158528d61848a34a0bb48cc8e98df10a2637ba6d0c4351b41404e73f841f1d0d3fde6d584311b4d3f666d484391dc93dee6ec86031bb93d1669281931af1397e09b8d5b8bda115a632c61f210d313e0f084ab09c10e9e2df83a6988317e48e34bd587222f5460944918922483a61bd0d721c530c629a91389777053c88e46a780a62eea205c05506961aa4353840b21b9309e2a482251b0e088a610c3f324ed30762e384169837397c20f8e6286c749ec1b14c0f83e604d416b90da980717bc9374bf5896a1f32375c1270dd61aaa5f5c5a71e8a3e725f1c30920092f6e1608ff68e1b164c3868cfa979b05a4186819c977f03240d74b23812a2c8a5d5cb7d21c9136e26d905c974b17341414b8d85ea0a0a5bcca9113e12db6020928296970cc409386ee9657072c1804b1d8d2205ac25890709387033c7ec8fc892d30c24802816921511ace31891e08c8b1ebc7be45c589963dea2c6c5ef0c2515ce28c82088ae335843028d648aaf157c2b1850e89d319d4180431384060952188d20f051d0b2e29285191d050b2628b923a84f3107421a8d5a84df13fc27b856884db09e415a4239a0de06a2077c08b02b902ce19b832b049a2c745c682391806091c127825106460c945e68b4b184244bc613826d001a2fd4145843916d900362b78fe70dee3d0c11e86fb0f461bf439986ff0d9e1c8c7cb825704b2147c01a856f05d20bac2df829904e2003400480ef0d7609bc05981df03b60b22059c0b303d2281a137c1bf0e9a1e4c1378a9520061632137c6910d160b2a11ccb8d066a08e45e69109049609246078c21169615b428f90130c92309a11cc23905ce09b211cc23904db30545f14239971a093411c826d17ea0a6410484e90d6509b611c8b8d04da00bc5bc426d840e2e3211ccb8d049a1bdc391826d04722fd2136c2991756001413642398dee09bc274823884df1c8c7a1823d0016171413942398dee1c8c7a1824d09da13c42b885730ade09cc137800b01e20a9411c8257184e30841298b4b0df21ab437e8741163a0cd4195822f05ba0b7c1168c1d1656155c5d2831106262ad44e1818f0c8a465a2abc9690aae271a5d2c69b20d12e7e8718b7d9e861bdc7f34b79845a2caa5acc3f3073d2cd628f8b4f1fcd17162df8c2689bb07940f4893a882715bc2c943a78a6a0a642ac87970e061c8c10d800904e1075e0fe80930d4d03a65cf81d718360f7407441d783ae444459a41d78a4a00f41d381d704161bfc3ac835706fe0e0c5d28c30874f135c26e83a7080903a65ac80e9166a104c60d8c3721a61712209cc65088210a48c08b7881d32d6401a81f909b613645df8c650a462fac6208b7d17b6024c10586f70792306c1a286a7085203a42098c4ea107420c3de4beb98ca148c5ac809506922efc01a81f909ae137410591110dee306c3538beb251e17125dfc4db09ba014c02a8bbea523111486e528f87421012888c52522220dfc26d84dd07220e140eb8181186146068b78c4e97d703b40758beb2302313a8a9c525071e4442829c519184a414c8a950fda1fa082a843c4af210d2a36066906a830314fc1ba417d830205f24e8c1ef02b126e64e882c7058626e24e8c9d1058a2a32946c24922cd4a260c18633082a) (ReplayFast.packedGroup 6 0x107474d47f583de06a40e5815a8f6b11d445a477d89be142c27d85070a0622f423a88288e9f473c8fd88b1122d1bb617180ee881b1a4480042ad88c2245a0dac77d0ff206d48c088da836b1df43da874f0ff2209437684d3055a09941a6834f07520ff4038880511ea033c0da891b118210340ee88bd121611840b589171e9e039444786d3025e1ae20dac0cf0efa209440686ed09a60ab413284a50d1a1fd442a84c3117a242c23084090c36245c7a7888f0bce1e443c986d30e8606d407247f583ba033c0728f2b0e961fd2412c33310e91ed63be86ed08ba244a3a7c54b0efa1fe443a83df104a1eac3da8f890e9e0d0c402869b1f3a497411a830704a92096406834310271a6c2db480d8b4e21d23fcc45d0dd91df620186ed0ffe0ab4132845f09a6131426384bb11de203443f8ff508c205ac3be88e71e9e22241ff8331025e1fe446981dd019e1bba406c45f10951ffe201846308be2092376c7ff239e47ec3768813101a2162409c81308f611cc4184813922e11d441d46ed869e476433e835106a611540e983fb039619d42518813066217648fd91cf113222744139283105a245c487892712421bb4267861b0f261e1c627482d83b60d3c1a883fb0662120448588f51226246c268816b0b4a186c8cb80d710e9209e418883b105a209c949883f0d2a186c627883521621e0244ec403113922d6239883a913b473c44e847b08f2239a44ed1fb239e20ec23b88248fff18cc48087ff098e213a3ffc6331202100c46a8905098a0ffc48487ff11e21a340ee902b0feb40741a146338a1613ec283850308ea11cc2388829120e23540458abe855b0ab431987f5109e142c27d8507069a140c1a987d10232227441448a39d7a1074758489d88ea131c4804893823222723fac6330fea22e446288b51146224a462c45d1183132c42a48a3914622f622e8463106122d622e891a91470d0c185845d10aa228c0f788b49173131c22f8403109521662638858916b04647f6487f88be235a319c63308c218cc156887f08e6240243fc47708062352319c2ad0fea18cc43f8893116a0d0a449c34d06a6224c754841f1d6122d618784c5121121fe319887f06860c3c22f84c5080623ba13cc2791a92107c6a7489d869a0d4c3e8487f8fea21fc449c353113918ce15687f506a618cc449887f113b107421a8ebc9127117448b834306120c3c4518893123518ce252890712020d0c3198309061e227448488938c5a1a7c2d186548c670d0c34e88930c6623f40b58ac28c6707841a883530c6622740b48fda91270d341a98421086e3aa243fc34d069e0d4c75484451d4d1cbe5e0925c855b0d3c1a88353215e476422a91cf23f6176433a867d0242072c0e984a307f627bc40982ad0e5e224c41d890f11f222d442c81db02d643d443f48b5a39e47ec41d8475098e245a449c473112647ec458c47b1061224e449880da3f611ec263880c91270d4c8fd8025069a00640c3811f0fa1204e1a7835323f6473c857881308f6224a44cd1fb239e226441d8473098a20c244cd1cf08f611d42628916910f077c0b5819a90cb186c348864e908f02542ba823c903b429c85e47f58fea10d420e834d06a61f441448e688feb0d341a987d105120d341a98c1a8fb3074434347cb8bde0ada3a9c75307691f160bb82fc8f7b07e401a809520951bd60fc851f0ada1bd410547b187da10123bcc277056e0ad433a8b2a8eef088c11947398a3a1ef2376c5a710fd1ba68c9807c8dab19d4335860e89931a7c30744bd8a72259a206c4c122b50d0e20688d110ca0ccc3fa80cd118a0d0c05684bd22b622f426884c911821b5442381dd02d60ffc20180e320d622d445886d30ef21db47fc46d581920d0a264c40d11a212f48ad88bd068602b446288650fea41ec25580c9108d12f61a180ad118a1fd443284a5097a41ec4604343881a23441a188c1098a4a5c20685a311a112f620688d1097a22f426888c510ca1fd40668333094a132442381dd02d6038c83586d30daa1de47c487750dc622e47ce819d0f9604bc11a8307113249144434343918a1fd443286ed094a41ec20688d10686130445e43438fea23140f588650b4e12947f986e91fd210348bb85131e7a1e047c487c30a6a3e742b7877511a21f641a184cb1ec6211c30f87b08ddb231420688d122b64a5c45e8587094e1bb2374c7f503d6231434c88650b4e033420688d10fb20d0c2528ff31fd245dc84e87810f0a144c2998f890eda1dd47958f9d20360394049857500563d8c2c984cb09821e7c42388bd08163192225c0cd03d6038a206c44b108e207426188bd0f8a1ba4460868f0fea07ac27087851e561e0439b8f8910ca033439c840d0a361924267844b0eee0ccc1a188c50b4e162483d8f9d01ca1e443e1802b00a61aec0d98c36903b1ce440e87c58dd223042258847094a12a4937440d8e72161c37488c10d1e21943e286e911821a3c3bb87f503d613843c187b70c9e1e143d78f2b0f023e2443280cd0e72133c225884706661f641a68353118a169c2c5858920f63e742db927901ca1f0c049853524f600ac02984c317aa43a445e8edd081a1b1a40ec5870dd2230434788650f8b4a5c05687c50fe91ce639c88c48f8b03343b7c1eb1e5a138239cc6e911821ce425286ec8e731ba4460844b108e44bc45e84a90ddb)))) (q (q (q (ReplayFast.packedGroup 6 0x80c07887f3108a230c06681dd0d323e7438f8f890db21eac071884f21a103c6189820303da03c43f58857019a169c7ce871f1f121b643d580e3109e4872078c097062608141008203061205a47068e371ffe1d147c4873705e2198c31286230c42098406680d501a21f5440080f11c760a642d184c10fde418c15b416d840a080c04b8fd70626210c450889703c21fc406688a50b4e3e7438f88250f0e1b647ff8fe9032a038a078c2031b8a081471b82011c1a07dc117822d1c8232cc29a8519005e1bcc3c786b51e6e099c8514097862621d415f8097119e248c40585a70d3607a40b7409790ea06d404b81e903ca0b743f34097836a1a4443a82bf040a080c1a080970c2e198c30e82ff114a20943f8409790ea0b740da869110ea0afc1a087450626025c0b680f10b4e0afc0b7c825068103c641980f1112105b618982050402201c3f785a71882216443087fd0fe247444044097836a1a4443a82bf0682025c3a6831302da05bc3f3812721ea1fec16f880909061fdc2408401100505be1a08825062603341a0874d066620cc09381bf21ea133c47b89112002100403b88de82db0c4c19986670b4e201c41980cd024e06fa04bc7490e5606d443a822d057e0c4c10282030372058c17e80970cca169c45287e110660c2c0b6816f01e2224415782591b8a21ac65940f1840a08046208861120611bc48e4097840a080c0b182fd037a06ec3a28f89036a1a4443a822f045a0c4c199826304c21e4429b809710fe179c2ee85e104ea03c438282e91976428c8a688808e0b220c43088a681e3081464f8dc921461c14078427586160b4444140f185d203c413a4881805e081a43fc7fd104a240a04bc7451f1206ec1898261012e098c102820302c60bf443f87d50fe20c2c0b682e91b9221ac65d487f840a080462087451f1206ec189826306661a440de87910a6e080c0b182fd104a224445288330bbe0a941858dc91976396c017807720a920963a587af0e9a1b641898203243a213c82441b590ea0c4c10282031186169c43f81b502c60bf444b816902e2211445d80c904aa41cc2c38824836b21d443f88c30d1a0c4c2d387f3019a21e41998205040206d44428c4110c20b5c45b88c91032134c2ee81291f0d06d643a887f11861a3418985a70fe6033443c833305ba0b7c40c88c9024e177c8cb81b5099e22cc45f8401090622b243fc7f303c60b7440c48798c2e186c30e919c90eb081414748718e8a3e243a68333019a07a43e182a9037d21b6348925d203a1faa412c825117d1aee17786bb05e121ae0178ab090c3081410082d90f95217601b90e890b30814100820305fe0bf433a918690ab161c12a484f8b0e212e05682548d7708dc35d4081826e0202420c7af1e5608042d28f710b6e01c441fc54b046520ee17582a3054a3e1a41ac85306122282416c7f30fe20c243f5482589663fca407c4b3207120360f68ff28f7f07a4915465183d2493219ec30b24b90c4e189833d248e210219ec3130e12217443088790d3608140ef8309064a0a4c1478105057e0cf43a686e71fbe12948338313910221843288841061e077c43c82050f7e46bc3a6874b0dce1ebc4078293051e0414406887106262174182886d0962221a189c861061e077c34d8169032e02b418983ff0b0e3a8c435480f9102194442087bf06322174412882d05ba203a416c86103be46bc3a686e7061e05a44a3482590c2077c8d7874d0dce081414881051ed11efe32888411102081415f828f05220c6442e8169020a218418781df097243aa328c2050ca20afc4b24651910220b442e861d10c20c2c43c869b040a0c8c41282930232203c0f287bf0e8e1edc32884b3095a21c443680c920e520b61028203063e1f12414c5a301920c4a412c2030b0e032412a430583060c12406c4b703c20414101828b10c246bc3a686e7055a277c42e916710d91c261028203063a3f5a1c2c3850a4200c414c84bd0e121d641ab433ba152407a08bc691022e0cea402c0311e7d1ffe21a841f1dad106e218842f08363b723e0c4af097212d458947b583c2077c0ee896e860b0814101863706091df60ef81dd0fe51d3e26291d28e630fec20246158b4e1852319c7310df1185610882628a170cb40b591428a0f17bc15d4503863a48ea1a9c0310dd10d462a98ed2869f0c2419f41b589aa06d21a6c61500f90d0e16e9206855b0c347ee41b58b564462012c0c914210066012801923f6473c3da4025869e0d4c00c8455038606d48ec866d09ca1d3a00cc1b500320ab48e98503004a246c1a88912804b140c0da8019055a474c012885506860d341a9915b121610242578ed7086a3c121a8c1b500320ab48e98503101a00941a883530f821a34170850712161b5424d45078a0606d400c82ad23a62094012885506860d3c1a9840923ce111c77642ad868620b42018503055a0d0a281c45d068700944278019036a0d441a98633120207cc272834324c61a2433586a103be241c24d890911fa0c3c25c85d3247e408a27dcf151b4e108476b4025912600660da850b09f6141c281877d0ffe20a44808019217e201200cc7ff109e141c28184fb0a1620a40da8025069a00641a9811f021a20c678a8da7083636923ffc7ff117920b622f846111cd209e1878b1c836b0f840da480588f6241a3fcd013086a) (ReplayFast.packedGroup 6 0x211492c8403109108de06a87e10fd5035618983050b4e201c06a87fb0fe21ff4405868d02d20c4c06b84d500f20c1c10282010efa1fcc19f874d0e8a43d47c490cf0242098c2ec82a9057a1fba06ac079064a0c14403818704ce225c46788b3036e1354346861d03ba0c4c06685a7066608dc40c82dd1082035439d86f10cd20a9c85e423789aa0c4c06685a7066609a44428237024e232437882df108109a626a8313019a0ccc102820118820b4445b884102521bc2133c079060a0c1c18980cd0b4e07dc10090410d36498482c925d0a96144c05780b10e9a1d1436c8f890e6e1dec7ce826300e2014c2b7853504660b7c16882dd0fc61d7c3ee889b111642f413382691f191d7e18980cd0b4e1a6c03c830724ba1d147c482630e9a1b643bd80531f3a1dc482c80b1015e49840ee81f709aa49647fe8fc906921d7c0b4816520fe438a3afc313019a01e4183925d0e8a3e24131874d066606fc40488150ebe2042404c1270252156a3f1c1dd062603340fb88a911f61f8c7b18925112a20f40b484d50c4208da403c31900f1200603c8319112d1d7e43890ce88d3416c81890571fa20e245d6876b0ece1b143af911d08d23dca3ffc2050402310443088b708ce2322284c32900f113f625b903911850c163f088f70ffa248c42b83130b56135427e890d060a229430e81691186201c42b81dd062616ac26a8079060e0ccc10282010d2221b43a6874521ea1e4409085d910e20af444844fd900e215c0ee8313019a01e4183833309fa14240b5861b11861a44436850b0e8a04843c885d910e2179c44847fd864a01e23fbc0eb0de51f9e1c08d548fc30c8c03c47d9875642b23ebc33902b11f5603591008f1f060c31b831923d90c060c18637093e1054180476183de3f140d4459981b6009a169c2d320e90c7618e8599229d1c160f58f928de707e455646e181ca038c02a802b012a01f48bd80b88d6b078c03b86af9fde2a922aec3290361156e3b084bc89cf1574273855a805b00b48854019803228d22ccc0190b31199e00c8b6c8aaf00642ab462f803218ba0bec01902f908e600c82388ccb00648374663803249c2311c0191e75185e00c92168bcf00648be45dd803247a20b9c01902e5143e00c8fd489bb00647d44111803204421e9c0191f010cf600c8f2886730064793413b803204ea013c019004d0bc600c850e81ab081410080d511090bb6102820105a63f4a175c1cf0fb10b260f48340855f1a4419e429b88621ffa140c5a7102509d60368c26836b14340da426d81fe2e3212dc525059109660f684dc827304e413642378662465a0f0c1e11fb508562589022824707fc09141b58be60a020cec38b1731065e21c923e812f17a48ef407980f220a404b416f85be0a3a078c6a1209901e604b807901e2094c262865a81e3025c101819c80f303c403c8845040a080c04b8fd7117e230c18985a304aa02b441684b520f503c61018097033a081410180971fae01e441a8313015a05bc18480f1114905be03c82050406025c7eb831310ae20d405680f1905a094c83d84a5242503567e9881880f305bc0da8079110a1a7404b83130406168c12a80ad20521fba03cc1b5055e03c41028203012e3f5c03c8843042a225c18980d504ae1a741028203012e3f5c2d18255015a409c3f840d586263ffc109874d0376033406a80d10dce065a10ac2050406025c7eb83130b4e229203cc1b5055e133c07883130666081410080791c220ba410a85a704b6230c7ff874d037e049c14d8e1705ba20ca10ac205040201e470880f105d60ba41898237036a0abc2678333042a098c13a871f0e3a06fc1538668842b025c2d18201062603c406b8dc1012e18ec10182551c46147c2c9879f0f4e1d7438090fb223e387c1e98e1c84273ffc7c5826280f303c41898237036a0abc26780970c760ccc10281f704b2095c10a82f11b920ce434e8fff0e8a01e40b482ed0b461f5c3c88e5d0bc6147c7b140799ffe1d34102831304260abc2678097066606fc093829f1caa168c1028dc91cba147c1018255015a1a741168cbb204e01e219cc2050406025c7eb8845036e1fcc46185a304aa02b425a8f8485e30c4c12b8259099e0ccc174827510750abe0f681e1108909d634e8699118506d60da8313117e200c48880cd20b106d604b8203015a06762d1825482df06d445f8853040a080462088ff09a6077c10180971fae22840b483130b4609540568803019a05bc3a6925d06721a5c15f87cb122905be04b83130666081410086e7037e0674090816e836b081410180971fae06d40b181b70b4609540568fff0e9a1b6413a88430fd605c40928851202e213213ac163040a080c04b8fd702d205ac3f8889f024a405c44d41b7912e05a442241b5862606d406687f3062606d406687eb062603c40da8fff0e9a1b9c12b80d101aa03340db8197840237041028e11012e18ec0fb82030b46095471180ad0ade147c0cb87d50b2603ac01c81bd8f461aba0dac0970b46025c1018255015a06d4252865a836b06d40de88451eee1faa0dec4cf040a08046208313066607840ce86b90dc604843a382b51ffe0b5c45b8129103106d6370874518aa06d20dcc5a7248106d67ff884482df0af4252906282db07847cc40f182da03c445f88530626200c4888f9d1f162f8a078c16d0626)) (q (ReplayFast.packedGroup 6 0x126417546db8c9a1642364c56f0e191b1e31784a08d6302542224687a0163e4233cc17d078202aa0bfc17f0ce305ec013445188a241da337c0d90809198e8b3920e88cf12e4233461f83e604dc0ad45e387e63f8a2eec5151e5d17367d584148b8f02940ec459d85a217722cbc597029e052c6b64597993a053464445958a3e0822074c0e90fa915de0748576892f03a424b455b81d230722a1c0e9174914260748ac489fb03a4939409b81d2026a26cc0e90b8d135e0748ab2899f03a458544a981d23d32246c0e90b9903f607480fc891703a42a1448981d21d92079c0e901e511a6074868683b303a40ec44678d164732224c1df06121ac47ef444783de460c0ad440b8cc6183a002c00b000a02d2074c0e9081511167f3803521d9108e16e8f20881730ec2058c2b170210748b78c58881730ec21a841f18a22dba1d7c02f20a90eb62b082f0862700bc60041c98c923cfa074c1c907b203a2182c29909790af629f837c846f11147b941d1846e289a0e4c6710cf212940e481d10ca507260e484d709b21f0415e84a7095a28c215ec4d909ae1f0451684b31455074618281d122de0af421f8c1e857b2e0421e82bc860b109421182bd87b630aa0e8cc5908760f6c60b41c9864612940e481d1177d0aa626390be84d303240d842678cfa19bc3074237941a28520dbd16513220c2c4c941258b2e1674331412188e611d44d6400180f20494000832510150006092800100f20c8c19281b710b6248c03c8307200a0c4c2d38079060e0ffc48c8f7724c20ff409041b780f20c94467412580020ff40008079060e0ffc09288030fe640e425b83230fd504960db81e9046e04920dbc1b7122201e4183832309fa215a0dbc313019a1a340db87870db2039413384b309c1099e03883130b4e01e4183820111b20c8c03b8853117e20bc82082dd107d06de03c83070e9a400c45f8079060e1d348018313019a169c38f82631f3a1cf434684cf06260334199807906460c644228897036e1ffc85e883b110908de0f581e3117e496c40c42138bda183a0fbd0111fcd04960f581dd10a50486189874b0f5e0a043a686d90ef60e4c47584b704cd03560668704800301e4183831306660c142d380d5099e1a641348237019a07ac090800124c241647ff82130e9a1d143a586d91f121ebc3bd8f9d050200ac029856f0a2614d41c985930f3e1e943d08f430e061b0c36786ad21c6455403e90e90ab205a441d86ea824307ac0668699099e169c3b9876d0e421b6c3d58f9d04c6039407190d10b6e014c015856f0a260e4c2c9879f0f4a3d0c38186c30d9e438c8aa807d21d205a45a54001860a09a411b88b301aa07ac1898699099e169c7fe8fc908d200047f9848909160af2000c31308920eb41d78349019a07dc0008fe90e0a41ec7d787810056015428985330eea164c7b1879f0c3e49fc205848c80030c4c22484ab0912122c09281eb062603341af8699099e0c4c2d38333040a080400085b71e8e1ecc3d585d9088e43d47c481210552098a000c5130a660e1c07a879f0f4a1e8435486cf0d5a43a42ac800108ce0d92224c3af03d6033434c85a71f3a444438f8f890f0e1b643d58c4f01ca43442db802b0a26418215ec35f0626169c19982050402448c2da90690f66176422390f502420aa615482bd08b22232092c1eb0626033434c84cf0b4e0ccc092906b0da641b42248f890f22098c154855a88d308dc182826911663ff406a83130d32169c234871f0f663e7486885b70a260a9a234c313116607ac06686d901c6039434c8ffd1f9202541c4845d019a169c23487ab1f123e741318bad1e823dca234c5a721a216dc93e8f4121b90a9e5d6875d0f3109a606a8079060e09a440787f284d30c1406a86990626169c03c8307019a07ac13482a70b6a3dfc7cd87b30f561b643b88f8901ca00ac189846911650a9e4598313019a0a9c25b87050b4e411c3c08f8904c6014c39b81eb0d321e1c2c584cf00f20c1c199909d068e21e43c9880102d21aea153c3130b4e033434c88b3054e403418980cd0b4e07ac153871f04c63e742c4858b0d32133c25487730db6039407180530fb61422254c313019a169c153871f04c63e742c4858b0d32133c19981f71ffa3f241a4809900b616541c58509024a41ec36984a90c7e1e441f785e30bc2156a2cac3130e3e3e747fe809906923f2406685a704c614d42c4858b0d32133c19981f70e0a0e1c254863f175a0fbc3c987670bb61ca2284c73d00f20c1c189833303ee00ac61b90e90c3a1b1c3c9927f0d750a9e2c481eb0f0e1b643b890b701ca038c0158ffd012a1652133c58b0b4e07ac0668699099e0ccc3a687450f0e1b647c484e101ca038c7ce82630c7e00ac1c980930a6a099c3c8426986260c142d380d5019a1a642678079060e0ccc817926120b240e47ff82130b1618fc3a687450e961e4436c8f890f5e14dc3bd8f9d050200ac1c9809304cf17fc36440d586260c142d38079060e0ccc0fb80d5046e0334134826711e61f7c45f891909aa1a6c930905903d2497492c85890e9a1d1436c87711f121dec7fe8fc91f3a098c370802b00a6025440480b9054e06fa133c237060a035403c83070fc2099c42642a7a4fe1b1a134c0d500f20a9c134832910990a9e03c832910a509a611b830501aa01e4183850904cf) (ReplayFast.packedGroup 6 0x27be76c84251dc91f763ee8eac9117222c56949e99e1a3b7c2148f0293bf33fc671842519d5277621784311d61272e09b8457138319b426d49bd9e923c824dad167241e26d214dc29b1dc2107478249bb9d8210d475549b585fe0bf42e591b4933b28c42568a2a8e630f3439844db8cea19f426d443d850e198c21e436b8b360dac8dd848d003126461998a8c931f0f7c8e9491b8cea19f434084da8cc7198c878458f9236163a251c62f09451ba601880530dd11bae3758afe92cf28241618a2492cb181c3048d6292c743c431b920e928f0f4c32a406f867201ba493c5f3203d1d8608c87608b8f02842e345918b223dac2ca49258bda184a162c2c51501248e4918c83071a31f2491c38f0726352a490d1b91d4a192c74f491595a627941608a9e8c730bec31c40db827e036a401cb291676192459c43718ade245206dc0db06e120064018d8b1002365248ec98f140e264c1628a1c92373d541ab487f83a621fa48cc031007a327248bce812452375a48ac51f169e082a489c2412421244650784731085239e1479125052920be473882f1989243e28f8f6e921b27fc524830914ad223e123888e921739c49148dcc81e703740794857941e06dc2408842836f06dc42b89d90612272a421ca13108518ce1678633041518e62c0863888a349dc22849098726337a483c39124510df61be83a8920b14fc1fd4903838e07540af49018ade2cd247fc1c51f6923f61b6806e91f714fc30648f991ea362c21c8e8688a33eac1ba91850a8a0aea0c2c2b708a20ad200ec01b003a061407448f780224a1a47ac435086e3652479c5cd21e11f563ea84c98cea1322478c04924d523be39982ce901320246a048eb9fc60ea2473c38f0702331a471cd27032235ea1a0d22b0682225e5538b16894f1f0425984a69087225c55a830d15d11ff642187fc91bf0c648e1442b885648c246dc5190a6a303246cc41f087235d246bc5231e2123566f9841f1bd922de21a841f1d51225e5098a1c9067072c45b483182fa128a2c6c67d106503ee07d889689f73abc75886471d5510f627d8831087e10f21cfc6a30b190bae175839e89fb401c27e48c9807a2322469c69f0cad23467db87d085f30be4467d1350505233625a84b3144d21ae01b886a919300d401c8d149187230c88448c58c923db2461d28b0b0523061878aaa917f080c08190f1117b08fc01348bba3123f2c00c48b981d61ef245bc1c3035122961c48bba8a17077c28541e583ca229211cc0790471225628f84128c6318c444a48b587464922459c4f9082d22c60448085115b0004013448b8422122a454c4d3211d1cbe0ee872e914f00c4841482190422b223dec3490f79142e268850a914b169c5ed480d8b4a203238ac3490e2906ae0f781aa89bb47ac26e4843885e210a3fec7fd1fed2286878824123ad210e21a8842913f0ae48f5833c887b109c21e8edc913b0ad415d82050be520de58389e5058e2b4a417c3891cf5208641b88e3105e11f4410489b858e0b0c4e047fb93761fea44cc3250fa9225e07f81d8912b09fc17f48938226056a448c27d05f90276573801b0139223e88486b31f8d223609d845691170c2455d455b814a09121cfc0fd0ab502060408137073e057a26dc4db08d122260ef8340910b045408e80269107046c08980268917093424546f586921bd2440c17d093921fe0e580ab067921e620a87d090eb03cc08f487184ee48d227ec4fd24ea0bc23f7c7a10fde21b601e8d1c90d700ec68644a7894e28b21bec06b026e0df242dc4f706b92116422862290b30ce401380f302b517ee29e85fa90af06dc4ce485390a6278c4da82c31399214e89b82c1058e2a72428c9e5139a265441389dc902705340a78c8c9017204c405484f80924992426c44d08d121261de8584908b01140ae45218a4214948b98e0a90871ff46db4841858628ea41fc43b1b1517e62fc859c907b18c431a8556906b1a040ea8458906719d42c285f2905b17ac111401f8036007a414c4d91f6d1836074837a85ab0b54306443d887a20c226dc4db0bea0bc23f3c7e71a8e0e1c6a547e7871a1f9a412c8251bd60e1c6f74825871a0e046fb47df8fbe2ba23fdca8f0ff62b8240cca8915a227a44e6444f889e07620f3c1e7126120560a7814d1931204e7d3814d18e9103e317840e9023136407e8fb690173e9c63c48098c0634f2403c43f1a75200e401843d087e3a1a401ce8108823a82400c43b1b1d1ffe51b84b3145d1ff621b843908663b822f9c5f70be60bc20a1c393070e31fa00fc01f02851fee16289d288a301ac22847f3814203723f0c7e10c12181c76247f194820b044d647ef806e1e823f5c7eb1d5a0e1c75347eb87020e3475a47e381662ca41c88c068fc339e43018e74874f181428a83a68fbf2a5416289d88fbb10ec76247db8cfa16123eac69f0ca91e9613f828e8f43145c8b0479f9bca0e4464f450fa3e6143a3ccc0f7004d1e4e19c8f588efb258c4bc82c312d91dd609d845a8ee718bc24d46878d0e43c23b3c033032602543b2cbb1040d1d7e54889bd16f11ca656a82c115411c3628382bb0a7a15a2366c7410d991c1628f85231b79127e24f9108893300d47a984988dd72b341618a988dc304ec22a4499806a4562053c56d2349028e05380a309510bd617a82f904a90036049800c85d7))) (q (q (ReplayFast.packedGroup 6 0x1c87e45e38e7208a47368dcb17321d4c732827520320bac2f18e6e8ea7309437b86a920a61d4c23790dc9733089469a8b8d849e0a3a3a9c5190716015458c45e384ea3f8c1f685e28e331c643e14739844e330a2f1d01906fe178c1ca8e671cc61d4c39c4b8183262d3a2aacfe7166a1be427685548d97024c79886cb0f46438c05c830d08252de692f8d09071a33aa4e9c93b13a626a485289ec928f01e434f855f0ac6251a5b7cb1715c226148528a76907f20fc6ca4b6d87fe160a5a7c03517663d8221ec52308792d2e7bd86090c0e3822595cfb7053520f608e804a85ab20f416a46b5819a169c35a4b2988a2426220dc391083523261cd915c847b15bc11e4547806e151a435c8c910d5207640e901c8503487c1404a2d8a4628b258ec0b316922e248cf8bca8eeb17b43ba441d9e3e3a0420e8e98951743545454aef810633922bbcaef08e215da58cc02f21891ec63d883b48b9b1734331436f86de1162585c38f16152c4e198832d15112c2e1c08cee943f287c06b89fa936f2c2c1c3839319e518e64db8639194d2c3e90d8a2496173bd41c48d0895af40c456b905695cf265418789cc8a83329c0a58d7887f315041fc4ac987260e247794639871237da246c48d0c7211a217ec58305f92b1604a80931c9d2a461218254912704c4449487990f20a4246aca9111a92b0e1c7838d194d2afe20f8ce29567147c28d4ab189ea008a557c09524f914865838ad305862a7a0b0c52102c10806100806d004d2ab61d59252954f1694812445b9236116a550cca1072637ba54cce9d1b22064c69e47778a0213e42b4877695174064119451b9502381c28d8e089503146428a85131c1528ae01590f693d31f3456949b787260e1c65148d7841647d446b40fb83b203ec05242598b6246da0f3c25903cd25be12c89b703c625ba3e2c7c5130926de12c89d303cf07ac0f3499d868a0d1c7644973a1fe264a4b5c9b7139d249667288ff01550bae12882ea9227074c88748bb8c122f42393d0f1043e475a338c2fd0e4e19c220dc41b13d10bae4a782ea8d0b113c22a42eb87b60baa2bdc4031895143e4b9868489b714642bd855885d7168c1be88bb0116166c00082eb046625ac000890307be100c1fe86a50a1e136414d437d8ace1842175c001042208a4113824d00c218441d488bb0a922f0c1be859b0b42136c57982eb205903ce8fb80f3023d1e6602492388e533eec14642f995161ca2052c0a505f102fe05f900e8b33137c2cc46bb8d46249231ac635122508161028798801b2eac00646618cc21aea41dc32f1075206642988188e13077481041f78a3e07da16ac5ef05a90c76384831c91530cc445444a7894e26724b5c527075922ee1ed81e507be0004125828f117602244b58a8c91770f6c0f2923907b6079414a828f01ee092c2d083e3079a0f7c0008f191e362a0445d8a2b05352a5606491dc95170b1c54547f18fe2296a4b5c96b04f60062227c1cb03a6113a3b2c0350ec9199633281ae847307c411c487f818e012a15cc87f05712a4621a923c951f37749148e86923719b448d49df83d6472a388c9df0e212a36331829a8be704d42f3c5f30bcd2a1675086031d3910061148faa86fb07cc200837d02bd25ce542816b02d20b0c557496b8ac2087c119494f87b607924a2c973128a25ac184894e91b327cc4cc830f13a9108646c8e01084235f2540c175015528de7908a35872a4262515d16d02f2222a506ca2b03a1096e506825b1be614546f74a319736064c5b148b182fa128a1fac063073a0fd2446d1f715be22323a8c23f04fa22c226dc66d09b615143a84a2da1960822515c1b70906210a509c04505ba047a06ec309148d019e03380dc916f1a4c5f5406f80de009a3ffc7ff096a12e458c48a3916e228a249c4d9092528260f884c72135156e0f881af1f62156a4f7c4c700492776018803b191126ee30185d68faf069447b4111817a030c0f781110fad230680c8f491785222e7dd916d0a021b1a0e2c1cd038a06a20e8c1d111162304172830d03a123ae5678b05061e288a426cde50c0637a2414c40111d51f1625b898a8b332b8c34786991635036606c85988afb06446bc457788ee117c58741a5834a06840ec44939f7e124c42689ee889f02ac09d443da196082a08bc30b022d0db64eb89f5061e266a1b5c2930cc61f420f2c3df03c90bfe301922085d71a941b541e5845e08b4125825104a60b7c16882dd05d606c408a811d050e1f1417f82510b0e15dc232916903ca11e423b89f513ae0c2c4e441e583ca0db41858a0886db2ae423d89c485ff094412582530536100c1d48f1900f2168c352857d06da009c33283cd01550bae17582dd05a20b7c1258251087a0a4c17f846485d70b7416882df045e08b41258251087a0944125829305d60bfe17f844f0d42195c313862b1f7e0a6a227c44f0aef27744dd444f836e11ec42142eb84a20a4c1d4824b1426168c0fa829b136a03e456f90d714560bac33e844d10510bae2bb924310520bac2274a2b816610d44888c089427168c352457d836201e48b68fbb02f2140427c85cb035e1b1c81d81c70afa27ba506c25b0a4614647724a09939a11ec56841e595a6299c5828a9f03ca2792503cde924523ac217fc2ff05fa19ac0e084e493df13647dd441b9e0e27ba14dc41b0535) (ReplayFast.packedGroup 6 0xe9c1458b48801f02cc002912d0392104c0388385049a0e440298031068a07ec1238251120e2e8c5c286830126304c1a985470eb6003c083828b16c5104e126805300620d145d084ef01c2091c1288f6117ba319c37b86ff0df6024c7a181d70d9e1e8c05c8109082513be12391a917b907260598005039213bc0f2825304962e245ff8bcb17e22d2401e820d0dee3d0c5fc8be105ce211c1e68bf689df0afc32a4385800a302a0e4c005016609340e48c152242444c01e841b16b62d1c5ae8b5f04aa14d42df82350dea2d120e4c00501660cd44259109070a07246338ba3120e2ce20e4c0b3006e0724059911f24521bec3f187a309de310c1c88b2e89df09348c68bdb0f3a200a0e4cba1172a2e2c5d38b25072215b40e44385816600141c2822d000a13bc8958ba118d2301c324901489df02cc0028037049a14d45de8bd0870b319c5d181f7871a48a2002c22f03ee02cc1268337171208c45928005120614341c786bd10a61aa4381839b172612f411b8299226100160fb800501662e9c883816e83ef08c40fb8271816610d459d41f7a2a602ca002c0b3070a149401e87ad045e08c410586fb0f461bfc36786f71e8624041448105060e306c2a5824712062f7c0fb8005164e217488b821783ba104a002c0b30a4a00f410586ff24521bec3d186cf0dee1c8c3818f43000a2f2c58e80e1082507de292803d04161bfc3678bc903ee21740ee9116800b093402983370532428c10b84ed09de16a459a8271001600143b28077208226ca5efc0b3086a2d7a209cf5d2316438c42e841309721a3415686e51ef907de292803d04161bfc36786f71e862f240fb90e323ca2172480c0b3070a48a4128838f16710e1611887ad05162e245d38289170e02cc1268b25070a2e4c5c48b250ce60cdc340839b1206183c1c788528f5b441412880b32226306c1189141038e075492783070a961eb41238bde8f5b14947b086fb0f461bfc36786f71e860d1442e8c271202462c87188950b4e1a3425c87ad0b6e11043d986e70a8a0ab2613cc2704991eb62928f610df61e8c37f86cf0dee3d0c1a2824d10ba1eb4613cb3916fe014c08481d68f5b24048c590e3112a169c30e868d097216dc3d68fa297bf02cc5b3844117bd306e056841b2225222634d8888976336b40c98d5693bf064c681499d872600b24b7c34901324222007c0af00e6003a448c3eb07fa160a366c64b032a45fc3668314911b0b9c36442638b4e098a435c32504a921868a48009043520ee16f8610905b14cc1c385588cf305240874021804219e2353c861105917ce03c8bb0814f147c053453b8afe14ea286c0310d4d0bb617685f2881f1434207448988361222350c6a118350e66021839886df17d41b747f386aa21aa0bdc17b1121079e4b784df03cd03fe03287f2814b03fc0524835869226720f6c1ed13bd0ba6174883a86833dd41a042b9a3d60ae200bc0171119163e28e858e8cf3006c33c44fd906a13f2332c0790cc926ee28a89ba881f14042074c1f830618dc9084c1d9a3a48a469b4b2985a22ca260dc62b2419305e16f83250fa920b62f7859c8d171a8c309839f10590cc6198868b0bbe19a257fc2e30c210eb62b283ac8d3b1a4c3468b068a8b076c0ee81df1261109e6ff85451afa109c7004545884a10fc6ba437988ae11542a283788d2b1a7434a869715991a7657f869d15a111be23783b4981b0a54602c88321410bce14882f321e11ade60286b71b5648a46be4c058d6e36ac1c7838d1809229e1c88517114d1ade6be83c91b5e0f646db83db1b7a0f7468d8705014d121e24382a6814f02547f380a70ada2d3c258901488df1adc3b5438b871611ba453d195000e229a237c055005e2c6410590530dee11bc9404c09829e2c62602cc9b046236ea600c4150532178a3cec02f041a1be435685190a6a0e443ce847b17212fae7a28e02881f17c42074905a3c624142b44711827a0ad220dc3dd2242106c16e83dd049e195660a828e8837195433981c70836069c272441b849e19541ee8c15016601141f0840324522b7c08f828f178a08bc20d87108cab093c60081a707ba02cc21a80b32242305433d83350ce63024292803d04a6082c32a86ff0eb22fac1ab4c0187ba19ec3398253049e194c0599121223e1bfc3ac8525007a305419a835701922fac604843b18092fae507828f08fe0b740db4bdb98d219246334921a256319a310c9211cf239cc3238e7689d70e4c27784eb227109ae310826b21092f5610f89268223000408840c383de0464171815b03de000418f8fed1f9a030c19c4bc189ee008a0bec17d082d2eee01a9220976305fc7d942b785120ada00fc01f0b8d2e962ab8fa4973302b483249c19382114a3a9c275203110f601a843d09e240521ccc063073202322f1cdcb174a1bfc3ac85e31cc62dc43a9838f19851d4e5d286ff0eb2372c2f18e6316e208c41c68e6c8bc71d4c2f18e6f1b96147c5d286fb0f461bdc3ae83c907b2399c735809501ea2d3c258927c8bc70f6c7318bb11cda2e642f18e151b962ec47368231198600f45d286ff0d861a9e1c786a697671b0c4524bb1974a1be435686ff0d86178c70a8dcb1762330c116915f1cb12ec629a8391062611ec3ce4ba59b962e9469a8035040d2e966e583dd223e398a5ccc22f1cb11d4e1ee8d348e73)) (q (ReplayFast.packedGroup 6 0x4cc7cf81ef064604440d4437781d20dda18ed0ef063a21c2284c2631f162222277c281131913665d88ef089af13142534197832e36c435b44cf8b461a82106c20d11ad12a61c98d60894f168c90944979912064c65244939932277c64242ef82d20bba246cd250afa3792002c00510e9007e002801e814700140514469800a171a224c00513811106002848c81f7001407d40f3800a03ca21ec0050fad109e0028492834b00140d24425800a272a20dc00511f50076002801c8827001430640e9800a03a21d7c005092d0e9e002854287230014284409b800a026a1c2c00509ad0cde00284ce866b001425440fd800a03f2195c00508d1076600281d886430014408429d8f82129a02ac05506a50a6600291f309b109c600285c7048909360f1903c840718b444c41fb800a171c42c41f783be0cb430e91e5097211247ef829d17c907960f9870a83ab237c8ff8882839f0b7c18c923a81bb033c06689fd01ba285a0e4c435086e1ada0e3c203117905660ac8389070233420accea7071e334a063cd6f1b42365c0638d9f07ba0f241ec8d131b32029c6cd41498c061ada084c68d1ff5031e0638d9d1ade04246478c250dfe1d641ed8c131b2d04260638d9d1ade14641298d13006a08b4113820b1b1235fc37c86ad116a457c6cb40c784620f6c6cb82530fe635bc29281e51b12323c10586ff0d8608a42868d7e8103020c0ab40478642411200ac0810d750036041808702fd002e03c8249018e19c2002c00507b200140fb80470016010c932827107ba00341ae8511002a10fc5d34015802a31145c08b5c802b10fc62380a716bd00360068b6303922dfa005c00b002a302a023c00d16ee00546308291085a44a2006c00b002a07dc002824d0cf60cd4339832b066e106c011884f21b2144427c8653224e011c0848b9b17fa316c5aa8b1f18c22fa462e8605087a003414c863d0aaa2a1c549896914150426023800503ee19cc33d884f0ca6071c2728015001643645de87fe808f106c0e381cf064606ba014c02f0726488200ac015021200a40238c6f02922d7c0ac8005014e0f646304159800a0f246234029821200a400a800b02b208b459b802f008e319c490820b00521bec3d1800b000a164c32383d918b505661168109002a05240ac8b21006a1dfc37d87a303ee001419a926507b22ce459980a717062cbc8848b2682b3056408441c988822cfa0acc24d0a6a0e4c30183ae82930f740024109974e002c5d08515049a14d400a800503f6011c5d184131736191c1e48b95069215b42128b9721e62e1c2df8f62808f07dc93280048053002c28c90e6802b00140248043008e00a4005824d03f605644a7810921e609c400a8b41164a2d8c5d18b95174e2e8428d9133170e0d2404a856d0b7e422200ac27121e600140218047005209340a481c9002a2cec5af8c470bc6014c1a480950fed07260028043008e002c1268b5d18ce2ce45f78c451502014c45c40158f121bec3d1852321e600140218047002a002c12681d5087e07245ad8b3717da316c02980eb07a21ef462141d5a1e613c42dc85bf0b26105c32384bb17d107261268535000a00a421f86f507b200141e48c3c829300140248029001609345bd86b716fe2dac29a85bf0dea09c45b94109800a253c02480290026002c12681fb066a04245bd8b7516c61adc5bf87050a6a08341a585bd0dee1e343ab856b048a2d9a084c00507b200140248427000a011c014894f07920124084814916aa2d7c89e8b508293001402380430052002c4a783c90392083437f86cf150209340a48053070a0a14123839103aa1ef48748bd2872303ac0768be6870b00140248047002a004c19a83370526233c12a41d5801609340fd819318b631846268c3d17ae14642de80ed0aea25ba0acc0050092010c00581f703aa071c0ac90df08c90be658790b3222a265a0a4c00522ae2cc2084cc6f18a610b45bf400b845e0e141c8851f05f2104c0a48fe70dfe1b7c36783a704e2002c084844196ee029c5b941098a3e0be41268193166630f402981090f79002e01a80b9169e002c5fb8b730cf22cba138c3c9000905262098385072209c40fb800516aa2d240a488f1167d052617c8271164200bc28f80050292110436e84b907922ed45a8444181d603b45a390f316a5104e1ec8004874f07dc478800487230e1413880050a5207dc1c88b5d00460f241ec8b7f188a1d9c62e439187b600121c2c2f904e2152c5928f33049a0be4592805304e22d04002852903ee07ec01183c907b22d8c5188b9522660d2404a917485f3434c0024271800a14a40fb8b68842f0be44b589e683ef07dc3408005072a075422c83a10ce6100c87c8f2083ef00141d182dd120507266338b5b18b62e840538c42816715148d98972804f020c0438026801f149401b820b0dfe1bec3d186cf0dee3d0c8d4821710b90016002800f0166444c20d8b5a816700140e4800f225a2e84059803703ee447c37b86ff0df63d0c36787a30722319c1238bdd2352085c87441f78166003c002844118d1003e00781f7045a09c20fbc385171207dc059439184a207221c2c385049a14d4059803711750e161268535016630548909113007a083420d86f716be2d1c381829910c10d1628b907c801f02cc0e48005049a003c60a911308362d6c5af8b470722) (ReplayFast.packedGroup 6 0xf41ec8f0f03f610cc35b41fb807a434c7888755070e3bdc116846d07322bfc00083a5023209b419a81fb001a3b1c32d884284db0fdc7b2802283f70e9401e90d31e221d5411383871dee08b402f90db0732054c71a853508da3a941e48f0106920514000806306ae359470587e3008607e419a81fb1ca619fc2ba86f70dfa1e3439985b9221a09b42f147559c160d5c6b2803d21a63c44116846d044e2eec71a435787ba00f6773803d071a213a01ece0b1dce00f40b083570eaa1ab41168231044e3a947888c311c690e96705808b074a213e1188f10874b0e94773822d0a960e74236911b1ded0e961168ea506fe0e641d2846d1dee3c443f1882d0f2e1aa438182271c6a3dcc11b84bd0886300478447e38a3e48da163c2c714350c6e29f8c2c85ab0c6c13b91ef16220b5208bc61d022d100611784008eff1dfc20b448fa03a46b424746ed8f86420413044e982321bb2223c119088d13762d3871d0f5e3e743f1921c82ff0c6413b88df23fe1a84022817f09d21372401c60314591b1e20283dd07511aee91688028d6300043588fe10d8d0f1e19b8aef04450c761f983ea85fb0f1c17e413f863a21c2099c13f11f9020609980808043004c010465d8d361972306c03d0c19103e27c840e85af0b5c35d40f391ee03ca425c001180917de2fb824f04a63b0a2fbcd4304a2358218ec5f70639211e2e9876a907f46b480e482182961b72408ce8d0c063a42403c15d21a61842401cabf19d5200636b8fe88c2b03340f4869b24ba0a043a2854b1f12185411947f7829e03923f9c5a70da61b647c487b304c60844119854b0b6d1fc60f884c71f611f8e11a88548faf09543398c2c8f930cfc801865c858f28cc16389988f8f04d47f547c1867e400c44b47ad848e156a3cac5630c211e4e55589c505822a0a018c031228e32840158d208f2308b493640a38146220a092c69f024a0caa02fc15100bd1e263c48039006a34623c4cd23006635da338c0010ce2101220bc299082d1dfe8e480fc8ed71a443e388648ecf3b0c6a18eb71d7e029c6f245558a3e15523b1c043073202ec41042b98b1a0ae226cc06309b11d5e20283bf07f519c606c86708e23169c0668f252066098201fc15d00f21fd401f87928e1718248de45dd87261772383c187169d1c162a2871d04c100160e181d31e3600120d1c1ed0f6a28620cfc19f0346076205bc03d13b900ee01d8039016d1bd614c8fba8cbb1a5c3488b1a821f00cc32e810f015e1bca378c03922751ae61e48dfc858b0b1435c46b1911612722ddc45708a604fc464425987b21b7412c86df07ba201a12cc22721a622d403886dd0dbe0f6437885230792096474f8b811d29096636e80330f121bfc367825916ca10fc74942598dba1e2437d87a30dee1d742918033015a064c0c68a9917f6386c74985350ada1ac437a83b51ebe40542dd8f710b66096436946f187b21b7c36e843f1bad1bbe28f8b4e8dbf0f6475084330dbb1b7447a83d91b151b766c7883f0dba34446b68d8f07b6364c05383c91b191b761ee88008d77000427a84ff17a90ece1d99290806300dc018803d18ed0b164d882c705891ae69008ab48d43087438846838fe2267c51c4681a0663dc233dc6d523a919e647b90a08ce70bac12a467187920fea334c31904fe0a4a32ac655071e0e3468346559dc60e4c674465395862a820a1c1431aaa0e2464144d980ba0fea249c4930712136231ec6470c9a3ac2306c02f24050e16032838486d30114064922684570da423241f7845607da198c22b0661096611582588c0b08ac4c842e984560ba22e3c22b1f0d16f611590688b5308ac7a3457d8456433a2bcc22b20d5151611586f0837f08ac0df454384561ae229cc22b0ddd149611586688a3b08ac3e4451784561e5226ac22b0f2105ce193817289a7081444f44d18e4e173202fc05f214111be30884648773233458084b914410ec62348254870715e4309422b87620e0c1dc822b07b210c45ab43b987ba0ec61d8846f07723062237c38307c20ec45a64383870608ac26a83b909a210d460c83c9173a11bc61f44d1870608ac21a83d909a20f2c60844d189aa2e3c237c3b5250a1daa1dcc43104550e0e1c183b118460e0c115843107b2317a1d9c6a90f2e20b21d8c43504550e0e129822b04960f7c1e683db07060ec45a6843b16ad0ec601a83b3087630fc1d88bd887672f3c60883b187621dfa1c1cb8f08762e72109c6a3042508ae5d4822b18e20ecc59e83db18520f3462483e316c20e3c1c143b387720ecc5b043b98456094c63843b3845631c41188c6b0766312445a8c2917520e341c143b384560f3463843b19ea20ee21c1c525076508ae1158ba886cf00dc28e835684570d9c614922904560d9c1c78c2886cf11bc1ee8b6084572cf41c18b6109aa0ec463590d3185208ac1e58c4906ce0ed2115d0d318520e0c2c383eb16b230e4115922887630e0c5b083b1185211be1ec83c918c6029c62443b187062d8401a84d5085e318c1e5846f18910e0e1c183dd18510e0e1c183cf18910e0e26a84d10ada0ec41b3d13f0ed508ae26a84d3070631ac1158bc700b614e41b3913f0ec51456175824104a90e16034821d01f50dd61bb8375070a05dc383450d83d249420d4c1a9071a2c2a0d4c1a907120e1c67341a992123b32088c11913a2))))) (q (q (q (ReplayFast.packedGroup 6 0x76e27f837b077a0fea0d9ccdd193e06cc21a8cd0837b173c8a541b387ba0f6c1ec83c918f6336c0d98cd682f3152c1aa8cd92452327c2a5835519b20514289835300a605e421a8e2482f3152c0a2835519b248a401b83670eb61b1488e8dcd0a260d4c02687351bc218242a48223052e0b320a3c1f102f212fc1918bbe825b07ac0f18897159a496c4e64125825a278409281bd028e084c2318af0825b04940de925b23a6076c58283ff097604b20edc1250e9e06f2092cafd091e06f40928ace837b2c0c0ed850b0a1a288c56781df1606085401f84d7160a23ac2e984b9203a1dac3a38af70f6e1e3c0de42158a1a288c56781df16061a5c28e81050a42131425d8b0511d62bdc2e982148a4314345118b03028e135c58285d309723a8228ecb03028e187c2308af08a1b2c0c0ed925b0a1711cc57e448f88ea27820edd1c113c106f62338ab6828f0b744f082df08f62c0a096caf7025a051c4f0412d944612c430d816b15d618ec46e88e105b625dc54d81dd019e23ac38480af01622b3c247876b0a1640fc2ea812d025606f47af414795ee2bac5678a2303b612c40b58691061e40743a689770db2033c3978f71028e142a26cc799052909168fb824489973e94908442f8a1a26521f3c29717850f961ec83e4818f031c21c8de887cb378c2188de88367029c66a419b87ca066c7568cd907cd066e0d983c907b202b40cd8e75129e1d9a0d9c1b31a850f960cd842e83670f941ee8eac833701e415f829480f306cc03c819b1d7e0f6c3ee41b384a606cc75f84311d890f961f083e4885f08b473a43e98296031a1f3d2291bc90f962178ebe8337253c0cd828e83673b1403c83e7086a3ab20cdc2651bca066c762852307ae09241298eb71c823b0c2ba8b4304121bdc37d8f430eba1e8c3dc8cfb175a43ec2c985ab0366042439d419b9a8601e46f280351d8a148c10586f70eba0f9475684291d7612449078eb7090a2eb41258e4080f3350c0828de51d86066c1f48e4101520f24756922919b21fac03c83cb00c6199c91943e99fce1bec3d18105001e3ab47628b8307a23afa0cdcfe70df61e8c37f86cf0dee1d7428f80351d6e029c04a856d22b22d941da8f5f0b2649f40ee816b0b4a066c3728f3885c3132c1f44203897642420f7c58f09da1e82092c00105c207bc5118125061223ac55b85a30405049657e9039094a12dc0928b0483df2bf408c81ef18e61174578434f83be0d3a233c61d08cd112e0f480cd09b10756199870482e711cc532413b83a21de4078c21d008f00040ea403f8276011c42982bf01e2259c08c803e81e303c409d88530efa011c0f482bf0a4205cc34a86eb20721384184878510ca31b4006851d0896137605684dc82e705cc262813a8a430c9409d4173894e04ea078c13b008e214c25280f102e6259a078c0f1096a1baa078c13b008e12bc19285a301e2171a09dc13b0a41171e54b82c315f104ee3be80470a3a033409d8967203a1d3436c830f03d20afc07280710c2a31b228ec84114c904ee0238853019204ea193c69103d20cfc3a687710db2169492586511ee23f2482080b10b161e6a023ca51159e214c1a18046807f0c9c01f40478b4e2b443498a890bbe22ac457877d1626225c50a851d15560c6402385210ba22b2c2e386eb0dae411a2e8c61b02d613f22e3cc1f030618dc25d83ff046a12843ec8ac68a3b2c4c3be8a8915a2177c34985a7112e28540b484fd0c3a2b4c19285a30efa169c56886931512177c5898897142a05a427e8625159603c423986ea89fb033428e85c70e420a7c3e14047959e1df42d18a51115622bc32d8047094a13f2006c001001a1d547dc44fd90021baa09dc2bf24b61cf422385d10dd504060008101017604ec27e48998232439244bc1dd03d22852445d11f040e15cc01a8d4a911309d47f14875929e08ca26cc4d924b91f8e29187e2900f0b8c30885670c2214a4011880690e305a40df486595562ae41618a8290c3072442ecceb0872324242cc1c91fb121567d58415213e3eda427c66f015510ce21984310d6d17d62af861088a710e470541cb9182114c7a484550bea072c19b45ef8bde43022b4c6692389001672f80051ab50bee294856885ef0bec17b828e908b024c83f918a906307246b884391be51fd634687de8f4b13341e588308e4b22cc392475584fa18b48ea80268d7f091c2c24629864a168c32d83e10106168c0a88153000209542348882824b1a7c09245c5882a0a3a286c5c513c90fde191825485930334164850d07ee1d12313c02f0d7e0c4a240c941130e12044c5403b807635c2307c5a70d2616da2aec001108914ae595829b01f21ff2134c4c304d10496133860f0daa04947e743e9819215720d8c3e90a560f940d845dd8c0617722e2c9cd103a27121a2c535068906c601181b0872f14a41cb8c2e86530ca44a785c48653000426586270652234a313c6290c4e2e9239ec1190fe906ae08c81aa88272ebc6728412807f07bc7e6803e8d5f06fc39e45e98b4e1aba2e8c4a5206d112e34d80cd0fe6112a28bc0cd03ba407418784d98e9a185436c908c87ef3e245cc8260874b0c643d243998bd217421abcad1061e289219acadf053509b608c89d083f7187480f8fd30bb20994804851682fb05a430e85c6811b023426c840481fb076407e817c807b) (q (ReplayFast.packedGroup 6 0x3402048c3a90352049201bcddb006e1fbc276858e80b7068c08a81e6806f00dc436405980ae08c430540578592182c24c8e851b9e0b2c04882a71a6e00d404a86dd0322064c0c68e71048e38f402b8e5701d63f9c37b86ff0df61d7436787a301da39f48ac83b51ebe01643de805b138503b61e58e8080af0b243058dcf059612647428091054e34dc04a86dd0326015c73f8e8109220b246e7860b059612647428091054e34dc02b8e7f012a1b740c88e71048e38f42b78b7d1f5a0b947f386fb0f461bfc36786f70eba1c0c8788297031a00d473e9159076a3d7c02c84bd1385015e164860b1b9e0b2c24c8e8501220a9c69b80950dba06440c4818d1d0603b402b405981261bdc37f8f430eba1b3c8c583b5016a16ac34087c280af0d2c73882471c7a15bc6e7803503f22fcc1138f611c322e7c37b85350f1a075c2e1805700b21aba04ac60b0592373c16584991d0a02441538d37090e0f2c12b8e71031e089c1648d371cfa025424c8e850ada0d246e782cb1d0607e470c85351ec240542228b350dee1a34354875d0f1a0ed455785b9019e3dc44e184851f7e41b411b42578592182c24c8e850122121c1e58e7d0ada12940828dcf05960a9c69b8307048e38f41138e191ec246a437b8f431f5a462c0b482571611121e6e782cb09323a141538d371d02065473882471c7a15bc25c9014854f09241278e3d1ce20f3c1f08e7d1d021bc432686dd090e223436482a71cfe395c172848501f243c42e782271f561062048c2c9012234dc1f0824f0932373c1658e83079e39c47428e810c9a373c73e80f50f4e1c042b940918592155474085cb048e39c416484991d0a19346e7803505963a0c7b091a70dfe1bf437d86cf0e821e8c05c86db012216cc80083168b97373c01a84991d0a438471e45559b9e12641e58e850dde39f224ccdcf1d06094c1258d371c7a00d404982511ce219fc37f86cf0172094c69b819507be3a0211bc2371cfd0b261e483d9059237742188dd685930f641ee82c91a8210c469d42c98c160f6430690d305923f9c37b86f90eba1ab43098e9d0d8a3a4c2aa882d0dde12642e583b48c27029c2188e968c1b182c45a83d91d3e10c401e460b8c16331430683db1999183664e860b198a0f7463c860b198a0f641e48ccb014e3322019c193006643a2305c435199d17ae1da8ce08b9707744e145ad89c6109a135c5ad0b0908f62af85eb0c250596066816902ca1bb2091c56f012600ac03e834d0d7a1b047a1878d0d9609ac11e40cb896e3fa43c187b70dc61e0439b878b0d1e0cbc86690bd02d22f3430e873f015e193c2df81230c1a032c2a145278d3e4682290c011003623dc0f984fe8197032c42244c9864a1316262894f229e251c30544c58d3e1f542648005098a195a05bc69b016d134636b84e0893b1e7c34b4467863218d222bc30d08cd0bf694582fc88ab253c12a417f85a205fa1eac0c9142504b60f4812c8593161c559403d807a342a115c98f000907de12487ac839b1a440fb40dd81ba25120d8c22b1e41002e127800a822b04640ae41018cde1d5a062c94f07be245a05fc8c108a9001600281cd129e031409b81410496094426c80bf0591031617581cd018a49d422c85f1003103160628101022a1524036894f0032443c3bb4115818a0c6c26840c5839a253c6ad86110a4e08a4386824b017f094433186ea800b0bac080800510ea12742d0859b0496253c3758fa521561c9c12582eb04a206c408080c5000a21d44a78c57022a0f5424e81cd0c2e02fc20243d5840202fc93b4005893a094412982eb03620404062894f039a166c2d0859d049608a462b86eb0b9a001422b83d5089d12761288253129e0bac080876108c9126e08d804a839b0bac4a785a104a20a5401181cd0dd63e44164c3df05350316062883c83471ed40d141cd87be253c12582eb04a2166c2d0810122ce0b241199019079a12740e6849b0e4e1baa0e6c1cd0cee1cc224ec4a1093a172c39387288593166c2d082c907be157c37591d7079a1482164c2eb0aed068e0f682c903451bae4a7862584a20a3a2d1c1f302bf12fc0af44d1929e08cc080c4d10b46253c11886110d4a02ec2d0859b04a20a54312804100c60402268c94f04a2094c1ef8083079a22d42d0859b04961894147866f20e2134414d46e587761752370c96510111b1654286090c0e3c320ddcf1d03761dba359c4a3099916be0fa85af03b11a5e1f28dde86b70d6c43f46358d6618d41784685900e0ea2306c333019a14e2164c1e9129502de2d382c8807702dc306803a8ccf00e4247400180021e92013c001004d0b5600082d481fb000407e406f800201ba0bfc00102fd0ae600082b881470004051440b8002102a317c00111090eb600083ac8c4b000460646238002220a22dc00108b5112600084488c2f00043ba444f8002113a2fcc0010bf1179e00085e68bab000444045d180021a122e3c0011161036600080d8884b0004212459d8002246a2c9c001124d128e00084a28b1b0004370455780021632290c0010ee5006600080188a3b00042ab450d80024852285c0010c5d13fe0008622897f000430b449f800216721e9c00107a50cf6000833c8673000419c42f180020bc2247cb2d11290ef6183928d03a10dee022923886cf0cbc4384355808203ca10ac49f16d9) (ReplayFast.packedGroup 6 0x26449c8025125212ac258893b09ae250204cc93d019e2504346892b0b4e121401289290fca1fa4085893b126202cc187901d206a0a043a687450b1616243b88f890e6e0ffc49a80d720ae416c11a8099183e0fbc49786190afa1704177410b819e25040128929205e24c2067c4d712760014315852708e624fa012c025248e2502012c10b0646032449884d703e2131c3f89073128206bc934892f127200940ba84ad055224fc2e981170bf224b2012c937004a118449f40258c76033c49b86a307fe24d4201893306c2032426381f106460094839916d12720dd42048eb28217033c498880f1275033e498832d127a1a34185892f019e24ec0f384b3021624d427087cd0b4a20343c082bf1fe219047c484d50a96180449f81e1046a415c49541e182ee132a085c0cf12760ff476840cf92620c2c504892e80e7033c2d2869b03d20cb43a687450e961b643b887af1ee20fc475180730a66162c2c490510ab218643cb84d50d5217841b241078b823d2a065c0cb020e0782065cfe90f061b8c0f580cb02160ab21c8c71921790d1e02c860a82fb07740be4331860e1312197c0110c450a869078d870722244c208426182d618120fdcb6d04920faa0b2c2c713263de44c640d585422ba44b88ae503f62b841978a1d208e1e047c48a5b0b4e03341308235183e2b9452d85a705422ba44b881fb15c20cbc50e90470f023e2425b80d5118e232c83d802b015e1e143d7869921a20334130856f02ca162c13180530e6e2ad442186610af90cbe0fd84c30192226462542a183f61304002921283f707ec4eb840308f22b420fdc4bb03f619ac7e141fb95ca0ffc56a85a512e2496c50e81dd099e2ba434680cf08060a8455a82dd02d2187410181fb152622a456d8f830c3e020c42541fb95ca0ffc56a85a524b628742678ae90d1a12ec20182a1156a0b7419790ef08a207ec8648a5b04222ab48df42a1830618dc25d84a1075648444b88ae5046a296c7ce871f0ee23ff41ff8ad483c71d7c2d3892d019a0ccc0f186d30db23e243d982630b6e135415086011525078e49681e3019a1fda0b3c91d01661d7c2d3892d019a0ccc15f851713ae26cc40d8817068e177c19881670b7a3cac38e858901c603940588164868f1d7c2d3892d0666275c4d985df09f90a7e056818b0ce608d40ea424d8fbe226c90c4217941200fc3af86830b4e24b406682bf0166247432c824d04c208d460f8217015a0a7c0b589b915ba2c541879058849b02cc2d380cd0e3e3e2436c87ab049a0394552807106da086e30a89d6842f24b448e83d7015e02c432c80b3007e0c64172875f0d06169c06683330c6209542c3801907fe14bc10b84130f661eac36c87711f123dc4818905b04c2098c03a83470aea33ec0fe81650e1e1bb42a18f370256086a209c75f0b4e16d490e87f487af196448e80b3007e0b943af86830b4e24b406680e30da60ffc7c4876d042e098482d823519f6307c389829f0ed205ac5d6429f8b4e0334199857901c61b4c36c8f890f66098c552829f15462a4c4138aa8820700e41d188308073016401c83a30c12216201cc3a30071024e0498b9f0c8e422c3b2403980721adc1488fe510f2040c2e7822705b2471201cc37f00720e8c42c9221044e1eea02cc07100b20dfc21a8ddd00e248a402c420f918a083a03dc2630f8601ea136c64d0c9600f20e7d0bd055a099490441ad85920e2474441ab87b206a2055c2e3015505c60ae811b09fd02ae0f9880723a61a8c094823d002249b47c188ff19ca104c1f083cb035204ec05580970486147209dc62302b904a6092897b03562c0409489e524b607cc569869b02e204ec44981cf004e19ec0d641cf825227940d58b0103e605c409d8ad30022049434d897b24b6474c0ae88ff0c460f841e59071035b299c0e8844a8023004400d808309fd04ee0d58b010252279456981ad02e2049434d925b12f600fc533844b060e04ea0d6cad312f604940d58b01035a45e41ff8aec835b152c569897b024a1efc3a28f89039e01c40b8897b024a06b411941cf95a625ec09287bf0e9a1b643bd8a6682e304a416e89e482471d1439b874d0db21dec8248123206904a609483d7028a20dc0e7891482530f5c0a28125157604a45138ad3106e24545f187451f1209b42318af482532aec0d58b0107ae0afc0a2883704262bd40948ad3065e25ec0f181250646051c5338afb019a05c42a28f2b088d0f5e21182df07ad108e4bd812515a61efc3a6874b0db2108c533844789ba4122211c97b024a2b4c3df87451f121d340f183230632289c55d8a67019a098c1b38211024e04a454f8fab15e90f5e23d8b0685b30b447d5426d92f6049416c8fab035b08442cf8a6683573b2c4bd8125035601c40d680d514cd06b626f83b9035a12940648446835b0b7c1eb41ab884612940d588cd023209b412781ac8357108c25284df03560ee2211c423057e27a2211c115024a1a644bd81eb11da23a45699039060e07442688a6687af11cc58343d3824a25d47ce8a628697014c4ce43498c92066a19ec6470f9e13c451642cb87a6161417842a7867a0ad208fc139023d095e0998422846f45b47df85f1212d075e34b8df30c9237c2076d1bf0539025607680951ddd063e1eb86b2831b273c81889a2831307d41aa40ed87260e1c67640958712))) (q (q (ReplayFast.packedGroup 6 0x41c4b442e1a3a612ec0498a6883db0ffc52f925b134e120c1548a6c8197032c0b68a5d03da28140978471025213a423a89ae83db257c1849042819704bc0b682fb019621dc43d85e51401032e0f6816d06ee0b8442f886313f20c3406584b7208e268c3c0878305c61cdc37181ce85c312cc170437792a640bc4a142fb825e0bec23a802509d211c44aa42fb82da12cc170834303c50b861858f7683c711d44d1412f88e604ba0b9c3ff14bd05b60b68a4d08e629240b989f724b626842418403148905ce4a88a4b03c6293c521830f02da293423981731491078e0b68a4d09ae11cc524416d83c629240b68a4f05c226841a182fa82db05b419489f685f727dc8178a4285c3078c23a8a4883c7135c52781e3055227da0f5c1f1098e49a433241e39486292c4a8830f02e7100c522925907fe291a0b6ca4312a2135c0f18a48825f0bcc53f40e5898a01d2009c013003608fc2f9407582420bec53d869914b60b845018bf5096a0afc7bb83070612293409f800d00ea05cc14a8105037602b428a80e504660e941d640e589ae00145e18229019f0ab4909407594b60b845018a7b05f612d47bb81210612293409f8a410c5a4754183800d02da1e14795878b17ea0afc196869910fa07ac26b8377037602bc058818b019e039429c8075025604bc3798a71052a0f1c1bf86230ca6101411480da819f296c1708a0314f60bec25a8f770612293431691d502420c1c006869917ea0afc1bb81bb015a0f1c24d833906fe425414a8623019e0c4422e8a71017e036a1bbc30712c10b86090811905c10c0616e800505da407c11483d90a590bee239895c85e70bcc1a1812085773f2415d42f385e611cc50142f3a05e0bbe2398a5a85770ff452941e3898a0c1c821416582ca29920edc30b24b106be059899309de26620d6c9d7133627d440e89c88327167422c4077874201da049d01d0e9a1d0c373830f0972186c3b58887085a421a03bc077045e099c36a88f1052a14a404986a308160f241ed86be8127076c1178077012605962648128812723c4869815d0126059431d814d852209940c98294812723c41488265052a434c0ae80770c160f742648c57063204a4059842f0b2e0534405824704a21adc64c80931919064e62b8319085d01de11488f121a60e5c117815d052a0a44132824f1e26315c18c832500ee10bc2cb82070dee1c0c0b2860b007e053414b8c8b097a324a0b2c14f104101de86988f1045e0a541278f13048e0944183815d072e0aec17982fb040e1bec3d1816507120f241ec81db035a0ffc0a780771c963924303833c80ef00947cb837100ee1854177416585f60e5c869822f11e20a54128824f048e0aec1798c571e260a44132815d0a960f241ec8165192e029c64a41658c1605340128165032606bc0f18cb685f70e5c869822f11e20a5412782f318ae05742a58597004a0f6417d860b092e059217dc3891bf610e46b942f391e2434c1ec82f30712321c640843f18e90bce68b8d59087e354a15dd0d311e23c4c179820705761bfc69f8c851766355a179cca9071237e215dd0d307920f6456284930ec9078e291820b0dfe1b3c37b8f430cce0dc47cb90e321d2190c85e86450e75059e0f18166835b06b41c48e8b1a7237440538e8e84bf1a8c11782430815076e1bf822f03b623c414841db86fe10141ec83c90a5208a411781db072e0bec482853d03a60aec22c868704bd076e1bf840507b60f641e48529045208bc2af86d504ce0bcc1fd81d30e1a076a179c37f080a08bc1ed83d90daa157c1e4852900d6076e0ed825f91e2065a0edc02305e609ac8eb413d8ace08bc13382290802141c3e585ef03a604f413d851d03b61012035c567045208c4200850700d62a2a125c807078d075650e8a5b15ca2b744b8816b019a169c0ea421585620a3a0fdcae30cba166457041ab94da27f422b8a4682bf097482b825f019a169c4bf40f9a4162a3a000c28f080a001411481190802036c08d80f91f420a6c33a914f000103e645f85cc81db057c07c825501da0b741bf84bb09c60ffc0f984d71f06339400887c706ee1ddc0d5853b0bf6110414740ed81f2095407683ff078e0fac0fd88c322120a1c7c1830081f3030407c83e1042903e607680f907aa07cc2ae415f929e03b412583e3023607cc1e6815e842b07cc1e3821501820b740b8421587d6085412a43c7808e03b616e8294808f0dfc01184f511e2011c0f982dd0f8e0f1c1194047800a011c1ec865a808f0b741bf88f1023208cc0768bc300da011c488837583660e4c0cd40ed80920dfc14780f711e208cc01184f9023219c41ec83c90cfa19dc8f8809508b203b21b2c94d17ea26121b0c989129a26143e28f98866346644f8431d800a05d2177c47713990ade2d28f38819705a434684b701950ab61ec83a883c3466c62590a5024106be6828193190d033e26b84c1019d05d618e840480ef01dc4eb925913cd045e1ff8a6c819f033c805410b924a188a06bcd271aae46c48de40cf8776101204cc28b056d009604c893901ae042c3518025080e102449b83ff0bda16ec87c40258216135c4a08931004a033c04c8939125205ac41f8fc0821724ec06b8931019e0094494902f20720cc44a040d7927e035c4a084d708e624ea06bc025125224c41878099127224fc0598847019f) (ReplayFast.packedGroup 6 0xffc7e1866b1e2e080c1888379083a45ac01f87e70fd600d43b280b508d6210c06e81dd0bd102c641d8039044e01740a9811302a2055408c810500e2020c19780a3011e12242348085001a0fac435830705120c642528fd3011a0ffc25d84e3082e1fe476d8279088a1d94066850f1611023633780210999021624483b080bb0174201805d06fe48a41758085045a01c41a38227046200e41d1905d04121be4356808d030e18bc064808f0eca34ac6188d4a811b01741fe818900710176116803921422f1405d805f00ba018c021808d019602c40cf80c920e60c44086859b0b42116c4ed410d819228241fb88cf051d032e02180392142017402f822d218619b405881a5216902c633c8038811b010c01c90a100ba017c3518679087a42d2021c79108c900e611682310072010c05883d9052a0a4418c90f1032d010e046804303e60b4a021c231011a02c40218bc50176032c1138071059227bc08b8fab0219045e00684d7007e085c07280d2821b02c41ec808d00862f1405d849f036a19b433a84e5038246ac20c819681971a9c2b480ca8213049434e81b9224625b2083c1d101cb210c4a2846b0d6a06da06fc1f3079612fc0ad40d38ebe0934162892d0d1a1874225816681970a4491186a3073e0e9a061c557093d023611880b1044e003412c83c9011a1844041814507ba0f6450881a30086101400287e305220a549098307063207ec47986e5053a1e2436280ae811b010c046867d23b61d8a058c29506320a4411388f30fa102be0388633067e1d343c386d90ef60d8203ac2351f3a003200ac0cd0d360a0492e86090a26153485285092002014c091401387fa230a006c013001a00542018a5080e70ffc1bc40158026003423b847908be296c4d18a5503e60b8c1ff80148027003400982ef001a01cc2648a5c80e7004c006895314b201cc31d80cb063e27e482387810eda01d40578a510ace022c342835f057502be238801280eb00340f1801280e7004c03a863b01960bcc00680730186078a039c00d002601d40578953015a1a3c4fc80b100e6268a058c07500260bcc057863b0196092400689b51cbe02c2057c013015e00340f140b188ba2952057c01300ea0bcc31d800505c6032c12a823f052a0bcc31d80cb0226009c055c2e319ca1e542fa846680eb004c00680e514b901ce25a810d0375004e52b800d81a601cc03a811708e6041c09680ab02420594486813f147a256416187bf08ee1d34373874505ba0c94006860b002627fc0f4886f10e604241968295020a188c02680af025e29ca057c16b095e066405780b101be0d34095854282cb034c0398075022e11cc09680ab064a04844ff895903d20b743e0874d0dce059453984af12c2221a0b2c07301a604b4055812f8982129a096c0d300e601d408b8473024227fc4ac81e905ba407418787470f6e04b404984b908ae29cc0b6878f063228f41618e72825b034c0398075022e11cc4ac812113fe40743a686e703d21d1439b830f05ba12940e7816d06323e243a4872b0c760424266878f2516307c51e8265046a0b0c23b82ab07a60d1c3138dcc82430d0c08bc0d3021201cc09089a881a7045c26b810900e626b453f925b14060c3c06941178806045c084810708ee11844d28955025a298416e87bf1f061d3403886d91ee205ca08bc10900e60afc23b8461134a00fc53087c7044e0b62084c073021201cc23d847908062992084c47b00e9034e26b8073020e25745018a7f064e045a03aca7700ea04ba055c12f14f101ce055847100e502ae03981ab0bfa02ac4fd902f02c902ae0d58073065204a425981ab00e60ca406580c3134a1f3416082d5147501ce0698187020e07fc05581ab0bfa05c4531886710d2496c50483ff134a05b40f69267055e01cc084874a82e305c40c184791351060e1a180d282e3034c0ff80ab020e496c23c83ff1412269c0ed816c81a7034c4ff82df0f2a07fc08380ab203a1d1439b874d0dce06ac531830f24b229ac0f484b9012611e40e78a73135205b41dd81710632060c0e1928906de119a069c0d300330b7c351823d012e1e5417880190632119c120825503820f8493140d3820e07fc05581ab02da0c2c1ff80d313fa49644fd41ff815606ac08389590552250c0ff802503e605c406941ff835611e44aa40ab899206ac53c8129015611e44d741ab8ace20ea072c47301c9041e0838a7d09ae29d423984c914f5041e08389ab035611d453a41ab820e26ac23c84030249041e0d58a3f0c7607fc0978a75181e041c09241ff835628fc31d82db047506ae0d5828309d2280420181fe850706ac045863b025e29ec53a82dd1f06118453741ab824a041c14b86910c76256c17181ab14020c3c15b81f323a61294170816d02d2224c04b828324121cba170c1f302e30b8c449867b004e05c215bc63b047706ac50081ffa05e29d20d5c0c324b6032c53a410788ee29ea069c16d0d220d3c3a587af0e9a1dc440e81ff0e8a18744b4830b07fe041c3f6895512ae169415b8aa70afa153c2a885890b8213cc38a8f312036034c11d410782da1a441a7874b0f5e1d343b88745061606ac2d292590ca2492c7e482b70afa21a4299810683570ffc52f81ab05c211e44d342e183be0b820d5c16d0d220d3c3a387b7035507b61ff81ed13f9041e2c5861d103a)) (q (ReplayFast.packedGroup 6 0x24403a80d28123024400f407580ea100c142802105120574006824f1e260c8c1928319048e007c03b82330fc6082437f86cf0422099404e842f024a04a440988151016169c5cf91a9072243a204ec075050a0a2404e841507fe2ca204ec01f00ee008411982b102ba184405f89ea81231b7421c86de80eb007c0488075146a105203ac01f00ee0a1419280210466087c10e8289064601d40cb4091850a0084144815d003e01dc237407b8b4e01ea03ac021099a0d6c1ac83d10b8d01ae092802100bb25e430a8ad0809733645bc86490ca9007e00f894f00420a1c01d822f041a1bdc38182d1044a058402e8265009621643dd886106d6236c91091550c4e1f4c355872d00e9012e00f894f045e14b41688021050e01740d4806b0cd209f446887d106d60924450823f00960dcc456406b803e0b4414390f10fa1007e04880cb00ba01ac05e8091019601ac04e810901f207c408e811901ee0174839920f003e043404881f1023201740628177047e0814074858c803f276c2b085650ce6007c04d410983e203dc3ca85f504ce498c35181a108ce0e9a07cc09103e2046402e8021046618441b48bc320e60ea490781cb13b5027603580910196017404e80bd834e0924546409d819601ac04e80050122046407b805d04aa02f479084650ac2159404d88a104860e6c22440bd800a017412a809101ee061c3ca85f501362284047876504f102760488119248e017401082330c220da404e406b8122032c08c806b0bde051c0f882a11e92100c4ed406b8196024408c811d000a01ac05e84011e4102f608e805d004202f4119406b9076099c1be86a700d6040204ec0f7000a1a942968255014a027417b848b08cd027604e83a6817b14b404fc2b30562127c2f380bd1521026e0528467119d024604880cb01360174010809f11fe03e408481f3065e03040f9832f021a08fc83883cd04a90436473840318650426065809b0122027c02e802119ca04241248663021a09fc8b38303217219d42668fa10a550436002816101f201744738c3306fe051401080c10276013458c86ba82130014065809b0122027c07c805d0042339411480f704aa042413f9079047e0eb409d840501b615da084c021228e00140b082090dfe1b0c0a2805d11ce43c446785c918663e8400d837f24520ff415e86bb223a2e4471340f9823601740108ce501ee1e54262855f04ce02ac1d388e721e21a8c057c505015e063c14d40af800a417c12a801b0152171c26683ea813f032c02e837b013e02bc04880cb01360174084827f018a09041d682170042182c8a987f91d0e0c4421884bb1d0103161728021228e19cc3eb8255042e14fc305882f01f2454c60e890b1c7a1b34062410980ba239c2808505048a1f5a04fc0cb00ba0dec00280af0122032c04d805d04aa027c13f8241075a1192057c0cb013603dc13380af0d4600641d340af819601741bd809b000a02442af805d098a1e5412a80a51142119c05788a281230084119809b04b6082437f86c317860844006861103520ea4048803f0b4e182c017807b0e363e243958745021205148b8911d0f7e20445684109807e02cc9158818813f03dc8fb88ce8137026c065805d04ca09ec91d82290a960034010810909ae1f1c2f7809f05d60c6c0838159036610bc0a7890a813f00843e384d7013e210c1bd84d708d625140068255046a22da084d23b0452001408491631806453c42a89111145042620082292476027c05784c91e4102be0db8a0f10ae11fc2b381d0813f2154451409b8196003404d80210f8e08cc15982b100ba09ec1b4923b00421f1c05984d70c2208cc108809f0b0e0bac0838cd90211027e10f852d04aa179c7e385810afe0cac27183ea8137003400281a3013605142968611004208cc158821d043e0a5c02e923b04f6179c09d824304aa02b404f810d015e468c165410d84b6082437e8733004233643f082cd1215026e0fa80050a5a1844010823305620874065805d2476179c04d8205008a095488483eb01ce06c48fe40e783ea07642d784951379037646084510622125480b409b81362a42065c05d052902be010846b108602bc4a240b1816231f202ec289049e0172057c0cd01c61a4c3f9405d850a072405782eb015e0dfc010803b02c2082c37f86c300ba3e5418987bb045200847ca81610076082c37f86c306fe01f400386f70eba14b41d482330a921ff43e883cb241e475c242856b076e368c21c8ed4815f09440e480ae81630e0463f40af80ba008401d816104161bdc3ae80af04521f4418c88f2815f3e54010815d046602c40d480af18420faa058c325029902be0d4865512460f2c93b83ed076a0e4c769405d8042218201ccc7d0f623382010c05d011602c445a807700721f8c02e822702aa01c4164880702a6054408c8145041218a437e832f0e660214006830705123f4c01f802107b23f0c335820308ee0b3c049c09303be07a44a640938f921d3436c877b131625340498982804300e402e815102a6055419784690912020c05180b1116a01dc3f180710592201c08c8145034607ec1ec866f109e00840b1829d0d8a0b3c0579039006a28bc07389848163017404582310162094c44586ff0d9e168401c822700ba05542cd85930456001412884d702a6054408c807101060cbc047800d07be) (ReplayFast.packedGroup 6 0x1bfc36181250c220a3c1ec85b30b6201ec90983070e3a04a403586c50c7e17fc2924033800601dc017801b051e0f641bf8003004208cc10891f50df61e8c37f86cf0036093c0068753136e050c04a890f067a019492b402d9eba3d7c7264029814e391c5c18eea8027000c00d82908007253c0098003005210d401e40298006004c4a7822f044a10d471a879d1e21000e4a780030042004c67482251c5208bc771802f20ba082c37c86ad0bba3b9a009c22f002600842ca86ff0eb2000c5b8843516f1004e014828b0042004c0d9800319d6006c65e85bf0c9208bc4018ce68027004c01791f50dfe1d641c78b70802708bc00980290192011400182dd07c20cd2009c013079600a4145802d000600bc8fa86f90d5a1bec3d186f70eba1c0c1128033006a3b94769856d1ecd00d628f801b017e178c7158d4f07163b545d580cb043100ce0cd8e1d0bba281a009c02d00520a2c001802f23ea1bec3d186fd0e821bdc381851f129e0afc00d8225002600cc2f18e2b1dc2353c5d587d30c7a0654772821900a6236a019c003129e0fac014828b0cb6006c3248f67025215ac1fe82fd20be02a422a401387d6196c00d84fb112a04a40098e3e805b00bc8fa86fb0f461bf43d480290516147c001894f004200b41e58b7919b2012c7ad8f6709e215b41a885d6805b00a41458003129e006c01083eb03520fcc46184548053000c11782250392008442e8021007647d437c86ad0052052c42c851f07262e443dd40299b521adc2ee8d8080070f74016822500ee0b744a782bf004200a40d980c5195e341c641851f006601246848003083e33f41e88adf0e0e33d2001c0211a1219242ca86fb0f461bf43a086ff0d9e00d428f801b197e2eac68081950f9e01d400180b9062e13b48528738818b00844a7802d0052006c2b986ff0dfa1b3c3a080c52362321466083d90366340c0ca8b2304da33dc18a82e505ce442465c40c5929e00b401485730df61e8c1ec802103660f2403e80bf9ece1924278880280eb008410786db1a0900a6016894f005e00a410386ff0d9e01d41ec80771ac2066c7858b2307923bf203ac3d900ee00a4016819b005e081c03a86fb0f4602fc1e48068817f01dc7b3856d08620f2477c40759aba10c46b140699e1a029c77f402987b201a461286f90d5a00b4112894f003601d40148e2f1c2638d42df864b100500a61c9802908f6189a03ace230bba3b1a034c3d9184a1be435686fb0f461bfc36186f70eba1c0c3548519005e00b4112894f057e196c03480750d960e4c61a80bf018a38c41e482191df6032e56b83b4818b3d9c30184ed09b502fe0178c250dee1aa437c86ad0dfe1b0c28c8c3507261bec36587a30dfa1d043d487030db6065432691a7062e405409490a509e20e5410c89bb1c5901d6017807700420dd41e48075014e3b0417f8e2080eb3ae417f8e1e80d3196c61286f90d5a1bec3d186ff0d861bdc3548519005e01a41c98c35017e0f2403a40bf9abe0bfc69640758c9a03d409483951aa101a669485dd1a89014e85283168067006c149802d849e00b41458021006610cc1ec8d0480670a2c0168439004210c41ec8c96805b01dc4a7828b005a00cc6dc84391e2100ce0168077129e0a2c0108f13041a1be435686ff0d8608940198e3506961ada019c43900d100b603b894f05160084789820d0dfe1b0c3f1822505ba0b7c00d803300ea178c7198d630d6e014c0a580eb005a11dc9178839021d01d6019828b087201dc21883d91b6900ce14580bf0d6e089403b894f00423c4c10686ff0d861be4356807507b20f2401983930296189c71840bf85160084789843900ee253c10686f90d5a0a2c11285dd08620f646c1407580ea1adc1a58d2e80eb10e403a40338dfe1b3c0538033048e394205acbc3075200fa048c3950ea501f6010803d190e34140538cf880eb177468740698bba361200fcb83014e393200dc01b07ba007a00dc01b05a201d422a80a5003e0a1c0348197241e258c8d5406987b2007a032c0cd01a202d2026c3e90365011e13e81c68037007c1ed801f07ba007c03b8021046601f4062883b0fc603dc024801b059201d412a80a5012208fc83c88ad009a01940a280471631019603b8021046601a4032883b001a136421e924703ee1884240919b016e312a03ec01f00ee0314024801b004208cc03a821d05660ac426980c1011e01dc41d87e3059200bc10386ff0d8600841198211001a0ccc12a80f9046a016c0748145008e04548b8807d019a014412e871f1f1206fc3a28341017e1f84370818b0ec902fe06a81d48037007c1ee801f00ea02fc14a80cb0036012403b80210466095417a823f040a08841c2846702120d0c0f8835908c904260108521004207d40238359007d006e03b80210466239c28085050446006c1ee905e8197007c03b8075017e0a5407b8049004208cc13b821d05660ac426980cb0f8e2a5407cc0210f8e095423481f109b1032e0248077004208cc10e84d30182012403b802104660874269825508d2032c1a180e9946e1192065c04900ee0084119821d09a6095412182970fc6082437e873303ea051416687e112220c0432d40c580ea0a5205fc01f017b01dc308409d809219c2048c8e7119e14045dc407584a2007c03b828500420a241838319064a0c8c006861102ba)))) (q (q (q (ReplayFast.packedGroup 6 0x41c60f885107ba194a004c02105ba0b7c15f800904aa08d4009801b005b135c8fc401f824a252405b8a1480370134006801b05f24664912830f214a120200dc0030a8200341ff801b191231dc0c8801f09060e1c56b8a28803f04a450f8949081a285200dc393002b04a423d83568027095411a800d05a20b7c15f8033005a003e26b84648013008416e82d105be089415f8285064a091c18c80150006146c2a0801b0026052c00780090726359c6b586b703fa15bc47285352205006e001801e802b003400a8025019a0ccc4cd81ad13e226fc4fa89d7139214242d3868d054a0a8c0be4015860e006c006803d024a26544e68015206900f6001865307260f645f581ae802b009405981251046265440f80151399008616e8225004200f412484030096013420180c106b60f841fe86c700ce196c16f885702f6095c456404b85be02cc15f800d004a033405683fd0d8e038c1af86d31e561db43a58341031900f601082dd001a0b7c15f8673046a100c01e8c4b2336429423d8364807b0b7c15f8039804a00d60f089d28067000c063402d80060ccc012802d06da236424688e30b66169c8528f9d13b226cc38e86410bbe1492016c025132642944cc402185ba091c127840303ea0d6c19280208037000c00d402185be1a94001883107fa0d641ca83c91e42174422782990efe3f2c28684590a161f6a00fcc89087232aa00dcca70c0632aa009c0030a82052c0a4400f8006371c21c8d688013000c2298d7a8007007c01a8021002601dc8a3822902c2082c37b8703000600241cd802c8013000c1bf92288007000c00d80130452003c0c2828f00420024305832300660ffc0c082131f06045a019c01b0006004c03b800f045200848a3816104161bf439986ff0eb21bdc3ae80090c160c7420283cb009600cc23c843508ee178c8868cb0806700e4674400f8036000c009828f048e01dc1148021228e058410586f70e0600b437f8759052204142a58009245200cc058800f22a232d2017c11b02260364037402d80060084004860b003632b465e830519bd004e001802f0006008411980090036004c01e888b0dee1bfc3ae8759005a0dfc444804b80420fb41f98b7119d217ac63e402d8026000c010802d046500f600180210466006c04880138042004c8a3888b03521bfc3ac8b71004206a400180090c16337c3858ce68027004c0248003003600341e483d9007a012c1ac828f00120084001800d0c16006c183832306320c9412387e30c2201f415c82090c0e034c37e814519ca1ac404988ee8097002401080030c16006c147861100fa0c1c303806a807b008404a8431136d00ee08d85a28013002401ac003005f006c312402d80361d4a004c01f001100a611180c10185007e001801b1719002600f802f0006006c01480090452058410586ff0dfa1d64399802d16e2007c00d8003005e058410586fd0e660e3c016ce851cc238a40168ee68067000c00d802119e248a40194009803e00bc001801b0042417432a820b24521bdc37f86f91d0a39846a68ee3029e302430487230d861b3c356807f000e0024027805109ce415431984eb01c202e413983670a621ecc90e40339d0a398476783051c5100a60198395001a006c001828f064a0c641918033060e01dc308801f08da00bc0108233040e1bfc367821103f200a4032803515822c6c48f8a330806179458b4035a4aa1a3401d40338036000c147830700ee184400f846d004208cc0068753159201aa014c01f0952006c001828f060e00842fb8d3f0ae2035a00fc00300360a3c1278029064a0c1c123800d003e48a4019803d0452014c00182290c22007c00d8021006a0ea41fe8888806b084400f800d066600bc8fa86ff0d861bdc28f8003003607e409281290ea601ac34e85a70b1201ec01a854d0e3a0f2c41a878d0bb61864292403d805e47d437e873300060084119804b0a9600f2019d229005e47d437e87330dfe1b0c28f8003183a00cc6a78d31218e08a44b2814f06e2013c03f90590c65014e01e8e42806b0fac41583ab24a60d8a014c24f003e0c1c01791f50dfa1ccc0018247001a00a42a58229006a00f41c7804b803639147078e39005a38f201ec02f23ea1bfc367806506661bec3d186f70e063d0c28f90e321d23d742478db30c3a05a42d38f390d1a03843d585a91f121cdc13190bb05d214dc8514035805e47d437e873300060e3c019c01b1a9e34ac69b8d33005b181c0a7910c80530dfc001801b004208cc3a981a8803f00a4019800300360a3c001802100ee00341198211005e47d437d87a30dfe1b0c183824f048e184401a803d00ee000c3088021001a147c1ec83c9080600b4034805b0b4e007c14086c51fe22b8201ec02f00060494035807b0e2e183a01ac6fd0e661bfc3618d3d0dc222940a78d5507ce0b32014c0330006006c01a828f0036000c0108077046602440068307064a093c12380288077000c010898b0c2a2ba2014c003004201dc01791f50df21ab437d87a30a3e0f641e4840307fa016c0148f5d0b22451472586471c9100a60018611004208cc108802f23ea1bfc361807b0e3e3e243b887450f9200a48de89711f922b52014c003005e47d437d87a30dfe1b3c37086c500ca029c014901b06c500d6001802100ee0034199801b006608cc108802f23ea) (ReplayFast.packedGroup 6 0x100c25291770ff5013e1148006807b0dfc01dc061004b24640124035800e15842b282290036005c147800700ee3394233802d91e601e2015c66300f10096028804d00820a3c14a864908763cfc029856d007a10a40de804e8037001c03b80170ace00941918319064a00ac0068229051200cc00d8d8701320ad4336867d0386074c1908078805700940898017064a093c123800700ee159c47f8565045201e401586a5005a04cc311810b006a11341fc83ae806b04dc0c983c5046d00b61fe86f48057046c7c18feb007645b41e08338804b001c007c077001d005e117800680270a2c3084007800e0bac01a400788060bac00b802b00b20034003802500e20e74009802c80b300ac06482eb00120164201805b002e001c12a8235001a08cc10883fd02be3e243a28341189500ae175802a8007000c31c407f8006075a03ec00307c901ee0018f2280f3000c46a40758006194a037c003104901ae001859680d3000c5a5406780064642032c0031e6901860018dce80ab000c6ec40538006375a028c0031b99013e0018dd4809b000c6ed404b800636fa023c0031b8101160018e048083000c6ee403d8006374a01bc0031bd100c60018de2805b032433982350062100c0f3402b804a02241138009000e00ac08f805900e2003401684d703ea0ff41aa40318ebe1c44496402b800600941d182270012005c146802b04921734215402d816624b448e824d1e4a3cac3c28403208e1fea015c003051a0e8c339875111e610aa012c02b001208cc003801706fe0094124802d00620ea405a80610a9200dc31780a101522bcc1f58141034900de41e9247051a08e404f82b30d4a13dc9218269088100c60019247052a0f9411a823304220034018821d146a18bc11f82431e4207c410a827080631d7c496824d1f3a1a3438f91230f0e19347f484030ff500b60048025049200ac119800d000e005c1bf84d9075200c405a80610a920a54016803709ae140c8848af307fa0fac13a814101fe039a01bc00904660dfc05a8017005100b6001807903661a5c6f38d1f006e229c0f78609043500a60018b4b2476210a012c02b001208cc003801706fe19cc01683a9016a01842a480c9000605fc05680090466084400680250b2e01141e7852d005100de0a781b2804b02cc01280cd01c61b4c7c487c304c6197c16389d5138e0c24814402d802e00f2015c003001237646ed851304660034003801706fe010411a82491a3a00dc0c3802b1b9e018421b85470dba023c317402b800637646ed8513072a000c3058d1d005637646e8802d18963c848cd8443214a0672016c00320e60c4401640378006002400b80070082092468e82351bb2182c006837f09b2373c01b88a7214a15ea020c6730192000c6ed8dc30ade19cc6e6860b04660dfc01e83a91b9e2f0c0bf88050c76100c42b403d87ba19ca01cc00300f21a5c6f381791a3d001e004808b000e0dfc01c8233016a018409d80c1002e19cc121852d05d900e61ee8009002e000c1478673011603bc089823300920f941ca803904ee011c11f822106b2026a01cc003169648140678842800f002400b8039000601641d4800d0c1605141bf8dcd1bb2376c119905d1b9e2f0c48c8f8f182607bc1a987c7019a1d6c2d385b3000e014402d87f30da2038c14f904e805b2d2c016403987ba00240a28059072a008200bc247049e005c0048059007200f40208227107600341fb8319064a0c1c08f80d2807b005c00481028073022c00bc325002d00d600486108067000c6e784351bb900b6001860b1bb237441d98dd48043000c3058dd91a3a37745158dd0802f005c004837c803f000c3058dd100aa373a00dc30701a5005e191800300122d2c28d8319049e091c00b82890036100c0fa801f1b0e3c8200fc23317860ea402483fd01e5006e0018233028a046c089801b0ffe007c13a820111121524036892507860eac26686b91ead007e1568003194a348c7018bb71be9006e1198f8300760f24414401781de000c2cb829104ca06b200ac003100e194a009d0991e41003e00188308017000c2104009845a0024145800f0036004c16f81450516005406480450016215c8a780171e41002e064828711ee002a00ac2df05160afc12a823508f611d45b7401380120a2c00d800f028a0b7c11284d70806004c12480c9141a05ec54a401384aa004c019847909ae0052009c003093a004a00dc0030d2e10d46f4401380060f940cd86971b8221340188344801f0a2c15f801f001e0b7c16e8025244a003405b8125066211f44f6400f803e0a2c26b800f0492032416f82dd005a004c006400f89ae007c14582bf04aa08d400682df05ba003c00d802d004200ce83984c703ee0ffc2c18bc107d500b6001849d109a278a010cae711b2154c1b6401f8806007c06482dd0095007e201828b057e095411a82df05ba00e200dc0031c0e0d24704400f804a27cc85289d88013002400d80c90222003416883f7142208d400784a505be0afc8fc919b18960ab485287cd07fa0d7c56b897c8037002416882df057e03241fb82350222009401a800f864620cc0e281f101f60a4a004c2bf05ba02cc16f82d1001a0084004824f0492003c001824f009a00341ee8653003e00b40568129077a0c3c4b68a891596049c130400f8066003c009c003015a)) (q (ReplayFast.packedGroup 5 0x339423381d1003f04942d382811fe22b3200bc563001207cc8e9832f01820f2c12f89248023000400580090026001c08c84c9046600441dc80050156074401883e1007100460f980110d1500060058009000e008c00b801f046203b403b80010b8a01e2010c60b071e018200fc0170452001c11880770046002c004801f000a00848a79163007e00ea010c0070012002c0118017046208a400f800500ee04a403f8025007e0b642bb401f84de01dc08c814509ae3e0c09485c50ff200fc16b877905da30b40e8851100fe06cc3748046802f008c005811b023200240038017044e020c425805f02a6021400284d724ca166c2d0889d07fe0f7c7e1866b1e2e080c188842522d601bc01f81d100a1005e0118017049601d200bc0090466008c006800b0236044c0038021000a009c00b801f026a08749098623005a14b42f38243018221aa016c00501ba468c04e401f800a33941198145178600fc02a804d0aee144c20291e1003e405c3924017846604640a28007002e03c40e840278d2a066c02886090079008611981451f061f1c0139019007e0f8c0104023801604140a28009000e0c1c128824f064a0a240118077046208a40b08fd3008200b2017c119080a00bc1df808d07d50106137807719ca019c92180410d4a05d42138078808307cc7c1841a805b00fc305804b0dd2019200bc129002e00fc026804107b2191c029402380160a24192824f048e0944183800d02360464004800700d200b40fd87ff007a013c041884b00be054c011806f011a05d2011c02309f219bc1ec80fd00f60112027c2330ea6000a01ec125006b2b442258978805b002c004806905120c9418c824f04a2003408c8105000e07cc1978011004e089c0518fd3005a00d403c83eb00de0fd42d640358146017c08d8113023200d40398071060e0f642ea8093157900d601184f909ea1c947dd820307fe19d48c7402d824a2b440948a2515722a742d381cc804f07cc0a28ce504661f1c19b8ab1002d002e004800b0529005e82e8233178606a400b400b8012009c005402b88be11c456c898108962c32013c79102b9005e01f801e8017005c18c800902ba089c005401b80aa0e3402b400b800e0a440ae800b0272458c19d80270cfa0402005d0f10015005e18c824f048e002400b8227052223cc04380df032d005e00481f30102001c0f281570eee04c48e24009929e08bc0044007802e08c40034017802e001c00d804f00ee00ac91d802d051d00ae01a8249002e001c00d807700560a3a01ac017000e159c00d803505d601dc01e800d0ebe169c49685650ac20a3c2a58255014a223c45084a31122) (ReplayFast.packedGroup 4 0x140008009000e003c00a807500ce008400c800b07fe060200cc00f001200142f78097002f00644734015846201bc03190a10529003e00284d7001a00040048007060e091c12883190646003c03a80670042005406983ff08a1005610986d5012e060428e83f304d5003e18384d700e208c4113801b00de003c008c0d31f5627aa007c6a30705002e6198401042e239a002c011001600240008295051e03dc54a800b107601dc004828f027a157c3ca800504aa228403c400b860e002c00081e7000a00340048007182e0c8c007802500d6004c2a583b9003d003e000832303ea0c640028c17002e091c12780090daa002c003802700ee019c133840502ea212428e800f05120e6400e801521a9009e1198bc30005005e0048016804b0494011c9330c2a273200bc13d0c2100562b1855f000a13341e5850b081e09ac28e4011800e0004232400b8002001c021400180161e44000400b8002002c0048017002a08a4008816f1806158c2af84c9100e046c08c8ce50156239c47980ae8023001c0058017000a091c00084c9100e00541148011049e00bc1838563001a002436a8267080a0fcc424810b0816036c344802a802b004400a8000802f0044000800b002e0052008c00b0002004400b8007023213241dc81a30ac6157c006854b0012))) (q (q (ReplayFast.packedGroup 3 0x18742d4400b801223e418380070006049400680010012002c03580228017003c0038003007e00241138fab0015003e0028009042621e2005c00910f1000e0058077000a135c00680010012001c0078011051e01f400a80030466009c036827701ca03240f540158016004403e800700120034002800f00ee000403888b5003600541ee84c707ee216c2ad401589ae00a410b81068023001c004800d000a002c007807709ae00041838319064600440248289009e01c411380bb00360a9c0694011801e01dc26b8011009e01ac132806903590046183800f00ee135c03882270022006a007c0770bde1e541ae80268017) (ReplayFast.packedGroup 2 0x1c001800b0002001426b8009007e04a4147923b04ca074401b860715a22ae440e8a248017002400285ef012e005c000c00700060014006800100120c64005803305120c1c09285a70666003c01f86a11b0e4284008806918663eec03c401180ba0492007c12509ae04a434685ef002643043c9854b0bb2)) (q (ReplayFast.packedGroup 1 0x2ae2005c007001200340028001017a01dc001812509ae04a4346830700d200d2000c0090066002c00180050012001c01f800103e2051c15080788003) (ReplayFast.packedGroup 0 0x1c00284d7000604a4004800100ee02f4005807d00d22b441ab830b1412))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25356 : (runProg 6 (evenMask 217) (s25356,get4 s25356 0) p25356).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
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
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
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
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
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
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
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
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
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
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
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
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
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
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2529 := (m.upC 48 1 [49, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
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
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2718 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2982 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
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
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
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
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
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
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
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
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3903 := (m.poolC true [13] [16, 32] 1 0 (by decide))
  have Z3930 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z3931 := (m.poolC true [31] [16, 32] 1 0 (by decide))
  have Z3943 := (m.poolC true [38] [16, 32] 1 0 (by decide))
  have Z3959 := (m.poolC true [47] [16, 32] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [16, 32] 1 0 (by decide))
  have Z3971 := (m.poolC true [61] [16, 32] 1 0 (by decide))
  have Z3973 := (m.poolC true [7, 11] [16] 0 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4081 := (m.poolC true [11, 35] [16] 0 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4325 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4329 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4331 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4353 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4357 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4359 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4363 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4545 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4577 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4582 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4585 := (m.poolC true [35, 61] [16] 0 0 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5939 := (m.poolC false [45] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6453 := (m.poolC false [27, 33] [30] 0 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6477 := (m.poolC false [27, 45] [30] 0 0 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 45] [30] 1 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [20, 34, 45] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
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
  have Z7652 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 40] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h42 h44 h82 h84 h86 h88 h90 h102 h104 h106 h122
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u22 := (R u86 Z1076 86)
  have u24 := (R u88 Z1182 88)
  have u87 := (R u88 (R u86 (R u84 Z1209 84) 86) 88)
  have u96 := (R u88 (R u86 (R u84 Z1219 84) 86) 88)
  have u72 := (R u88 (R u86 (R u84 Z1220 84) 86) 88)
  have u120 := (R u88 (R u86 (R u84 Z1221 84) 86) 88)
  have u26 := (R u90 Z1288 90)
  have u38 := (R u102 Z1924 102)
  have u40 := (R u104 Z2030 104)
  have u108 := (R u44 Z2242 44)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s25356 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4030 u72 72),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u113 (R u65 Z853 65) 113),(R (R Z5099 u87 87) u120 120),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u104 Z2061 104),(R Z6490 u122 122),(R u104 Z2061 104),(R u104 Z2061 104)⟩,⟨Z3080,(R (R Z7282 u82 82) u122 122),Z3080,Z3080⟩⟩,⟨⟨(R Z167 u20 20),(R Z4366 u87 87),(R Z167 u20 20),(R Z167 u20 20)⟩,⟨Z1277,(R Z5587 u96 96),Z1277,Z1277⟩,⟨(R u44 Z2261 44),Z6727,(R u44 Z2261 44),(R u44 Z2261 44)⟩,⟨(R u127 Z3259 127),Z7648,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u65 Z450 65),Z4680,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1496,Z5785,Z1496,Z1496⟩,⟨(R u113 Z2531 113),Z6878,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3496,(R Z7817 u122 122),Z3496,Z3496⟩⟩,⟨⟨(R u79 Z659 79),(R Z4890 u72 72),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u44 Z1820 44),(R Z6168 u122 122),(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨(R u113 Z2744 113),Z7058,(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3758⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4082,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u84 Z953 84),Z5153,(R u84 Z953 84),(R u84 Z953 84)⟩,⟨(R u44 (R u42 Z2140 42) 44),Z6562,(R u44 (R u42 Z2140 42) 44),(R u44 (R u42 Z2140 42) 44)⟩,⟨(R u63 Z3137 63),Z7349,(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u65 Z232 65),Z4498,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1350,Z5630,Z1350,Z1350⟩,⟨Z2345,(R Z6754 u82 82),Z2345,Z2345⟩,⟨(R u127 Z3293 127),(R Z7684 u122 122),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨Z512,(R Z4724 u120 120),Z512,Z512⟩,⟨(R u86 Z1535 86),Z5954,(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨(R u49 Z2549 49),(R Z6907 u82 82),(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3543⟩,⟨⟨Z704,(R Z4954 u87 87),Z704,Z704⟩,⟨(R u104 Z1856 104),(R Z6222 u82 82),(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨(R u102 (R u86 Z2798 86) 102),(R Z7127 u122 122),(R u102 (R u86 Z2798 86) 102),(R u102 (R u86 Z2798 86) 102)⟩,Z3811⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4130 u87 87),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u86 Z1058 86),(R Z5441 u87 87),(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨(R u42 Z2156 42),Z6616,(R u42 Z2156 42),(R u42 Z2156 42)⟩,⟨Z3186,Z7441,Z3186,Z3186⟩⟩,⟨⟨(R u102 (R u86 Z283 86) 102),(R Z4540 u96 96),(R u102 (R u86 Z283 86) 102),(R u102 (R u86 Z283 86) 102)⟩,⟨Z1400,(R Z5705 u120 120),Z1400,Z1400⟩,⟨(R u102 Z2382 102),Z6816,(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨Z3353,(R Z7729 u122 122),Z3353,Z3353⟩⟩,⟨⟨(R u79 Z557 79),(R Z4750 u72 72),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R Z1631 u24 24),(R Z6034 u82 82),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u113 Z2632 113),(R Z6981 u122 122),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3602⟩,⟨⟨(R u79 Z742 79),Z4990,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u102 Z1906 102),Z6282,(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u49 Z2927 49),(R Z7177 u82 82),(R u49 Z2927 49),(R u49 Z2927 49)⟩,Z3873⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4326 u87 87) u96 96),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1153 u24 24),(R Z5467 u87 87),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R u44 (R u42 Z2245 42) 44),(R Z6698 u122 122),(R u44 (R u42 Z2245 42) 44),(R u44 (R u42 Z2245 42) 44)⟩,⟨(R u63 Z3237 63),Z7595,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z364,(R Z4579 u120 120),Z364,Z364⟩,⟨(R u90 Z1436 90),(R Z5748 u96 96),(R u90 Z1436 90),(R u90 Z1436 90)⟩,⟨(R Z2478 u40 40),Z6840,(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨Z3451,(R Z7765 u122 122),Z3451,Z3451⟩⟩,⟨⟨(R Z617 u108 108),(R (R Z4827 u72 72) u96 96),(R Z617 u108 108),(R Z617 u108 108)⟩,⟨Z1770,(R Z6099 u122 122),Z1770,Z1770⟩,⟨(R u84 Z2683 84),Z7034,(R u84 Z2683 84),(R u84 Z2683 84)⟩,Z3649⟩,⟨⟨(R u15 Z762 15),(R Z5018 u120 120),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u104 (R u102 Z1965 102) 104),Z6402,(R u104 (R u102 Z1965 102) 104),(R u104 (R u102 Z1965 102) 104)⟩,⟨(R u63 Z3030 63),(R Z7239 u82 82),(R u63 Z3030 63),(R u63 Z3030 63)⟩,(R Z3963 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z4042 u72 72),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R (R (R Z886 u20 20) u22 22) u26 26),Z5117,(R (R (R Z886 u20 20) u22 22) u26 26),(R (R (R Z886 u20 20) u22 22) u26 26)⟩,⟨(R u42 Z2084 42),(R Z6530 u122 122),(R u42 Z2084 42),(R u42 Z2084 42)⟩,⟨(R u44 Z3091 44),(R (R Z7291 u82 82) u122 122),(R u44 Z3091 44),(R u44 Z3091 44)⟩⟩,⟨⟨(R u84 Z183 84),Z4432,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R u90 Z1320 90),(R Z5598 u96 96),(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨Z2303,(R Z6731 u82 82),Z2303,Z2303⟩,⟨Z3264,Z7652,Z3264,Z3264⟩⟩,⟨⟨(R u42 Z466 42),Z4692,(R u42 Z466 42),(R u42 Z466 42)⟩,⟨Z1503,Z5853,Z1503,Z1503⟩,⟨(R u113 Z2536 113),(R Z6882 u122 122),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3505,(R Z7842 u122 122),Z3505,Z3505⟩⟩,⟨⟨Z676,(R (R Z4901 u72 72) u120 120),Z676,Z676⟩,⟨(R u44 Z1827 44),(R Z6186 u82 82),(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨Z2755,Z7107,Z2755,Z2755⟩,Z3763⟩⟩,⟨⟨⟨Z35,Z4098,Z35,Z35⟩,⟨(R u88 (R u84 Z1003 84) 88),Z5170,(R u88 (R u84 Z1003 84) 88),(R u88 (R u84 Z1003 84) 88)⟩,⟨(R u42 Z2144 42),(R Z6567 u122 122),(R u42 Z2144 42),(R u42 Z2144 42)⟩,⟨(R u127 Z3152 127),Z7360,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u65 Z239 65),Z4510,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1361,Z5652,Z1361,Z1361⟩,⟨Z2351,(R Z6762 u82 82),Z2351,Z2351⟩,⟨Z3318,Z7691,Z3318,Z3318⟩⟩,⟨⟨(R u15 Z519 15),(R Z4733 u72 72),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u86 Z1546 86),Z5986,(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨(R u113 Z2570 113),Z6921,(R u113 Z2570 113),(R u113 Z2570 113)⟩,Z3559⟩,⟨⟨Z718,(R Z4962 u87 87),Z718,Z718⟩,⟨(R Z1868 u108 108),(R (R Z6231 u82 82) u122 122),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u63 Z2824 63),Z7134,(R u63 Z2824 63),(R u63 Z2824 63)⟩,Z3823⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4150,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u88 (R u86 Z1105 86) 88),(R Z5450 u87 87),(R u88 (R u86 Z1105 86) 88),(R u88 (R u86 Z1105 86) 88)⟩,⟨(R u44 Z2198 44),(R Z6627 u122 122),(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨Z3195,Z7457,Z3195,Z3195⟩⟩,⟨⟨(R u102 (R u86 Z293 86) 102),(R Z4546 u96 96),(R u102 (R u86 Z293 86) 102),(R u102 (R u86 Z293 86) 102)⟩,⟨(R (R Z1415 u20 20) u26 26),(R Z5711 u96 96),(R (R Z1415 u20 20) u26 26),(R (R Z1415 u20 20) u26 26)⟩,⟨Z2390,Z6821,Z2390,Z2390⟩,⟨Z3373,Z7733,Z3373,Z3373⟩⟩,⟨⟨Z579,(R Z4758 u72 72),Z579,Z579⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6054,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2636 113),Z6995,(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3616⟩,⟨⟨(R u79 Z746 79),Z5000,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u104 (R u102 Z1951 102) 104),Z6298,(R u104 (R u102 Z1951 102) 104),(R u104 (R u102 Z1951 102) 104)⟩,⟨(R u113 Z2953 113),(R Z7216 u82 82),(R u113 Z2953 113),(R u113 Z2953 113)⟩,Z3880⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4331 u87 87),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1248,(R Z5483 u87 87),Z1248,Z1248⟩,⟨(R u44 Z2249 44),(R Z6706 u122 122),(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨(R u63 Z3247 63),(R Z7622 u122 122),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z406,Z4585,Z406,Z406⟩,⟨Z1464,(R Z5752 u96 96),Z1464,Z1464⟩,⟨(R u49 Z2510 49),Z6846,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3458,Z7770,Z3458,Z3458⟩⟩,⟨⟨(R u15 Z621 15),(R (R Z4846 u72 72) u120 120),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1796,Z6112,Z1796,Z1796⟩,⟨(R Z2694 u120 120),(R Z7038 u82 82),(R Z2694 u120 120),(R Z2694 u120 120)⟩,Z3668⟩,⟨⟨(R u15 Z766 15),Z5043,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u102 Z1969 102),Z6434,(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R u127 Z3045 127),(R (R Z7247 u82 82) u122 122),(R u127 Z3045 127),(R u127 Z3045 127)⟩,(R Z3975 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4070,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z917,(R Z5135 u120 120),Z917,Z917⟩,⟨(R Z2130 u106 106),Z6539,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R (R Z3121 u108 108) u122 122),Z7321,(R (R Z3121 u108 108) u122 122),(R (R Z3121 u108 108) u122 122)⟩⟩,⟨⟨(R u1 Z195 1),(R Z4458 u120 120),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R (R u90 (R Z1338 u82 82) 90) u122 122),(R (R Z5605 u96 96) u120 120),(R (R u90 (R Z1338 u82 82) 90) u122 122),(R (R u90 (R Z1338 u82 82) 90) u122 122)⟩,⟨Z2326,Z6738,Z2326,Z2326⟩,⟨(R u63 Z3268 63),(R Z7659 u122 122),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨Z486,(R Z4710 u120 120),Z486,Z486⟩,⟨(R (R Z1521 u22 22) u26 26),Z5864,(R (R Z1521 u22 22) u26 26),(R (R Z1521 u22 22) u26 26)⟩,⟨Z2541,Z6889,Z2541,Z2541⟩,⟨Z3521,(R Z7852 u122 122),Z3521,Z3521⟩⟩,⟨⟨Z688,Z4909,Z688,Z688⟩,⟨Z1834,(R Z6196 u82 82),Z1834,Z1834⟩,⟨(R (R Z2777 u22 22) u38 38),Z7115,(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩,Z3769⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4108,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u88 (R u84 Z1015 84) 88),Z5189,(R u88 (R u84 Z1015 84) 88),(R u88 (R u84 Z1015 84) 88)⟩,⟨(R u44 (R u42 Z2148 42) 44),Z6588,(R u44 (R u42 Z2148 42) 44),(R u44 (R u42 Z2148 42) 44)⟩,⟨(R u127 Z3163 127),(R Z7394 u122 122),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z258,(R Z4516 u96 96),Z258,Z258⟩,⟨Z1381,(R Z5659 u96 96),Z1381,Z1381⟩,⟨Z2358,(R Z6778 u122 122),Z2358,Z2358⟩,⟨Z3323,(R Z7696 u122 122),Z3323,Z3323⟩⟩,⟨⟨(R u79 Z539 79),(R (R Z4740 u72 72) u96 96),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z6006,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2595 49),Z6936,(R u49 Z2595 49),(R u49 Z2595 49)⟩,Z3582⟩,⟨⟨Z722,Z4979,Z722,Z722⟩,⟨(R Z1892 u38 38),Z6246,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨Z2860,Z7159,Z2860,Z2860⟩,Z3830⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4170,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u88 (R u86 Z1117 86) 88),(R (R Z5454 u87 87) u96 96),(R u88 (R u86 Z1117 86) 88),(R u88 (R u86 Z1117 86) 88)⟩,⟨Z2235,Z6664,Z2235,Z2235⟩,⟨Z3201,(R Z7467 u122 122),Z3201,Z3201⟩⟩,⟨⟨(R u15 Z314 15),(R Z4552 u96 96),(R u15 Z314 15),(R u15 Z314 15)⟩,⟨(R u90 (R u84 Z1422 84) 90),(R Z5715 u96 96),(R u90 (R u84 Z1422 84) 90),(R u90 (R u84 Z1422 84) 90)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6829,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3380,(R Z7740 u122 122),Z3380,Z3380⟩⟩,⟨⟨Z593,(R (R Z4801 u72 72) u87 87),Z593,Z593⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6070,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2659,Z7001,Z2659,Z2659⟩,Z3620⟩,⟨⟨(R u79 Z750 79),(R Z5007 u96 96),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u102 Z1955 102),Z6312,(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R Z2961 u122 122),(R Z7229 u82 82),(R Z2961 u122 122),(R Z2961 u122 122)⟩,Z3885⟩⟩,⟨⟨⟨Z141,(R Z4354 u87 87),Z141,Z141⟩,⟨(R Z1259 u26 26),(R Z5497 u87 87),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨(R u44 (R u42 Z2253 42) 44),(R Z6711 u122 122),(R u44 (R u42 Z2253 42) 44),(R u44 (R u42 Z2253 42) 44)⟩,⟨(R u127 Z3251 127),Z7633,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u1 Z423 1),Z4628,(R u1 Z423 1),(R u1 Z423 1)⟩,⟨Z1471,(R Z5776 u120 120),Z1471,Z1471⟩,⟨(R u49 Z2518 49),Z6854,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3464,Z7792,Z3464,Z3464⟩⟩,⟨⟨(R u15 Z634 15),(R (R Z4857 u72 72) u96 96),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1809,Z6136,Z1809,Z1809⟩,⟨(R u49 Z2713 49),(R Z7043 u82 82),(R u49 Z2713 49),(R u49 Z2713 49)⟩,Z3686⟩,⟨⟨(R u79 Z788 79),(R Z5054 u120 120),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R Z2002 u40 40),Z6450,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u127 Z3056 127),(R Z7255 u82 82),(R u127 Z3056 127),(R u127 Z3056 127)⟩,(R Z4002 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4078 u96 96),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z940 u20 20),(R Z5144 u96 96),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z2135,Z6555,Z2135,Z2135⟩,⟨(R u63 Z3125 63),Z7333,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u1 Z213 1),(R Z4472 u96 96),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1343,Z5613,Z1343,Z1343⟩,⟨Z2340,Z6746,Z2340,Z2340⟩,⟨(R u63 Z3272 63),Z7674,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u90 Z497 90),Z4718,(R u90 Z497 90),(R u90 Z497 90)⟩,⟨(R u90 (R u86 Z1531 86) 90),Z5871,(R u90 (R u86 Z1531 86) 90),(R u90 (R u86 Z1531 86) 90)⟩,⟨(R u49 Z2545 49),Z6897,(R u49 Z2545 49),(R u49 Z2545 49)⟩,Z3538⟩,⟨⟨Z693,(R Z4918 u120 120),Z693,Z693⟩,⟨Z1848,(R Z6212 u82 82),Z1848,Z1848⟩,⟨(R u86 Z2788 86),Z7120,(R u86 Z2788 86),(R u86 Z2788 86)⟩,Z3794⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4115,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1044 u22 22),(R (R Z5432 u87 87) u96 96),(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨(R u44 (R u42 Z2152 42) 44),(R Z6599 u122 122),(R u44 (R u42 Z2152 42) 44),(R u44 (R u42 Z2152 42) 44)⟩,⟨Z3175,Z7413,Z3175,Z3175⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),(R Z4532 u96 96),(R (R Z272 u22 22) u38 38),(R (R Z272 u22 22) u38 38)⟩,⟨Z1390,Z5670,Z1390,Z1390⟩,⟨(R u42 Z2367 42),Z6791,(R u42 Z2367 42),(R u42 Z2367 42)⟩,⟨Z3327,(R Z7711 u122 122),Z3327,Z3327⟩⟩,⟨⟨(R u79 Z550 79),(R Z4746 u72 72),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R Z1627 u24 24),Z6022,(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u49 Z2610 49),Z6973,(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3591⟩,⟨⟨(R u15 Z731 15),Z4986,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1897,Z6262,Z1897,Z1897⟩,⟨Z2912,Z7170,Z2912,Z2912⟩,Z3854⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4184,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1142,(R (R (R Z5461 u87 87) u96 96) u120 120),Z1142,Z1142⟩,⟨(R Z2240 u108 108),(R Z6672 u122 122),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3227,(R Z7577 u122 122),Z3227,Z3227⟩⟩,⟨⟨(R u79 Z341 79),Z4574,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R u84 Z1429 84),(R Z5739 u96 96),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6836,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3397,Z7756,Z3397,Z3397⟩⟩,⟨⟨(R Z613 u108 108),(R (R Z4809 u72 72) u87 87),(R Z613 u108 108),(R Z613 u108 108)⟩,⟨(R u102 Z1750 102),Z6088,(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨(R Z2671 u20 20),(R Z7008 u122 122),(R Z2671 u20 20),(R Z2671 u20 20)⟩,Z3639⟩,⟨⟨(R u79 Z757 79),(R Z5011 u96 96),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u104 (R u102 Z1961 102) 104),Z6335,(R u104 (R u102 Z1961 102) 104),(R u104 (R u102 Z1961 102) 104)⟩,⟨Z3018,(R Z7235 u82 82),Z3018,Z3018⟩,(R Z3930 u96 96)⟩⟩,⟨⟨⟨(R Z162 u20 20),(R (R Z4358 u87 87) u120 120),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u90 Z1264 90),(R Z5505 u87 87),(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨(R u44 (R u42 Z2257 42) 44),Z6719,(R u44 (R u42 Z2257 42) 44),(R u44 (R u42 Z2257 42) 44)⟩,⟨(R u127 Z3255 127),(R Z7642 u122 122),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u65 Z441 65),Z4644,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1490,Z5781,Z1490,Z1490⟩,⟨(R u113 Z2527 113),(R Z6862 u122 122),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3489,Z7812,Z3489,Z3489⟩⟩,⟨⟨(R u79 Z648 79),(R Z4866 u72 72),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1814,Z6156,Z1814,Z1814⟩,⟨(R u113 Z2731 113),(R Z7050 u82 82),(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3738⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R (R Z5091 u87 87) u96 96),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z2015,Z6470,Z2015,Z2015⟩,⟨(R u127 Z3063 127),(R Z7263 u82 82),(R u127 Z3063 127),(R u127 Z3063 127)⟩,(R Z4012 u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4034 u72 72),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z5100 u87 87),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u104 (R u102 Z2067 102) 104),Z6494,(R u104 (R u102 Z2067 102) 104),(R u104 (R u102 Z2067 102) 104)⟩,⟨(R u44 Z3085 44),(R Z7287 u82 82),(R u44 Z3085 44),(R u44 Z3085 44)⟩⟩,⟨⟨(R u84 Z175 84),Z4422,(R u84 Z175 84),(R u84 Z175 84)⟩,⟨Z1287,Z5588,Z1287,Z1287⟩,⟨(R u44 Z2262 44),Z6728,(R u44 Z2262 44),(R u44 Z2262 44)⟩,⟨(R u127 Z3260 127),Z7649,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4682 u120 120),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1497,(R Z5786 u120 120),Z1497,Z1497⟩,⟨(R u113 Z2532 113),Z6879,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3498,Z7837,Z3498,Z3498⟩⟩,⟨⟨(R u79 Z660 79),(R Z4896 u72 72),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1821,(R Z6170 u82 82),Z1821,Z1821⟩,⟨(R u113 Z2745 113),Z7064,(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3759⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4083,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z969 u87 87),(R Z5154 u120 120),(R Z969 u87 87),(R Z969 u87 87)⟩,⟨(R u42 Z2141 42),Z6563,(R u42 Z2141 42),(R u42 Z2141 42)⟩,⟨(R u63 Z3139 63),Z7351,(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨(R u65 Z233 65),Z4500,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1355,Z5645,Z1355,Z1355⟩,⟨Z2347,(R Z6755 u82 82),Z2347,Z2347⟩,⟨(R u127 Z3296 127),Z7685,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R u15 Z513 15),(R Z4726 u120 120),(R u15 Z513 15),(R u15 Z513 15)⟩,⟨(R u90 (R u86 Z1543 86) 90),Z5960,(R u90 (R u86 Z1543 86) 90),(R u90 (R u86 Z1543 86) 90)⟩,⟨(R u49 Z2550 49),(R Z6913 u82 82),(R u49 Z2550 49),(R u49 Z2550 49)⟩,Z3553⟩,⟨⟨Z709,(R (R Z4955 u87 87) u96 96),Z709,Z709⟩,⟨(R u104 Z1857 104),(R Z6226 u82 82),(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R u102 (R u86 Z2799 86) 102),Z7129,(R u102 (R u86 Z2799 86) 102),(R u102 (R u86 Z2799 86) 102)⟩,Z3813⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4142,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u86 Z1059 86),(R (R Z5443 u87 87) u96 96),(R u86 Z1059 86),(R u86 Z1059 86)⟩,⟨Z2189,Z6618,Z2189,Z2189⟩,⟨Z3188,Z7450,Z3188,Z3188⟩⟩,⟨⟨(R u86 Z290 86),(R (R Z4542 u96 96) u120 120),(R u86 Z290 86),(R u86 Z290 86)⟩,⟨Z1401,(R Z5706 u120 120),Z1401,Z1401⟩,⟨(R u102 Z2383 102),(R Z6817 u122 122),(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨Z3357,Z7730,Z3357,Z3357⟩⟩,⟨⟨Z562,(R (R Z4753 u72 72) u87 87),Z562,Z562⟩,⟨Z1659,Z6038,Z1659,Z1659⟩,⟨(R u113 Z2633 113),Z6989,(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3613⟩,⟨⟨(R u79 Z743 79),(R Z4991 u96 96),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1912,Z6286,Z1912,Z1912⟩,⟨(R u49 Z2929 49),(R Z7190 u82 82),(R u49 Z2929 49),(R u49 Z2929 49)⟩,Z3874⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4327 u87 87) u96 96),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1154 u24 24),(R Z5469 u87 87),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u44 (R u42 Z2246 42) 44),(R Z6699 u122 122),(R u44 (R u42 Z2246 42) 44),(R u44 (R u42 Z2246 42) 44)⟩,⟨(R u63 Z3238 63),(R Z7596 u122 122),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z4582,(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨(R u84 Z1440 84),(R Z5749 u96 96),(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R u104 Z2494 104),Z6842,(R u104 Z2494 104),(R u104 Z2494 104)⟩,⟨Z3452,Z7766,Z3452,Z3452⟩⟩,⟨⟨Z618,(R Z4828 u72 72),Z618,Z618⟩,⟨Z1788,(R Z6102 u82 82),Z1788,Z1788⟩,⟨(R u84 Z2688 84),(R Z7035 u122 122),(R u84 Z2688 84),(R u84 Z2688 84)⟩,Z3651⟩,⟨⟨(R u15 Z763 15),Z5019,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u104 (R u102 Z1966 102) 104),Z6410,(R u104 (R u102 Z1966 102) 104),(R u104 (R u102 Z1966 102) 104)⟩,⟨(R u63 Z3031 63),(R Z7244 u82 82),(R u63 Z3031 63),(R u63 Z3031 63)⟩,Z3971⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4046 u72 72),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R (R Z887 u20 20) u22 22),Z5125,(R (R Z887 u20 20) u22 22),(R (R Z887 u20 20) u22 22)⟩,⟨Z2099,Z6534,Z2099,Z2099⟩,⟨(R (R Z3118 u108 108) u122 122),(R (R Z7292 u82 82) u122 122),(R (R Z3118 u108 108) u122 122),(R (R Z3118 u108 108) u122 122)⟩⟩,⟨⟨(R u84 Z187 84),Z4438,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R u90 Z1326 90),(R Z5600 u96 96),(R u90 Z1326 90),(R u90 Z1326 90)⟩,⟨Z2304,Z6732,Z2304,Z2304⟩,⟨(R u63 Z3265 63),Z7656,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z470,Z4696,Z470,Z470⟩,⟨Z1504,Z5855,Z1504,Z1504⟩,⟨(R u113 Z2537 113),(R Z6883 u122 122),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3506,Z7849,Z3506,Z3506⟩⟩,⟨⟨Z679,(R Z4903 u72 72),Z679,Z679⟩,⟨Z1828,(R Z6190 u82 82),Z1828,Z1828⟩,⟨Z2764,Z7108,Z2764,Z2764⟩,Z3764⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4100,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u84 Z1006 84),Z5183,(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨(R u42 Z2145 42),(R Z6568 u122 122),(R u42 Z2145 42),(R u42 Z2145 42)⟩,⟨(R u127 Z3153 127),(R Z7361 u122 122),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z244,(R Z4513 u96 96),Z244,Z244⟩,⟨Z1363,(R Z5653 u96 96),Z1363,Z1363⟩,⟨Z2352,(R (R Z6763 u82 82) u122 122),Z2352,Z2352⟩,⟨Z3319,Z7693,Z3319,Z3319⟩⟩,⟨⟨(R u15 Z524 15),(R (R Z4736 u72 72) u87 87),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1553,Z5990,Z1553,Z1553⟩,⟨(R u113 Z2573 113),Z6922,(R u113 Z2573 113),(R u113 Z2573 113)⟩,Z3575⟩,⟨⟨Z719,(R (R Z4963 u87 87) u120 120),Z719,Z719⟩,⟨Z1871,(R (R Z6232 u82 82) u122 122),Z1871,Z1871⟩,⟨(R u63 Z2826 63),(R Z7136 u122 122),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3826⟩⟩,⟨⟨⟨(R Z87 u82 82),Z4152,(R Z87 u82 82),(R Z87 u82 82)⟩,⟨(R u88 (R u86 Z1106 86) 88),(R (R Z5451 u87 87) u120 120),(R u88 (R u86 Z1106 86) 88),(R u88 (R u86 Z1106 86) 88)⟩,⟨Z2209,(R Z6628 u122 122),Z2209,Z2209⟩,⟨Z3196,(R Z7460 u122 122),Z3196,Z3196⟩⟩,⟨⟨(R u15 Z305 15),(R Z4547 u96 96),(R u15 Z305 15),(R u15 Z305 15)⟩,⟨(R (R Z1416 u20 20) u26 26),(R Z5712 u96 96),(R (R Z1416 u20 20) u26 26),(R (R Z1416 u20 20) u26 26)⟩,⟨(R u102 Z2394 102),Z6825,(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨Z3375,Z7737,Z3375,Z3375⟩⟩,⟨⟨(R u44 Z580 44),(R Z4764 u72 72),(R u44 Z580 44),(R u44 Z580 44)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6062,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2647,Z6998,Z2647,Z2647⟩,Z3617⟩,⟨⟨(R u79 Z747 79),Z5001,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u104 (R u102 Z1952 102) 104),Z6302,(R u104 (R u102 Z1952 102) 104),(R u104 (R u102 Z1952 102) 104)⟩,⟨(R u113 Z2955 113),(R (R Z7226 u82 82) u122 122),(R u113 Z2955 113),(R u113 Z2955 113)⟩,Z3881⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4338 u87 87),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1254,(R Z5484 u87 87),Z1254,Z1254⟩,⟨(R u44 Z2250 44),(R Z6707 u122 122),(R u44 Z2250 44),(R u44 Z2250 44)⟩,⟨(R u127 Z3248 127),(R Z7629 u122 122),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u1 Z414 1),Z4586,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1465,(R Z5765 u120 120),Z1465,Z1465⟩,⟨(R u49 Z2511 49),(R Z6847 u122 122),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3460,(R Z7775 u122 122),Z3460,Z3460⟩⟩,⟨⟨(R u15 Z622 15),(R Z4848 u72 72),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1799,Z6118,Z1799,Z1799⟩,⟨Z2700,(R Z7040 u82 82),Z2700,Z2700⟩,Z3670⟩,⟨⟨(R u15 Z767 15),Z5045,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u102 Z1975 102),Z6436,(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨(R u127 Z3049 127),(R Z7248 u82 82),(R u127 Z3049 127),(R u127 Z3049 127)⟩,(R Z3978 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4072,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z934,Z5136,Z934,Z934⟩,⟨(R Z2131 u106 106),Z6540,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R Z3122 u108 108),Z7330,(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨(R u1 Z200 1),Z4464,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R (R u90 (R Z1339 u82 82) 90) u122 122),(R Z5606 u96 96),(R (R u90 (R Z1339 u82 82) 90) u122 122),(R (R u90 (R Z1339 u82 82) 90) u122 122)⟩,⟨Z2327,Z6739,Z2327,Z2327⟩,⟨(R u63 Z3269 63),Z7663,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u90 Z488 90),(R Z4712 u120 120),(R u90 Z488 90),(R u90 Z488 90)⟩,⟨(R (R Z1522 u22 22) u26 26),Z5865,(R (R Z1522 u22 22) u26 26),(R (R Z1522 u22 22) u26 26)⟩,⟨(R u49 Z2542 49),Z6890,(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3524⟩,⟨⟨Z689,(R Z4910 u96 96),Z689,Z689⟩,⟨(R u44 Z1838 44),(R Z6198 u82 82),(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨(R (R Z2778 u22 22) u38 38),Z7116,(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩,Z3773⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4110 u120 120),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u84 (R Z1020 u82 82) 84),(R Z5190 u120 120),(R u84 (R Z1020 u82 82) 84),(R u84 (R Z1020 u82 82) 84)⟩,⟨(R u44 (R u42 Z2149 42) 44),Z6590,(R u44 (R u42 Z2149 42) 44),(R u44 (R u42 Z2149 42) 44)⟩,⟨(R u127 Z3164 127),(R Z7396 u122 122),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R Z268 u22 22),(R Z4522 u96 96),(R Z268 u22 22),(R Z268 u22 22)⟩,⟨Z1382,(R (R Z5660 u96 96) u120 120),Z1382,Z1382⟩,⟨(R u42 Z2360 42),Z6782,(R u42 Z2360 42),(R u42 Z2360 42)⟩,⟨Z3324,Z7699,Z3324,Z3324⟩⟩,⟨⟨(R u79 Z543 79),(R Z4741 u72 72),(R u79 Z543 79),(R u79 Z543 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z6014,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2597 49),Z6961,(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3585⟩,⟨⟨Z723,(R Z4980 u96 96),Z723,Z723⟩,⟨(R Z1893 u38 38),Z6250,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨Z2870,(R Z7162 u122 122),Z2870,Z2870⟩,Z3831⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4174,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u88 (R u86 Z1118 86) 88),(R (R Z5456 u87 87) u96 96),(R u88 (R u86 Z1118 86) 88),(R u88 (R u86 Z1118 86) 88)⟩,⟨(R Z2236 u108 108),Z6666,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R Z3224 u122 122),(R Z7488 u122 122),(R Z3224 u122 122),(R Z3224 u122 122)⟩⟩,⟨⟨(R u15 Z315 15),Z4560,(R u15 Z315 15),(R u15 Z315 15)⟩,⟨(R u90 Z1423 90),(R Z5716 u96 96),(R u90 Z1423 90),(R u90 Z1423 90)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6830,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3392,Z7745,Z3392,Z3392⟩⟩,⟨⟨Z602,(R (R (R Z4802 u72 72) u87 87) u96 96),Z602,Z602⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6078,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2664,Z7005,Z2664,Z2664⟩,Z3632⟩,⟨⟨(R u79 Z751 79),(R Z5008 u96 96),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u102 Z1957 102),Z6318,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u42 Z2977 42),(R Z7230 u82 82),(R u42 Z2977 42),(R u42 Z2977 42)⟩,Z3886⟩⟩,⟨⟨⟨Z146,(R Z4355 u87 87),Z146,Z146⟩,⟨(R Z1260 u26 26),(R Z5499 u87 87),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨(R u44 (R u42 Z2254 42) 44),(R Z6712 u122 122),(R u44 (R u42 Z2254 42) 44),(R u44 (R u42 Z2254 42) 44)⟩,⟨(R u127 Z3252 127),Z7639,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u65 Z434 65),Z4634,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1478,Z5777,Z1478,Z1478⟩,⟨(R u49 Z2524 49),(R Z6855 u122 122),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3465,Z7794,Z3465,Z3465⟩⟩,⟨⟨(R u79 Z645 79),(R (R Z4858 u72 72) u96 96),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1811,Z6138,Z1811,Z1811⟩,⟨(R u49 Z2718 49),(R Z7044 u82 82),(R u49 Z2718 49),(R u49 Z2718 49)⟩,Z3688⟩,⟨⟨(R u79 Z791 79),(R Z5055 u120 120),(R u79 Z791 79),(R u79 Z791 79)⟩,⟨(R u104 Z2004 104),Z6453,(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u127 Z3057 127),(R (R Z7256 u82 82) u122 122),(R u127 Z3057 127),(R u127 Z3057 127)⟩,(R (R Z4006 u72 72) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4079 u96 96),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z941 u20 20),(R (R Z5145 u96 96) u120 120),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u44 (R u42 Z2137 42) 44),Z6556,(R u44 (R u42 Z2137 42) 44),(R u44 (R u42 Z2137 42) 44)⟩,⟨(R u63 Z3127 63),Z7339,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u65 Z221 65),Z4482,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1344,(R Z5614 u120 120),Z1344,Z1344⟩,⟨Z2342,(R Z6747 u122 122),Z2342,Z2342⟩,⟨(R u63 Z3273 63),(R Z7677 u122 122),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u90 Z499 90),Z4720,(R u90 Z499 90),(R u90 Z499 90)⟩,⟨(R u90 Z1532 90),(R Z5872 u120 120),(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨(R u49 Z2546 49),(R Z6900 u122 122),(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3539⟩,⟨⟨Z694,Z4919,Z694,Z694⟩,⟨(R u104 Z1850 104),(R Z6218 u82 82),(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨(R u102 (R u86 Z2789 86) 102),Z7124,(R u102 (R u86 Z2789 86) 102),(R u102 (R u86 Z2789 86) 102)⟩,Z3799⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4116,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1046 u22 22),(R Z5433 u87 87),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R u42 Z2153 42),Z6608,(R u42 Z2153 42),(R u42 Z2153 42)⟩,⟨Z3177,Z7423,Z3177,Z3177⟩⟩,⟨⟨(R (R Z273 u22 22) u38 38),(R Z4534 u96 96),(R (R Z273 u22 22) u38 38),(R (R Z273 u22 22) u38 38)⟩,⟨Z1392,Z5671,Z1392,Z1392⟩,⟨(R u102 Z2376 102),Z6807,(R u102 Z2376 102),(R u102 Z2376 102)⟩,⟨Z3328,Z7720,Z3328,Z3328⟩⟩,⟨⟨(R u79 Z551 79),(R Z4747 u72 72),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R Z1628 u24 24),(R Z6026 u122 122),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u113 Z2621 113),Z6978,(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3594⟩,⟨⟨(R u15 Z732 15),Z4987,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u102 Z1899 102),Z6270,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u49 Z2914 49),(R Z7171 u122 122),(R u49 Z2914 49),(R u49 Z2914 49)⟩,Z3861⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4186,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1145,(R (R Z5462 u87 87) u96 96),Z1145,Z1145⟩,⟨Z2241,Z6690,Z2241,Z2241⟩,⟨(R Z3228 u122 122),Z7585,(R Z3228 u122 122),(R Z3228 u122 122)⟩⟩,⟨⟨(R u79 Z344 79),Z4576,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1430,(R Z5741 u96 96),Z1430,Z1430⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6837,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3399,Z7757,Z3399,Z3399⟩⟩,⟨⟨(R Z614 u108 108),(R (R (R Z4810 u72 72) u87 87) u120 120),(R Z614 u108 108),(R Z614 u108 108)⟩,⟨(R u102 Z1751 102),Z6090,(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨(R Z2672 u20 20),(R Z7026 u122 122),(R Z2672 u20 20),(R Z2672 u20 20)⟩,Z3641⟩,⟨⟨(R u15 Z759 15),Z5015,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u104 (R u102 Z1962 102) 104),Z6336,(R u104 (R u102 Z1962 102) 104),(R u104 (R u102 Z1962 102) 104)⟩,⟨(R u63 Z3019 63),(R Z7236 u82 82),(R u63 Z3019 63),(R u63 Z3019 63)⟩,(R Z3931 u96 96)⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (R Z4359 u87 87) u120 120),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u90 Z1265 90),(R (R Z5506 u87 87) u120 120),(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨(R u44 (R u42 Z2258 42) 44),Z6720,(R u44 (R u42 Z2258 42) 44),(R u44 (R u42 Z2258 42) 44)⟩,⟨(R u127 Z3256 127),Z7643,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u65 Z446 65),Z4646,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1491,Z5782,Z1491,Z1491⟩,⟨(R u113 Z2528 113),Z6870,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3491,(R Z7814 u122 122),Z3491,Z3491⟩⟩,⟨⟨(R u79 Z656 79),(R Z4867 u72 72),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1815,Z6158,Z1815,Z1815⟩,⟨(R u113 Z2733 113),(R Z7051 u82 82),(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3739⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z5092 u87 87),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z2029,Z6477,Z2029,Z2029⟩,⟨Z3068,(R (R Z7264 u82 82) u122 122),Z3068,Z3068⟩,(R Z4018 u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4036 u72 72),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z5101 u87 87),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R (R u104 (R Z2081 u72 72) 104) u120 120),Z6518,(R (R u104 (R Z2081 u72 72) 104) u120 120),(R (R u104 (R Z2081 u72 72) 104) u120 120)⟩,⟨Z3086,(R (R Z7289 u82 82) u122 122),Z3086,Z3086⟩⟩,⟨⟨(R u84 Z177 84),(R Z4426 u96 96),(R u84 Z177 84),(R u84 Z177 84)⟩,⟨(R u90 Z1315 90),Z5593,(R u90 Z1315 90),(R u90 Z1315 90)⟩,⟨Z2295,Z6729,Z2295,Z2295⟩,⟨(R u127 Z3261 127),Z7650,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z459,(R Z4684 u120 120),Z459,Z459⟩,⟨Z1499,(R Z5787 u120 120),Z1499,Z1499⟩,⟨(R u113 Z2534 113),(R Z6880 u122 122),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3500,(R Z7839 u122 122),Z3500,Z3500⟩⟩,⟨⟨Z669,(R Z4899 u72 72),Z669,Z669⟩,⟨Z1822,(R Z6174 u82 82),Z1822,Z1822⟩,⟨Z2750,Z7066,Z2750,Z2750⟩,Z3761⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4084,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u88 (R u84 Z1001 84) 88),Z5155,(R u88 (R u84 Z1001 84) 88),(R u88 (R u84 Z1001 84) 88)⟩,⟨(R u42 Z2142 42),Z6564,(R u42 Z2142 42),(R u42 Z2142 42)⟩,⟨(R u63 Z3140 63),(R Z7352 u122 122),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u65 Z237 65),(R Z4502 u120 120),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1356,Z5648,Z1356,Z1356⟩,⟨Z2348,(R Z6760 u82 82),Z2348,Z2348⟩,⟨(R (R Z3316 u96 96) u120 120),(R Z7687 u122 122),(R (R Z3316 u96 96) u120 120),(R (R Z3316 u96 96) u120 120)⟩⟩,⟨⟨(R u15 Z517 15),Z4730,(R u15 Z517 15),(R u15 Z517 15)⟩,⟨(R u90 (R u86 Z1544 86) 90),(R Z5962 u82 82),(R u90 (R u86 Z1544 86) 90),(R u90 (R u86 Z1544 86) 90)⟩,⟨(R u49 Z2551 49),(R Z6914 u82 82),(R u49 Z2551 49),(R u49 Z2551 49)⟩,Z3555⟩,⟨⟨Z710,(R Z4956 u87 87),Z710,Z710⟩,⟨Z1860,(R Z6228 u82 82),Z1860,Z1860⟩,⟨(R u63 Z2814 63),Z7131,(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3816⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4146 u96 96),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1075 u87 87),(R Z5444 u87 87),(R Z1075 u87 87),(R Z1075 u87 87)⟩,⟨(R u44 Z2191 44),Z6622,(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨Z3190,(R Z7452 u122 122),Z3190,Z3190⟩⟩,⟨⟨(R u102 Z291 102),(R (R Z4544 u96 96) u120 120),(R u102 Z291 102),(R u102 Z291 102)⟩,⟨Z1404,Z5707,Z1404,Z1404⟩,⟨(R u102 Z2388 102),Z6819,(R u102 Z2388 102),(R u102 Z2388 102)⟩,⟨Z3359,(R Z7731 u122 122),Z3359,Z3359⟩⟩,⟨⟨Z565,(R Z4756 u72 72),Z565,Z565⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6042,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2634 113),(R Z6991 u122 122),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3614⟩,⟨⟨(R u79 Z744 79),Z4992,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1917,(R Z6290 u122 122),Z1917,Z1917⟩,⟨(R u49 Z2932 49),(R Z7191 u82 82),(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3875⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4328 u87 87) u96 96),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1235,(R Z5471 u87 87),Z1235,Z1235⟩,⟨(R u44 Z2247 44),(R Z6700 u122 122),(R u44 Z2247 44),(R u44 Z2247 44)⟩,⟨(R u63 Z3241 63),(R Z7604 u122 122),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z4583,(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨Z1447,(R (R Z5750 u96 96) u120 120),Z1447,Z1447⟩,⟨(R Z2503 u108 108),Z6844,(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨Z3455,(R Z7767 u122 122),Z3455,Z3455⟩⟩,⟨⟨(R u15 Z619 15),(R Z4836 u72 72),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨Z1789,Z6106,Z1789,Z1789⟩,⟨(R u84 Z2689 84),(R Z7036 u122 122),(R u84 Z2689 84),(R u84 Z2689 84)⟩,Z3661⟩,⟨⟨(R u15 Z764 15),Z5020,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u102 Z1967 102),Z6412,(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨(R u63 Z3036 63),(R Z7245 u82 82),(R u63 Z3036 63),(R u63 Z3036 63)⟩,(R Z3973 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4052,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R (R Z888 u20 20) u26 26),Z5128,(R (R Z888 u20 20) u26 26),(R (R Z888 u20 20) u26 26)⟩,⟨Z2102,Z6536,Z2102,Z2102⟩,⟨(R Z3119 u122 122),Z7296,(R Z3119 u122 122),(R Z3119 u122 122)⟩⟩,⟨⟨(R Z189 u72 72),Z4446,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨(R u90 (R Z1335 u82 82) 90),(R Z5603 u96 96),(R u90 (R Z1335 u82 82) 90),(R u90 (R Z1335 u82 82) 90)⟩,⟨Z2318,Z6733,Z2318,Z2318⟩,⟨(R u63 Z3266 63),Z7657,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u42 Z472 42),(R Z4698 u120 120),(R u42 Z472 42),(R u42 Z472 42)⟩,⟨Z1510,(R Z5857 u120 120),Z1510,Z1510⟩,⟨(R u113 Z2538 113),(R Z6884 u82 82),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3517,(R Z7850 u122 122),Z3517,Z3517⟩⟩,⟨⟨Z682,(R Z4906 u87 87),Z682,Z682⟩,⟨(R u44 Z1832 44),(R Z6194 u82 82),(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨(R Z2775 u22 22),Z7110,(R Z2775 u22 22),(R Z2775 u22 22)⟩,Z3765⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4104,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u88 (R u84 Z1013 84) 88),Z5186,(R u88 (R u84 Z1013 84) 88),(R u88 (R u84 Z1013 84) 88)⟩,⟨(R u42 Z2146 42),Z6570,(R u42 Z2146 42),(R u42 Z2146 42)⟩,⟨(R u127 Z3154 127),(R Z7369 u122 122),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z247,(R Z4514 u96 96),Z247,Z247⟩,⟨Z1364,(R Z5655 u96 96),Z1364,Z1364⟩,⟨(R u42 Z2354 42),Z6769,(R u42 Z2354 42),(R u42 Z2354 42)⟩,⟨Z3320,Z7694,Z3320,Z3320⟩⟩,⟨⟨(R u15 Z529 15),(R Z4738 u72 72),(R u15 Z529 15),(R u15 Z529 15)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5994,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R (R Z2593 u82 82) u122 122),Z6928,(R (R Z2593 u82 82) u122 122),(R (R Z2593 u82 82) u122 122)⟩,Z3577⟩,⟨⟨Z720,(R Z4964 u87 87),Z720,Z720⟩,⟨Z1885,Z6234,Z1885,Z1885⟩,⟨(R u127 Z2846 127),Z7143,(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3827⟩⟩,⟨⟨⟨Z88,Z4158,Z88,Z88⟩,⟨(R u86 Z1112 86),(R Z5452 u87 87),(R u86 Z1112 86),(R u86 Z1112 86)⟩,⟨Z2229,Z6658,Z2229,Z2229⟩,⟨Z3197,Z7465,Z3197,Z3197⟩⟩,⟨⟨(R u15 Z308 15),(R Z4548 u96 96),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R (R Z1418 u20 20) u26 26),(R Z5713 u96 96),(R (R Z1418 u20 20) u26 26),(R (R Z1418 u20 20) u26 26)⟩,⟨(R Z2397 u106 106),Z6827,(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨Z3376,Z7738,Z3376,Z3376⟩⟩,⟨⟨(R u44 Z581 44),(R Z4766 u72 72),(R u44 Z581 44),(R u44 Z581 44)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6063,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2652,Z6999,Z2652,Z2652⟩,Z3618⟩,⟨⟨(R u79 Z748 79),(R Z5002 u96 96),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u104 (R u102 Z1953 102) 104),Z6310,(R u104 (R u102 Z1953 102) 104),(R u104 (R u102 Z1953 102) 104)⟩,⟨(R u113 Z2956 113),(R Z7227 u82 82),(R u113 Z2956 113),(R u113 Z2956 113)⟩,Z3882⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4350 u87 87),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1256 u26 26),(R Z5486 u87 87),(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨(R u44 Z2251 44),(R Z6708 u122 122),(R u44 Z2251 44),(R u44 Z2251 44)⟩,⟨(R u127 Z3249 127),(R Z7631 u122 122),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u1 Z415 1),Z4587,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1467,Z5767,Z1467,Z1467⟩,⟨(R u49 Z2514 49),Z6852,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3462,Z7783,Z3462,Z3462⟩⟩,⟨⟨(R u15 Z630 15),(R (R Z4849 u72 72) u96 96),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1800,Z6130,Z1800,Z1800⟩,⟨(R u49 Z2706 49),(R Z7041 u82 82),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3680⟩,⟨⟨(R u15 Z768 15),(R Z5051 u120 120),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1977,Z6438,Z1977,Z1977⟩,⟨(R u127 Z3050 127),(R Z7251 u82 82),(R u127 Z3050 127),(R u127 Z3050 127)⟩,(R (R Z3991 u72 72) u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4074,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z935,(R Z5138 u96 96),Z935,Z935⟩,⟨(R Z2133 u106 106),Z6546,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R (R Z3123 u108 108) u122 122),(R Z7331 u122 122),(R (R Z3123 u108 108) u122 122),(R (R Z3123 u108 108) u122 122)⟩⟩,⟨⟨(R u1 Z201 1),Z4466,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R (R u90 (R Z1340 u82 82) 90) u122 122),(R Z5607 u96 96),(R (R u90 (R Z1340 u82 82) 90) u122 122),(R (R u90 (R Z1340 u82 82) 90) u122 122)⟩,⟨Z2328,Z6740,Z2328,Z2328⟩,⟨(R u63 Z3270 63),Z7665,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u90 Z491 90),Z4714,(R u90 Z491 90),(R u90 Z491 90)⟩,⟨(R (R Z1525 u22 22) u26 26),Z5868,(R (R Z1525 u22 22) u26 26),(R (R Z1525 u22 22) u26 26)⟩,⟨(R u49 Z2543 49),Z6891,(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3525⟩,⟨⟨Z691,Z4911,Z691,Z691⟩,⟨(R u104 Z1845 104),(R Z6202 u82 82),(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R (R Z2779 u22 22) u38 38),(R Z7117 u122 122),(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩,Z3774⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4112 u120 120),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1023,(R Z5191 u120 120),Z1023,Z1023⟩,⟨(R u44 (R u42 Z2150 42) 44),Z6594,(R u44 (R u42 Z2150 42) 44),(R u44 (R u42 Z2150 42) 44)⟩,⟨(R u127 Z3165 127),(R Z7397 u122 122),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),(R Z4524 u96 96),(R (R Z270 u22 22) u38 38),(R (R Z270 u22 22) u38 38)⟩,⟨Z1388,(R Z5661 u96 96),Z1388,Z1388⟩,⟨(R u42 Z2361 42),Z6784,(R u42 Z2361 42),(R u42 Z2361 42)⟩,⟨Z3325,Z7702,Z3325,Z3325⟩⟩,⟨⟨(R u79 Z544 79),(R Z4743 u72 72),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z6016,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2598 49),(R Z6970 u122 122),(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3587⟩,⟨⟨(R u15 Z726 15),Z4981,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R Z1894 u38 38),Z6254,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R (R Z2883 u24 24) u40 40),Z7167,(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩,Z3832⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4176,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u86 (R Z1127 u82 82) 86),(R (R Z5458 u87 87) u96 96),(R u86 (R Z1127 u82 82) 86),(R u86 (R Z1127 u82 82) 86)⟩,⟨(R Z2237 u108 108),Z6668,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R Z3225 u122 122),Z7567,(R Z3225 u122 122),(R Z3225 u122 122)⟩⟩,⟨⟨(R u15 Z317 15),Z4568,(R u15 Z317 15),(R u15 Z317 15)⟩,⟨(R u90 Z1424 90),(R Z5730 u96 96),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6831,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3393,(R Z7747 u122 122),Z3393,Z3393⟩⟩,⟨⟨Z605,(R (R Z4803 u72 72) u87 87),Z605,Z605⟩,⟨Z1712,Z6086,Z1712,Z1712⟩,⟨(R Z2669 u20 20),Z7006,(R Z2669 u20 20),(R Z2669 u20 20)⟩,Z3633⟩,⟨⟨(R u79 Z752 79),(R (R Z5009 u96 96) u120 120),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u102 Z1958 102),Z6328,(R u102 Z1958 102),(R u102 Z1958 102)⟩,⟨(R u42 Z2982 42),(R Z7232 u82 82),(R u42 Z2982 42),(R u42 Z2982 42)⟩,(R Z3895 u72 72)⟩⟩,⟨⟨⟨Z148,(R Z4356 u87 87),Z148,Z148⟩,⟨Z1261,(R (R Z5503 u87 87) u120 120),Z1261,Z1261⟩,⟨(R u44 (R u42 Z2255 42) 44),Z6713,(R u44 (R u42 Z2255 42) 44),(R u44 (R u42 Z2255 42) 44)⟩,⟨(R u127 Z3253 127),Z7640,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u65 Z437 65),Z4636,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1479,Z5778,Z1479,Z1479⟩,⟨(R u113 Z2525 113),Z6860,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3467,(R Z7795 u122 122),Z3467,Z3467⟩⟩,⟨⟨(R u79 Z646 79),(R Z4864 u72 72),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1812,Z6146,Z1812,Z1812⟩,⟨(R u49 Z2719 49),(R Z7047 u82 82),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3733⟩,⟨⟨(R (R Z810 u72 72) u96 96),Z5056,(R (R Z810 u72 72) u96 96),(R (R Z810 u72 72) u96 96)⟩,⟨(R u104 Z2009 104),Z6454,(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u127 Z3061 127),(R Z7261 u82 82),(R u127 Z3061 127),(R u127 Z3061 127)⟩,(R (R Z4008 u72 72) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4080 u96 96),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u84 Z951 84),(R Z5146 u96 96),(R u84 Z951 84),(R u84 Z951 84)⟩,⟨(R u44 (R u42 Z2138 42) 44),Z6558,(R u44 (R u42 Z2138 42) 44),(R u44 (R u42 Z2138 42) 44)⟩,⟨(R u63 Z3128 63),Z7343,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u65 Z225 65),Z4492,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1345,Z5615,Z1345,Z1345⟩,⟨Z2343,(R Z6752 u82 82),Z2343,Z2343⟩,⟨(R u63 Z3274 63),Z7682,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u90 Z502 90),(R Z4722 u120 120),(R u90 Z502 90),(R u90 Z502 90)⟩,⟨(R u90 Z1533 90),Z5915,(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨(R u49 Z2547 49),(R Z6905 u82 82),(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3540⟩,⟨⟨Z695,Z4920,Z695,Z695⟩,⟨(R u104 Z1851 104),(R Z6219 u82 82),(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R u102 Z2796 102),Z7125,(R u102 Z2796 102),(R u102 Z2796 102)⟩,Z3800⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4118,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1048 u22 22),(R Z5439 u87 87),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R u42 Z2154 42),Z6614,(R u42 Z2154 42),(R u42 Z2154 42)⟩,⟨Z3182,Z7424,Z3182,Z3182⟩⟩,⟨⟨(R u86 Z281 86),(R Z4536 u96 96),(R u86 Z281 86),(R u86 Z281 86)⟩,⟨Z1393,Z5700,Z1393,Z1393⟩,⟨Z2377,Z6808,Z2377,Z2377⟩,⟨Z3351,(R Z7722 u122 122),Z3351,Z3351⟩⟩,⟨⟨(R u79 Z555 79),(R (R Z4748 u72 72) u120 120),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1629,(R Z6027 u122 122),Z1629,Z1629⟩,⟨(R u113 Z2622 113),Z6979,(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3595⟩,⟨⟨(R u15 Z734 15),(R Z4988 u120 120),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R u102 Z1900 102),Z6278,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u49 Z2920 49),(R Z7172 u122 122),(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3866⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4322 u87 87),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1150 u24 24),(R (R Z5463 u87 87) u96 96),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨(R u44 (R u42 Z2243 42) 44),Z6694,(R u44 (R u42 Z2243 42) 44),(R u44 (R u42 Z2243 42) 44)⟩,⟨(R Z3229 u122 122),Z7586,(R Z3229 u122 122),(R Z3229 u122 122)⟩⟩,⟨⟨(R (R Z349 u72 72) u87 87),(R Z4577 u120 120),(R (R Z349 u72 72) u87 87),(R (R Z349 u72 72) u87 87)⟩,⟨(R u90 (R u84 Z1434 84) 90),(R Z5745 u96 96),(R u90 (R u84 Z1434 84) 90),(R u90 (R u84 Z1434 84) 90)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6838 u122 122),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3417,(R Z7758 u122 122),Z3417,Z3417⟩⟩,⟨⟨(R Z615 u108 108),(R (R Z4811 u72 72) u87 87),(R Z615 u108 108),(R Z615 u108 108)⟩,⟨(R Z1762 u106 106),Z6094,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R Z2673 u20 20),Z7031,(R Z2673 u20 20),(R Z2673 u20 20)⟩,Z3642⟩,⟨⟨(R u15 Z760 15),Z5016,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u104 (R u102 Z1963 102) 104),Z6338,(R u104 (R u102 Z1963 102) 104),(R u104 (R u102 Z1963 102) 104)⟩,⟨(R u63 Z3024 63),(R (R Z7237 u82 82) u122 122),(R u63 Z3024 63),(R u63 Z3024 63)⟩,Z3943⟩⟩,⟨⟨⟨(R Z165 u20 20),(R Z4363 u87 87),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R u90 Z1267 90),(R (R Z5507 u87 87) u120 120),(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨(R u44 Z2259 44),Z6721,(R u44 Z2259 44),(R u44 Z2259 44)⟩,⟨(R u127 Z3257 127),Z7644,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u65 Z447 65),Z4676,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1494,(R Z5783 u120 120),Z1494,Z1494⟩,⟨(R u113 Z2529 113),Z6871,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3493,Z7815,Z3493,Z3493⟩⟩,⟨⟨(R u79 Z657 79),(R Z4879 u72 72),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1817,Z6160,Z1817,Z1817⟩,⟨(R u113 Z2738 113),(R (R Z7052 u82 82) u122 122),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3741⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z5094 u87 87),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u104 (R u102 Z2057 102) 104),Z6478,(R u104 (R u102 Z2057 102) 104),(R u104 (R u102 Z2057 102) 104)⟩,⟨Z3071,(R Z7268 u82 82),Z3071,Z3071⟩,(R Z4026 u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z4038 u72 72) u120 120),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R (R (R Z885 u20 20) u22 22) u26 26),(R Z5116 u96 96),(R (R (R Z885 u20 20) u22 22) u26 26),(R (R (R Z885 u20 20) u22 22) u26 26)⟩,⟨Z2083,Z6522,Z2083,Z2083⟩,⟨(R u44 Z3087 44),(R Z7290 u82 82),(R u44 Z3087 44),(R u44 Z3087 44)⟩⟩,⟨⟨(R u84 Z181 84),(R Z4428 u96 96),(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R u90 Z1317 90),Z5596,(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨Z2300,(R Z6730 u122 122),Z2300,Z2300⟩,⟨(R u127 Z3263 127),(R Z7651 u122 122),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z460,Z4688,Z460,Z460⟩,⟨Z1500,Z5788,Z1500,Z1500⟩,⟨(R u113 Z2535 113),Z6881,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3501,(R Z7841 u122 122),Z3501,Z3501⟩⟩,⟨⟨Z671,(R Z4900 u72 72),Z671,Z671⟩,⟨(R u44 Z1826 44),(R Z6182 u82 82),(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨Z2753,(R Z7067 u122 122),Z2753,Z2753⟩,Z3762⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4092,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u88 (R u84 Z1002 84) 88),Z5156,(R u88 (R u84 Z1002 84) 88),(R u88 (R u84 Z1002 84) 88)⟩,⟨(R u42 Z2143 42),(R Z6566 u122 122),(R u42 Z2143 42),(R u42 Z2143 42)⟩,⟨(R u127 Z3151 127),Z7353,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u65 Z238 65),Z4506,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1357,(R Z5650 u120 120),Z1357,Z1357⟩,⟨(R u42 Z2349 42),(R Z6761 u82 82),(R u42 Z2349 42),(R u42 Z2349 42)⟩,⟨Z3317,Z7688,Z3317,Z3317⟩⟩,⟨⟨(R u15 Z518 15),Z4732,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u90 Z1545 90),Z5970,(R u90 Z1545 90),(R u90 Z1545 90)⟩,⟨(R u113 Z2568 113),(R Z6915 u82 82),(R u113 Z2568 113),(R u113 Z2568 113)⟩,Z3557⟩,⟨⟨Z715,(R Z4958 u87 87),Z715,Z715⟩,⟨(R u104 Z1863 104),(R (R Z6230 u82 82) u122 122),(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨(R u63 Z2815 63),Z7133,(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3817⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4148 u96 96),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u88 (R u86 Z1104 86) 88),(R Z5446 u87 87),(R u88 (R u86 Z1104 86) 88),(R u88 (R u86 Z1104 86) 88)⟩,⟨(R u44 Z2197 44),(R Z6626 u122 122),(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨Z3194,Z7453,Z3194,Z3194⟩⟩,⟨⟨(R u102 (R u86 Z292 86) 102),(R Z4545 u96 96),(R u102 (R u86 Z292 86) 102),(R u102 (R u86 Z292 86) 102)⟩,⟨Z1413,(R Z5709 u96 96),Z1413,Z1413⟩,⟨(R u102 Z2389 102),Z6820,(R u102 Z2389 102),(R u102 Z2389 102)⟩,⟨Z3372,(R Z7732 u122 122),Z3372,Z3372⟩⟩,⟨⟨Z567,(R (R Z4757 u72 72) u96 96),Z567,Z567⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6050,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2635 113),Z6992,(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3615⟩,⟨⟨(R u79 Z745 79),(R Z4999 u120 120),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1923,(R Z6291 u122 122),Z1923,Z1923⟩,⟨(R u113 Z2952 113),(R (R Z7201 u82 82) u122 122),(R u113 Z2952 113),(R u113 Z2952 113)⟩,Z3879⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4329 u87 87),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1247,(R Z5472 u87 87),Z1247,Z1247⟩,⟨(R u44 Z2248 44),Z6702,(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨(R u63 Z3244 63),(R Z7611 u122 122),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z4584,(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨Z1452,(R (R Z5751 u96 96) u120 120),Z1452,Z1452⟩,⟨(R u49 Z2509 49),Z6845,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3456,(R Z7768 u122 122),Z3456,Z3456⟩⟩,⟨⟨(R u15 Z620 15),(R (R Z4838 u72 72) u96 96),(R u15 Z620 15),(R u15 Z620 15)⟩,⟨Z1791,Z6110,Z1791,Z1791⟩,⟨(R u84 Z2693 84),(R Z7037 u82 82),(R u84 Z2693 84),(R u84 Z2693 84)⟩,Z3663⟩,⟨⟨(R u15 Z765 15),Z5034,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u102 Z1968 102),Z6426,(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R u63 Z3037 63),(R Z7246 u82 82),(R u63 Z3037 63),(R u63 Z3037 63)⟩,(R Z3974 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4062 u87 87),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R Z889 u22 22) u26 26),Z5134,(R (R Z889 u22 22) u26 26),(R (R Z889 u22 22) u26 26)⟩,⟨Z2121,Z6538,Z2121,Z2121⟩,⟨(R (R Z3120 u108 108) u122 122),Z7297,(R (R Z3120 u108 108) u122 122),(R (R Z3120 u108 108) u122 122)⟩⟩,⟨⟨Z194,Z4456,Z194,Z194⟩,⟨(R (R u90 (R Z1336 u82 82) 90) u122 122),(R Z5604 u96 96),(R (R u90 (R Z1336 u82 82) 90) u122 122),(R (R u90 (R Z1336 u82 82) 90) u122 122)⟩,⟨Z2319,Z6737,Z2319,Z2319⟩,⟨(R u63 Z3267 63),Z7658,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R Z480 u26 26),Z4704,(R Z480 u26 26),(R Z480 u26 26)⟩,⟨Z1516,Z5858,Z1516,Z1516⟩,⟨(R u113 Z2540 113),Z6885,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3519,(R Z7851 u122 122),Z3519,Z3519⟩⟩,⟨⟨Z685,Z4908,Z685,Z685⟩,⟨(R u44 Z1833 44),(R Z6195 u82 82),(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨(R (R Z2776 u22 22) u38 38),Z7114,(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩,Z3767⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4106,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u88 (R u84 Z1014 84) 88),Z5188,(R u88 (R u84 Z1014 84) 88),(R u88 (R u84 Z1014 84) 88)⟩,⟨(R u44 (R u42 Z2147 42) 44),Z6586,(R u44 (R u42 Z2147 42) 44),(R u44 (R u42 Z2147 42) 44)⟩,⟨(R u127 Z3162 127),Z7393,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z249,(R Z4515 u96 96),Z249,Z249⟩,⟨Z1366,(R Z5658 u96 96),Z1366,Z1366⟩,⟨(R u42 Z2355 42),Z6776,(R u42 Z2355 42),(R u42 Z2355 42)⟩,⟨Z3321,Z7695,Z3321,Z3321⟩⟩,⟨⟨(R u15 Z531 15),(R Z4739 u72 72),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5998,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2594,(R Z6931 u122 122),Z2594,Z2594⟩,Z3578⟩,⟨⟨Z721,(R Z4965 u87 87),Z721,Z721⟩,⟨Z1886,Z6242,Z1886,Z1886⟩,⟨(R (R Z2855 u87 87) u120 120),(R Z7151 u122 122),(R (R Z2855 u87 87) u120 120),(R (R Z2855 u87 87) u120 120)⟩,Z3829⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4168,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u88 (R u86 Z1116 86) 88),(R Z5453 u87 87),(R u88 (R u86 Z1116 86) 88),(R u88 (R u86 Z1116 86) 88)⟩,⟨Z2230,Z6660,Z2230,Z2230⟩,⟨Z3200,Z7466,Z3200,Z3200⟩⟩,⟨⟨(R u15 Z309 15),(R Z4550 u96 96),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R (R Z1420 u20 20) u26 26),(R (R Z5714 u96 96) u120 120),(R (R Z1420 u20 20) u26 26),(R (R Z1420 u20 20) u26 26)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6828 u122 122),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3378,Z7739,Z3378,Z3378⟩⟩,⟨⟨(R u44 Z585 44),(R Z4767 u72 72),(R u44 Z585 44),(R u44 Z585 44)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6066,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2653,(R Z7000 u122 122),Z2653,Z2653⟩,Z3619⟩,⟨⟨(R u79 Z749 79),(R Z5004 u96 96),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u104 (R u102 Z1954 102) 104),Z6311,(R u104 (R u102 Z1954 102) 104),(R u104 (R u102 Z1954 102) 104)⟩,⟨(R u113 Z2958 113),(R Z7228 u82 82),(R u113 Z2958 113),(R u113 Z2958 113)⟩,Z3884⟩⟩,⟨⟨⟨Z139,(R Z4353 u87 87),Z139,Z139⟩,⟨(R Z1257 u26 26),(R (R Z5496 u87 87) u120 120),(R Z1257 u26 26),(R Z1257 u26 26)⟩,⟨(R u44 Z2252 44),(R Z6710 u122 122),(R u44 Z2252 44),(R u44 Z2252 44)⟩,⟨(R u127 Z3250 127),(R Z7632 u122 122),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u1 Z420 1),Z4588,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1470,Z5775,Z1470,Z1470⟩,⟨(R u49 Z2515 49),Z6853,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3463,Z7791,Z3463,Z3463⟩⟩,⟨⟨(R u15 Z632 15),(R (R Z4855 u72 72) u96 96),(R u15 Z632 15),(R u15 Z632 15)⟩,⟨Z1808,Z6132,Z1808,Z1808⟩,⟨(R u49 Z2707 49),(R Z7042 u82 82),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3684⟩,⟨⟨(R u79 Z785 79),Z5052,(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R Z2001 u40 40),Z6442,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u127 Z3051 127),(R Z7254 u82 82),(R u127 Z3051 127),(R u127 Z3051 127)⟩,(R Z3998 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4077 u96 96),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z938 u20 20),(R Z5140 u96 96),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R Z2134 u106 106),Z6548,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨Z3124,Z7332,Z3124,Z3124⟩⟩,⟨⟨(R u1 Z211 1),(R Z4470 u96 96),(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z1341,Z5612,Z1341,Z1341⟩,⟨Z2338,Z6744,Z2338,Z2338⟩,⟨(R u63 Z3271 63),(R Z7666 u122 122),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨Z496,Z4716,Z496,Z496⟩,⟨(R (R Z1526 u22 22) u26 26),(R Z5869 u120 120),(R (R Z1526 u22 22) u26 26),(R (R Z1526 u22 22) u26 26)⟩,⟨(R u49 Z2544 49),Z6892,(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3536⟩,⟨⟨Z692,Z4917,Z692,Z692⟩,⟨Z1847,(R Z6210 u82 82),Z1847,Z1847⟩,⟨(R u102 Z2787 102),Z7118,(R u102 Z2787 102),(R u102 Z2787 102)⟩,Z3793⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4114,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1038,Z5192,Z1038,Z1038⟩,⟨(R u44 (R u42 Z2151 42) 44),Z6596,(R u44 (R u42 Z2151 42) 44),(R u44 (R u42 Z2151 42) 44)⟩,⟨(R u127 Z3166 127),Z7412,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),(R Z4530 u96 96),(R (R Z271 u22 22) u38 38),(R (R Z271 u22 22) u38 38)⟩,⟨Z1389,(R Z5669 u120 120),Z1389,Z1389⟩,⟨Z2364,Z6789,Z2364,Z2364⟩,⟨Z3326,Z7709,Z3326,Z3326⟩⟩,⟨⟨(R u79 Z545 79),(R Z4745 u72 72),(R u79 Z545 79),(R u79 Z545 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z6018,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2609 49),Z6972,(R u49 Z2609 49),(R u49 Z2609 49)⟩,Z3589⟩,⟨⟨(R u15 Z728 15),Z4983,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R Z1896 u38 38),Z6256,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R (R Z2884 u24 24) u40 40),(R Z7169 u122 122),(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩,Z3847⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4178 u120 120),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1141,(R (R Z5460 u87 87) u96 96),Z1141,Z1141⟩,⟨(R Z2238 u108 108),(R Z6670 u122 122),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R Z3226 u122 122),Z7568,(R Z3226 u122 122),(R Z3226 u122 122)⟩⟩,⟨⟨(R u15 Z320 15),Z4572,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u84 Z1428 84),(R Z5731 u96 96),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6835,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3395,Z7755,Z3395,Z3395⟩⟩,⟨⟨Z612,(R (R Z4805 u72 72) u87 87),Z612,Z612⟩,⟨(R Z1735 u38 38),Z6087,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R Z2670 u20 20),Z7007,(R Z2670 u20 20),(R Z2670 u20 20)⟩,Z3635⟩,⟨⟨(R u79 Z753 79),(R Z5010 u96 96),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u102 Z1959 102),Z6334,(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R Z2987 u26 26),(R Z7234 u82 82),(R Z2987 u26 26),(R Z2987 u26 26)⟩,Z3903⟩⟩,⟨⟨⟨Z159,(R (R Z4357 u87 87) u120 120),Z159,Z159⟩,⟨(R u90 Z1262 90),(R Z5504 u87 87),(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨(R u44 (R u42 Z2256 42) 44),(R Z6714 u82 82),(R u44 (R u42 Z2256 42) 44),(R u44 (R u42 Z2256 42) 44)⟩,⟨(R u127 Z3254 127),Z7641,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4638 u120 120),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1482,(R Z5780 u120 120),Z1482,Z1482⟩,⟨(R u113 Z2526 113),Z6861,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3488,(R Z7796 u122 122),Z3488,Z3488⟩⟩,⟨⟨(R u79 Z647 79),(R (R Z4865 u72 72) u120 120),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1813,Z6154,Z1813,Z1813⟩,⟨(R u113 Z2727 113),(R Z7049 u82 82),(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3735⟩,⟨⟨Z811,(R Z5090 u87 87),Z811,Z811⟩,⟨(R u104 Z2010 104),Z6462,(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R u127 Z3062 127),(R Z7262 u82 82),(R u127 Z3062 127),(R u127 Z3062 127)⟩,(R Z4010 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4081,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u84 Z952 84),Z5149,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u44 (R u42 Z2139 42) 44),Z6560,(R u44 (R u42 Z2139 42) 44),(R u44 (R u42 Z2139 42) 44)⟩,⟨(R u63 Z3136 63),Z7345,(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R u65 Z227 65),Z4494,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1349,Z5616,Z1349,Z1349⟩,⟨Z2344,(R Z6753 u82 82),Z2344,Z2344⟩,⟨(R u127 Z3291 127),Z7683,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R Z507 u106 106),(R Z4723 u120 120),(R Z507 u106 106),(R Z507 u106 106)⟩,⟨(R u86 Z1534 86),Z5939,(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨(R u49 Z2548 49),(R Z6906 u82 82),(R u49 Z2548 49),(R u49 Z2548 49)⟩,Z3542⟩,⟨⟨Z703,(R Z4953 u87 87),Z703,Z703⟩,⟨Z1854,(R Z6220 u82 82),Z1854,Z1854⟩,⟨(R u86 Z2797 86),Z7126,(R u86 Z2797 86),(R u86 Z2797 86)⟩,Z3810⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4120,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u86 Z1057 86),(R (R Z5440 u87 87) u120 120),(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨(R u42 Z2155 42),Z6615,(R u42 Z2155 42),(R u42 Z2155 42)⟩,⟨Z3185,Z7434,Z3185,Z3185⟩⟩,⟨⟨(R u102 Z282 102),(R Z4538 u96 96),(R u102 Z282 102),(R u102 Z282 102)⟩,⟨Z1394,Z5704,Z1394,Z1394⟩,⟨Z2378,Z6815,Z2378,Z2378⟩,⟨Z3352,Z7727,Z3352,Z3352⟩⟩,⟨⟨(R u79 Z556 79),(R Z4749 u72 72),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R Z1630 u24 24),Z6030,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u113 Z2623 113),Z6980,(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3596⟩,⟨⟨(R u15 Z741 15),Z4989,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u102 Z1901 102),Z6280,(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R u49 Z2921 49),(R Z7176 u82 82),(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3868⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4325 u87 87) u96 96),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1151 u24 24),(R Z5465 u87 87),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨(R u44 (R u42 Z2244 42) 44),Z6695,(R u44 (R u42 Z2244 42) 44),(R u44 (R u42 Z2244 42) 44)⟩,⟨(R u63 Z3234 63),Z7591,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z354,(R Z4578 u120 120),Z354,Z354⟩,⟨(R u90 (R u84 Z1435 84) 90),(R (R Z5747 u96 96) u120 120),(R u90 (R u84 Z1435 84) 90),(R u90 (R u84 Z1435 84) 90)⟩,⟨Z2454,Z6839,Z2454,Z2454⟩,⟨Z3418,Z7763,Z3418,Z3418⟩⟩,⟨⟨(R Z616 u108 108),(R (R Z4812 u72 72) u87 87),(R Z616 u108 108),(R Z616 u108 108)⟩,⟨Z1765,(R Z6098 u122 122),Z1765,Z1765⟩,⟨(R u84 Z2682 84),(R Z7033 u122 122),(R u84 Z2682 84),(R u84 Z2682 84)⟩,Z3644⟩,⟨⟨(R u15 Z761 15),Z5017,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u104 (R u102 Z1964 102) 104),(R Z6346 u122 122),(R u104 (R u102 Z1964 102) 104),(R u104 (R u102 Z1964 102) 104)⟩,⟨(R u63 Z3025 63),(R Z7238 u82 82),(R u63 Z3025 63),(R u63 Z3025 63)⟩,Z3959⟩⟩,⟨⟨⟨(R Z166 u20 20),(R Z4364 u87 87),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R u90 Z1268 90),(R Z5508 u87 87),(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨(R u44 Z2260 44),Z6722,(R u44 Z2260 44),(R u44 Z2260 44)⟩,⟨(R u127 Z3258 127),Z7646,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u65 Z449 65),Z4678,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1495,Z5784,Z1495,Z1495⟩,⟨(R u113 Z2530 113),(R Z6873 u122 122),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3495,(R Z7816 u122 122),Z3495,Z3495⟩⟩,⟨⟨(R u79 Z658 79),(R (R Z4880 u72 72) u120 120),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1818,Z6162,Z1818,Z1818⟩,⟨(R u113 Z2739 113),Z7057,(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3756⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z5098 u87 87),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u104 (R u102 Z2058 102) 104),Z6482,(R u104 (R u102 Z2058 102) 104),(R u104 (R u102 Z2058 102) 104)⟩,⟨(R u44 Z3079 44),(R Z7279 u82 82),(R u44 Z3079 44),(R u44 Z3079 44)⟩,(R Z4028 u72 72)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25356 ok25356)
