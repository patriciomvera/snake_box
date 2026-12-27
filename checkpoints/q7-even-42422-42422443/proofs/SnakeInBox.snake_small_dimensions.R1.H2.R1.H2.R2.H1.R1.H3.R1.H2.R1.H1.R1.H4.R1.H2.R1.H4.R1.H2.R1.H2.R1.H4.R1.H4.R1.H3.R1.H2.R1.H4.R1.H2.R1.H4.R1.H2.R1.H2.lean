import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1_H4_R1_H2_R1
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
private def s36498 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3195139) (lf 8707709954294892953608) (lf 57349)) (node (lf 103914386137229) (lf 981874339434151964) (lf 7453367409167124955186) (lf 103914386137229)) (node (lf 15369609413) (lf 8265042148516679974936) (lf 15369609413) (lf 15369609413)) (node (lf 1990851) (lf 122610043125768) (lf 1990851) (lf 1990851))) (node (node (lf 40133852274697) (lf 3522863) (lf 7305739392490930634764) (lf 40133852274697)) (node (lf 15637880969) (lf 981891933365026870) (lf 1062968272872112202) (lf 15637880969)) (node (lf 8043708269824413548682) (lf 9298086840443081441308) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 16040943819) (lf 108858027065380) (lf 16040943819) (lf 16040943819))) (node (node (lf 1224996691971768328) (lf 3375457) (lf 7453331363877431509012) (lf 1224996691971768328)) (node (lf 64325255864341) (lf 138551552344176) (lf 64325255864341) (lf 64325255864341)) (node (lf 14430134419) (lf 8264961099116549947444) (lf 14430134419) (lf 14430134419)) (node (lf 13724936101522781798452) (lf 1062972119954849848) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 18143619751945) (lf 13086605328) (lf 118761349333028) (lf 18143619751945)) (node (lf 32439015923739) (lf 109958679560208) (lf 32439015923739) (lf 32439015923739)) (node (lf 14698569931) (lf 9298122893429356281928) (lf 14698569931) (lf 14698569931)) (node (lf 16980599027) (lf 1099005860212703327) (lf 16980599027) (lf 16980599027)))) (node (node (node (lf 1597575) (lf 3457297) (lf 1062968268442927112) (lf 1597575)) (node (lf 778255) (lf 107214866432046) (lf 9002857885863061717048) (lf 778255)) (node (lf 113812943986823) (lf 9298140881439586730008) (lf 113812943986823) (lf 113812943986823)) (node (lf 15638241477) (lf 1004410478438940684) (lf 15638241477) (lf 15638241477))) (node (node (lf 5033271307) (lf 3359035) (lf 972886380558991372) (lf 5033271307)) (node (lf 4093943821) (lf 1116994973108994106) (lf 4093943821) (lf 4093943821)) (node (lf 13758980293) (lf 927840484519739438) (lf 13758980293) (lf 13758980293)) (node (lf 1135037413930598604) (lf 1004403883113906214) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 14161240211) (lf 3375473) (lf 9003056024455457079316) (lf 14161240211)) (node (lf 1098979476296319124) (lf 85764994203664) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 14564237461) (lf 9298077846437966217268) (lf 14564237461) (lf 14564237461)) (node (lf 8121147479) (lf 909834881834975295) (lf 8121147479) (lf 8121147479))) (node (node (lf 101715094446217) (lf 123156241842192) (lf 7305757421183091310630) (lf 101715094446217)) (node (lf 1126002723126591642) (lf 1135024762163740688) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1843357) (lf 9150566957436944203852) (lf 1843357) (lf 1843357)) (node (lf 14020102025499227553852) (lf 8707493781512778776584) (lf 14020102025499227553852) (lf 14020102025499227553852)))) (node (node (node (lf 4630683653) (lf 3440925) (lf 828739301008506892) (lf 4630683653)) (node (lf 6509830173) (lf 136347495456814) (lf 972885284268572732) (lf 6509830173)) (node (lf 110514274869385) (lf 1116978477548290076) (lf 110514274869385) (lf 110514274869385)) (node (lf 16040911015) (lf 1004393986301149204) (lf 16040911015) (lf 16040911015))) (node (node (lf 1140957189) (lf 3260743) (lf 882786895388770324) (lf 1140957189)) (node (lf 32439284441139) (lf 1008918479804039244) (lf 32439284441139) (lf 32439284441139)) (node (lf 43435743043599) (lf 1116994970222805038) (lf 43435743043599) (lf 43435743043599)) (node (lf 131407344877774) (lf 1004403883382341674) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 10268876947) (lf 3424633) (lf 828760191729549348) (lf 10268876947)) (node (lf 828762948696850582) (lf 112155286683664) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 135804116066455) (lf 8043699250522946633782) (lf 135804116066455) (lf 135804116066455)) (node (lf 66528306077753) (lf 1004418178912763974) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 3959644179) (lf 878300893584719896) (lf 9002812842170206535722) (lf 3959644179)) (node (lf 139100906021045) (lf 702645112269930520) (lf 139100906021045) (lf 139100906021045)) (node (lf 1827031) (lf 9298167937122211463254) (lf 1827031) (lf 1827031)) (node (lf 1007735) (lf 846751500763168776) (lf 1007735) (lf 1007735)))) (node (node (node (lf 4765048839) (lf 3211559) (lf 6567806579146423091212) (lf 4765048839)) (node (lf 10773348927598900822020) (lf 1008905279020367907) (lf 7453376426261984362564) (lf 10773348927598900822020)) (node (lf 58829174317131) (lf 8264979100320919928860) (lf 58829174317131) (lf 58829174317131)) (node (lf 16712016103) (lf 122610043224084) (lf 16712016103) (lf 16712016103))) (node (node (lf 1140973575) (lf 3162451) (lf 9002776801278559600660) (lf 1140973575)) (node (lf 1482805) (lf 119859854573658) (lf 1482805) (lf 1482805)) (node (lf 123159128408264) (lf 1008919572671741998) (lf 123159128408264) (lf 123159128408264)) (node (lf 111830139851395719213236274) (lf 1044957721042681906) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 5838675991) (lf 3408255) (lf 891816085010481188) (lf 5838675991)) (node (lf 12416639129) (lf 1135006070465789968) (lf 12416639129) (lf 12416639129)) (node (lf 16711950553) (lf 8265060181606887161914) (lf 16711950553) (lf 16711950553)) (node (lf 136905641107641) (lf 1099000918181838922) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 85835946946058649289785356) (lf 1116999920173121560) (lf 8560181056392919564330) (lf 85835946946058649289785356)) (node (lf 565315) (lf 7527082313574408159256) (lf 565315) (lf 565315)) (node (lf 942187) (lf 666607518017028104) (lf 942187) (lf 942187)) (node (lf 1958111) (lf 6936741458422261956616) (lf 1958111) (lf 1958111))))) (node (node (node (node (lf 155655) (lf 3318163) (lf 7748515291257270468616) (lf 155655)) (node (lf 6936696433977169445004) (lf 89620667564060) (lf 972886383109128242) (lf 6936696433977169445004)) (node (lf 1630279) (lf 8043699234030272217112) (lf 1630279) (lf 1630279)) (node (lf 7315726437) (lf 1062972116733624328) (lf 7315726437) (lf 7315726437))) (node (node (lf 9740205143287027277828) (lf 3391797) (lf 8707691942095406694412) (lf 9740205143287027277828)) (node (lf 90068884532267569981440010) (lf 107214598438966) (lf 1062977069904658536) (lf 90068884532267569981440010)) (node (lf 1679437) (lf 8265123215508996046876) (lf 1679437) (lf 1679437)) (node (lf 15772246187) (lf 115455096930340) (lf 15772246187) (lf 15772246187))) (node (node (lf 3422724115) (lf 3490145) (lf 9002857866071852417044) (lf 3422724115)) (node (lf 64324987297813) (lf 83565970915344) (lf 64324987297813) (lf 64324987297813)) (node (lf 16443449555) (lf 837768494254080052) (lf 16443449555) (lf 16443449555)) (node (lf 16980549875) (lf 1004410481660166204) (lf 16980549875) (lf 16980549875))) (node (node (lf 10330320810210796666888) (lf 107214597963792) (lf 134154915053604) (lf 10330320810210796666888)) (node (lf 94905178124558541550600218) (lf 981896874993221648) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1843419) (lf 1008916275210747976) (lf 1843419) (lf 1843419)) (node (lf 16846315707) (lf 5460866824533992112136) (lf 16846315707) (lf 16846315707)))) (node (node (node (lf 1335443) (lf 3178773) (lf 6272559594774731063308) (lf 1335443)) (node (lf 1319055) (lf 112163272884270) (lf 9002893914660080746552) (lf 1319055)) (node (lf 8486430125394151096454) (lf 1116976278525575192) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1099008067021611204) (lf 945832893937762316) (lf 1099008067021611204) (lf 1099008067021611204))) (node (node (lf 9597722763) (lf 3506491) (lf 8560199054298754662412) (lf 9597722763)) (node (lf 1351139265865924644) (lf 963880284506996808) (lf 1351139265865924644) (lf 1351139265865924644)) (node (lf 130305886871693) (lf 1116991671687872558) (lf 130305886871693) (lf 130305886871693)) (node (lf 1135037413930598604) (lf 1004411579695415334) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 15944596496403) (lf 3482023) (lf 118758396182564) (lf 15944596496403)) (node (lf 31339772796967) (lf 900805692213133328) (lf 31339772796967) (lf 31339772796967)) (node (lf 2007189) (lf 8265105214304626065460) (lf 2007189) (lf 2007189)) (node (lf 16712130791) (lf 1004418178778546244) (lf 16712130791) (lf 16712130791))) (node (node (lf 119309428007049) (lf 136350381572112) (lf 7453367402570055188518) (lf 119309428007049)) (node (lf 68723570860085) (lf 1135026961187029008) (lf 68723570860085) (lf 68723570860085)) (node (lf 2072781) (lf 9298167931624653324364) (lf 2072781) (lf 2072781)) (node (lf 139105067180221) (lf 6567707497755597504520) (lf 139105067180221) (lf 139105067180221)))) (node (node (node (lf 13221568645) (lf 3359007) (lf 909804095509135372) (lf 13221568645)) (node (lf 10805813401) (lf 138546787147822) (lf 972886383780216892) (lf 10805813401)) (node (lf 128107668906183) (lf 7527082315773431414812) (lf 128107668906183) (lf 128107668906183)) (node (lf 1908841) (lf 828743701672427540) (lf 1908841) (lf 1908841))) (node (node (lf 5167620109) (lf 3162443) (lf 1044916484390027284) (lf 5167620109)) (node (lf 92487031319405306755432466) (lf 1135019267223158860) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 13893198023) (lf 963880277192015918) (lf 13893198023) (lf 13893198023)) (node (lf 13577380161132323242088) (lf 118758665084970) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 99516339658901) (lf 3539321) (lf 118759201587236) (lf 99516339658901)) (node (lf 1107986125593821334) (lf 7516569616) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 9076798002144061472918) (lf 9298086854736732602422) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 13872496543863466164280) (lf 1044957722384859206) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 6107389979) (lf 878304192119652376) (lf 8707691958588081111082) (lf 6107389979)) (node (lf 16980091037) (lf 819738698689396760) (lf 16980091037) (lf 16980091037)) (node (lf 193520556818464) (lf 1135026961187209306) (lf 193520556818464) (lf 193520556818464)) (node (lf 974911) (lf 118756382900232) (lf 974911) (lf 974911)))) (node (node (node (lf 13355786375) (lf 3162411) (lf 7305676342096147333132) (lf 13355786375)) (node (lf 12282290311) (lf 98963563118627) (lf 8560199085085080240196) (lf 12282290311)) (node (lf 58829979607051) (lf 8265042150715703230492) (lf 58829979607051) (lf 58829979607051)) (node (lf 15638241481) (lf 1099000914557960212) (lf 15638241481) (lf 15638241481))) (node (node (lf 5301723147) (lf 3342675) (lf 7305712375291212873748) (lf 5301723147)) (node (lf 64325255864371) (lf 1135026965952036954) (lf 64325255864371) (lf 64325255864371)) (node (lf 15034073288) (lf 117655261069358) (lf 15034073288) (lf 15034073288)) (node (lf 16443662515) (lf 1004410481391730744) (lf 16443662515) (lf 16443662515))) (node (node (lf 12282175639) (lf 3539327) (lf 1098981670956531748) (lf 12282175639)) (node (lf 136901614297241) (lf 1008906378532012048) (lf 136901614297241) (lf 136901614297241)) (node (lf 16711884953) (lf 9150593969139103825978) (lf 16711884953) (lf 16711884953)) (node (lf 136904835801273) (lf 1044957723190165586) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 10478020865789331144716) (lf 107212853067804) (lf 1062968270724628522) (lf 10478020865789331144716)) (node (lf 1614019) (lf 810731503327019032) (lf 1614019) (lf 1614019)) (node (lf 1892581) (lf 747672311309844488) (lf 1892581) (lf 1892581)) (node (lf 8658067569) (lf 6936777487219280986120) (lf 8658067569) (lf 8658067569))))) (node (node (node (node (lf 1106053) (lf 3211529) (lf 7748524298456525225992) (lf 1106053)) (node (lf 778273) (lf 1134992876326117404) (lf 9003056040948131495986) (lf 778273)) (node (lf 56630687883271) (lf 9298077831044803428376) (lf 56630687883271) (lf 56630687883271)) (node (lf 7852630117) (lf 1004384090159480844) (lf 7852630117) (lf 7852630117))) (node (node (lf 10268778629) (lf 3473719) (lf 972880883000770572) (lf 10268778629)) (node (lf 1053944578863022218) (lf 900822190994817082) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 59928551661581) (lf 9150593952646429409308) (lf 59928551661581) (lf 59928551661581)) (node (lf 7584194667) (lf 127550328922148) (lf 7584194667) (lf 7584194667))) (node (node (lf 82814444134824463330082835) (lf 3260771) (lf 8707745989688981749780) (lf 82814444134824463330082835)) (node (lf 134702591025331) (lf 900803493189845008) (lf 134702591025331) (lf 134702591025331)) (node (lf 1728661) (lf 8265042163909842763828) (lf 1728661) (lf 1728661)) (node (lf 16712114405) (lf 118759873044540) (lf 16712114405) (lf 16712114405))) (node (node (lf 10330428900450345582600) (lf 109964249595920) (lf 6567806593440074252326) (lf 10330428900450345582600)) (node (lf 103916399583387) (lf 1135019264605519888) (lf 103916399583387) (lf 103916399583387)) (node (lf 1794253) (lf 1135017065582559304) (lf 1794253) (lf 1794253)) (node (lf 9298289549712696230074) (lf 6567671468958578475016) (lf 9298289549712696230074) (lf 9298289549712696230074)))) (node (node (node (lf 872488965) (lf 3375385) (lf 7231790286609372577804) (lf 872488965)) (node (lf 1826971) (lf 119857706909742) (lf 972892980581646392) (lf 1826971)) (node (lf 57729259987013) (lf 819740897712652316) (lf 57729259987013) (lf 57729259987013)) (node (lf 7047274567) (lf 1044912086343999500) (lf 7047274567) (lf 7047274567))) (node (node (lf 11476787339) (lf 3178821) (lf 1098997065730392076) (lf 11476787339)) (node (lf 25841409253391) (lf 109964249923656) (lf 25841409253391) (lf 25841409253391)) (node (lf 1941709) (lf 1008906378532012078) (lf 1941709) (lf 1941709)) (node (lf 7584211047) (lf 1004418176765280294) (lf 7584211047) (lf 7584211047))) (node (node (lf 29139004465157) (lf 3178869) (lf 846770192460890148) (lf 29139004465157)) (node (lf 65424633258023) (lf 1008892084880637968) (lf 65424633258023) (lf 65424633258023)) (node (lf 65426781003847) (lf 9150593965840568942644) (lf 65426781003847) (lf 65426781003847)) (node (lf 16577880247) (lf 1044957722250641476) (lf 16577880247) (lf 16577880247))) (node (node (lf 7969822186296669536392) (lf 138546787147792) (lf 1044953871946678310) (lf 7969822186296669536392)) (node (lf 4094074909) (lf 136347495825424) (lf 4094074909) (lf 4094074909)) (node (lf 1135030266031079580) (lf 8265123242996786741326) (lf 1135030266031079580) (lf 1135030266031079580)) (node (lf 139104664527037) (lf 972858892499451912) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 882786900221427845) (lf 3490079) (lf 1062926485121433612) (lf 882786900221427845)) (node (lf 1843361) (lf 837768497676632116) (lf 8707773033276978577468) (lf 1843361)) (node (lf 13490495625) (lf 810733702350274588) (lf 13490495625) (lf 13490495625)) (node (lf 66527500738633) (lf 1004410478975811604) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 85771370446980) (lf 3293515) (lf 7231871355800711905300) (lf 85771370446980)) (node (lf 102816485367955) (lf 1135020366734786638) (lf 102816485367955) (lf 102816485367955)) (node (lf 13893165199) (lf 1117002666804314158) (lf 13893165199) (lf 13893165199)) (node (lf 1657395039200706664) (lf 1098971775352168490) (lf 1657395039200706664) (lf 1657395039200706664))) (node (node (lf 12147957909) (lf 3391869) (lf 846777889042399268) (lf 12147957909)) (node (lf 66524279136281) (lf 837768490630152208) (lf 66524279136281) (lf 66524279136281)) (node (lf 16711885015) (lf 9298167919530025418806) (lf 16711885015) (lf 16711885015)) (node (lf 136905775554777) (lf 1099000917913403462) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 12550627475) (lf 963859940656201752) (lf 972880885014036522) (lf 12550627475)) (node (lf 516143) (lf 927825091356901400) (lf 516143) (lf 516143)) (node (lf 1843417) (lf 9298276029010826690656) (lf 1843417) (lf 1843417)) (node (lf 2105591) (lf 6272640657369000624136) (lf 2105591) (lf 2105591)))) (node (node (node (lf 13355901063) (lf 3457325) (lf 8707628891700623392780) (lf 13355901063)) (node (lf 1368201) (lf 1135006073083625524) (lf 1098997069488488516) (lf 1368201)) (node (lf 99740291233316286277107722) (lf 7600977378459460927516) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 7315742795) (lf 122607492284452) (lf 7315742795) (lf 7315742795))) (node (node (lf 13892706439) (lf 3539287) (lf 8707664924895688933396) (lf 13892706439)) (node (lf 29140480991253) (lf 123158389456992) (lf 29140480991253) (lf 29140480991253)) (node (lf 50033618214931) (lf 1117012562409111598) (lf 50033618214931) (lf 50033618214931)) (node (lf 2007157) (lf 1004413779926663224) (lf 2007157) (lf 2007157))) (node (node (lf 12282159239) (lf 112163272884259) (lf 1044942872669356068) (lf 12282159239)) (node (lf 12416622745) (lf 918836583665713168) (lf 12416622745) (lf 12416622745)) (node (lf 136903761928345) (lf 9298276008120105762874) (lf 136903761928345) (lf 136903761928345)) (node (lf 9187586568371679461560) (lf 127557845188703) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 10537361557) (lf 878301993364799516) (lf 972878686527619122) (lf 10537361557)) (node (lf 1613893) (lf 819738702581776408) (lf 1613893) (lf 1613893)) (node (lf 1876131) (lf 1004406080123928584) (lf 1876131) (lf 1876131)) (node (lf 8657969249) (lf 972878683709046792) (lf 8657969249) (lf 8657969249))))) (node (node (node (node (lf 1597573) (lf 3326221) (lf 8560199052099731406856) (lf 1597573)) (node (lf 778267) (lf 107214463729710) (lf 7453331383668640809016) (lf 778267)) (node (lf 98531217821732469624815622) (lf 963853890657894424) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7852564517) (lf 765688908842614796) (lf 7852564517) (lf 7852564517))) (node (node (lf 900803497552822404) (lf 3211577) (lf 7305793435686459179020) (lf 900803497552822404)) (node (lf 7315218469) (lf 1008908582051905594) (lf 7315218469) (lf 7315218469)) (node (lf 13758980293) (lf 9298275991627431346204) (lf 13758980293) (lf 13758980293)) (node (lf 8389533805) (lf 134148203995172) (lf 8389533805) (lf 8389533805))) (node (node (lf 14161191059) (lf 3211625) (lf 8560199058696801173524) (lf 14161191059)) (node (lf 134702859460757) (lf 1008889885857349648) (lf 134702859460757) (lf 134702859460757)) (node (lf 1777861) (lf 8043699249423435006004) (lf 1777861) (lf 1777861)) (node (lf 9298276040563618513076) (lf 1098981670956818492) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 119307280507017) (lf 117658683621392) (lf 7305676356389798494246) (lf 119307280507017)) (node (lf 846779546229620890) (lf 1117005965339246608) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 14698520733) (lf 9298086866831360507980) (lf 14698520733) (lf 14698520733)) (node (lf 68727329366077) (lf 7305541231908302716936) (lf 68727329366077) (lf 68727329366077)))) (node (node (node (lf 1409392645) (lf 3490073) (lf 9002677717688710758412) (lf 1409392645)) (node (lf 999887088542466190) (lf 10939662382) (lf 8707908139066776682552) (lf 999887088542466190)) (node (lf 1477237857281687560) (lf 927827290380156956) (lf 1477237857281687560) (lf 1477237857281687560)) (node (lf 16577798375) (lf 1099000914021089292) (lf 16577798375) (lf 16577798375))) (node (node (lf 13624500363) (lf 3342661) (lf 765693303332306964) (lf 13624500363)) (node (lf 11142328850567594852390) (lf 963882483530252364) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 130305886822541) (lf 900822184887795758) (lf 130305886822541) (lf 130305886822541)) (node (lf 7449960495) (lf 1044957720237375526) (lf 7449960495) (lf 7449960495))) (node (node (lf 10182836929063844724740) (lf 3342709) (lf 118758664650788) (lf 10182836929063844724740)) (node (lf 101717107957911) (lf 98959536537616) (lf 101717107957911) (lf 101717107957911)) (node (lf 12618104422856248573974) (lf 9298276004821570879540) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 2039929) (lf 1099000917779185732) (lf 2039929) (lf 2039929))) (node (node (lf 1946378259) (lf 89620398587928) (lf 6936777505910978658346) (lf 1946378259)) (node (lf 12685107381) (lf 6641530511643681980440) (lf 12685107381) (lf 12685107381)) (node (lf 778327) (lf 1117005965339525198) (lf 778327) (lf 778327)) (node (lf 1056891) (lf 747672307484622856) (lf 1056891) (lf 1056891)))) (node (node (node (lf 2617319431) (lf 3260709) (lf 6936723446222775697420) (lf 2617319431)) (node (lf 417827) (lf 918841538447507508) (lf 1098997068951617596) (lf 417827)) (node (lf 15638012041) (lf 8264961085922410414108) (lf 15638012041) (lf 15638012041)) (node (lf 13282196222757368004680) (lf 1004413777510744084) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 918820095354028164) (lf 3359055) (lf 6936741465019331723284) (lf 918820095354028164)) (node (lf 8929061901273753084066) (lf 1117010368419266646) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 13893214409) (lf 112157702848558) (lf 13893214409) (lf 13893214409)) (node (lf 7986896979) (lf 1004410480989077554) (lf 7986896979) (lf 7986896979))) (node (node (lf 6641530511650192507012) (lf 3506557) (lf 1044936275599491108) (lf 6641530511650192507012)) (node (lf 1405189058262892568) (lf 981883680853491728) (lf 1405189058262892568) (lf 1405189058262892568)) (node (lf 123709622509721) (lf 8043681238323460374586) (lf 123709622509721) (lf 123709622509721)) (node (lf 141303956283625) (lf 122610043666506) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 1286173) (lf 1008913529116033048) (lf 972885283060613162) (lf 1286173)) (node (lf 1515681) (lf 1116976278525034520) (lf 1515681) (lf 1515681)) (node (lf 942181) (lf 122608834625599) (lf 942181) (lf 942181)) (node (lf 2056431) (lf 972868788104249352) (lf 2056431) (lf 2056431)))) (node (node (node (lf 13745036271623) (lf 3408175) (lf 8707664920497642422284) (lf 13745036271623)) (node (lf 15637733513) (lf 900819991971561526) (lf 1062968272603676742) (lf 15637733513)) (node (lf 120410282221707) (lf 918820093407363100) (lf 120410282221707) (lf 120410282221707)) (node (lf 16040960235) (lf 103360468844580) (lf 16040960235) (lf 16040960235))) (node (node (lf 10035172900632860393480) (lf 3473755) (lf 8707691946493453205524) (lf 10035172900632860393480)) (node (lf 33538930286613) (lf 1135030264486920288) (lf 33538930286613) (lf 33538930286613)) (node (lf 12470512451469747699730) (lf 136347495825454) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 68727597867061) (lf 122610043519032) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 1253401) (lf 107212584452112) (lf 1044943972181000228) (lf 1253401)) (node (lf 16711622809) (lf 1116994970222805008) (lf 16711622809) (lf 16711622809)) (node (lf 67626072694811) (lf 9150503904843137646664) (lf 67626072694811) (lf 67626072694811)) (node (lf 8389615707) (lf 129757339123820) (lf 8389615707) (lf 8389615707))) (node (node (lf 88521223348365) (lf 900827138327379996) (lf 7231970451485188653106) (lf 88521223348365)) (node (lf 11953940559313576148996) (lf 837753101091291160) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1892515) (lf 1004413776705437704) (lf 1892515) (lf 1892515)) (node (lf 2105593) (lf 7453331357280361742344) (lf 2105593) (lf 2105593)))))) (node (node (node (node (node (lf 90117) (lf 3219847) (lf 9002857859474782650376) (lf 90117)) (node (lf 10537312397) (lf 981891931620196380) (lf 972885283597484082) (lf 10537312397)) (node (lf 13758931077) (lf 900803495874592792) (lf 13758931077) (lf 13758931077)) (node (lf 1990819) (lf 1044909887320743944) (lf 1990819) (lf 1990819))) (node (node (lf 9740205138888510980100) (lf 3162419) (lf 7453313345080875483148) (lf 9740205138888510980100)) (node (lf 127555698213000) (lf 1008906383028650038) (lf 8707908148962381332554) (lf 127555698213000)) (node (lf 8634004080183119200394) (lf 8265105201110486532124) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16040943787) (lf 122608834625572) (lf 16040943787) (lf 16040943787))) (node (node (lf 1204243) (lf 3408225) (lf 972880883537641492) (lf 1204243)) (node (lf 33538661720085) (lf 1135043456478969976) (lf 33538661720085) (lf 33538661720085)) (node (lf 8929206034056095482002) (lf 819754095744565300) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 13724936103172250566708) (lf 1098979471933562936) (lf 13724936103172250566708) (lf 13724936103172250566708))) (node (node (lf 31338296188949) (lf 98966985670672) (lf 1062964968028782628) (lf 31338296188949)) (node (lf 67623924949035) (lf 1117002666804314128) (lf 67623924949035) (lf 67623924949035)) (node (lf 16846119115) (lf 8265123239698251857992) (lf 16846119115) (lf 16846119115)) (node (lf 16980599019) (lf 1099005867393450088) (lf 16980599019) (lf 16980599019)))) (node (node (node (lf 1204363) (lf 3490065) (lf 1098997065461956616) (lf 1204363)) (node (lf 86441664369572614215221262) (lf 109962102112302) (lf 7453367412465659838520) (lf 86441664369572614215221262)) (node (lf 118211393151111) (lf 1008889886931681304) (lf 118211393151111) (lf 118211393151111)) (node (lf 16443613413) (lf 891789698409218060) (lf 16443613413) (lf 16443613413))) (node (node (lf 2885804043) (lf 3391803) (lf 8560181039900245147660) (lf 2885804043)) (node (lf 7315365925) (lf 1116999922454822970) (lf 7315365925) (lf 7315365925)) (node (lf 112713566560397) (lf 963869282075574318) (lf 112713566560397) (lf 112713566560397)) (node (lf 138554371817700) (lf 1004406082137194534) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 14161436819) (lf 3408241) (lf 9003074038853966594068) (lf 14161436819)) (node (lf 1098981675319574676) (lf 810733698323546128) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 16443449493) (lf 8043708256622689763380) (lf 16443449493) (lf 16443449493)) (node (lf 8121147447) (lf 909834883244310596) (lf 8121147447) (lf 8121147447))) (node (node (lf 119307280490633) (lf 123158389325840) (lf 972880884745601062) (lf 119307280490633)) (node (lf 1548349) (lf 1008926169741606928) (lf 1548349) (lf 1548349)) (node (lf 16980385997) (lf 9298140910026889052236) (lf 16980385997) (lf 16980385997)) (node (lf 14020102025498824900668) (lf 9002641686692668473352) (lf 14020102025498824900668) (lf 14020102025498824900668)))) (node (node (node (lf 4630814725) (lf 3473693) (lf 846753699786424332) (lf 4630814725)) (node (lf 2214797329) (lf 136352529055790) (lf 8560172059089269456956) (lf 2214797329)) (node (lf 14564270279) (lf 1134992876326207516) (lf 14564270279) (lf 14564270279)) (node (lf 16577781959) (lf 765693306889125908) (lf 16577781959) (lf 16577781959))) (node (node (lf 1946296333) (lf 3293511) (lf 909808493555646484) (lf 1946296333)) (node (lf 63225610018867) (lf 112161125695564) (lf 63225610018867) (lf 63225610018867)) (node (lf 61028197556239) (lf 1135009369000722478) (lf 61028197556239) (lf 61028197556239)) (node (lf 62129856946281) (lf 882798991828877354) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 10537312403) (lf 3449251) (lf 846774590507466788) (lf 10537312403)) (node (lf 1107986675685277862) (lf 113254932529168) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 9076798002144061571270) (lf 8265060179407863906358) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 13872528070710259515496) (lf 118760544133190) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 6107127827) (lf 819744752580083736) (lf 6936804527508742930474) (lf 6107127827)) (node (lf 139100906021021) (lf 9150287705672744402968) (lf 139100906021021) (lf 139100906021021)) (node (lf 1827023) (lf 1135024762163953750) (lf 1827023) (lf 1827023)) (node (lf 1007727) (lf 882780298319003656) (lf 1007727) (lf 1007727)))) (node (node (node (lf 9597689991) (lf 3260711) (lf 6789167508031340363788) (lf 9597689991)) (node (lf 1368103) (lf 1008905283517022260) (lf 7748524331441874059332) (lf 1368103)) (node (lf 58829979623499) (lf 837755300114546716) (lf 58829979623499) (lf 58829979623499)) (node (lf 15638257865) (lf 1044916484390510612) (lf 15638257865) (lf 15638257865))) (node (node (lf 3154255887) (lf 3195219) (lf 6789203541226405904404) (lf 3154255887)) (node (lf 33538930286643) (lf 1117012565295038554) (lf 33538930286643) (lf 33538930286643)) (node (lf 123159128408264) (lf 1117005965339246638) (lf 123159128408264) (lf 123159128408264)) (node (lf 16577896691) (lf 1099000916571226162) (lf 16577896691) (lf 16577896691))) (node (node (lf 5838921751) (lf 3441023) (lf 118759872757796) (lf 5838921751)) (node (lf 16711622839) (lf 900819985864507408) (lf 16711622839) (lf 16711622839)) (node (lf 15101272217) (lf 918836586081779770) (lf 15101272217) (lf 15101272217)) (node (lf 141303956185305) (lf 118761349439570) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 10477894764999764770828) (lf 1134996726496591896) (lf 8707755008982864412714) (lf 10477894764999764770828)) (node (lf 581699) (lf 7896017195049270280216) (lf 581699) (lf 581699)) (node (lf 876579) (lf 1004384089891045384) (lf 876579) (lf 876579)) (node (lf 1153058960071049438) (lf 7231889363602151653384) (lf 1153058960071049438) (lf 1153058960071049438))))) (node (node (node (node (lf 155659) (lf 3326211) (lf 972885280778911752) (lf 155659)) (node (lf 270363) (lf 107212853608476) (lf 972892980178993202) (lf 270363)) (node (lf 47834058006599) (lf 8265060162915189489688) (lf 47834058006599) (lf 47834058006599)) (node (lf 7852597349) (lf 1098953083654496264) (lf 7852597349) (lf 7852597349))) (node (node (lf 10268778631) (lf 3359031) (lf 9002839847275296391180) (lf 10268778631)) (node (lf 102266058326154) (lf 1116999922186387510) (lf 1099008065946943596) (lf 102266058326154)) (node (lf 59928551710789) (lf 981870488190664732) (lf 59928551710789) (lf 59928551710789)) (node (lf 9224444023324234301610) (lf 122609640030244) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 5570207763) (lf 3514795) (lf 7453367392674450538516) (lf 5570207763)) (node (lf 93091568025198314593337364) (lf 810731499300257808) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 14564352149) (lf 9150422829054728552500) (lf 14564352149) (lf 14564352149)) (node (lf 139104933028069) (lf 1004411581171810364) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 10330428900450345598996) (lf 102265520603152) (lf 1062977062656868388) (lf 10330428900450345598996)) (node (lf 103916399648939) (lf 1008918473160097808) (lf 103916399648939) (lf 103916399648939)) (node (lf 15101288653) (lf 9150593976835685220424) (lf 15101288653) (lf 15101288653)) (node (lf 16846250203) (lf 630578717038575624) (lf 16846250203) (lf 16846250203)))) (node (node (node (lf 1597587) (lf 3277077) (lf 6567707499954620760076) (lf 1597587)) (node (lf 1826977) (lf 113260637044782) (lf 972886383511781432) (lf 1826977)) (node (lf 8486466154191170060422) (lf 1134990677303492632) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1892455) (lf 1004418175020449804) (lf 1892455) (lf 1892455))) (node (node (lf 10403029131) (lf 3522875) (lf 8707809035685718540300) (lf 10403029131)) (node (lf 1351139264657915916) (lf 981894683016511560) (lf 1351139264657915916) (lf 1351139264657915916)) (node (lf 1679557) (lf 1135006070465789998) (lf 1679557) (lf 1679557)) (node (lf 138554371768524) (lf 909818390569893926) (lf 138554371768524) (lf 138554371768524))) (node (node (lf 29138736029715) (lf 3506545) (lf 1062940778772611108) (lf 29138736029715)) (node (lf 31339772796951) (lf 918820090991050768) (lf 31339772796951) (lf 31339772796951)) (node (lf 16443285653) (lf 963869283820683316) (lf 16443285653) (lf 16443285653)) (node (lf 16712130775) (lf 118760409915460) (lf 16712130775) (lf 16712130775))) (node (node (lf 6789122479188201341064) (lf 136352529055760) (lf 972885282792177702) (lf 6789122479188201341064)) (node (lf 4094124061) (lf 123152819290128) (lf 4094124061) (lf 4094124061)) (node (lf 1679517) (lf 1117004865827897420) (lf 1679517) (lf 1679517)) (node (lf 141304224719085) (lf 6936642379230459625480) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 10000375941) (lf 3408159) (lf 945832893064970252) (lf 10000375941)) (node (lf 1319069) (lf 138551552344110) (lf 8560181066288524214332) (lf 1319069)) (node (lf 119310502125705) (lf 7600869292068403839004) (lf 119310502125705) (lf 119310502125705)) (node (lf 62129454243913) (lf 1004403881905946644) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 81000833945388945089052676) (lf 3195211) (lf 1062930883167944724) (lf 81000833945388945089052676)) (node (lf 102816619602099) (lf 1135019269370642508) (lf 102816619602099) (lf 102816619602099)) (node (lf 16040714443) (lf 981894675969933358) (lf 16040714443) (lf 16040714443)) (node (lf 1657386792662171752) (lf 122610043404330) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 10537345173) (lf 3187075) (lf 1044932977064558628) (lf 10537345173)) (node (lf 1515577) (lf 136347495284752) (lf 1515577) (lf 1515577)) (node (lf 9076798001593970114710) (lf 8265105215404137693238) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 13872528070710259417144) (lf 1062958370959122502) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 10537361555) (lf 918823944382414872) (lf 9002839863767970807850) (lf 10537361555)) (node (lf 1135011022429913244) (lf 837753097467314200) (lf 1135011022429913244) (lf 1135011022429913244)) (node (lf 1585337444088922144) (lf 9298276025712291807322) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 909407) (lf 1044909887320260616) (lf 909407) (lf 909407)))) (node (node (node (lf 11208351879) (lf 3326251) (lf 7748398199865981878284) (lf 11208351879)) (node (lf 15503646887) (lf 98966986162228) (lf 8707809066472044118084) (lf 15503646887)) (node (lf 99740291233317385855918146) (lf 900805694897848348) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 16712016073) (lf 122606686879780) (lf 16712016073) (lf 16712016073))) (node (node (lf 5301723143) (lf 3359063) (lf 7453286327881157722132) (lf 5301723143)) (node (lf 33538661834789) (lf 123152819290147) (lf 33538661834789) (lf 33538661834789)) (node (lf 15034056904) (lf 1135024762163740718) (lf 15034056904) (lf 15034056904)) (node (lf 16577880243) (lf 891813887665029176) (lf 16577880243) (lf 16577880243))) (node (node (lf 14429659287) (lf 13086515216) (lf 891820483057057828) (lf 14429659287)) (node (lf 1515701) (lf 100063074762768) (lf 1515701) (lf 1515701)) (node (lf 136904298930377) (lf 9298167921729048674362) (lf 136904298930377) (lf 136904298930377)) (node (lf 9445854497302812360920) (lf 1062964968028889170) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 10478020867438799912972) (lf 810737553593761820) (lf 8707908131370195288106) (lf 10478020867438799912972)) (node (lf 1630403) (lf 9150395792063801491480) (lf 1630403) (lf 1630403)) (node (lf 1925349) (lf 1004393985495842824) (lf 1925349) (lf 1925349)) (node (lf 8658067553) (lf 7231925392399170682888) (lf 8658067553) (lf 8658067553))))) (node (node (node (node (lf 1138821) (lf 3260681) (lf 972886380290555912) (lf 1138821)) (node (lf 221207) (lf 1134996726765027356) (lf 9003074055346641010738) (lf 221207)) (node (lf 98531217821735768226848834) (lf 7896134288639582126104) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 7315693637) (lf 76972189581324) (lf 7315693637) (lf 7315693637))) (node (node (lf 110511187370117) (lf 3506487) (lf 8560136003903971360780) (lf 110511187370117)) (node (lf 1053944578863022218) (lf 900827140340645946) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 1495254455082893380) (lf 9298167905236374257692) (lf 1495254455082893380) (lf 1495254455082893380)) (node (lf 68726792478797) (lf 127558314950692) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 10134659219) (lf 3309923) (lf 9002893894868871446548) (lf 10134659219)) (node (lf 103915996995733) (lf 918817891967762448) (lf 103915996995733) (lf 103915996995733)) (node (lf 16443400389) (lf 900818889037381684) (lf 16443400389) (lf 16443400389)) (node (lf 16712114357) (lf 122610043551804) (lf 16712114357) (lf 16712114357))) (node (node (lf 84122774184073) (lf 112161125400592) (lf 6789167522324991524902) (lf 84122774184073)) (node (lf 138001394393259) (lf 981897974504865808) (lf 138001394393259) (lf 138001394393259)) (node (lf 2072795) (lf 9298276015816687157320) (lf 2072795) (lf 2072795)) (node (lf 2072701) (lf 6789032397843495747592) (lf 2072701) (lf 2072701)))) (node (node (node (lf 1409359877) (lf 3408153) (lf 7453151215494289850380) (lf 1409359877)) (node (lf 1237135) (lf 119859854393390) (lf 1044953873154637880) (lf 1237135)) (node (lf 40136939708425) (lf 837755296490569756) (lf 40136939708425) (lf 40136939708425)) (node (lf 7047274535) (lf 1044957718492545036) (lf 7047274535) (lf 7047274535))) (node (node (lf 13624270987) (lf 3195205) (lf 8707908114877520871436) (lf 13624270987)) (node (lf 61026049810471) (lf 1117002666804314147) (lf 61026049810471) (lf 61026049810471)) (node (lf 1679501) (lf 100063074762798) (lf 1679501) (lf 1679501)) (node (lf 7584211023) (lf 118758396649510) (lf 7584211023) (lf 7584211023))) (node (node (lf 83417800140907063963435012) (lf 3195253) (lf 882798990016725028) (lf 83417800140907063963435012)) (node (lf 93696104730989123407855638) (lf 85769423388688) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 47834326425623) (lf 9298167918430513791028) (lf 47834326425623) (lf 47834326425623)) (node (lf 16577781943) (lf 1062957271447494724) (lf 16577781943) (lf 16577781943))) (node (node (lf 7969822190145161576584) (lf 138551552344080) (lf 1062968270456193062) (lf 7969822190145161576584)) (node (lf 8389107765) (lf 138546787516432) (lf 8389107765) (lf 8389107765)) (node (lf 1826911) (lf 9150566958536455831630) (lf 1826911) (lf 1826911)) (node (lf 16980549821) (lf 8559955857719852957704) (lf 16980549821) (lf 16980549821)))) (node (node (node (lf 1105927) (lf 3522847) (lf 1098955282677268492) (lf 1105927)) (node (lf 303139) (lf 878304193998700596) (lf 8560235109484052758588) (lf 303139)) (node (lf 119310502109321) (lf 9150395794262824747036) (lf 119310502109321) (lf 119310502109321)) (node (lf 66528037642313) (lf 891794096455729172) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 918820095354028164) (lf 3342667) (lf 9002758786880050085908) (lf 918820095354028164)) (node (lf 133603213615283) (lf 981902379597906006) (lf 133603213615283) (lf 133603213615283)) (node (lf 16040714383) (lf 1135017065582231598) (lf 16040714383) (lf 16040714383)) (node (lf 1990771) (lf 1099000916034355242) (lf 1990771) (lf 1990771))) (node (node (lf 10537312389) (lf 3416479) (lf 882806686598234148) (lf 10537312389)) (node (lf 66524279119897) (lf 900818886352863248) (lf 66524279119897) (lf 66524279119897)) (node (lf 14564384921) (lf 1116992771199991862) (lf 14564384921) (lf 14564384921)) (node (lf 136905775456473) (lf 945866978798223434) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 12550627467) (lf 963877532842246168) (lf 8560136020396645777450) (lf 12550627467)) (node (lf 1548473) (lf 981868287690653720) (lf 1548473) (lf 1548473)) (node (lf 2105569) (lf 1135043453861691504) (lf 2105569) (lf 2105569)) (node (lf 2105583) (lf 6936723444023752441864) (lf 2105583) (lf 2105583)))) (node (node (node (lf 13356032135) (lf 3506477) (lf 9002776796880513089548) (lf 13356032135)) (node (lf 1908903) (lf 1135014320561684532) (lf 8707908145663846449220) (lf 1908903)) (node (lf 99740291233317385788735498) (lf 7896125283639350624284) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7315742763) (lf 101159298072612) (lf 7315742763) (lf 7315742763))) (node (node (lf 113259295359110) (lf 3359067) (lf 9002812830075578630164) (lf 113259295359110)) (node (lf 64324987412517) (lf 1117015863829921888) (lf 64324987412517) (lf 64324987412517)) (node (lf 63228026183699) (lf 123152819290158) (lf 63228026183699) (lf 63228026183699)) (node (lf 68727597867123) (lf 945857083193573432) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 14429642887) (lf 117660831105059) (lf 1062957271447273508) (lf 14429642887)) (node (lf 16711622837) (lf 981886979388424208) (lf 16711622837) (lf 16711622837)) (node (lf 9150593986187843141784) (lf 8043699260418551283784) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 9445854497302006923448) (lf 127558315868264) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 103914386186381) (lf 837759151358033948) (lf 8560118010396182773810) (lf 103914386186381)) (node (lf 11953940561512800755778) (lf 7527109335172172431384) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 1925351) (lf 882780300131205128) (lf 1925351) (lf 1925351)) (node (lf 17249050873) (lf 8707691939896383438856) (lf 17249050873) (lf 17249050873))))) (node (node (node (node (lf 1138823) (lf 3375377) (lf 8707773004689676255240) (lf 1138823)) (node (lf 188431) (lf 100066497314862) (lf 972880885953560632) (lf 188431)) (node (lf 98531217821735768159698950) (lf 8265123213309972791320) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 6778560549) (lf 828739303625916428) (lf 6778560549) (lf 6778560549))) (node (node (lf 1138699) (lf 3277113) (lf 972885281047347212) (lf 1138699)) (node (lf 4093992973) (lf 1008913531397734458) (lf 4093992973) (lf 4093992973)) (node (lf 1679563) (lf 819754091852234798) (lf 1679563) (lf 1679563)) (node (lf 7584194637) (lf 134155384815652) (lf 7584194637) (lf 7584194637))) (node (node (lf 12013723795) (lf 3309929) (lf 8707773011286746021908) (lf 12013723795)) (node (lf 846777897163571348) (lf 83570400100368) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 2007257) (lf 8265060178308352278580) (lf 2007257) (lf 2007257)) (node (lf 2023543) (lf 1099000917242314812) (lf 2023543) (lf 2023543))) (node (node (lf 88520954912905) (lf 117660831105040) (lf 8707628905994274553894) (lf 88520954912905)) (node (lf 1126003273486450858) (lf 1135020364117164048) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 16980336797) (lf 8265105227498765598796) (lf 16980336797) (lf 16980336797)) (node (lf 14020102025499227619436) (lf 7453115184498247565320) (lf 14020102025499227619436) (lf 14020102025499227619436)))) (node (node (node (lf 2483134469) (lf 3522841) (lf 747674506507878412) (lf 2483134469)) (node (lf 1318945) (lf 13087146030) (lf 9003074058645175894072) (lf 1318945)) (node (lf 13490512069) (lf 981870486713909276) (lf 13490512069) (lf 13490512069)) (node (lf 15638257863) (lf 81370236092436) (lf 15638257863) (lf 15638257863))) (node (node (lf 7453250302387237781643) (lf 3162439) (lf 801722100888141844) (lf 7453250302387237781643)) (node (lf 11142328850567594852366) (lf 981896879892283468) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 15906480269) (lf 918836583665713198) (lf 15906480269) (lf 15906480269)) (node (lf 7449731119) (lf 1062940778773078054) (lf 7449731119) (lf 7449731119))) (node (node (lf 10182836931262867980292) (lf 3252619) (lf 1044928579017981988) (lf 10182836931262867980292)) (node (lf 100617327796375) (lf 100059182383120) (lf 100617327796375) (lf 100617327796375)) (node (lf 119311441748167) (lf 7527172402059630149686) (lf 119311441748167) (lf 119311441748167)) (node (lf 66528440393833) (lf 909835982755938374) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 1946378251) (lf 83567380381720) (lf 7231925411090868355114) (lf 1946378251)) (node (lf 12685107357) (lf 7379400274593406222360) (lf 12685107357) (lf 12685107357)) (node (lf 778319) (lf 1135020364117442638) (lf 778319) (lf 778319)) (node (lf 1056887) (lf 765686706262540296) (lf 1056887) (lf 1056887)))) (node (node (node (lf 4764803079) (lf 3309861) (lf 7305658327697637818380) (lf 4764803079)) (node (lf 1368227) (lf 963877534721294388) (lf 8707908141265799938108) (lf 1368227)) (node (lf 8560262138234951729288) (lf 819740901605031964) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 13282196226605860044872) (lf 945837291984273428) (lf 13282196226605860044872) (lf 13282196226605860044872))) (node (node (lf 112160656171140) (lf 3457359) (lf 7305676346494193844244) (lf 112160656171140)) (node (lf 8929043885775664726162) (lf 1135024766928781398) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 15101190349) (lf 1117004865827602478) (lf 15101190349) (lf 15101190349)) (node (lf 8255332435) (lf 1004411580500721714) (lf 8255332435) (lf 8255332435))) (node (node (lf 1237015) (lf 3539325) (lf 1062950674377408548) (lf 1237015)) (node (lf 12416639157) (lf 1008905279020367888) (lf 12416639157) (lf 12416639157)) (node (lf 119311441666201) (lf 8265042167208377647162) (lf 119311441666201) (lf 119311441666201)) (node (lf 141303956283609) (lf 1044946171204460618) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 33537051025429) (lf 89620399128600) (lf 8560172049193664806954) (lf 33537051025429)) (node (lf 2105529) (lf 1134990677302951960) (lf 2105529) (lf 2105529)) (node (lf 942183) (lf 127558314950719) (lf 942183) (lf 942183)) (node (lf 2056415) (lf 9002758780282980319240) (lf 2056415) (lf 2056415)))) (node (node (node (lf 40133852209159) (lf 3440943) (lf 9002812825677532119052) (lf 40133852209159)) (node (lf 1515657) (lf 900827140072210486) (lf 9003074066341757288518) (lf 1515657)) (node (lf 120410416439435) (lf 9150503880653881835548) (lf 120410416439435) (lf 120410416439435)) (node (lf 16846266603) (lf 122608163455012) (lf 16846266603) (lf 16846266603))) (node (node (lf 1224988445433233416) (lf 3490139) (lf 9002839851673342902292) (lf 1224988445433233416)) (node (lf 64325524332597) (lf 136350381572208) (lf 64325524332597) (lf 64325524332597)) (node (lf 12470512453668770955282) (lf 138546787516462) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 13724936103172250681444) (lf 1044936275599810616) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 13745439023113) (lf 89620666875920) (lf 1062958370958917668) (lf 13745439023113)) (node (lf 16711622809) (lf 1135009369000722448) (lf 16711622809) (lf 16711622809)) (node (lf 12765696389844703002698) (lf 9298077857433082495048) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 8389615675) (lf 134155385634932) (lf 8389615675) (lf 8389615675))) (node (node (lf 103914654638229) (lf 918823944650850332) (lf 972880885550907442) (lf 103914654638229)) (node (lf 11953940561512599404548) (lf 9150422813661565763608) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 1990891) (lf 945830694914506760) (lf 1990891) (lf 1990891)) (node (lf 2105569) (lf 7748479262460251439112) (lf 2105569) (lf 2105569)))))) (node (node (node (node (node (lf 155653) (lf 3285391) (lf 7305793433487435923464) (lf 155653)) (node (lf 12684861589) (lf 1008895937198424092) (lf 8707746006181656166450) (lf 12684861589)) (node (lf 15369543813) (lf 9150485864056349065240) (lf 15369543813) (lf 15369543813)) (node (lf 8929278100447367282850) (lf 1044957718224109576) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 9740205143286557491204) (lf 3195187) (lf 972878683977482252) (lf 9740205143286557491204)) (node (lf 1400875) (lf 1008913531129298998) (lf 9003056054142271029322) (lf 1400875)) (node (lf 8634058123378647646346) (lf 963856089681149980) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 16846250187) (lf 111057050353700) (lf 16846250187) (lf 16846250187))) (node (node (lf 1543675923) (lf 3440993) (lf 8560136008302017871892) (lf 1543675923)) (node (lf 64325524299813) (lf 1135043458626453624) (lf 64325524299813) (lf 64325524299813)) (node (lf 1777875) (lf 7379535397975390371892) (lf 1777875) (lf 1777875)) (node (lf 139104933028083) (lf 1099000916973879352) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 31337759285257) (lf 107214463729680) (lf 127557845188644) (lf 31337759285257)) (node (lf 94902964506261946789871642) (lf 1135017065582231568) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 14698504347) (lf 981894677446475848) (lf 14698504347) (lf 14698504347)) (node (lf 16980598971) (lf 1099008059235991647) (lf 16980598971) (lf 16980598971)))) (node (node (node (lf 1335435) (lf 3522833) (lf 9003074032256896827400) (lf 1335435)) (node (lf 1319067) (lf 109964249595950) (lf 972885284000137272) (lf 1319067)) (node (lf 8486466157489772093634) (lf 9150593950447406153752) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 15906676933) (lf 1004411577950584844) (lf 15906676933) (lf 15906676933))) (node (node (lf 5033287691) (lf 3440955) (lf 8707754992490189996044) (lf 5033287691)) (node (lf 7315169293) (lf 1135009371618508858) (lf 7315169293) (lf 7315169293)) (node (lf 15906480331) (lf 1008905279020367918) (lf 15906480331) (lf 15906480331)) (node (lf 130307833233612) (lf 882796792805621798) (lf 130307833233612) (lf 130307833233612))) (node (node (lf 7748434236364146507923) (lf 3441009) (lf 765703198936973348) (lf 7748434236364146507923)) (node (lf 1098981675520925844) (lf 819740897712504848) (lf 1098981675520925844) (lf 1098981675520925844)) (node (lf 2007237) (lf 927840486801653812) (lf 2007237) (lf 2007237)) (node (lf 7986667575) (lf 1004413780731969604) (lf 7986667575) (lf 7986667575))) (node (node (lf 119309428007061) (lf 10939662352) (lf 8707709970787567370278) (lf 119309428007061)) (node (lf 4094124085) (lf 119854284357648) (lf 4094124085) (lf 4094124085)) (node (lf 15101173917) (lf 1008918474234003532) (lf 15101173917) (lf 15101173917)) (node (lf 139105067245805) (lf 666607514057605128) (lf 139105067245805) (lf 139105067245805)))) (node (node (node (lf 9463472261) (lf 3490077) (lf 882782497342259212) (lf 9463472261)) (node (lf 6509830169) (lf 138546786975779) (lf 8707746011679214305340) (lf 6509830169)) (node (lf 15638012103) (lf 6715425576528734748700) (lf 15638012103) (lf 15638012103)) (node (lf 16577781927) (lf 1004396185324437524) (lf 16577781927) (lf 16577781927))) (node (node (lf 42333143965709) (lf 3342663) (lf 945837291111481364) (lf 42333143965709)) (node (lf 63225878437907) (lf 112163273179212) (lf 63225878437907) (lf 63225878437907)) (node (lf 12322920488879339945998) (lf 918844280247222318) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 70926084186217) (lf 1004410480452206634) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 12147925139) (lf 3473785) (lf 882803388063301668) (lf 12147925139)) (node (lf 1107986675685277846) (lf 117653515911184) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 8191327264458147414166) (lf 918834387058524214) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 113643749955258445950943288) (lf 122610043633734) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 3959644171) (lf 878301993096364056) (lf 7231952432688632627242) (lf 3959644171)) (node (lf 12685058205) (lf 9297861658262689251352) (lf 12685058205) (lf 12685058205)) (node (lf 1843297) (lf 1008926170815397978) (lf 1843297) (lf 1843297)) (node (lf 1007711) (lf 891787497707962376) (lf 1007711) (lf 1007711)))) (node (node (node (lf 10134560903) (lf 3309863) (lf 6936741460621285212172) (lf 10134560903)) (node (lf 10847144907794593103878) (lf 1008905279020490804) (lf 972886384317087812) (lf 10847144907794593103878)) (node (lf 50032947060747) (lf 7527172387765978988572) (lf 50032947060747) (lf 50032947060747)) (node (lf 136904835899593) (lf 1044957719029415956) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 5301739535) (lf 3227987) (lf 6936777493816350752788) (lf 5301739535)) (node (lf 31339638579237) (lf 1117012567442522202) (lf 31339638579237) (lf 31339638579237)) (node (lf 13826097352) (lf 1135020364117164078) (lf 13826097352) (lf 13826097352)) (node (lf 16846332147) (lf 1004406083345154104) (lf 16846332147) (lf 16846332147))) (node (node (lf 10268893331) (lf 3473791) (lf 1044938474622779428) (lf 10268893331)) (node (lf 12416639129) (lf 918834384642424848) (lf 12416639129) (lf 12416639129)) (node (lf 16711885001) (lf 9298077849736501100602) (lf 16711885001) (lf 16711885001)) (node (lf 141303956185273) (lf 122610043732050) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 10478020867438799962132) (lf 1135014318682636312) (lf 9002902914162754109482) (lf 10478020867438799962132)) (node (lf 614467) (lf 8043591147639215128600) (lf 614467) (lf 614467)) (node (lf 942147) (lf 74773166325768) (lf 942147) (lf 942147)) (node (lf 2105473) (lf 972870987127537672) (lf 2105473) (lf 2105473))))) (node (node (node (node (lf 286739) (lf 3350935) (lf 8707745983091911983112) (lf 286739)) (node (lf 270359) (lf 1116982328255512604) (lf 1062968271261499442) (lf 270359)) (node (lf 56630687899719) (lf 918817894384107544) (lf 56630687899719) (lf 56630687899719)) (node (lf 7047258181) (lf 1099000913752653832) (lf 7047258181) (lf 7047258181))) (node (node (lf 110511187370119) (lf 3408183) (lf 7231970430594467725324) (lf 110511187370119)) (node (lf 128655344099490) (lf 1135007172595253302) (lf 9003074085033454960744) (lf 128655344099490)) (node (lf 42336231399437) (lf 9150566931048665137180) (lf 42336231399437) (lf 42336231399437)) (node (lf 1941613) (lf 14496292900) (lf 1941613) (lf 1941613))) (node (node (lf 5570256915) (lf 3539297) (lf 7748515297854340235284) (lf 5570256915)) (node (lf 103916265447603) (lf 819738698689216528) (lf 103916265447603) (lf 103916265447603)) (node (lf 1728709) (lf 7527172400960118521908) (lf 1728709) (lf 1728709)) (node (lf 16980582645) (lf 909830485197799484) (lf 16980582645) (lf 16980582645))) (node (node (lf 10330428896601853558792) (lf 107214866432016) (lf 1099005860212703268) (lf 10330428896601853558792)) (node (lf 103916399648923) (lf 112157702848528) (lf 103916399648923) (lf 103916399648923)) (node (lf 16980386011) (lf 9298167929425630068808) (lf 16980386011) (lf 16980386011)) (node (lf 16846250171) (lf 6124949611188743929864) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 7158066364012550996100) (lf 3293461) (lf 6789068428839538032652) (lf 7158066364012550996100)) (node (lf 1269911) (lf 117658683621422) (lf 972888582535069752) (lf 1269911)) (node (lf 8486466157489704943750) (lf 9298275989428408090648) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7449944167) (lf 118756651819020) (lf 7449944167) (lf 7449944167))) (node (node (lf 11476770955) (lf 3350935) (lf 1044953870201847820) (lf 11476770955)) (node (lf 1351139265865924620) (lf 1008916274136809507) (lf 1351139265865924620) (lf 1351139265865924620)) (node (lf 15906480325) (lf 900819985864507438) (lf 15906480325) (lf 15906480325)) (node (lf 1957999) (lf 1004413778718703654) (lf 1957999) (lf 1957999))) (node (node (lf 15944596496389) (lf 3539313) (lf 801734195516096548) (lf 15944596496389)) (node (lf 31339772698647) (lf 963856087935844368) (lf 31339772698647) (lf 31339772698647)) (node (lf 1098997070428668052) (lf 981883682330198068) (lf 1098997070428668052) (lf 1098997070428668052)) (node (lf 16712130743) (lf 122610043617348) (lf 16712130743) (lf 16712130743))) (node (node (lf 7969714099905612644488) (lf 138546786885648) (lf 8707745999584586399782) (lf 7969714099905612644488)) (node (lf 8389107771) (lf 1117015860944044048) (lf 8389107771) (lf 8389107771)) (node (lf 2072733) (lf 1135019264605814860) (lf 2072733) (lf 2072733)) (node (lf 141304224653501) (lf 7231790284410349322248) (lf 141304224653501) (lf 141304224653501)))) (node (node (node (lf 13221601413) (lf 3440927) (lf 118756651335692) (lf 13221601413)) (node (lf 1319065) (lf 819754099167117364) (lf 972888582803505212) (lf 1319065)) (node (lf 14564270277) (lf 8043591149838238384156) (lf 14564270277) (lf 14564270277)) (node (lf 66527500755017) (lf 1004406080929234964) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 112710479093899) (lf 3244363) (lf 1098959680723779604) (lf 112710479093899)) (node (lf 100617462112403) (lf 113260637323342) (lf 100617462112403) (lf 100617462112403)) (node (lf 13893197967) (lf 1008916274136809518) (lf 13893197967) (lf 13893197967)) (node (lf 1657395039200723052) (lf 1044928579018416170) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 99516071190661) (lf 3219847) (lf 1062947375842476068) (lf 99516071190661)) (node (lf 31339772813337) (lf 138546786975760) (lf 31339772813337) (lf 31339772813337)) (node (lf 15101272279) (lf 963870383332311094) (lf 15101272279) (lf 15101272279)) (node (lf 13872528070710125199416) (lf 1062972120894373958) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 10537361547) (lf 918841536568459288) (lf 7231970447087142141994) (lf 10537361547)) (node (lf 516155) (lf 900803493190025240) (lf 516155) (lf 516155)) (node (lf 1585337444088922144) (lf 1117015860944175200) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 115457138689183988937637950) (lf 1062924286098178056) (lf 115457138689183988937637950) (lf 115457138689183988937637950)))) (node (node (node (lf 13355835527) (lf 3375405) (lf 972870987395973132) (lf 13355835527)) (node (lf 1035927981061849222) (lf 98963563241524) (lf 1044953873959944260) (lf 1035927981061849222)) (node (lf 99739700883462732043010058) (lf 9150485866255372320796) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1117020816129425608) (lf 93464864047140) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 5301985295) (lf 3424599) (lf 972875385979420692) (lf 5301985295)) (node (lf 33538661834773) (lf 123156241973344) (lf 33538661834773) (lf 33538661834773)) (node (lf 1728595) (lf 1008926169741606958) (lf 1728595) (lf 1728595)) (node (lf 16846315699) (lf 1004411580903374904) (lf 16846315699) (lf 16846315699))) (node (node (lf 12282159251) (lf 107212852977692) (lf 909834881834975268) (lf 12282159251)) (node (lf 12416622745) (lf 1135007169977434128) (lf 12416622745) (lf 12416622745)) (node (lf 123709622395033) (lf 1116994970223247418) (lf 123709622395033) (lf 123709622395033)) (node (lf 9445854497302812360888) (lf 1062972121699680338) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 86322065875085) (lf 878300893853155356) (lf 9003074050948594499626) (lf 86322065875085)) (node (lf 1663171) (lf 9297969744653746339864) (lf 1663171) (lf 1663171)) (node (lf 1990885) (lf 828737104602660872) (lf 1990885) (lf 1990885)) (node (lf 8658034801) (lf 972875385174114312) (lf 8658034801) (lf 8658034801))))) (node (node (node (node (lf 1204357) (lf 3293449) (lf 9002902895471056437256) (lf 1204357)) (node (lf 221199) (lf 1135014318951071772) (lf 7231970454783723536440) (lf 221199)) (node (lf 98530627489893313900199942) (lf 9298086838244058185752) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 7315693605) (lf 122604942032908) (lf 7315693605) (lf 7315693605))) (node (node (lf 13490004101) (lf 3522871) (lf 8707709956493916209164) (lf 13490004101)) (node (lf 4093992997) (lf 918841538850160698) (lf 4093992997) (lf 4093992997)) (node (lf 1495254455082893324) (lf 1116978477548830748) (lf 1495254455082893324) (lf 1495254455082893324)) (node (lf 7584194661) (lf 129749620613156) (lf 7584194661) (lf 7584194661))) (node (node (lf 10403094675) (lf 3342691) (lf 7748524305053594992660) (lf 10403094675)) (node (lf 134702859460787) (lf 963853888912556048) (lf 134702859460787) (lf 134702859460787)) (node (lf 14161584277) (lf 9150485879449511854132) (lf 14161584277) (lf 14161584277)) (node (lf 16980549861) (lf 1044957721713770556) (lf 16980549861) (lf 16980549861))) (node (node (lf 101715094462613) (lf 112163272884240) (lf 6936741474914936373286) (lf 101715094462613)) (node (lf 102816351084699) (lf 1008919572671741968) (lf 102816351084699) (lf 102816351084699)) (node (lf 1794205) (lf 7896134317226884448332) (lf 1794205) (lf 1794205)) (node (lf 68727732084845) (lf 6936606350433440595976) (lf 68727732084845) (lf 68727732084845)))) (node (node (node (lf 2483101701) (lf 3424537) (lf 972858892767887372) (lf 2483101701)) (node (lf 1826967) (lf 123156241842222) (lf 1062968271664152632) (lf 1826967)) (node (lf 57729259986953) (lf 900805692213280796) (lf 57729259986953) (lf 57729259986953)) (node (lf 6912794663) (lf 1062926485121916940) (lf 6912794663) (lf 6912794663))) (node (node (lf 11476885643) (lf 3260741) (lf 9003074034455920082956) (lf 11476885643)) (node (lf 61026049777679) (lf 1117002671837872200) (lf 61026049777679) (lf 61026049777679)) (node (lf 15906480269) (lf 1116992771199516718) (lf 15906480269) (lf 15906480269)) (node (lf 7584210991) (lf 122610043371558) (lf 7584210991) (lf 7584210991))) (node (node (lf 10182728842672787832836) (lf 3277173) (lf 891806189405683748) (lf 10182728842672787832836)) (node (lf 93696104730989123407757334) (lf 1116978477548142608) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 12617996332616565440534) (lf 1116991671688364084) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 16577650871) (lf 1062972120760156228) (lf 16577650871) (lf 16577650871))) (node (node (lf 7969822190145161560200) (lf 878287699444989976) (lf 1098997067475222566) (lf 7969822190145161560200)) (node (lf 68723570810909) (lf 1135043453861691408) (lf 68723570810909) (lf 68723570810909)) (node (lf 794719) (lf 9298140911126400680014) (lf 794719) (lf 794719)) (node (lf 16980484285) (lf 8707529810309797806088) (lf 16980484285) (lf 16980484285)))) (node (node (node (lf 1006706695) (lf 3178789) (lf 6272640659568023879692) (lf 1006706695)) (node (lf 319523) (lf 900827139937992756) (lf 1044953873423073340) (lf 319523)) (node (lf 15638143177) (lf 9297969746852769595420) (lf 15638143177) (lf 15638143177)) (node (lf 108807751488355205487820872) (lf 1004411578487455764) (lf 108807751488355205487820872) (lf 108807751488355205487820872))) (node (node (lf 112159649513604) (lf 3391821) (lf 6567806583544469602324) (lf 112159649513604)) (node (lf 102816619585683) (lf 1008923977362178134) (lf 102816619585683) (lf 102816619585683)) (node (lf 131405532717255) (lf 981896874993221678) (lf 131405532717255) (lf 131405532717255)) (node (lf 7852679251) (lf 1004403883919212594) (lf 7852679251) (lf 7852679251))) (node (node (lf 12147990677) (lf 3441021) (lf 891813885987192868) (lf 12147990677)) (node (lf 1405154423445291032) (lf 918833285130780688) (lf 1405154423445291032) (lf 1405154423445291032)) (node (lf 123709622509769) (lf 1135007169977909302) (lf 123709622509769) (lf 123709622509769)) (node (lf 136905775456441) (lf 1004418179181199434) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 14698373275) (lf 981891931351760920) (lf 8707709972986590625834) (lf 14698373275)) (node (lf 1548449) (lf 1008889885857529880) (lf 1548449) (lf 1548449)) (node (lf 1843361) (lf 14965792804) (lf 1843361) (lf 1843361)) (node (lf 2105567) (lf 7231871349203642138632) (lf 2105567) (lf 2105567)))) (node (node (node (lf 7305658333200028598407) (lf 3522861) (lf 6789203536828359393292) (lf 7305658333200028598407)) (node (lf 12416508041) (lf 837769597188259894) (lf 9003074065242245660740) (lf 12416508041)) (node (lf 129206509478091) (lf 8043699236229295472668) (lf 129206509478091) (lf 129206509478091)) (node (lf 7449960523) (lf 101161445556260) (lf 7449960523) (lf 7449960523))) (node (node (lf 18143082815497) (lf 3391835) (lf 6936804515414115024916) (lf 18143082815497)) (node (lf 64324987412501) (lf 1117015865977405536) (lf 64324987412501) (lf 64324987412501)) (node (lf 12470512453668972421186) (lf 1117015860944044078) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 66528306159669) (lf 1004418177973239864) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 14429905047) (lf 119859854393379) (lf 1098986069003108388) (lf 14429905047)) (node (lf 1515673) (lf 1008908577555300368) (lf 1515673) (lf 1515673)) (node (lf 1794139) (lf 8265060189303468556360) (lf 1794139) (lf 1794139)) (node (lf 9445854496202495295672) (lf 129756868476991) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 10537361549) (lf 878304192388087836) (lf 8707691962986127622194) (lf 10537361549)) (node (lf 11953832472922519257092) (lf 8043618169236979400728) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 1990887) (lf 1004410478170505224) (lf 1990887) (lf 1990887)) (node (lf 2105597) (lf 7231970428395444469768) (lf 2105597) (lf 2105597))))) (node (node (node (node (lf 1204359) (lf 3408145) (lf 972892977360420872) (lf 1204359)) (node (lf 516119) (lf 107214597963822) (lf 8560136028093227171896) (lf 516119)) (node (lf 118211393167559) (lf 981868289167409176) (lf 118211393167559) (lf 118211393167559)) (node (lf 15906709733) (lf 1004403881369075724) (lf 15906709733) (lf 15906709733))) (node (node (lf 1812045835) (lf 3309881) (lf 8560172032700990390284) (lf 1812045835)) (node (lf 7315365931) (lf 102265521045562) (lf 7315365931) (lf 7315365931)) (node (lf 15906480331) (lf 900818886352863278) (lf 15906480331) (lf 15906480331)) (node (lf 8389501005) (lf 1004396186532397094) (lf 8389501005) (lf 8389501005))) (node (node (lf 14161207443) (lf 3342697) (lf 1062968269248233492) (lf 14161207443)) (node (lf 1098981675520925874) (lf 1116976278524854288) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 1777813) (lf 918833287546896436) (lf 1777813) (lf 1777813)) (node (lf 8121147507) (lf 891820484734795844) (lf 8121147507) (lf 8121147507))) (node (node (lf 101715631349909) (lf 119857706909712) (lf 6936804525309719674918) (lf 101715631349909)) (node (lf 1126003273486450842) (lf 1008923970718318608) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 1843405) (lf 8265123241897275113548) (lf 1843405) (lf 1843405)) (node (lf 114852675792889672658419772) (lf 972854494452875272) (lf 114852675792889672658419772) (lf 114852675792889672658419772)))) (node (node (node (lf 4630618117) (lf 3375389) (lf 765688905285795852) (lf 4630618117)) (node (lf 2214830105) (lf 136347495284771) (lf 7305793462074738245692) (lf 2214830105)) (node (lf 119310502125765) (lf 1008892084880785436) (lf 119310502125765) (lf 119310502125765)) (node (lf 15638257831) (lf 122605478903828) (lf 15638257831) (lf 15638257831))) (node (node (lf 1155085) (lf 3211591) (lf 828743699055018004) (lf 1155085)) (node (lf 11142328850567594819598) (lf 981896882039767116) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 1695823) (lf 1008908577555300398) (lf 1695823) (lf 1695823)) (node (lf 16040943823) (lf 1062972118746890278) (lf 16040943823) (lf 16040943823))) (node (node (lf 10182836931263069331460) (lf 3375481) (lf 1062942977795899428) (lf 10182836931263069331460)) (node (lf 135801968418983) (lf 102258474074128) (lf 135801968418983) (lf 135801968418983)) (node (lf 135804250415303) (lf 8265042165009354391606) (lf 135804250415303) (lf 135804250415303)) (node (lf 66528440295481) (lf 1004413780866187334) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 3959660571) (lf 107212584632344) (lf 7305712387385840779306) (lf 3959660571)) (node (lf 16980091067) (lf 7526974227183351070744) (lf 16980091067) (lf 16980091067)) (node (lf 1843423) (lf 9298276019115222040654) (lf 1843423) (lf 1843423)) (node (lf 1056879) (lf 801715503818375176) (lf 1056879) (lf 1056879)))) (node (node (node (lf 2617368583) (lf 3326245) (lf 972868788372684812) (lf 2617368583)) (node (lf 1400995) (lf 981883685752750132) (lf 9003056046445689634876) (lf 1400995)) (node (lf 1663051) (lf 7379535384781250838556) (lf 1663051) (lf 1663051)) (node (lf 13282196226605860028488) (lf 1004418175557320724) (lf 13282196226605860028488) (lf 13282196226605860028488))) (node (node (lf 1171471) (lf 3490127) (lf 972870987932844052) (lf 1171471)) (node (lf 8929061900174174208146) (lf 1008926176385433690) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 15101190345) (lf 1135019264605519918) (lf 15101190345) (lf 15101190345)) (node (lf 8255332403) (lf 118759201955890) (lf 8255332403) (lf 8255332403))) (node (node (lf 1677910035) (lf 3359103) (lf 1098979471933243428) (lf 1677910035)) (node (lf 12416639157) (lf 98963563118608) (lf 12416639157) (lf 12416639157)) (node (lf 136903762043033) (lf 9150485882748046737466) (lf 136903762043033) (lf 136903762043033)) (node (lf 136905641238745) (lf 1044957722653294666) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 18143888187405) (lf 107212585173016) (lf 8707746001783609655338) (lf 18143888187405)) (node (lf 140750106329248) (lf 6862999526919656341528) (lf 140750106329248) (lf 140750106329248)) (node (lf 843843) (lf 630578720997998600) (lf 843843) (lf 843843)) (node (lf 2023663) (lf 6567806576947399835656) (lf 2023663) (lf 2023663)))) (node (node (node (lf 13745036271621) (lf 3457327) (lf 6936804511016068513804) (lf 13745036271621)) (node (lf 1908921) (lf 918841538581725238) (lf 8560235117180634153034) (lf 1908921)) (node (lf 129206509461643) (lf 9298077833243826683932) (lf 129206509461643) (lf 129206509461643)) (node (lf 15906726091) (lf 107758515421220) (lf 15906726091) (lf 15906726091))) (node (node (lf 1224996691971784716) (lf 3539291) (lf 7231970434992514236436) (lf 1224996691971784716)) (node (lf 31339638464533) (lf 136352529055856) (lf 31339638464533) (lf 31339638464533)) (node (lf 14698602707) (lf 1135043453861691438) (lf 14698602707) (lf 14698602707)) (node (lf 13724936103172250681396) (lf 1044957721445335096) (lf 13724936103172250681396) (lf 13724936103172250681396))) (node (node (lf 31337759301653) (lf 107212852920336) (lf 1098987168514752548) (lf 31337759301653)) (node (lf 1531963) (lf 918844280247222288) (lf 1531963) (lf 1531963)) (node (lf 12765696389844703002650) (lf 9150512912042392404040) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 8255332411) (lf 1062977062656868447) (lf 8255332411) (lf 8255332411))) (node (node (lf 103914654638221) (lf 918841536836894748) (lf 8707709977384637136946) (lf 103914654638221)) (node (lf 13758963909) (lf 9297996766251510611992) (lf 13758963909) (lf 13758963909)) (node (lf 1925315) (lf 1004418174752014344) (lf 1925315) (lf 1925315)) (node (lf 3162371) (lf 972880882732335112) (lf 3162371) (lf 3162371)))))) (node (node (node (node (node (lf 286725) (lf 3293443) (lf 7453367386077380771848) (lf 286725)) (node (lf 12684861581) (lf 1008913529384468508) (lf 9002893911361545863218) (lf 12684861581)) (node (lf 8412634141899923931268) (lf 9298059816646293913624) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1876069) (lf 1062924286098661384) (lf 1876069) (lf 1876069))) (node (node (lf 9740205143287027277830) (lf 3326259) (lf 8560117989505461846028) (lf 9740205143287027277830)) (node (lf 3959808043) (lf 100066497790006) (lf 9003074068540780544074) (lf 3959808043)) (node (lf 8634058124478159274122) (lf 9298122869240100470812) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16846250155) (lf 122609103093796) (lf 16846250155) (lf 16846250155))) (node (node (lf 1812111379) (lf 3473761) (lf 8707709960891962720276) (lf 1812111379)) (node (lf 64325524299797) (lf 702645106632753168) (lf 64325524299797) (lf 64325524299797)) (node (lf 14564352197) (lf 8264979113515059462196) (lf 14564352197) (lf 14564352197)) (node (lf 16712114419) (lf 882808887433527356) (lf 16712114419) (lf 16712114419))) (node (node (lf 31338296188937) (lf 100066497314832) (lf 129756868476964) (lf 31338296188937)) (node (lf 94905178124558541550665754) (lf 927853678659469328) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 9224371956382669815962) (lf 9298140907827865796680) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 16846315739) (lf 1099008066416705644) (lf 16846315739) (lf 16846315739)))) (node (node (node (lf 1597579) (lf 3522835) (lf 666609713080860684) (lf 1597579)) (node (lf 1319063) (lf 112161125400622) (lf 8707746009480191049784) (lf 1319063)) (node (lf 7896134315035445444742) (lf 9298167903037351002136) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 16443547845) (lf 909804096918732812) (lf 16443547845) (lf 16443547845))) (node (node (lf 5033517067) (lf 3473723) (lf 972888579582279692) (lf 5033517067)) (node (lf 7315365901) (lf 1135014320964337722) (lf 7315365901) (lf 7315365901)) (node (lf 13758980237) (lf 98963563118638) (lf 13758980237) (lf 13758980237)) (node (lf 138554371817676) (lf 1004410480183771174) (lf 138554371817676) (lf 138554371817676))) (node (node (lf 1220629) (lf 3457393) (lf 828753594659684388) (lf 1220629)) (node (lf 1499191) (lf 837755296490422288) (lf 1499191) (lf 1499191)) (node (lf 1613973) (lf 9150512901047276126260) (lf 1613973) (lf 1613973)) (node (lf 16712130803) (lf 945863680263340100) (lf 16712130803) (lf 16712130803))) (node (node (lf 119307817394313) (lf 13087146000) (lf 7305793449980110340134) (lf 119307817394313)) (node (lf 33539064504349) (lf 1117012562409111568) (lf 33539064504349) (lf 33539064504349)) (node (lf 16980385949) (lf 9150593979034708475980) (lf 16980385949) (lf 16980385949)) (node (lf 16980599021) (lf 6272559592575707807752) (lf 16980599021) (lf 16980599021)))) (node (node (node (lf 10000343173) (lf 3522845) (lf 891789696731217932) (lf 10000343173)) (node (lf 6509830161) (lf 138549404860462) (lf 9002893916859104002108) (lf 6509830161)) (node (lf 13490512009) (lf 6862999529118679597084) (lf 13490512009) (lf 13490512009)) (node (lf 15503777959) (lf 1004400583371014164) (lf 15503777959) (lf 15503777959))) (node (node (lf 5167521805) (lf 3375433) (lf 118757188206612) (lf 5167521805)) (node (lf 92487031301390908245950482) (lf 1117004870861127756) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 12322920488879339913230) (lf 927851479636181038) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 13577380161132323242088) (lf 1004411579963850794) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 86321931657349) (lf 3506553) (lf 891810587452260388) (lf 86321931657349)) (node (lf 1107986675685179542) (lf 123151745138704) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 9076798002144061571222) (lf 9298077847537477845046) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 13872528070710259515448) (lf 1044943972181205062) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 6107127819) (lf 837759151089598488) (lf 972878685990748202) (lf 6107127819)) (node (lf 16980091061) (lf 810731499300438040) (lf 16980091061) (lf 16980091061)) (node (lf 193522637217886) (lf 1117012562409291866) (lf 193522637217886) (lf 193522637217886)) (node (lf 974959) (lf 945830694041714696) (lf 974959) (lf 974959)))) (node (node (node (lf 11208302727) (lf 3326247) (lf 7231889365801174908940) (lf 11208302727)) (node (lf 10847144912192639614982) (lf 1008913530995081268) (lf 972888583340376132) (lf 10847144912192639614982)) (node (lf 50033081278475) (lf 8043681221830785957916) (lf 50033081278475) (lf 50033081278475)) (node (lf 16712016101) (lf 1062972117538930708) (lf 16712016101) (lf 16712016101))) (node (node (lf 3154239499) (lf 3277139) (lf 7231925398996240449556) (lf 3154239499)) (node (lf 31339638579221) (lf 1135026963804553306) (lf 31339638579221) (lf 31339638579221)) (node (lf 15034073292) (lf 1008923970718318638) (lf 15034073292) (lf 15034073292)) (node (lf 16443662547) (lf 882806688410271800) (lf 16443662547) (lf 16443662547))) (node (node (lf 10268893319) (lf 3506559) (lf 1062952873400696868) (lf 10268893319)) (node (lf 16711622839) (lf 927841584031383568) (lf 16711622839) (lf 16711622839)) (node (lf 14564270233) (lf 1008908578629353530) (lf 14564270233) (lf 14564270233)) (node (lf 141303956054201) (lf 1044950569250971730) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 10478020867438799962124) (lf 89620667023388) (lf 8707809052178392956970) (lf 10478020867438799962124)) (node (lf 680003) (lf 8264952076524132401176) (lf 680003) (lf 680003)) (node (lf 106994141370981130044981282) (lf 122604673597448) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 8658067577) (lf 8707628889501600137224) (lf 8658067577) (lf 8658067577))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3178761) (lf 9002893888271801679880) (lf 77978150488493595035746308)) (node (lf 270351) (lf 1116999920441557020) (lf 1098997068280528946) (lf 270351)) (node (lf 47833655336967) (lf 9150503878454858579992) (lf 47833655336967) (lf 47833655336967)) (node (lf 7047258149) (lf 666609717040283660) (lf 7047258149) (lf 7047258149))) (node (node (lf 13490004103) (lf 3424567) (lf 7453331359479384997900) (lf 13490004103)) (node (lf 128654337392778) (lf 1135014320695902262) (lf 128654337392778) (lf 128654337392778)) (node (lf 59928551710733) (lf 1008892085954936860) (lf 59928551710733) (lf 59928551710733)) (node (lf 68727060930667) (lf 14967046180) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 5570453523) (lf 3162467) (lf 972885281584218132) (lf 5570453523)) (node (lf 101716973740181) (lf 837753097467133968) (lf 101716973740181) (lf 101716973740181)) (node (lf 2007251) (lf 7896107282434980642868) (lf 2007251) (lf 2007251)) (node (lf 139104933028021) (lf 1004418178241675324) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 10330428900450345598984) (lf 109962102112272) (lf 1099008059235991588) (lf 10330428900450345598984)) (node (lf 138001394393267) (lf 1117004865827602448) (lf 138001394393267) (lf 138001394393267)) (node (lf 15101288605) (lf 1117002666804641864) (lf 15101288605) (lf 15101288605)) (node (lf 16846119099) (lf 6272523563778688778248) (lf 16846119099) (lf 16846119099)))) (node (node (node (lf 1089541) (lf 3326229) (lf 6936642381429482881036) (lf 1089541)) (node (lf 1269903) (lf 117660831105070) (lf 8707773031077955321912) (lf 1269903)) (node (lf 1646665) (lf 810733698323693596) (lf 1646665) (lf 1646665)) (node (lf 7986815079) (lf 122610043158540) (lf 7986815079) (lf 7986815079))) (node (node (lf 13624254603) (lf 3547567) (lf 1062968268711362572) (lf 13624254603)) (node (lf 1351139265865875468) (lf 1008916280780783688) (lf 1351139265865875468) (lf 1351139265865875468)) (node (lf 13758931085) (lf 918834384642424878) (lf 13758931085) (lf 13758931085)) (node (lf 7584211051) (lf 945847187588923430) (lf 7584211051) (lf 7584211051))) (node (node (lf 29139004497941) (lf 3424627) (lf 828755793682972708) (lf 29139004497941)) (node (lf 30239992635415) (lf 981870486713761808) (lf 30239992635415) (lf 30239992635415)) (node (lf 1761367) (lf 1008905280094470196) (lf 1761367) (lf 1761367)) (node (lf 16577880279) (lf 1044942872669577284) (lf 16577880279) (lf 16577880279))) (node (node (lf 7969822190145161576596) (lf 138549404860432) (lf 972886382303821862) (lf 7969822190145161576596)) (node (lf 68723570860061) (lf 1135030259721961488) (lf 68723570860061) (lf 68723570860061)) (node (lf 16980222109) (lf 9298276018015710412876) (lf 16980222109) (lf 16980222109)) (node (lf 16980549869) (lf 7305577260705321746440) (lf 16980549869) (lf 16980549869)))) (node (node (node (lf 13221666949) (lf 3473695) (lf 1044912086343516172) (lf 13221666949)) (node (lf 15100813465) (lf 878301994975412276) (lf 8560199080687033729084) (lf 15100813465)) (node (lf 15638012101) (lf 8264952078723155656732) (lf 15638012101) (lf 15638012101)) (node (lf 66528037642341) (lf 882786897200971796) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 112710479093893) (lf 3260747) (lf 6936723450620822208532) (lf 112710479093893)) (node (lf 133602945179827) (lf 1117005970372755534) (lf 133602945179827) (lf 133602945179827)) (node (lf 16040714439) (lf 109958679560238) (lf 16040714439) (lf 16040714439)) (node (lf 1657395039200723048) (lf 1044957720505810986) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 10268876933) (lf 3375485) (lf 1098976173398310948) (lf 10268876933)) (node (lf 66524279136309) (lf 819754091852234768) (lf 66524279136309) (lf 66524279136309)) (node (lf 14564384969) (lf 9150593966940080570422) (lf 14564384969) (lf 14564384969)) (node (lf 136905775554793) (lf 1098987168514957382) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 12550643867) (lf 927848735823216664) (lf 7305757423382114566186) (lf 12550643867)) (node (lf 516151) (lf 918817891967942680) (lf 516151) (lf 516151)) (node (lf 1585337444088922144) (lf 1135030259722092640) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 2105595) (lf 1098953083654012936) (lf 2105595) (lf 2105595)))) (node (node (node (lf 11208417415) (lf 3391789) (lf 8560054939110678544396) (lf 11208417415)) (node (lf 1515687) (lf 107214464221236) (lf 1062968272469459012) (lf 1515687)) (node (lf 99740291179273090748661770) (lf 9298059818845317169180) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1925227) (lf 122606955348004) (lf 1925227) (lf 1925227))) (node (node (lf 13892706443) (lf 3490135) (lf 8560090972305744085012) (lf 13892706443)) (node (lf 64325524299827) (lf 123152819290179) (lf 64325524299827) (lf 64325524299827)) (node (lf 63228026216531) (lf 119854284357678) (lf 63228026216531) (lf 63228026216531)) (node (lf 16309182643) (lf 909828286174543928) (lf 16309182643) (lf 16309182643))) (node (node (lf 14429642899) (lf 107214597963811) (lf 118760409694244) (lf 14429642899)) (node (lf 16711622837) (lf 900822184887795728) (lf 16711622837) (lf 16711622837)) (node (lf 136904298930329) (lf 1135009369001164858) (lf 136904298930329) (lf 136904298930329)) (node (lf 9445854497302812229816) (lf 1099000918718709842) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 103914386186389) (lf 819744752848519196) (lf 6936804531906789441586) (lf 103914386186389)) (node (lf 1728707) (lf 8264961083723387158552) (lf 1728707) (lf 1728707)) (node (lf 1876163) (lf 1004403881100640264) (lf 1876163) (lf 1876163)) (node (lf 8658034785) (lf 6936804508817045258248) (lf 8658034785) (lf 8658034785))))) (node (node (node (node (lf 1335429) (lf 3326217) (lf 972888579313844232) (lf 1335429)) (node (lf 516123) (lf 98966985670702) (lf 7305757431078695960632) (lf 516123)) (node (lf 98531217785703672605851654) (lf 8265105198911463276568) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7852564549) (lf 1004393985764278284) (lf 7852564549) (lf 7852564549))) (node (node (lf 13490135177) (lf 3178809) (lf 9002857861673805905932) (lf 13490135177)) (node (lf 2885984269) (lf 981891933633462330) (lf 2885984269) (lf 2885984269)) (node (lf 1495254455082844172) (lf 1134992876326748188) (lf 1495254455082844172) (lf 1495254455082844172)) (node (lf 68727060930637) (lf 129757338239012) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 12013707411) (lf 3178857) (lf 9002902902068126203924) (lf 12013707411)) (node (lf 134702322573461) (lf 981868287690473488) (lf 134702322573461) (lf 134702322573461)) (node (lf 16443400341) (lf 9298059832039456702516) (lf 16443400341) (lf 16443400341)) (node (lf 16980549813) (lf 1062972120223285308) (lf 16980549813) (lf 16980549813))) (node (node (lf 119307280507029) (lf 113260637044752) (lf 7231889380094826070054) (lf 119307280507029)) (node (lf 138001260109995) (lf 113257214492688) (lf 138001260109995) (lf 138001260109995)) (node (lf 16980336845) (lf 8043708269816829296716) (lf 16980336845) (lf 16980336845)) (node (lf 70926889558125) (lf 7231754255613330292744) (lf 70926889558125) (lf 70926889558125)))) (node (node (node (lf 4630585349) (lf 3473689) (lf 8707529812508821061644) (lf 4630585349)) (node (lf 1826959) (lf 123158389325870) (lf 1098997068683182136) (lf 1826959)) (node (lf 57729259970569) (lf 918820090991198236) (lf 57729259970569) (lf 57729259970569)) (node (lf 16040927463) (lf 1098955282677751820) (lf 16040927463) (lf 16040927463))) (node (node (lf 13624369291) (lf 3293509) (lf 747678904554389524) (lf 13624369291)) (node (lf 11142112669538808283150) (lf 1135017070347386952) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 13758931085) (lf 1135007169977434158) (lf 13758931085) (lf 13758931085)) (node (lf 7449960527) (lf 1044926379995160614) (lf 7449960527) (lf 7449960527))) (node (node (lf 10182836931263069331474) (lf 3309941) (lf 945849385739436068) (lf 10182836931263069331474)) (node (lf 101717107957927) (lf 1134992876326060048) (lf 101717107957927) (lf 101717107957927)) (node (lf 12618104422856248672278) (lf 1135006070466281524) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 9150697582724241866934) (lf 1098986069003329604) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 1269787) (lf 83565971005464) (lf 6789203553321033809962) (lf 1269787)) (node (lf 8389107741) (lf 702645107840745496) (lf 8389107741) (lf 8389107741)) (node (lf 778331) (lf 1008919573745631310) (lf 778331) (lf 778331)) (node (lf 9445872513900345131196) (lf 9002677715489687502856) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 1543577607) (lf 3195173) (lf 6789149493632830849036) (lf 1543577607)) (node (lf 352291) (lf 918833290969448500) (lf 1062968271932588092) (lf 352291)) (node (lf 14564270217) (lf 7527091322972686172188) (lf 14564270217) (lf 14564270217)) (node (lf 13282160193960349040712) (lf 909808494965243924) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 112160656171146) (lf 3457357) (lf 6789167512429386874900) (lf 112160656171146)) (node (lf 6863008549520194945170) (lf 117660831318102) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 8781650092016033906830) (lf 1008918473160097838) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7852679219) (lf 882803389875388466) (lf 7852679219) (lf 7852679219))) (node (node (lf 12147925125) (lf 3473789) (lf 118759604289572) (lf 12147925125)) (node (lf 1405189058262908980) (lf 927840484519739408) (lf 1405189058262908980) (lf 1405189058262908980)) (node (lf 136904298930391) (lf 7527172404258653405242) (lf 136904298930391) (lf 136904298930391)) (node (lf 136905775325369) (lf 118760812568650) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 8043618171440365453450) (lf 1008895936929988632) (lf 7305793452179133595690) (lf 8043618171440365453450)) (node (lf 2105533) (lf 83570400280600) (lf 2105533) (lf 2105533)) (node (lf 843877) (lf 122606687084582) (lf 843877) (lf 843877)) (node (lf 2056439) (lf 7748380183268449107976) (lf 2056439) (lf 2056439)))) (node (node (node (lf 1122313) (lf 3359023) (lf 6936777489418304241676) (lf 1122313)) (node (lf 15637880999) (lf 878304194132918326) (lf 1044953874094161990) (lf 15637880999)) (node (lf 113813212455051) (lf 8265060165114212745244) (lf 113813212455051) (lf 113813212455051)) (node (lf 7181262891) (lf 122607894986788) (lf 7181262891) (lf 7181262891))) (node (node (lf 10035172900632860393480) (lf 3440987) (lf 972878684514353172) (lf 10035172900632860393480)) (node (lf 33538930286629) (lf 1135030262339436640) (lf 33538930286629) (lf 33538930286629)) (node (lf 12470404365078690807826) (lf 1135030259721961518) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 68727597867109) (lf 118759604609080) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 7896026202252887867526) (lf 89620398407696) (lf 118760543928356) (lf 7896026202252887867526)) (node (lf 2039993) (lf 102262098051088) (lf 2039993) (lf 2039993)) (node (lf 50033349713947) (lf 918844282663174216) (lf 50033349713947) (lf 50033349713947)) (node (lf 2056315) (lf 129756868477023) (lf 2056315) (lf 2056315))) (node (node (lf 12684861595) (lf 900809546141335580) (lf 9002839868166017318962) (lf 12684861595)) (node (lf 97926681079912863791333380) (lf 8264979098121896673304) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1892547) (lf 1004411577682149384) (lf 1892547) (lf 1892547)) (node (lf 17249018081) (lf 7305757404690416893960) (lf 17249018081) (lf 17249018081))))) (node (node (node (node (lf 1335431) (lf 3440913) (lf 1044953869933412360) (lf 1335431)) (node (lf 516111) (lf 102265520603182) (lf 8707709980683172020280) (lf 516111)) (node (lf 127007486189767) (lf 9150566928849641881624) (lf 127007486189767) (lf 127007486189767)) (node (lf 16443580645) (lf 882782499154460684) (lf 16443580645) (lf 16443580645))) (node (node (lf 2885787659) (lf 3326265) (lf 8707745985290935238668) (lf 2885787659)) (node (lf 7315218445) (lf 107214866874426) (lf 7315218445) (lf 7315218445)) (node (lf 13758980237) (lf 918833285130780718) (lf 13758980237) (lf 13758980237)) (node (lf 139104127639757) (lf 1004400584578973734) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 12013756563) (lf 3285391) (lf 1098997066267262996) (lf 12013756563)) (node (lf 9002857885867424759956) (lf 1134990677302771728) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 16443449541) (lf 9150503893848021368884) (lf 16443449541) (lf 16443449541)) (node (lf 8121147495) (lf 1004411581708681284) (lf 8121147495) (lf 8121147495))) (node (node (lf 119307817394325) (lf 119859854393360) (lf 972878685722312742) (lf 119307817394325)) (node (lf 1126003273486385306) (lf 117655261069328) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 2072801) (lf 981896876469731404) (lf 2072801) (lf 2072801)) (node (lf 14020102025499227619388) (lf 8559919828922833928200) (lf 14020102025499227619388) (lf 14020102025499227619388)))) (node (node (node (lf 2483200005) (lf 3391773) (lf 801717702841630732) (lf 2483200005)) (node (lf 2214830097) (lf 136350381572142) (lf 7453367414664683094076) (lf 2214830097)) (node (lf 128106595147973) (lf 85769423536156) (lf 128106595147973) (lf 128106595147973)) (node (lf 16040911047) (lf 747678908379611156) (lf 16040911047) (lf 16040911047))) (node (node (lf 1140957195) (lf 3227975) (lf 846758097832935444) (lf 1140957195)) (node (lf 1466419) (lf 1008918477656555596) (lf 1466419) (lf 1466419)) (node (lf 61028197556295) (lf 102262098051118) (lf 61028197556295) (lf 61028197556295)) (node (lf 16040911055) (lf 1099000915765919782) (lf 16040911055) (lf 16040911055))) (node (node (lf 86321931657363) (lf 3408249) (lf 1098971775351734308) (lf 86321931657363)) (node (lf 135801968320663) (lf 109955994992656) (lf 135801968320663) (lf 135801968320663)) (node (lf 119311441649815) (lf 9298059833138968330294) (lf 119311441649815) (lf 119311441649815)) (node (lf 70926621122665) (lf 945864779774967878) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 6107144219) (lf 810737553325326360) (lf 8707664936990316838954) (lf 6107144219)) (node (lf 103916399665309) (lf 8264843990133075312664) (lf 103916399665309) (lf 103916399665309)) (node (lf 1827035) (lf 1008923971792142422) (lf 1827035) (lf 1827035)) (node (lf 1056863) (lf 828737101985251336) (lf 1056863) (lf 1056863)))) (node (node (node (lf 4764852231) (lf 3162407) (lf 8707610877302113878028) (lf 4764852231)) (node (lf 1466531) (lf 981891933230809140) (lf 9003074060844199149628) (lf 1466531)) (node (lf 50033081294923) (lf 7527109337371195686940) (lf 50033081294923) (lf 50033081294923)) (node (lf 136904835915977) (lf 118757188689940) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 1140973579) (lf 3539279) (lf 8707628896098669903892) (lf 1140973579)) (node (lf 8929061901273685835922) (lf 119857707090010) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 15101173961) (lf 981897974504865838) (lf 15101173961) (lf 15101173961)) (node (lf 7718199347) (lf 122610043469874) (lf 7718199347) (lf 7718199347))) (node (node (lf 3691192343) (lf 3383707) (lf 882808885621522468) (lf 3691192343)) (node (lf 1515703) (lf 1116991671687872528) (lf 1515703) (lf 1515703)) (node (lf 15101272265) (lf 9298059835337991585850) (lf 15101272265) (lf 15101272265)) (node (lf 136905641238713) (lf 1098989367538212938) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 33537050976269) (lf 1116982327987077144) (lf 7748524317148222898218) (lf 33537050976269)) (node (lf 1597507) (lf 7379508360984463310872) (lf 1597507) (lf 1597507)) (node (lf 843811) (lf 1004379691844468744) (lf 843811) (lf 843811)) (node (lf 2023647) (lf 6789167505832317108232) (lf 2023647) (lf 2023647)))) (node (node (node (lf 40133852209157) (lf 3506479) (lf 7231952416195958210572) (lf 40133852209157)) (node (lf 1908873) (lf 963877534855512118) (lf 1044953874362597450) (lf 1908873)) (node (lf 8634058124478226456770) (lf 927827292662120476) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 15906726059) (lf 122608700391460) (lf 15906726059) (lf 15906726059))) (node (node (lf 1224996691971784712) (lf 3318163) (lf 7305757411287486660628) (lf 1224996691971784712)) (node (lf 64325255864357) (lf 138549404860528) (lf 64325255864357) (lf 64325255864357)) (node (lf 16309215443) (lf 7896026217641687826484) (lf 16309215443) (lf 16309215443)) (node (lf 13724918087124272316468) (lf 1062950674377728056) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 31337759301641) (lf 10939121680) (lf 1062960569982205988) (lf 31337759301641)) (node (lf 33539064487979) (lf 981894675969933328) (lf 33539064487979) (lf 33539064487979)) (node (lf 12765696389844702937114) (lf 8265105225299742343240) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 8255135803) (lf 1062977070374420584) (lf 8255135803) (lf 8255135803))) (node (node (lf 10805813389) (lf 963877533110681628) (lf 9002857882564526833714) (lf 10805813389)) (node (lf 13490495621) (lf 8043681219631762702360) (lf 13490495621) (lf 13490495621)) (node (lf 1925283) (lf 118756383383560) (lf 1925283) (lf 1925283)) (node (lf 3187075) (lf 8560136001704948105224) (lf 3187075) (lf 3187075)))))))
set_option maxRecDepth 524288 in
private def p36498 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4bd4912409b919248dc04d86d52462046401185ef0bda15d491680af0b024214281803d0a5e232491b86d5246216042f285db0c0e17bc2f5849b08fe12f4264922b08620fe4209882ba58e22c22bac1190aea421405691c707e2004c47384bb22ae0a54415921a91cf232432486288aeb0fc44648649091a239c314409b823215d491a8625244a026c98091c7015a02e498e5301813615d491a915726020a5490d53018912467e3da86aa9057081c06d409b8aea48d4312922507c2455c12981190c0e026c1f988b10ffe243c4739085015e02b491691c70cee179c319882a91cf181c464923702321894912809b07e622dc404885b22ae094c98d80230be217b498091c704c20a8417082f324364c148f845758aea455a1f9c3e107e520ae138919e8aeb4bdc08cc8c9246e181c2f885ef0bd64c4c8ab82530aea04649128625009248d4016882b21ee00fc9908271233e18cc98a885510b21ffc402890f11ce0f9433885e691cf48b425088e6a6431b5436b9231024647c2473c8e7090920ae46492372626455c2ba81190a4e48922bac5f10bde0c2417990f723e2011c08b802c82334c8424488c9246e17bc2f5932510aa1ffc4708119008a011c84290f7091a48b42ba848482334c9442d8809116e2164402882b22ae010c1f093130c0e17c42f7802d0206046487b83f9027210bc0bc8098a63b4214246922c8233040c42d8809116e21543ff88e107c2232491b8607022e04648f892310dae13e41fc852f26394c968ab804304a6181c1305323808a0352990d15700860f8412988c9246e181c990804721ee0c2497788b71012216c1305321a2ae010c1299313119248dc30385f10bde00b498f88b71012216c130830905e643dc08b91f0a63f0f841fd531d8bde17a42178431085648aa98cc24d035d4c5e12481aea6274c4c8ab803b210a4c5c98c921aa63718948ab804324494c5e98991570086489431282a324694c4e989931722ad4c66032806300223be498c41fd83fa034298cc0d103fa07cc11c531780ce467c12a806500c6007400888c9246e181c2f885ed1df209841708309060a0bcc87b921b23e20b741c5838d238e08e414b819b03f60454842531584aa232491b86070be217ac3129157246a098414c829185460bcc14891c6a627455c034922b262a48943129312a62b216c40488b707c6181c21883f8a5f70c143cc870090d34bec43448c99192455c3119313a46a17c42f5829926230a3c8e342918522486c1c591f0813710bc04d48c9a2ae188c464530f8916124491680af21094c3625e84c9245618c402d841691cf239c2ba530b900a24d43805309854a455a983c73502ea0d12982c38b05b9026e04d922d260702e405791c7210a4c0614b91568137026c919861d22ae232697b923481374c0c98088b71012216c45887ff11920f8430385e90136009c00d80131df210c421b922b1fe210a421584bd01de11bc2f186770ce2471c91a80b50c46455c91b809902d6098411c8309033643da981cef9007a010401b908521ee3fc4979c0ab25e54c061f092ff8c0e0fea97ec8c925f7252c45852f989ca167427452f785320a948e380ad21094bd68ab8625246a4bd484280ad0532471a97ac625054a48d2979c01b002602a404c92f18336064c11c52ef8c2e01041fd52ed821604ea975c2410b97088c2e5884912be24022bac5750b0248c4974c3e70daa042c27d52e790b24b9648f882aa5c71d3c3ac87e2a5c3013420352df8e9620e641c890b128d4b761e7815f0e460cd43a5888b12be24f296dc0ad01a14b6622a866d25af1d4c3b187e2a5ab0fb434480b9090524ce3058811102a200c404893312361bfc968c5db0cb14b3e1f484af089a101a95ac0ad051d04560ac802301a1044e08a81130471219e43392b5259e00d42578033005e036c961820321954b3e95a8037006a00cc01790c122e612d496752c38b5a1aaa433d2b510ce4b4496184af006a00cc01780d5015a42e4103829d217d4b46433802f095e4b3a433c4b310cd4a7e12f8317253d219e01b803500664b44860480d901a219a969c865118723fc46152d1805e4b3e10180daa59b1f34367895d2597257c49052c992962322963c7ff11754b1645d894b122d235e49488d6919722f446552c3805e12bc06d52c182d608e244fc80d113d4afe40288e6a57b18c420b52bb9006246295bc621256d22f640188bca56b00dc01a803100664ad295cc7e90d9d21864a68860a56f0fa422784af080d234640488d0a56b413481385212089217e4a5885ea5670404958c907104324a441052af82de05cc01646ab8d5617ac35352ad82e205b401652ab82ce059401652a981c603fa10fc21f042a1dec1c487a1254f22844af894ea54b0c3c08b82daa547096c14552a188561364216529f822e1ba416d529d8faa1f4c1f583ed09ad48be94e922f0922488a94ec48f091a489a94bc3ed07d24a5c928923f892248fa94bc48f091a491294ac431086e404a949d295252e4a4a94dd07720860bcc84b5297a52e45a417291fea52b4a5417d82e305ee453a94cc7cf039e0e7294bc2e905fe450a949d293252b4a54177830522814a568ae82eb23ed4a4e8a891ef05e64882948c06b00de08e21fac3e107e93e269478f89006200d48134f89a51e3e9401d8f88a51f00cc01c803f1f15) (ReplayFast.packedGroup 6 0x2362450c95f1141222e4af888a923f247c49a489b923e226a466c93b119922664a6889890a7252c42947fd92961ff2470c94b11c11f364b287cc925f25a43e6491592c21f32489c9670f9924464b187cc921f25743e646e1925e1b822f3c9110bcd214e48785e690a324542f3484f9226179a111c8510445213642782229093214c1114827909a088a405c849044504464138110801f202c0074807900e003a400c801001d1ff63fe800e870b0f341c24387879a0e1a1c4c3cd071115f62db857c8a6f16e429b45358b7214d229cc5b90a71131e2dd84c688db0f94236447187ca11c2235c3e508d513ee1f384fa8b8f16d42e345c98b6a17229b4c25d26d14d261b69348a70b091c2e6530187da4c02984c6ef261122ee1f688baa5df0f849774803879a200a87bc3ed21ed15d61f185748fff0fa43ff52e187d24b82967c04d259d135e2e184d685170974145428f84ba0a3a9c1c25d0519101e1f48406890f0fb4243448187da120223fc3ed08fd4a9612f92a484db096c13652a381624a8a16bc25f05ad0b6e12f82da8a070fbc281442b87d610aa2a5c5c10a9515262e085488a8f17042a342df84be0b7a16cc25f05b10b7612f82dc85270974149442987d610a2212c3eb0849109e1f5842689070fb4241448587da12122a1c5c10a8515162e085448b0f16fc2c3442d87d610b23d6c25f0f594ade02692b6a703187c38c537f920a20d64a188349097212c111537d80820fe29bdc13b26f34c941fc537782164d6a9bac5f50e3123be48588ee911f250c4475373a6da1bfa9b8c6ff26df0fe49b6c8b7126d4dae084935aa6d302c41475367905a24da322c6450c7a1db2033c06700e6116a216c0730c8e10b21fcc3e107f14d960de81e4908f22bc42353638f0a0e6a9b0c0c31212078a2e7c5b50b9d4d7e0b48340a6bb24144a0c94312814d6e1f0804102724c941fc535987de0fa4296535780964b6a9aac225045a06aa435c8ad10d54d4e115823503554d4632286410fc50b1e12c82c6a69f1e141ce534d8fea0f729a5c63100b61964042891b9236205647f8814a6930934965c3c707b921de9658876a68f038c15e53458f0a0e7a9a1c5a70b5e13aa9a0c7e70df21e7a99fc60d0cb14cf626e85b0a6772df40618c64a6734ce4936843524c94ce621b843324ed4cde5d680c319214cd6842818520694cce21b860d07f14cc63eb87cf0ee54cbe01e83faa65b089411681aca6571b94374839a87f7184c1fd48b791fe22da994c225045a06ca416c8ff10594c9e31187b10e314c9645c882f915a20ba990c5f30bea1e4298ec7fb04a20f7298dc6b507a2038c15d53158fd21de434b87a10d9a4c4e4a8895312454c4635a86990d9917362da87f10b994c3e8e387f30fc51d961f585c30b8210b23aac7550eca1f8a441c94b11054c3634c869b1b5106d60da86190c2a49d20dad1730c2245d20d8c1b1044e06d2984c1230a050cce1e78332a60b04644595303806e0fda980c0af09014bfe2e092af005a072c11c52fb92be21da97bc5b50b9a078c97ac903107f254c41f52d1849a48c60b581b2a45b4b2c46c51c78f061e0430240db8d021b0206bc0d70026036a87bc0af0905242610a80fc91cf06fc2bf48c98d6a1b3a45dc0af0909204630e867d0d4920264858908900b05a412683610365200e3bf81c9070d1ffe02784068f5b1bbc09182da8f530bd4084813a8d4f183c13045758c6a018420c429190ae04664a6881081370a4404d92330c42489430e92352612421442d8809116e1a9c90d8119013648cc42d8809116e15d2353c85b101222dc42c8805126a026c9198621244a0f848ab80430c0e0fec04d92330c3e48dc31092250c3a48d48ab86070bde17ac244848b261e48b424292fb0b021b5491841198912122c9168207261e026c919861d246a4c2484281191fe2179602280d28aeb188491283e122ae010c97f4119813648cc310922507c2455c02186070bde17ac08c83fb086612242f2922a8523026c9198621244a455c02182530c3e48dc30e92350c0e17c42f5826105324bdc148409b8c92026c14191570aea189491a85f10bd60a6497b93108aeb026c7f8915704a6239c46492370c0e17c42f686a70aea09841708309060a0bcc87b921b23e2045c16e82db071605d48e38297210a012c1008159049a06ca2bac09b1fe2489421b88e70aea48b41f286070f511a9e04d8ff1244a10dc32488c90c52239c2ba922d07ca181c2f785e910061ffc039842d099e1a9c3d4c85b101222dc1fc46a781363fc48ab825311ce232491b86070be217b42f58ef904c20b84184830505e61a9c87b921b23e21ea43d6811705b60cf43f147ff81363fc4912843711ce15d491683e50c0e24643ff88ba923322c41fc48bb81363fc4915805b0c92116c912843711ce15d491683e511764af425e84e49007192446484b10c511dd6459880312324b423b8c7750fa21dc2473c03522ad15d698185ef0bd615d41f083e3244a48ac24c85e58992120a2bad30301363fc446492370c0e17bc2f58575244a18948ab92350932120c1529085009a1794129826105460c2406c921b040243da2f2c8550ffe22ec98684c9086a48aa2bad30301363fc421b811911621ffc45d85ef0bd615d42c8930d090515d698185ef0bd6126c24241198c0e0fe204dc1190136)) (q (ReplayFast.packedGroup 6 0x259c9c7542b847e1fa4062942aa843243ca104909847e208c4228908a90f0314a43548981ca521e11f948592d2053e95880fc828305040a7802ca9072fac07e53f1848e4fc407f5481808a03429ced39d03c1172e2da81610b9551fe02c8266a8fb02040c7547b8d0e0a4aa3cc12f047a0792a3bc24112d151d63bc87a0a8e70c0417a8332a7b34f640f5544fa89e0792a38c047013151be0b68340a8db038c9d28950a8d70d0439882dca8d30b044015467822e0b5a2a4c1750a9151962e79463a7161e7a9c7c7eb271d5186143931b289a0e22a2fc2872635517610d80fea8b71c94199534ba69606cc0d8814f25554d2e045809125564d2aa2cc09928af00740ac53afa75e0782a2ac7e9047e1a64a29c0c325d551464ad81e6a89f2114454544d914621e29e9c1bd0ef64f4c0f3544b906a209a9dfc699277d259e48387c312cd512602580d0a88f07041c354458cb2510e95d88b2a883011c997802ca87f4e2c2e7543d8c8610aaa1dc83f03cd50e60b481aea86f4e544a8543591da2412a19c285073d50c69588d1491eb23d4481542f81ca03f2a16d3f307f150ae34b9414a85323ac48085cea81706f4a05542790ee1b32a12c1cb039a00b2a05c3af2815508e0af818e97d720844264b5f96be16845f5542192421b3269cc375263934d69fa80fe9a63091c2e74b5f96be34c2654d2fd07f12d7e69a8b5f283e32a246fc6b501c6237c46c88251102248469c541f8fe2091ca0ed38528371ad40718901120e4bec41089271a734c6c69c80fca833117c35d84c4a82f1e241ce86eb8dd61f8aa08c6bb057534e614f86cc9a3f1964685d2bb10ad314e3c6839e97d750445f58d391a3e34d434b879316be314c0628d0b01ae1aac1db9094a82b038c35a92eaa8232d7c6298beb1a3e34c469a823f018a4e14483882101fa038c6544d279042345607180fc97d7314c5af823f1a16504426f8d351a2a4c741ba8beb1952020469388231256254469cc59f1a7150465af94111a61504e142931aa82308fc69a8ca90186503e07180fd1042241c9c2540d837a502e3bd8388a81319fc9c152c18b824b020a3c147027e00b2a03c2870711501648888ed0a71500e2ac9230a8031f0c3d053e3810203fa685d3e30792342a9ffc14b03614ea69d486cc9a1734e469a93e307460eec68593ab19514ff6123808127f7173c9bf818ea7c734d45af8c53047e4f8c62983bd1952342c9fcc0c327dd4fde1d193baa7eb20d440f53f390ba22e2959c08125654fc695885cea7df038c14380fd27db4c6c9f5d2fb10354fa611981aaa7cf4ab41a353e581da131a9f1cc531a722d7c6548d3527c308fc06180e30d6a1fa49efc69925d54f763c78586a777090406193852776241c10a882101f94f6e39281630a714ee635993b8a7871a5c3f481bf0ef2117c3d093c30afd4f6642093d7906a062a9eac83f10954f4e3d0895b908e256a9e8c1c90efe0e229e7d06d054a47a29e6c1e7273603f29e5c169068d4f263f5869d271d03de9cd80f6a78f191c21553c58ef215fa9e1c8ad12b14eee12093baa77f1fa49df9384a7571dec4a886b5050e1ef649092fb11424eac15d421f8ef61e8410f894f0da34bec15d46cb8da21ef436553c18482173a9dfc903120e24d449393bd8f421f0c36653bba70a4bd40f353b981ca13129dbc82101fd4ed69d486cea76706f40f353b183ce4bd42e753af907e20ca9d6c40b08714eae10a83889a4f03fc08080e5018a349c26d8d1ea753173c9d3c80912554e9696e80fea7471aec15e53a1905e21429cfc1e7273b04049cdc82110854e6695f88b4a72f1de42be5395a6261e829c9c4b301ad4e4611981b2a71f173c9c6c7a1271724d44815389a70a4e1e95880fea6c320242e7534b805a05040d7534790162402999c247018e4ace95985cea65f018c0328238a623201c42749099212079a981d2b327094bde1118912a5d703f436692dd904a24b295ec61726e14ad63bc88e6a543039407f49698fd6173a4b3c9270d992596455890c92c7048c37782dc855321bc15449198c2e24624b0c23f26c1257e2da92ea92bb10d49a5495384824bda4a8c7e9262125361a892dc929712449974943806e4cca146c25b051924ee1e8934687f70f841fd492987c24c0a473c5b711cd242e1f192bc8d4f094c35341fd808a07f23d4c0410f5123fe12e92b485770f4415d428984ae0a22239c3e508e5104e1f1841288330f8c20c4335879e0cd2133c25504cd099612a8264857b0f4415e42b787a20ada237c3e508dd0ae61e882b884c3094c13042c984b20b2247dc3eb25410fde1f083f6915f01041fa44f987ce13e220ac3e30829105e1f1841688370f8c20d44f587ce13d227bc3e709ed15fe2db857e898b16ec262457b8b6e15ea424c8af109104464578110915722bc4554895915e2252440c8af110121d64578874907722bc41d4825915e2092111c90b04452116485884491bb242c46e48ad921623ea411c90b1045003e456800e90bb22b442e4819915a206240bc8ad102d221e4568886900f23fc40349279252249a46dc92911b521f6494887c90e324a443846e192861b82476c94311d924d64a9895091eb254c47a48d592a62352451c953114522264a9888890df254c437490f92be243a405c95f101523ce4af88f291d7257c47548d992be) (q (ReplayFast.packedGroup 6 0x370434c8dbe81970f844a588b12592566c45c8819007a170406580c3173d032e05086b30195321e64386991909504607694108897112cada40cbab861fc406595c984824ed2992d32502694c4608586d52621571e10180d6ab8b16fc2e193012b7a38cc2488f7e982716f42e18c1309cd570e3f8938518334e9c3674c178efe5304a344c138912304c2588f7f182e38cc2578f310c26170c2de84e9085e025c1378e051d263ae401a892900b24c14ae14c17854a3a4a609ce930b8216f460b85c31826306435987f10d9e24ac41183d31e2a2c5415094caab8716f42e180852b8310bc27455b79c5e56dc71955bf87de4c22adbd5c12b6e1834adf88b910ba1474708851b1c723854712c30904c1385e712842d1c2d57060218e14ab7f14741fc80411c2156f62df85c32b7319f423f55b78b82170c21784370862377c71295b580d2109a9e3c7eb0f4540663c781d5073d1b7636e877b05913f963a38fb5a6ba173a7d8c073278d3e9e1e0934e8caf0d941a34411a886195a201d5b9052e100c15084110092004c7f282930716101628c8ffc88073ec4ada86191f4e0c2420886d5080610140248013054a0a5c7da8fe505260df4164888312621c043c986a92031548e03082649f6b14647f64fa78092013c7d34fb1809e01247d844118092013c2088fb182163e9e28c8fb08823012402784111f4a0a947da82970cfe3e9a208c4112b69406628c90208823548cadc861906120124adb95bf2b7a19bc36a83ff005e0f9c474893910a213e437f87392b8218c420882610be621543fe80a1203655ec80c55c187fe00442f9852f0856012428c9012aa4700bcadc86190612548aadfc25304ae3f3433f8fbaab6f012415295b6ab7b56e4024867d0d1256f27f2c5191fc956f615295bb852e3f9aadcc0492b6f14647e455b58092146481155b3aace0b72ad8c7b52b61077e18381df25d956c633f86a8ab5f19fc35255ad8d12121204ec3e7021a02743fe55ab8c66016413255a987160b72acdc0a10ce2566aad3c631086a016c20b55a58f0a1edaad1c63328fd56864068850ab3f18c421a8658ab3b2184400559b891e11baaccc33705b5565e4749595905e04e2ac9c49107ed52ae39a94aa890717ac2f484c90852006c2415591807600d47cb558f90c2215aac6c61b2a63010c130551faa62244a45dc4b31175221e253951e81470b24443885080bb0954051805d001d562e3fe8828ab1311143365587830a10dc9ad5585802a008c06a5583808a026400d80d4aa4f0114a935581802a008c069557f840e035aabec5b909f155ee30e866caaf3548c49c5577896613aaabac69725d555ce02c8084aae31d0437f556f802a007404c48bb8ba2115c27544a9895222eaab6c4352a91246e041891b0cad55ae3188656aad309849f983f6aacf17ec14955658e721bfaab1c03707f24c14041556191620fe2985d30b1181557e01b88b91166205c95d808506a24cfaaaec817010954a69c195290515556e4478826aab317cc35055578bd217cc3525555822e0b7aaa9c0470346115c04c555182c25294aa7c83903155536a7a8877127543de33e90f6aa97157c273550180865404130554980b60212aa3c03f030a5372aa2c5fb0e31540642b92bb2a011a4e3498852aa87010ca16d42d04c155062e884eaaa7f00d417986a69a17342c32b553d8ce6214aa9dc011080d54e62f98482aa6f4d844494d1f8c1e347c3535535806a1a9aa99c291010954c62dd80ed04454b9e08482f125cd54be403885aaa5b191c039826caa5700fc17e818525cd54a62f9801b04d922ee33e88baaa4f0264a92c01b01a5548e42e8260aa43132496a44138c62104aa8fc58111755476034842aaa37048c37782deaa3319f435055178092101aa8ac4b9080d544e09c93670dfd544637482d8aa1f02b414552e782724b9c353550d886a18c4a85c05b0831542601f9507827254169738260aa071db428f8772aa0310c4318933ea9ff010ca5e54fd8c7610aaa7dc27f0ee553e613086ff123e2162a7bc5690edd53d635a86cca9e70f343bd890e8dd71bb437554f18ef61e82a77c5d109c553b6062823f03cd53ae31392e0a9d31c843a145e7a57e179aa73c491221d53963cd94e392b220242e354e1a87e1e6aa31c7790fd609044b483b528c5537e01a861905fe5376042829104c1536e3f794d9848a535e0c5883529ab24142e754d38fe61c343b754658fd65192a68c7f70edd533e0de877b070d53362ce84e4a997091ca1754c9876e0a1ca0654c782c21c8429b54c5911e2292a61c4b50d5553064518914a97f0afc3788322a97b186c1fc53d3875e4f4aa5dc905120e2504493874b0f8e1b1aa5cc895121952de956802d059a0d12a5ac6b30d9952ce12081bf2761072e1a881caa9630d440af872306694c369868dcf0d3a3692a57c50f0b0d52b634c87a2a95705d42a554a98ef24e3aa53c245031d529639087468397057ca5141218396082208ec121023a08e2940d281215e123493754a38fde4fee12293faa943073c11c549f839e0e7aa11c081284552763f8869928e9526e125836b26994db69b686faa8b7058ca2d5499850e4f42a4bc66d0505525617094672525524e0569490a88b51141fb54918cfe0a3aa47c1cf269d52361179369073d522e3bf946092cf1a5c3f4824112d2) (ReplayFast.packedGroup 6 0x10b472a4ddb9ef61d0477c4da98b82170c31986311d5a10b479e444b8b82170c22548fd8c1a23f2640c5c10b8618cc3188c099d4e10b478f4ab38b7a170c2744aad8b82170c75a842d1e8928462e085c31d7e10b47a84947822e0b7247ec4370cb123de2de85c309cd20669d386cc8f531ba408b831705b9130e19b929e898319fc075c6230f621a8a02ec0eb00b91196022809883bb16fc2e18c08835b018431a841681971b549b392ec80bb2064798805d09123e0c30b80cb02f216f42e085bf03ba381401b95d31cca3a4c7b985051ed21b5408581ad0e021bfc3c987390b6215cc0ec842f26f506b6ae98e6510323cc402e84892b8a3d740ee8e051ee614147b4810b1f061b5401b861707c224c449b893911c222dc27d83f908ca10bc21981ac83bb017424485c30b7a138c22b8f72814b12bc2de85c3089a138a02ed5cf2b7a3e0c30b931f116a247c02e86d52b2e029474986fe835b3ae47a440a581963e0c02e86d50c2e4c7c45888e12b2e042c27c8161035a0f846ed85bd0e42029418086f9025e07747ae85770982130c36ec2450ceb1fbc299c5cf26ba1d2a261cda90b5a31da260c5bd0b66170c2d485ab1926320450882450fde173c0749346814b16f42e080cb02f21ce436a8617263e22c4470810b09f23dcc2b9872102c222d448f88b9105e4b246ed85b325da1c0411e87790fce02943a5818508ae3812052c1bf128e24f44568223121e239c05284c30cea11ba02ec1ad1f06185c98f88b5123e22c444188b90196376c2e085b30b7e3da41f793091dc24c9436b882f0c2e0f8417a87a902121c0437f823d037e1b7416482c70afa0ebc0af88f711fa223c455884929620174a0641ad835a38cc7b4447191da209a0d6cf830c2e4c7c45888e10daa13ec08595968263058412287eb29ad000e245867111ca4afc46688b508e2000c1fd40cbab2e032c00580032b9a22e441781391ee6146c7498f82819703acae688b9105e206479895d31cca010406581dd1eba06b4338848b11624b2423895951ed213c409a857708de0f940988ddb0b7a3e0c29685670ad23bf47028eb91e9214cc205805b0982003c5568ab30fde257a75cc5c10b8610b42138eb900a60954007559590323cc402095cd117220bc2e085bf07de4c242878ee12b2a3e0aae8c0690ec957360d688191e6207747ae848b07f656f60209597aba63992aaec0590ff93dfeaae8850835b03acae981ad1c6714147b941ad9efe06b47198819097604c42e1852d0ace53ba749c3091d25565608482f5027106b607581ad1efd3b3e246931e835b574c7c185c10b7e399401c81ad2b2a0fbc984850d1d9e3b84798810918264bbaacacf831cca06b401c813110323cc429692ef117220bc77e837526a53bf6098850503523da477e810b060204e20d6c1dd1eba04c411a822b0912123479886252aca14640d6556588a2545a992c5111cc9304eaca88b89813127c9804b9f8b7e170c401c0b90d12121a3cbc6e905b914c624e95bc83bb126c5cf4131819616f40988793100612247b9851d0a32141428d8c091cca3cc47b48f830216010436a92ef116222e4470882f09f604e43bc82e106020bd477e85311eba239c25284a711ee23cc7bf8e33111e24043cb81dd28b6173c5f78363182514c67b98803091230242828f690a363e0c36a851d1cca042c28c8f3125de22c447084fb037e04c43bc92c900820f840658ddb0b8216cc2e184b3096238cc7bf81dd01421e5cacd84bf1e9210b42218eb9084e095402987fc897f14cc29884c1097e4bda78ac01b01a13b3e2e085bf2612144477082f51cc9200e09887930b7a16fc2d881d910063dcc604c51d0a32141428d8e651e623da47c1804125de042c99248038b7e16f409887930b6207642e08f730a3a1464282851b1cca3cc47b48f830082571430b810b0daa04d47ae92e5105a123445a89371c660fe4103842f1e2a15cc1839564826357447bf81311006565cae74803826257443ed87d51822200c07587b6900704c42de8c0b182216b45de82410b7e30240df95d11efe0e8c3d98f831ee614742e48e651202240cae688a1107e0bd40f38ee110062fcc14f838b1d9d565eae2848b1eb904c609880eb8a363dca074c0e901d61ff2098c5bd0b52309c2d58bc5048216fc61095d31cca1224ae88f7f01961f543ef8f830c22575439c876b0a321414acb8f311ed204c41fd84ef26d957562de8c27019630b439087ef1ee6173cacb8905060225043a555d1aba2574e28e8f72aba316fc2e184b12b7a3d74ae88c21182a117c60855d19cca1ebc3da8f831e2a0c1c7c18f732b2f14642828f311ed2010430b810b0daa565aae6cf832b9a573e40c8f30ab9b17042df80410c2e4bbc45c88b5105e247c09c87010206042c36985031ed15416a828132ab9717042df95beab2f04e49b3d3670e01304e6138be70df23092065c0cb18263bf43ea85bd0b821f7c40c8f311ee61474282851b1cca3da47c1876d0216185c1808573190f10bc9ad48198a323dca065cc131dfa08d411588191e62032c0a58e65035e0104282851b1ed23e0c36a810b0602565c27c40cb8b7a170c0658f730ace138a5cfc5bf0b864c0496a95bd1c663b3c14f8f7e903308d411585270a3206ba065c4b109563cc42598e330b5212242de85c11efe126c7ae8c870196)))) (q (q (ReplayFast.packedGroup 6 0x50b42eb85db0c9a53e2702c2751d5137ae785842d1d45114e04b81b280a718cc31880531559112e76d842d1d3d014e31986310a2a014cae5844b1bee114c019893302163b2a499c5c10b863ac42168f4088a7114c3248e6688a718cc31885150faa1f7c3248a110eda1d045af84530ce6054475044538c6618c428a8a110e821f543ef86490eda112c6fb85bd0b82049c019818526a615cc765842f001224cc042444b8c6618c428a85d70bb61f542de85c10fbe19246f58e051da6112c28d8a110eda1d042b9842f08a64dc4640444b80a6572c318844b1e8237ac7028ed3021618cc28a85d70b7a170c0bc813925ca20b445a89371eb2284428f8f4919013d8624484e29eb3175c2ed95709bd7068c750405380a638146f58ed3807e3c7a6f5cdeb1e3d3b2e0c286310c66175c2ed958702723204416851f126e55c45084deb80a6381431986310a2a175c31585c10b86098442d88151da610b42258deb030a3b2a769c6330c6214540298e051db60424769952b1bed3b4e3198631014b09c47544053846a1f7c1a286330c62175c3158649024e3a4c78f86d31d4205e40d18df7006a098442d88151d963aa40298437014a3202029c08500a609b2765c5c10b8610943b2842f00a602126fbc5c10b8637dc2168dea9d43148c3248f1f0c6618c428a85d70bb61f542de85c10fbe28443b687410ae614842178c8100864dc271cc6731d261b4c17f85151c2e09bc7544e17809617042e1842d0eca3a8c00d87db8402034228ac5c10b863bb42168ea0861f16fc2548515061e3964a49805d14221f6c02e8a110c1639ac7568ea91d3e3a7412983e50dae19dc428885d2a7e37ac2258aac8fb7182c2e085c3085a3a0c79e8edb1d8e094c1f286d70cee214442e953f04ea37da28ac30f1cb219cc749805d0b7e18ac2ef85dd0bae18cc3188f1f14221b4c2548da91c2e3aa474f876500a6006c0348deb006a54fc42a885b116e1f6c74e80a70ffa043c758851507f232023edc04b0fb608c433f829325b608041ce4e1780ba17042e1842d292618c476383d3052a3c2a369c5c10b86385a187ce9300ba17042e186d30c6618c470b805d0da618cc72c86310c565374339804b1c720c3c1008f651d521d9400d84b501b10c3e18787db04620e7ca3383371d3a0a547514e3980960174319863114221774315860f0cfe3d640568ea905261d941c580691d4637ac182803504c2216c45b80d50972250c64046d380ba5374339830f022e39647498ecb1c72012c9b38ebf2a2a16fc2548f612b963dbc1f3860f04a605e40d08e0d006a0164042880f10be568c19392a529261b4c7b48ed2a6cf16fc2548f612b963dbc1f3804b00ba183c129830f022e1f6c1188263066e3d6450892a528ce3b4c1cf86d30cee080413a885302b238344078179006a5522765c26f1d953d963398337061e519c3ed82311eca0f4c1cf4f7f89761ed42d84f658ce63a4ca9d8f59866e4a942fd88fe9d9753743398e9326ce06947179493034a3ad42df84a9034206940bc805d0c1e094cae58ecb1eb23d9470083e50cee1b5401a80591efd4d9e339830f0ce64d9c08b804b2a29565e380804326dd5376339830f022e3a4c70a804b29ba545610181589e3f17042e18f1ea9bb069474753678ce63a4ca9d4f878b82170cada4e678a4619ca732c8171189397602c94dc9cb319cc74988f71f0d19ce7498e110ce6399c47bc4b511ed3916312804d2a2919ce7498e112b8a01747498e110ce6399472c8e508ce738f412986731c8a39a4acb805d1c0a183c1f2884f116e3974728804309160fda72ece931c2239660528e609c8b38f47498e1100ba56dc72295cd2b6e183c2df85c300864d9c42d88b707ee122424593011cb139163398e5c890f16fc2e180af090d19ce33886731cb22e7c72255b79cca573272ed5b70a1e3972adbce3d1d26384402e95b72b9b149472855b7ab6e57160ee8e58ab6f010c1f3860f04a6381424583f71162214c36986df1c8e56dc25995bd05323912adec0ad01a956de00a82dd05320a8c722838b1c99565e2e085bf0daa1b5c72e95bf1c8d56562de85c30966138aa9ec67110a54c0e1239302aa7756dc2938e20a64b095c304953c9f0f56dc2958e209f07510c99f4e978b82170c31986311d2d3d7601181589ccb39942188e549e2f045c0ac4ee1886e24a274bcf4d085a3af2749cee11d2654ec7ae8f1705423a5a7aecf830a52149c02e8f35264a3a5c7ae88b910ba4d9c1e98f0100ba1f543ef8f870eda1d0417f8b5eaabf10dcaaf553b854a3dcc7494f838a4e3e0a770ce930a4e3b847c1c03b1f054d1e2ed86fe9c671ed47194ee19ee614a41508297268e017429393251eba3b84a06c51d1ef53b8645a891f1172217477083d326f714747894ee180ba149c99285110faa1f7c3b6936726f63c3c7708ee4a6f708143da83cb0a3a376c5af82ff05e63b041c58ed4a6cf0b8435353478a4e147479653258c1e183473f4f83807a39fa7b9c51d1d1d3da633b88529ebb16f42e18f49a63e0fe42448f31885e138a78fc6330c623bf6735842d1d053b8636a82ff2ae13a4e47b84b11d26399a5f5cbeb01fd3ae62e085c32a76109a749c2a51c7913ce3fe84f310a539962e085c3085e10dc21380691bc53906123938e9c6712c42d84e058b82170c31986311c82) (ReplayFast.packedGroup 6 0x782a0cc11705b5503e0898158a80b1d0494554038df248ea08ac20102294f6611e93d8a7571c8c3a55371806e020c9b3d30512514d4e363874b26932504492516d924e1b1a847d08f09164232824d04922da123c82250498922122c8245325891a4252984d58b02754b9e00d8098a56749d4943848d2169467e08d82da9f0f05849fd4f6f80d210a27b4c41107ed3d9605a828e92330f8448c45cb848a172a7acc24325653d3630595709e9300fc9734f3d8d6a553278fc60d2a013c2e17e95469dfb1fa4a564ee18486508a76dc3ad2755399e31b8e669da7091ca07444b807e112a767c03d1d9d177e30685de83bf00e40ef4ecb81da5062763c3b727753a9e30d8ea69c7305c471c465782d2195a75fc0432b213af61d794ce9d630f14a4d4ead849e500a4a5c3e11295250e1f089429d531fd49a44ea780860fda751c1cf07413a863068ee08a931cd42a44e9f8c6e18e43f14e9d8e460cca74bc5f70bde19b2735c071084d399e33c861d0c09396631f842880db01b411c4e3984d20d1a70bce1721da0bac8634e1786060bb48a44e058c6609924e9c6eb05b927464e889d30c0937de67a80e317590c2e160830a9bd71af43024dd98d321fa43664dd781ca1acc2634da9815a0a4a685c7f30ed5320612583dc98131594556c7130ee1284612081e49267091c4b448f18482079a3b2c7ef29491b4e01f8309019511861f192c710a61184ad3462f8fde0914a1494c68c570c2417a8e708bbf10c49be41a58a4a06922d9c361035d06960d282710a36015c204864908b62aca2bcc51b1e591456085950889731ba438c44878b7a170c22b84e288970bf4130443d8fde52ca0d2ceb50c92069428e8672834b015c2258ea70862069430683f9116a247c45c882f087a3ac475a851b1d7e121c75e84b90a2a0c1c8cf8ea28a2b1b542de85bf25da1c04261c1d90f2616c225cc48709623af2243c43d1d62015c2258ea70862069430683f911623ad428d8ebf0daa121c75683e300a619c442982531cd512a61c583ca890f015c1f18053173e14c474e93251d79112e28c8eb4887b141475a430f8046005406841a5808639aa02bc057014b17042e18efc80af192421e867300ae24cc2858aac80af192421e8e930da619cc0528df7006a183c129805307ce130c50886d5061e3aa40d2885310aa098418280570bea38e20d2c66f090e069479e430f8986284436a83e7087a19243398e930da6183c12980a51bee014c2e085bf0b8610b42d984a91d5a0c3c429866f0cee3a7405682930896216c45b89430a4e11c2225c0a51bee00d430782612a7e0c14225838b0af10c3e3248e930da602946fb80350c1e2154458826112860bfc23885150c4a12e4187842f1d71130e1f3843d0c9219cc261852b08e1130e21e86491d261b4c33980a51bee00d430785c10b86250c72c88b910ba09842d9842d09863d342bc829904024d5c76345b38c9210f43398e930da6012c75e829905463a742bc820125b511c62e085c3181110f62388aad014a37dc2ef952b087a09bc28a4471821604242d989330dde112a21ecea907d602946fb80350c1e098442b92bb10b2247c42d88b70b7a1704a9595070a2a05e421e842f0ae61ce43b08a1108e21bfa21ec0530b7a17041fc86591d4e1ce421e85728bbf2ab4170830906060bf41788a110a2a112c37487610af24c9c1378ebd1d520a9414c86d31d3a02b41c5829305ba17cc00e87648af317042e18dea814b15e405244c385d60bdc22584c30a29177668582608b6717042df81030216140c4994579888e3e1a283c201289111c62e085bf0daa1b5c49993090895069633b88ff1d8d04ae01f8e2480af0bcc17f844b0a2a0cdc95240538c9218ac319863100ae37dcae880530ce6069428a8dd902550696ae88e0480a718cc31880571bee014c7548f1f05fa09d428a41358a0614b2095c5291421015e02982e10c6218cc3158649155a3a7c2388a1100ae3a4c33986d31e3e069402582f3060a112c08b81590402385c78540578c6218cc2388a11155a141c6408437006e014c6eb862f0bae176c2d982f507f222c445c88e1105e205c22595cb126604ac08584f9026a13ec0df8056825718cc31884711422014c17a844b2b9624cc5568507190210dc01b85d707f222c447085db025613ec0c086310c662ab42838c8108e22844029812b0bba375c0bd85b30c5e176c21b80370bae0fe445888e105ea112cae5893309f214e4478884911da22cc95d862d0aee15e46d489110a621cfc74b86c50cb9112e2e085c30895177621b80370bae0fe445885dd0bbe01543fe80df2ac511c631886331ccd015e0448085047e015c02a84710a713a7e31886330a2a37645088e678a362ab26ecc05305fe3c7a283c6491cce18c431985070a3e2842283c05306123c7a029c6310c6618ac3248053155a37646408e9f1d5209d46fb85071ccf148433945078c6218cc7338a11155a37646408dd70c5e18b42eb85db0b6600cc78f826110aa216c42c88e1105a247c750850712653a8608584f9027213ec37f870102c21cfc3bc94049d3f17042e1843d0849399e6ec8c810c6218cc28f8aac9bb318c43198aad1bb2146c5084dd99d3e01047338f1e9baf17042e18dd9085a375a733c5d71ccd3a7e3188633155a175c32486731e3e148c0218a111ccf)) (q (ReplayFast.packedGroup 6 0x49ce30786150c3649cab66c03725795b2e36b8700ad931b5438056c79f1e0a647c556c5852e47aaaddcfa12b763f329e7c299279d1356863818522ad036e26a80daad87443c0c29224ad8345cc8ee829524895afe95581b2aac724a401b9562ad7b0a5492b56bb80b6016482d56b98daa5ade02092bcad6b00fc7d656b38c2a0982b58c61303693f7e7ef82991f7d47168e2829922a54ed63f893b4ad5f115414156ad87820e7ab55d239054a4562b06c3512c195a863f896a0ad53229c43e9410ad4f424cb52c2a522c95a8e84a91d5052e459ab50c69b27515a7e1439410983317343298c18ad3b194c3674a11837e2842b2ec7212cb95a6eaf493a7a74e1b2ab4cc2870571428e21990a2ad2f0ca41c25695848a5a4e3f893a8ad231c3c3b6568f8c66347ab46c1230a595856b0a87a0ad1723544814965a8ee2594a0556898c4612e27f2c7ef1fc93ed63f78fb50ec95a1e116823301764aaab42c681099611fab41ce9d04260e1ab40c247018a4ec2b3fc06104cd4eb604086530e4205849d6567d86a658ea90ad215243e122c90c567b81ca038c670489190fa22424adc3b512b515662ac81aeacf31744945564da1ea47bc17891508a671fbc3908532abbf0b2cb26839c88470184aef4075884601d2a11c23d025e508a09ac59102694c963ee93251bd559de00b802501a559d62108074aa4b0044a925673a14210d48565671844e0d1aab5c4312ad5513e160944eacdf431c01d9034a46748ac9198431244959b6021803f221d59ae2fc85ff0d814936848924d091a4902888c48d222159a634b938eaccf432c17a914caccb1ba416d566385e643c2a5bce39296d598617691f6acbf488487a82f523dd46be31991aea8870904a21565d8e46352a67fc72119fd594630993708fc31f643f087d32ca1596e05580a90471596608f838d05ad54de390840b2a6e14e2b2bc683051d5956160945aaca702d411c5651a6a209b2b27c0970ace58f2b26c22d0689592e3f385ceac93006c214495b8ef206fc4ad561b8df21fbcb0d495f837e257ab23c351193559163419382aa9f1c840b0954f0e95590e0328176ac0f0324b0356418d321a6c690553b82be1c8ca9d563f93120d444bc563d82a20dc40d853418bea17ec360495b83ca256c9a0560d82be1c8cb064f6587363d941ce563b8fd6573e09795ceab9b5734413562f8fce0904b175639845a0e82b1bc04b02b158d633c86a2ac67096c12f8342ac631a0c47f562f876a58baae7c23d0b9e24144818835107e573c0c5562f8df2586eb0d85ceac5b253c3cf562b836e161aa27cebd075e06f4a2746378c6e19b29bfc6790d494c9620e84fe9bd71afc6f542d385a60e720c4d37f031149469289325248958a600c802701b150b60af8245069a50b2b13c5470a8605cc214562587de0fac2a156238cd658862b28772a9cf0c1c8c4517985ea45223ddd179086645c23a6d11d29ce40d23a4c74d0f761d2227fc54f09fe150ab0fc0c5214158763f585c6927b1c8c9d582c10a6624f4106888b1d39586e4828903128224d43a387c12681586606494b2ac2f1de40df879f2c2b256c0f256139146212aa1fd43f29e1584606493d2abcf03241d895e6ac1f1f043cd560daa9e1d1ab02c0c9025e5812b05c38b2705305e2db8c16ac13031c0618c36ac0f0ec43f386f92c0b1a740c8895b0f45580e37c87a2ac03208c45455ff8fde173a1a4c023003a03ca0bac175069157f62828586a78f50fc9e355fb89be1aaa60bc3cf182d57e61b1876c9f0f1fc47c34e6580b654347328082abef0ee416f83208aab04bc0c545498aaa15229a9c7ed26a557d60af93faabe70b2c7d355f1819257b2af7c15f1d392006041811982322002af6c24127670eac9d953398fde4ce29d7c12f275d57ae3908538a673091499c55e98fe2171a9d7c23d275e062a19ac88f066954de10d84c6a67354dca58501fa672407a8b5c437086a45aaaf3c12f03215796021931eabc7044c0bb55e18e460d443a5544ba896062a200c4010c5148be917908920fe122c84155df8c6a106aaeec48b07f5576e08584f89073063c41c8746abb3245c42f9278abaf010c01d909eabab05d41a355d38aae1dcaae8c03500763e82a91c7ef2a45478621991e0aa47091c07cc5cf256203e293cc6352a45082e0df945128e907ae810926f086649e20f4c38b064106460f4820b03d506360c8820d0319573e10981e4ab9b223c74e5443a8ee4bd40f54d53a67e510c1f94bf197e22d7c681835117d12fc66a98353069e2fc26a9cd53069a30a2ad4c3152b5157168c58fcd086e45caadbc2f5217107ce05581f2ab23012404c558b839a074c1e5517fa2e64144246917eab0f0914a5455718d321a6c6bd5563a60a022296fc72325be3b8294ac6f9216935360b0815f1a993f9637c8fe4a03f407c94a900aaa9b01c429f842aaa8f0914a9fc72302be1fbc2e789052a7720d444789411d3a062c17a8746aa571f9c37c8746aa2b1c8c0af92f6aa0f1fbca80c2450b9d3c560088f14a94b454ca528fbe83e707cc06854dd891624a208ac04b0229230e3bc890e8aeb21944618574a5cf004c97354cf9f9e10cc8be54ad9f9245bc2199176a75b102c9d68539118f23ac46354a588664552a4dc0331f85524e0748930a85b04bca6b5429881614e2a11c18b0426) (q (ReplayFast.packedGroup 6 0x1f743e98772a4e749ccb5691730c1245c2bd9d1850e824622a02d40525115ec63fc9782996b0d3465a55a58fea5692bd7c28f05165eb6343839c88230fcc3198410ae5f097403483eb008a5cbabd5c47d0d155ea602083f685931b5c1644f698c1a18cc7b457a7a312458c18c90c6aa331294a8c55438c36550a2a3c16b0e5615742a348f5837e23d2bd2c2472bfd5e8e98986c8858f1b5c17482c6a6f34de409b41758e6a05d27c1c4371f063a82bd0c24d2df124f6329893c8c8f191c137930704d939ae2648e6aab57569c96995aaaf3f1324948468981721a2414740b38166133424045838bea17b4336447f8b0611fa349c6110daa1a4cb64579d899210a2bcdc2f3060a0c248725799af320bc418191feaf33442417590f288a7093c0b4836508a55c2e396970aaf2f030c07e56f38e425bcaaadc15f2ab61cbabcac23f018a5052b01c3b52c05079e0de83af03cd5d3e3fc974e91eb09042e688f50af955d637582deaa271fa4aba438d837a0e12107c6d50216544a080c38d05bd03ee07d820f020124f63f8893c90930f3c0af8848af2708b41ce579190de21e2bc7c7c1070d5e3622184d6af171a64b7542d38f120b4abc4c0c90d3a0ababc3c3b3277d5e169d39384ac5b0ea4b165653851602c4b29578386c65e063968772aeff1ad4ae1577d8fe250729fcc23f27f127364e689cb0059557e087955eaef719f424257798cc2199c30255e3abc608e2bbbc5ff0be21aa2bbad051052a41c2bb9c2a720815dc634d869d1ba55dbe2f985eb0cd95db63968344aed70b341a05769a84a0822bb3c56d2ecb025c0d851dda0ce47748b98297213d5676ace8264858f18cc1948659122e217c441826700120b1a04fc257013e1ff221fc5c10b8610fcb9854eb895e53aaabcc6192af25b22bb1c61d0d454f1e3f593c6ad071b5427d562d8df21dec3f382c1069e5a0cb16531986ea4c62b41c88b11425a0abb0c24128c95d7e3ce87c30d915d760719482aeb70204a3e80e31a694d3e1de934eaeb31cac2a152cb86de4b2ababc7110e0e1812baac49d2a415d4e34e93d2aea309049d857318c761092a28c0452e611e7ea28879eae9f0de412683dca7bb4beca0952df86a24b7a3c5c1d527b91e1e3c3878b0c094e6630b9398ae9b13f46cb574b90ba5ce2ba4c03d2e524bf41fb57478a0a3d5a053c5bb0b6e029c33b8472ae8b14ec7a957438b2a1212ba0c04703460262b9fc0af2e7b012c06a573b88264b1c48c5739861254d2b94c5bb0b6e5ca2b9bc6f510a55cd62888e28a7330fe49cc97338daa16dc2dc84f4ae6302bc016572f815a00b2b96c5b70b721b541fd939909e95cae95f972488d716ec2db867108d5104e2dd85b908255ca6050846c87eb01041fa9727a7325c962db85b9021613dab91c05b082907060e087fcab9b18942568406aabf1b7c16340838062020aa3fc63300b222c4aaf885f28fd50d62e694350a710416083810502125732385c7050e1637aab90c72d0fc556b605c95aca52301ccb9051e18e561db28edc017004a03528ebd29104d945ae21b91e0a143475c8ed84351fc53f2e84d90a1086242b23ddcfcb22d61eeab90c64708513f2e7e58fc308623f12a3dc39328f55c7e37582d8ae3b08f411f8b12ae374a9c3cf57198dca1b8c3f15717847e0edc06181e6a8a708fca2953a381da4e8a77ccef904715c563e3874aae271ca43938604ae2319fc6d4570f8ff20dbcb835349a6925a72b86c7210e955c2e1b493caae131cac2a8876aabd70584af55707878a3202a3ec24328f95c1632f9704ad231fd41b7969088f711ec26b57058cca471aadbd02705ea40fa044d5b72259021e0448001010d5c0e1df949ea5ff0fac034809125fd5c0632187e2adff3a7c33656fd8d6a5a7243bc6b5057a21dcb4e56fb8d6a1b3443b82bcad3b1fb4b4e55378d661fb432986cf124a24ac4769536ad63194cb5856f982d206aaa82c03f2a095bde13f827d0355525e12d85f90be2525aa9bc8dd2a6d5bd635a890eade7194c3a556f18dd20b7ab77c5e90be61a8ab58d6b10d9d5bb614e9164add708fc1db80c3041511fe342847eadd30dac98e4c198fda3062b73c8dd10fd06960d2805c827b186c28a4137827a001409b55c98fe257222bfc45f0d661fa434b87790d8e24ac45688dd0afe5b3e10a84c4ad634d243a146d38c321b4a320c6830c815ab630d96ceabdf1a34b5855d58f0a5ab2397c3512bdd13fe39784fea7cb1aec9f2548f8e6a57521e1c3c3291d13ce1f384f2897f16ec25f44618c621182051c25901455b968439081086241fa72cc4cf1cb15b8e152912e831309140c456a3a2625a8a833d067054a0a7c8995067a0ce0a648225131adc644c2b62d18b2d8a42cab71c2a7053a0a8c81e5131a262410c14c9064a2630a9489856dda482458cab4c61b008655a29b7c61700824dbc38153cfa79e5b72af4d6e32dbd20663f888192bd1352e0af81611a95190632086c0adc744bc14f9040adc305440d856dfa2b6422414b91c8a2630a7c1539130ad8f5b7cb6353cfa79e44e414f904cadbf0a7c1528fbaadbb47a48578297230d5b6e31f84cf0d815b6625886a49f3f3e4c21b907e9f333e642188f9eada312b4b6856d7a122458c14b91d0adab0a547c756d385363eeab68c62526fd4d6e085861726b55b3e309860d2315) (ReplayFast.packedGroup 6 0x240447988ed07be063c3e1862d02ba529c0c58033042e531c55c8ad3272e15ec0838463274204ea10bc0330c5a042c9768829258e238442984f90d6e569caf5415d87be084c0b0815d15722b4c9cb93c509f2118c2f3418f8fd609142e7890512821d2c3a3890111e623b440485b5042e0b24132818f043a058415a42c9848a1fac2e789010b6a062c098821d056b230c5694217a98e2b4c3bc9397042e244a132c0330de62414476880907be0fa41f6810b25da20a497292c711c222d4b4184f912861de4af5891300b6569c79084670ff903a612287eb0b8a0f7c4b6985913fe0584a53818b00665b642b9842f0b9e241448088ed12822364af594c704ca1d1c3a5863100b6042c37b92ed10524b1c47088530ffa242cb41846901d21adc26241c7848a615c1a581c712fa27a4bbe8a0a838f05541e2832480ab091402a8351143a2a24bbe963e80ab09143f585b507be0fac1f785cf120a24044a0805511e65ef40c789f112de056c109821d02c205742d5859514fe29f4540854b0ef24f149cb871b121e118c13287470e9618b427c86f70bcd015612287eb0b6a0b841ef888f00aa09940e3815f0e461cbcaf094b103161d1c12c81090c1618cc02c803325da20a442f888310a6173c70282b512021ae4a7941c78fd6015413288ed048a0b841ef89f112de16ac2e78a7d120623540e3810b006604ec41492e5105a238445a893709f257ac3b2970d0c62177c37b869308c2124a132c6d90de61d1a0e3d6d9026229fc2a7807b94f602044c44055911e23b4b6c824505c20fa41f583ef298e01540c5815f13e229fc0aa854f221a44542198a7a80ab5b6412287eb0b6a0f7c01985cf1202243402a8107027620a444182650c9a07240e382b512de29fc3fe854f00f629ea15ac7230e5e0b243a3426587be0fb41f7878b0b2a27d44b689f1038a5574a58405591e600cc1f683ef272e19343c5859513ea61644f894f30e961cbc42494b1056a18b4084805504ca04ec41688648c9b5b641f483eb07de2b4c540854f2bc22aac21a843724c5028ec2b89e5160a09143f785cf120a240441a88ed111e2504c318a15159616545749861142a05549ac82e103922a9c1df80a315b6531c3268a8f0ca30b2c1ad831e8c9b601c3f7824506a25ef4af0985d031600cc30580ca814707240e187ef07be0fa41f583ed07de52ac2a78a8f156e0d4439797bd2bc21944326985d0dae028c21a843708c64982c31c3ed07de618c0df81bd15d21e2c553586393ca091458287ef0b9e2404c30c9e5300e09142da8a4b07a2202c07189b2b00f0fac1f7816102be601ac2fc0e50b9561763f783eb07de1d1c3b28723300d616e1f583ef143a52ac51756f5941e27a45018a0b30b20f443bc96f4b0b30fac1f787210e465f6aa8fc399073608943e783dc8d771aeca8f58578a365b62c2acad329562a02c29d76128ca09144da58518a521dbac19c6010bde080c2d69832b09f08b40d7584d8a521dc2c25c66b0ee161263bd8779152d611e1e88a36b08b1ad451b584381c628a2c20c15106da0c6ac1fc7f904960ddc1ee4acbb07e16ac2d68acab07f27f42d48a14b07b0db498e583b90124f02c1cc0c51da560de458981ca56b117c95a583586960f72c19c3e907de1c6429658318e5a1dbac17d15d23960a5c845582d8f6a5d8ac15c3d1143160a61f583ef2fad41b6c1482a1052a41b2c14d04d053644e2c13d09124ae60961529162b0471cb41a1486186522184aaf488590be59fa430c88510c259fac10d2c911623b3ac0fc1cf0731607630d8ece81ef064411f80f6b02b003c4698472a503605450c5267860a0c0c88f50a7a502429c933848f2135561e53389c12b0e297ac0dc5ef0bfa1a8ac0cd1f105e648dac0bc7eb12bd60560718984a14f122c24890a6af270b2c1a183410fae5e4aa3fd47f1d41604e17f9542a9bb184ca6e5017a016405c2459020b0231ad4514580f8d6a290a9b3d367010960363eb87cf0edd59fe31a967eadb3009c2fe980d2db20a3c9e756d98bde17f4b6c580d804e006425980d4b0171db4c04c7d70f6d601e54794ab15b560161e783d11439600e35a96a0b003091c07e57ff848e053c2e757fd8d6a5a4abfdc78b0b6159f65808a6f15e22bf44ee8a0b076e59f2bfcd79b2f315fde1239692afeb057c1e793d528f15fce5398a5f0fd21a641db820aafe32bc457c8add2f171fa4bc557ef87d60fbc0af81612fdb2a14bf5d4ab15a95fa655c8849295629f2bf3c69929e15f9611283dcafc75f7406857e1afc22bd43f88afcafc31fb43f78af0ac4b1544b1257df8d325b7abeec24b07924d32bedc9f1295627fab6acf952daa3e2abecc6b32d255f5e0b58544afab03140f356258e565892be9c2cb06395f46495882301f55f3e1d794f0a713091c9c454cb850e532c9f59410ac970c148a4543986d250e2a5cc6972d2545fe122964b29721cba0f4c1e906494126824917ea45345d491482fd22255f3600a801303ee075abe5d10722ce0c2492f57c9af920c14bcc57c9af92433417790baaf930bb4183914eaf8f190c39a951caf8b0d849af5751837a0eac0649750af870d84a47538f84824e3abe0c6430e565472bdfc6790cf61f8abdec15f06a2529abddd11f218e0bcc87657b985fe0bdc92c57b78e5a534aaa2c5eb2a895ed617e9542ad5b))))) (q (q (q (ReplayFast.packedGroup 6 0x27844e089b52c5e00344ec420b8c0217bc003871907de0064051802b043e056401385fd051e0b241f6831f07961e2c351857b041627844e086f92476448c17e918e8417082c30085ef0e32152c27c457b800e028c34c869d158a1674b3e454b8a9660ac50c8a6f13da297c35a823d0b6e1de4a3a97f3129e255c05e890f124e5b7c39e86c88a970d4ca0144f984162d7c5078ae515fa08f40978779037e1a64b0a44678df260ba18fd31d0c0217bc00387190032028c015821f02b2009c2fe828f059259f435186992d46487cbe59107017a58a44e089ed03061644bf9421f804e17f41478007059217bc30087190056092c233831f07ba1f943e7949f05ba4a4c50c8a5314de0a1c35a8699043d0c7e23385ef000e0b2401385fd051e0c7c2ca80a30c021c6410384f90b56152c2e3857b158d171e1f483ed0ba21a7482492b305fe561a2bdc02b0042009c00c8a5906a627322a5c3e907da48bcc178a590df22b1a233c3d308cd13e62f785fd0b561aa2233c4670032009c2d580d488cf001c16480270bfa0a3cc0d96a2863f18042f780070e320fa41f7852d30660814b6b42c98c0200ac01385fd07460a3c1d983ad076e294c4f681cf293e0e640e3c7cf05b60d7c64040a388c2063c27581c70146118403b818f04ca164409897e1066e171c164831f1202240c10a84632de911862b396d8866f268cbf88a06863f4fc416441c7adb2159c74b83750a3a00842fb97a104da0a0a051c6010bde001c38c814b26b2159c2d5818f09d5001e00380a3031f158cb6c40a3831e001c1b8964f0146009c2fe824d063e11841ee82c90f9e0a3c19b85952e0661243f58d311202241c4508927038e28ec54f8ae103920eb4a0341c7aefa1a6452181c70d950cde01385fd051e1fac2da83ed07de0cdc698878b073e240448196f5036e118e41f971688c30c7c1e283b9066f0cdc5058a3b153e0a1c4b243378b9a240c4838935124e1fac34c895113d25f3c510431f848e0b264d58991134e194c34c969a831f028c0c782471365063e003964f156e2c140518a4b16021ad460c40a3adb2001c2b38af50146281c57c87e7134613ac11f818e84cb154cc1440a395ea2be42ca8add056a1f9c2d58ac104ca2bc2003c0070146003450382c90b2a2b72164c007001a2bc4003800d15ea0ad40518a0715f21f9c2d5826515810ad61f583ef0e421c8cbf642658ef216dc34b9845308e243c49094f5146d096646e88ad08be5b3c9e24217aa8649ba105c7e90fce2bf20e3ca3b0ca62892098c5b90b6e2b4a074c5a11429028e00380a3001a2be2051c007014603a44ec8af51582268c0e18131308a2bc2098c1310fce08f4bf7984707d60fbc2db8779037e088ca8a8913150a1c84bf541c381c628da0c7caf113460edc0618699041604c62c88adc81d35b64051854d0b3a2b1c55c87e70b721c8451483d12dd20ee454a877b2992228c48a98111589028e003800d15ea1f9c4ec823d03b200341f783ed091216c43c58a9b01925d4a006c5d12db1001e1f683ef0b8a001c0ec800d09125fec00680a3000e12240ec85c50b6203a41d182410fd60fb41f793c901921ddcb1593b081d31fac12085cf120e249c4818935107e03a45108951153d03a61d781e72f9e1a3494b400d801a028c00387eb0482173c48088a130ae0fb41f780e9026228a455e878b29922a52098c7eb0482173c48088a10b222b945198131024e063ca648a96831f0ee40ae8a8122fe0afc1b5831e82bb0ee432841318fd609042e78903107e241441a83eb07de041c54b815d031604c40af985482bb0ee41a583512fa62a02083c3af26c903a60df87eb0482173c4818935107e0edca4e9717134d00360518007005600840138019001a27342c889d512f21fac12085cf1206015641f81bf2e2d00363f582410b9e240c41f81d90b8a0fb41f7848912f25f54bfd89c8800f028c3f59857005600840138019000e26d40aa93590b5616544e689d50ef200344e785c71202236476589bc801b27842da86010bde17f42fb89bd07a200342a789d112f21c8412385cf1202243c35a89dc801b26f41e889e10b8a16d41f583ed07de15cca5585c7138a240448387231042243c35684d701ba25e412380c701f9001e05187eb30ae16d41f583ed048a001c507815526b216ac2ca85cf158e2b944828901106a236402a8ad90a9e2ad40068acf01d2135c57e86ad297103a61f583ef29562a2c0af83cf01ba08a4119880b0a9626ac0e487d11dc22a8c1df983480ab09143f585cf1202058402a87c90e4a2a2c12285b5148626ac071880b03922a8c1df865080ab1fac2e78779120216d452183d1121e603c57e400d9d96290a003c007106a2414a834007848a028c3f598570b8a0b841ef83e907d60fb41f780552956071c074815526b215cc2d58595085e173c4828901128223cc003871d0e3e1c844b98ab915a600343a486f702ba529c0c58033020e20a497292c710a622d423183f92a164982083c13b25da070c9cb400d87d60fbca55872115721f0412287eb0b9e240c49a873b0d3a1e6a003c2450fd6173c482894111da0fac1f794ab07d20fb43a58107000e003412a825912ea25cc4b88161026257aca53813b10524b9496388b52b4e250c22f920123520cdc91141078fd609142e7890512821d1c37b86f30e96) (ReplayFast.packedGroup 6 0x17f4149801902f2026453b807b1312287407489f101a20a1c0618f8e81d317bc2fe97dd151e1a8c54482870d323f9a051c37d0696001c3fc85cb0bce028c98e83dd047603a432881310d2626cc2bd89a312d2240c4d38935076e5272349d31d01c6070c5258ec714751946003862d8ff20f74113872d059209cc3b6851b2f0504c61a585cb000e1fe42f380a307de0fb43c5931d01d26014098815f0c5a5fc44d1462d87de0fb43c5837d0c5a1944574895f0fe22c02328d8171d8e2b82316c9b3302e15ea098c13115090b2639683468263001c5478a81302e58940b08a7e81d325f498e82c881470d2c00387f90bce172c1f783ed0f1605e4015802700320e8c1dc815901d227b405180d10c5a0c040068a03142a1de4098462d92fa280c50a862d018e27f42ce82c98592281a316c779000e409c81a82ff0ac204c6a328a0681d30fbc1f6878b07d60d2c2e580070ff2179c1dc862d295604c400c802702f200ac0ac83a3047a194409780d10d2606fc0749807149626cc1e880e30186202c41e81e08d27009c2fe828f0bde267c061902720520a64351903681d308f40df9479107a20fc481896901d20034bf740e9800e03a42b096d88ca308f41f783ed0f160faca5581310772172c5398a5f143260ac52d81bf02c22614326c0e327aa5c5a316c3a30c5a193411e9805000e2a045278a1d2c4a16dc0df8a7f28f2058441e880b01c62622326c23d069a261453780c32fe518b64f6834d13e1179e1dd8c808b97001c3fc80270bfa1e141de83dd044a0a3c1cf45c9849a1fd41de83dc8b8f00dc9b3457b87da0fbc4cf878b131914ce329977e8a5f16ec35d44f18b6a0fac1f785cb10925f6a08cc119010913be2da83eb07de172cbf444618fda194c96f4265848e5e940639430843f1ad44c0418f8d6a616a0a7c14f0b91017e962959e800f001c02f818f00be290c4d5941f15f9063e2cf8af480bf017c10f843d000d017e230821f031e017c0038ad70b522ae42d689ff145e60e44cd418f80be001c56a826513b20fac1f794ab150a0d440af859315ba268c121818f10623b8455784618a9e5b620c7c9a3038616dcc23888b101603a474e81c9057e0f0c54d405f800e017c2cf818f09de118455744ef800e167c217843d8b5213aa0c7c0070b52063a164ca0b283e27a20c7c7ef031e34c44838821048e017c00385930f2616b475482c9087a2b2c0638d1513d110f612380c30762345421e8a328593091c52c80c71a2a28620c7c7ef00be001c2c9899f0b5a16a44be8995031e3aa44c2420b86ea5f7202fc20b00be087c4ec89b512f2030c4bc89b50592241c41082411a2a26f2164c7ef2781017e003805f0b260b242cf8adc8593164c4cf8a33283e2b82074ca07308e268c0df81c31015017e02f80070592058410585b90b3e0f1c05180270bfa281cc2389a3146e06fc0e1884d10fa0dac9a6828f044a2bc4aea931b050e2a6a02fc5c50592082c074852f000e017c21785732db1017e02f851d2db105761e683d11441017e12281610b7257fc02f8905111e24044be815d09de202c07189e889df06dc0e489f51f4e57cc15f872f13e105761e889e880bf091438b95ff120a23b4a6384f109de24343f781610b7206fc02f895f10920f341e88a2102ba287202fc2450e2e57fc48288ed2bd616a43f787930af625ac4ca805f2c7e0574ba8898c80bf017c122816107be536c7da8533025a182c2bb94930e0115ee12295ff120a23b4af5805f120e20843f787933086039406289530af63ed42bb85328af7061407d45778c164c2c48542c982c2082c07480070b2660ac4f68a5f043e299c3f7928112bd087e2cf8006841716b400340e981d2001c0158021004e00642d6859f0b52164c4da89d9139a27543f7818f87625862074d6d9000e16b40b08353000e03a4a6d818f047a1744503418f86a60584a6d818b106620fc2cf85a9140e579c56040e9800e04bc2e88a07048a04bc4f480270bfa0a3c00c83530f260fbc068897d01d20ef44fa82871596031c835903d0da63ed2074c62f0fde04bc4f480e307a20d4c1f685931406551c7da85cb13e20c1c2bb835f2431028e11e824312f9001e2f78007014629cc582818f13ca0d4c30087190056008401385fd0bee0a3c105835f151e0b6c13682c901d2087c2a5812f142a1684a9f8af88a9742e486a82f321c1087e01385fd051e292cc0383ed07de0a1c553878b15d216dc18f8a15076204bc9ec8297043d0b2601385fd051e006401582c902b10c7e1dd981e859314741018205056b41b4b6b421f87a20fb41f790c3216e43142bb82b1289503a6122823d01d22be2105c0a3043e082c57c421f804e17f414785ef0032001c0518a73160a063c4f2835300422c0435189b32db2157c55b8e970132194c0408fdf2471063e051821f031e2be210fc0a304172c04525941f136503661e991088147001c10f82c904160d2c18f80d90b3a028c57a8b5f2c76283a051c007043e0b2410580d90b3a164401385fd051e028c4f68a5f14ce10f405e84b109f1028e3f3820b069618042f780070e320064051802b043e05649ac82c90df217442a5868d0f4625544a0952b0f82614c15a454b843e009c00c8007059217f4147820b01a213e206cc0270bfa0a3c2f780190d52036427cc3d32d450c7e00380a3043e)) (q (ReplayFast.packedGroup 6 0xfbc9b18399044a08bc118839b0f9e0f742778a470816279c50b83b5098d13be00b8375281d131e30185f122120ddc38c440b93ce285c1da825f0052005c37c8a3f06f226e40ac812f2f3642fa1f7ca1704be097418f89e7005628c40df83a3077a291c263840b137251e4423859d07de28d2205ca1704be097418f83a3077a131c205859d1469131e52389e704be097451396772eee1a7406484f92dbe41e4172905088170ef4523825f04ba0c7c4f3802b1462131c37886f9147e15a41bc840b07dd131e1de8a4704be097418f89e70056518c518440b912a211c12f825b04ba1fe4c0698230ede0e6c50d871b0e560fac1d18a2d142e28440b1947287df1fac120890d0b9d00ae0ea802a87db0a1c35a87bd0d910fae3eb87d107725f941ce43e98816236447584c70f8e50a21efc3bb20310cde3f793aa843f1c8c0af8835111e25040c5872f0e8e049ca5f421d83921dfc1c482ad038f21c445341878a763ec20aec0070aca1c343eb97051a1504c61ce83990d0e23fa07cc1cf063e0e7c37681c681d31d443ad87e280ff5f1c9e5407b8c66183c32c402b84be09743c783a08043090406280f880331874350400d801a3fd421a9242801b10cc2188ffe800f5b6400385652db200640038021001a2644512941f01d1008610e802100fe04c40c34021adb208740158019000e15bc98e89c112f226f4b8783b9136a4fe44e4400d801a001c3fc821d0056006403d807f0fe209142e689071042249c010821f130a0574b4986cf13661a3432483c70e1e6024b48421d86ee001a109c61707f1070e12085cc805704c4015418f850e0b048db402b801a00ac4ec8187803226f4a0f897880575b6400c807b005609142e689051202240c483890d106a4bec41f89270fe2061c10d8213043a057c0b0818f30b6254415d93a92d42601c14e829f09de508c2d784f0830f006412285cd00f6001ca6b93fb025e0ddc2b2818702ba25f4bee89b2830f0064040941b144900ae00696d9000e159401540a3848e5052015d7ef155e01ec4d181c30102090c69a947c8043091c040945d27f9006600c8a890056008403d89a704860204770883710424aa451d402b800e5b642b489dc804300845584027878e0c72010c0a32db1006600383670042009c2fe828f000e1fe4b6c81310e5a01ec015876d00320d1411383dd13ba269c07581870102159455841879fbe3fca015c13107d60fbca55807b000e19ac4ee8ad71476269c558816104865d6a00cc007004e17f414787f902621cb41f583ef29560fb44ee8ad71476269c2dc816107a2090c00c878b0b96179c5708b01141606fc32640198032001c3fc876d00f6180401585ef004e17f416e8a9f2e0e5a4418a828701a21a8c89891c88043001cb6c8131004200642b2809882bb087c34c881880f704c403d407f800e1fe41f683ef00fe1e2c2e585e7066d01ee03d89dd12f226f41a5815d13924fe476d89b52fba27920aec07b13ba001c4bc89bd01c61ad43fc834b0b96179c4f29455136904c600385692db101eeb6c807b01471594003407f9536268c51b8af127f23b6c50397dd15f101ee05183eb07de057403d94ab00fe061c5498991144a2aa4098824301c616e40b08bea830f01fc1f583ef00f60c9c01380a30bfa0a4c010801902f20264b6c834b000e0f7c1f483ed030e1d7413998230af63f548049005200e3f8c7e1900f04aa018431a82670daa19dc30c95a08af71804051802b05ba0b841f5857b202a3f3c7ed85f72cfd15ee30080a300560b7417080070e720fac1f786170af61bfc2ed86d51fae40447e3806104ce17deac7958c8af724c449c885f10ba54c47dc967f1f89061e003807b0e5a028c1a586010056061cbb682dd0e2615ec0034187800e01ec396834b046617dc0c3876c8bef008400c8179013201fc003807b0e2617da328d6c72b7517de1f583e9064e028c300802b05ba1eecb6c80070eb6089c1a587390bfa0fa41f583dd01d649cc29185f71f523ecc7d68faf05ca3c7a2fbc2fd08960d5c15bc89910ad061e00387f7253a13a203fc07f13020204512407f80fe008400c81790132061c0408027014617f4149898d050e09cc1f483eb22d642820c3c07f04c605fc0c383eb07de01eca5580a302ba2a4c4c88aa901c616e4098822310fe0a1c15b4131839206f4555859513f101fe0038021003205e404c96d9069601fc0408a2502620a0a2bdc7f90ed904c63248ab12efe03a62b08aae80ff028c003834b00f6608c0c28327004e17f4149898d1322260403f860100560b7417083eb07de0a1c074813121b6477c3d4831323ca44d48e783ad2af104c617080070e7259fc431889b06ad03a61f483eb0ca101ee01380a30bfa0a4c010801902f202641a5860100560fa42fb83eb05be09b403d8131131a26444c0828701d215ec1948651a32e10cc8cc457b87d20fac8de8433237504c61a580a300f60d3400380210bee09b4015860105be00640bc8099004e15ec50c8a252e1e02044f480d1026115ee1a580a300f60d3400380210bee09b4015860105be009c2fe8293003205e404c857b01022a4c52a970f13f2034414380c320c20ca482a457b800e1fe401385fd05260d2c074857b2e0e0a1c529457b804e0064068828713ea04c60618f8d06523e42074cfdd06523f4203dc021004e) (q (ReplayFast.packedGroup 6 0x497a33bc02704be097455082c1050e46e2278c25f0052005c0ac84f10df25e6c50689df025e42fa300ca6b134a009c071825f04ba276c57d82432c5a2a74015831f07322b7c50481b70b6e0ed4bfa457b8d7626bc546857b06ea19dc57f457b8d762a34300860304be17c457f86770af61c649498a708d77097c12d835f0d730d0c1a086b78fa21aa611383dc8cef278c12186011606009c07186a90cee2a92354c7ed004e1ad41e8825f04ba00ac1cd839915ce1a4e3bb81b70b6e545233bc9e30c022c0c1a882430fda009c143931b10f6223c39782c1043e29c2300c25f0052096c12e801706ee1fe4ba7830b19020f74c1189e314e2284c0ac8225151a04bc1cc834d098e43d22fed7a328e917de12f825b2f8917be4f980c31315172e126934c8af7097cc20430b84be0dbc18543a58af60e941d889f28af729441d589ea898f131c52883ad14e1131e1d983a515490fbe3868770874f432c173914c87071924141414984b605221b6c35d06810cc61c1832f06624bda185c7130639079612f825d1d4505d635980e528a905261bd81078cd60a0a013c175143605244dc8027004a17fc12d825d074e28fc391835103ca0c2c50b836b078e0f141b68a470fce041c49f87450c920a0c0758a3929025f7a083c1e50616285c1e38a4707de287c3bd8107004e24d42bd430b83ca05d450d814913720e9c51f8351020e009c1f78a1f058258b43978a47111a0f2444489e7025e0c2a0f2c175143605244dc83a7147e0d4408383ef143e097c12e840b142e0b04b1691ef228646e452381e5052e28c483b8025002e166c068440b84be17c42ff825d06d60c748a891c30e2e0a64351921e874f05d450d810704be009412d80170ff20ddc4bf83a71902279c06880c320b241f41949076874f25fc12d8a3902ea286c0a489b904be17c401285ff002e0e9c1a68a17078e5c3c52386a313ce034434c80c320be0ca483c43a786ee05d450d83ef143e097c2058a1705820e9c8a0440b94720ddc2f880250bfe097400b83c72e1e291c35180d12fbd0db60a489b9020e0f1c1e28a47098e279a0bac35f029226e412f825b02ea28b40b0810707de287c014825d002e608c1a18341147e1c6c3e8822707ba0db452397dd078e279c0ac8a17037a04bc1a990bd275e0a5c86b436d947e041c01383ef143e1dec3f38a3909de05244dc85b9004e0fbc50f83cd12aa25644a789411012243c3a186b30ca628ac511950709ba28d20a4c25f04b60524be28a1a8293041c01383ef143e0db41bc840b142e3aa40a48a4713ce1dec0de897f2e2e21144ac857b947213be3f486990f39102e1b683792e9e0fbc50f82c1004e097c01285ff04ba005c51c83a7229e44b4075914d0d320a7c52397e3207d0e9e51c802704be17c401285ff04ba005c1d382fd09de102c35180eb2fba4704068829720f513be12f802504ba0a6434c82a521aa291c83097dd2891102e12f802504ba43c48df82970a0e41e21d3c25f0bfe09748fb91b701d60e9a1b6c107004e0fbc50f860304be097451f837506da285c160834f23ee47bc8db9141264e0e9e14c91f486db0dd40a489e707de287c7548a470ef628fc51c87ed020e009c2f885ff04b61a8c34c879d129e228475e836d22560ca48ad436d820e28fc1ba8a390fda009c1f78a1f1d52291c3bd86990f3a253c4508955128217c42ff86a302921c8c1b687468293097c0a483c506350db61f78a1f004a096c00b89e71d7a502c194829701a2417a083c3ef143e041c1b583a307de287c12f83a7142e0c7418d8717148e0ebc1b643a787de287c1d383a913ce5f745234107874a285a013c02707461bc41f78a1f04be041c50b832307560db60aa89e6820f009c1f783a5143d009e0838a17004e291c37c8a3f06ee041c50b8027148e1be451f83ef143e097c2f885ff04b6608c50d82c114721a8c34c91f505fe4532013c107142e009c4f397dd0b3628c40f2c3ef143e0ddc1ba835f147e26e450d82c128d253143974107804e279c378825f078a055419140278de2097c0838a47004e285c1e3836b0639009e0f289b9004e28fc0ec8029002e0b841a9812f02b20ccc1b683d3217d0db612f83d32f350cce12f90e305e642f20f2c027147e041c52381d907de287c12f802504b6097400b8ea9142e0dd49af8a1b069e0b048a091b7052e034483a4027820e291c378825f004e285c0f2830905ea04bc180914106f226e20f2c107148e167c51a82410de2009c50b83ef143e06f412d81e5107a2284199970b143651a42c98a30866720f44508841111e285c1f78a1f037a07640148017137205642e5834b06c6286c0af82c12f1e0cca013c25f06de009a083c3ef143e0db427789b9047a102c0938107108a25642bd8a388817076437883ef143e172c1b783d30815172e12f825b30460c8450d8a17069a0b0409790e289df0db43c986f109dd15ee3f497e689df0de4ba783ef03b20f2c12f815106410db6378825f147e1be450b84c7137205441b68320898f08f451f87e707de287c3bd81bd04be0dac19081272c2a1a6451c43ef84be09741f783b907320e6c11287cf06d60f721f7c25f04ba0c7c4f386030be2285c1f7936307320e6c5238225045e08c43e783b507ba102c27784f10e32131c1bc812f137113c612f979922d1131e12f825d063e) (ReplayFast.packedGroup 6 0x1ecc2d0859d0b121494b3b8485137e264c56189fb139a2b2455d823f025e1fa4b0b49bf84be412491782e505fa439c875848d205526f61e982188ad7007c12d80170ad61d842b7875d01320a0a4cbc25f0432433487982e507a643ea2c6c23f12b5079e4cb81e70b1a26e6123977d004d265e4dc81e70b1a1fc410c8027132e26bc1e483bd12f6262c1439411307621fa4dcc1e70b1a26e44cdc027133625eca3b8907124e25424dcc1e70b1a009c4dac6b5048e26ce34c96929313038c9c4458d8b1a26240f389b3131b08640138af7140a0eec4c649b38b1a079c4c485a1142626ae3f482190746009c76d869912a227cc491802b126a51d4500458d804e26ac0f3898904320e8c1e483bd140a27cc159858d140126ae4c481e7043225ec4cd83c9135d266e10c8027077626424c4c1e7133626244cb89a1131606f4013821907463b6c14389af282221e445183890efe16344ce49899336079c11f89ab018626224d5c1e71336009c9fc859f1531269e0af81610ae9266e4cd89a7047e009c01580c31a2a206c46c89ab15ee2b445738ecb0b3a2b224d5c3bd0431269e10c83bd135d266e0f3802b004e1ad44cd80e328a9266e3f482190746009c4ce87790d3250da3d1c2872d5253223c8d3eb1a2914be143802683cf079c4d2852f1412009c5668aed04321e4457f83bb153a0a1ca08887f101224ca3c8c3c9043114be4d281e715da2b342978aff0432009c1de8a9d0186532a297c0c32911079e012801f01e61684b358acd13362bfc4d28a09047e009c10c83a303ce14bc56f802b153a1dec0de80c3280e580468a452f934a28240df877904320e8c01383b9153a030ca0389091151079e57f89a5141208fc2dd802701c616f41e88603005200942ff8a6b04a21fec4d18a9d0ef606f40f380c51586162c56f81d70f2208e43f1815b0e36088c29788a90fce1e8c57d9721150d079e11f802701c603f440e883f03cd268e11f802700562b7c0df80c32e2e267e9cd8d14933726942d08a09047e2b3410c80270186345440d92fb28220a1c1de8a9c932b009c12e8ac3153a2bfc34e80c7050e41c22d2c219004e0eec1e485a5135e264676d898a8b4b08641e483bb004e262412385a515ee263676d8a989313009c68a93ef10462a94495895080db01c40364985818a24224c0c24926aa08224bfd1b922860a648fe497da2d20bd48a1497989e655824bac0f1005925cebee86aa894702bc02684a301a925c60008009027125be02195332b1925b62a9923092d71fa434b947492bf0904b50493f8fba1f4c3b6465d8486020432dd3a52d3915d62ba967e8baf19742eb865a926f18fcb804919a5a649e2003c0072ef1245600397569227001ca284787800e1e1a46ec0072ed1230e0039424915b001cb8948a7800e4f9a385c0070e15226600396be911b001cb43488b800e4c92444c007296d21c60038dea90c7001c7334147800e051a0a0c0070281215e0039440908f001c9a54841800e4c3a419c007238d20a600392ac8fcb001c95547c9800e4aba016c0070059181600386048f7b194ca7446c78d8e1f1c3a142598d661a5c3f4877904b225643cd47a3875251a2252c4a52b711d96adb90528eb70a6415290548e9340ec14f91248e8f466c14b905e8e3f0974af446bb84821aea323c3a32f9101ce03986468e3b1fb4b79470f891a5d22229c56d08a5040608f810086c30d84bd046ff8c1e112a37bc7f925951b4e0b6976a897712ecabf46bb8fd650fa349c34f2a7519de1d996048bfb010c48c457b886a3992278c0f12ce9102e1a99546874b009c1438a5085670724a454219856616b410c430b818e1a6c97540a38fe2028a0a4c0970291087ea838351043e2412159c2b30b3e0862159c40b04be097410c9363004e009412d8017050e27cc54c830b074a0a5c14c80d11316416407182b3153a1fc4a2943a58616009c1438025002e034412f825d04324d8c2f790428617097c12e821926c6009c14389f304820e9414d829d06162a843f7898b282a2a72205c25f04ba08649b1840b1532097c12e821926c6009c012801701a2262c89884f11539102e12e8027004a005c0689131081628144bd8a0909e31ad43f894272635102e12f825b04ba0eac8ca91b920ca030c35d898706520b042058982898f54bca9a439b94ea2a841ccc25f04b60d9cc11431f8fd217f210cc02704be17c42ff825d0d7615ec10c8a8707320c7c53a86a30d320eb414391d4873315ec10c86bb13de17c401285ff04ba005c35180d1076e5a8a10cc21904be0e6418e831b0a4605542f880250bfe097400b86a301a24f3a1ccc2190af60e641cd8a6a87330864301825f0be200942ff825d002e4a4c38c87f919020f7411283990d46034426396a28737009c12f825d130613c43e7839b0c033b6c52844f1a63a298c6408ec713d508662bd802707a20dd41b583770c021ad43f484f113062d7c4df80e30e46090c33b869314a21dec36982190f9a24bc43e889526360e0439746d3804e1ad407182430d2651845284693804e0f4412f825d00560e6c1cc869314b919de2bd8677076e27aa33bc25f04ba19da278c37506d60ddc2f886030e32097c014825d002e13c4be481590cef0c7c26344f18af60dd41b583770be2180c38c860104be17fc12e84f1063e19dc37c86a30d32)))) (q (q (ReplayFast.packedGroup 6 0x3ae0f384db01d626944cd89a081d71e4c0758247047e2702075c02701c6007c10c80eb14d62bb40c683c514110636061948481d717c42ff87930d461fa4013821904be097476d869912a2505479e892b124202f441192fb25524c6c1e98077052e5b7ca4b914d06521ce41cc8467073500a6820908b05e641d200fc01f01d6086412f83d300520f240c691f722ba14bc1788485132d063600f825f031a121419982f5061245020c6c5f10bfe1a8c1be402984320f4c00f80eb004a005c0688029077a14bc15485ef031a4102297c25d305d00a6012801701a203ac00f80290be217fc351852f24760a7c845452f8be217fc3518025002e03441bec01f031a1c7a154c52f0051079618490e28293052455f401f83ca007c10c83a3004e097c012825b04ba005c1a5837d064e608c1a1834115f61f5c11683a107360acc1548ae323b61664068437d81d6009c12f825d0b460df454382c1050e180c17f912c86fb168c1be8219004a005c2d283c901a20aa600f80eb04320e8c01382870a8e4c6c301868d10f20bfc15445a585c208642f885ff0b4a0f2a452c92125f6517a3edc72b0edd168e1a582190be217fc1eb85a30bce0f2454e85a58d46151c05e85a523b5168e013801f043217c401285ff002e03442a3868d0d4a1a8c1de8a9d0bde27cc2d1823f15321fc4a0a454784be09742a382ff05d240fc2fcd12d053e45322a3c0eb0c06151c14b85f7853e463a2a3c0eb04be1f6c83d44678432030c1dd89ee83cb007c10c802704be0974233834b069e0d4c1eb85470df20bfc1748301225a42ec14384850bf2079481f80c313dd151e233834b069e0d4c07580270c060a1c2fc8a870bee0d3c1a989c30696096c1418547012e194c53c45f984be096c12e834326be0d043eb9639138d17de07584670c060d2c1a9834f0432009c12f85ff04b60a1c2fb9763077a29d49af89c68bef119c39c85f90be219b4075860304be17dc3ed914f0532484a3edc0eb05ce0b94866848520a5180e12f825d23820b9489f45f784ba02f422a93ce8a8f097c90882e52319121610c8025002e1f6a233c0eb0432097c012825d002e0f4c23391f722ba60bc17880d1040243ea233c02701d608641e98029050e0f5c2f880250bfe005c37c818d03ca0344820871f0bde0ef435141e58432179c1e48aa4831b03ac014821904be009400b829705e60c2483a87db066500a612f825d236e44bc17991ca803f08641d1802707a2097c12d825d134a1ad44de801f13521fb4014899d0b6e06344c3834306821c6c3eb822d0742262c3bf81c92982501a0c6c029133a269400f89a90fda26f401386b501d608641d1802504ba005c1a78723182e262c1dd83bd01a2119c4d74029803e26a44de802704be096c12e802b131600a49af8987069e063a014c9bd003e26a44d2825d12ee0d4c0148599132625cc8ed869b2dbd007e4de89a501d608641d18399130e007c015898b031a15a43b8827f27fe25ec2c885890b26264c4d08967135d0636160802704be09744bb834d0a8d007e4de818d03ca15a44de818d03ca15944bb89bd031a07941cc8987003e096c00b809905061d8c2f3898b069a009c12f825d031d07961cc898701d6097cc06877103ca09fc4c582c127fe25dc1a691f0831b26741cc8987137a2694075818d04fe12140148569301a17da014c97b01d60b84014801712ee0564097833321f517de013825f04ba4ca41d0818f1315151e14391b6890b26741cc8987004e1ad407582e104320e8c12f825d069a25dc1eb8569301a4ca43b783a10e360f2c4c5859f182e1fc44d0418d8732261c4de80eb0432009412d82830ee201dca4083d723c226640c6834d0ad225da0c6c399130e26f44d280eb04320e8c2f885ff04ba60bc0c688a528d2262c1de89af0d465f7a0c6c835111e516c17a8569031a25da075c2e10432180c2f880eb0e320f2407581e7004e17dc26e898d0d6a151c242899312f6257c4d04485890a28344c78af2890b1fb4242802701c61ad44d1830b13f5268e3f68485004e038c35a898f06162afa4c7c02701c61ad410c825b2712572403b86490ad526364d28afb141208fc01380e315da1fbc2e789071042030cc0045f785c217c430180eb0e32009c10c801f002e0ef41e9949700ee02642fb859f131a269457d8a0915da038c0619522931b009c4c6898f15224fe44fb498d931a26a44c58987134224f61a7893c931b009c35a80e3090a196c55093f914191216123823f140903ae38680eb05c2086424289a515fe16ac1e589a314111216242898d137226fa4e4d2d10e5653ea4e2d3e1004d263601389a115da2bdc07186b528aa26324e0c98d15d926263f886ce81d703ac24284ea8a8f13640f34149804e270457b40eb829219ac24283990bfe086407581e7004e1ecc29284d90a8e26244d08aed15ee2afc4e0d42b1319262610c957f131226fe4d2899b135d262601380250bfe038c4c48ac315fe521c1bb8a092e8648ba4c4c02701c6086412d938900ee15ae1e982828a8f009c12d834b050601dc2a3834d150e261c4c48a828a8f009c4bb89db1312275a242c1e709ba15ac0f3801f004a17fc2fc89bf049e0dec26d85890a1e14a42428547036206bc215827f04665ab426b49bf8bfe086407589bd0de208641d18029003e00942ff80170a52) (ReplayFast.packedGroup 6 0x22bc9bb409f8a3a38f41f883e1006237541468057086e183435081810986146c282848907f23a6c74588b1117222d42a3810b25922384417891f2d6e576c27d87010276027c39f81bf0ef239bc5cf8e8701421ff42f1825508de12fc05241dd866608c414681dd0732129428e9543051a16f42e0842f086e10cc2b9805d0a0a05e42f88f41027a3952252c035051a1ce43b4805d00a610dc68f439986660e6428c851d1ca10e660ee803504a6009c199828d0b7e170c29884a50a32388479283e501421414794810b05423c241cc805d00ae131a1ccc7b5052e0e6476245318a323884234c2a51e69077619981dd0a3237d20eec0271bbe0a342d1981d129637e42988e08804f077419984b30a0a37f428d8e0d0daa14646fa8de7051a16f42e184691e62009a234c4b30b7a16fc3c985b1040e37c43cc88f71c11077619981dd132e017402b80530a320a34259851d0f8a19cc26182530c1e54d4315885510b6217447083e50a36141479c8f29065a042c27d885108d2201a261c28d0b7a16fc73f860d0a3614144a18e9b1d1622e445a8547021620bc48f8701098604ea350c28d1cfe183421b93771d16143cae58e9b0d4239c20eec1dd0a3237e47928e870c5601744cbc455156518ae21b899686673a3c2de85c309ce12cc2588332846f38042e085c3085e08dc02e8435086e3d1479684ab084a17a475c4237885e08dc3154995aa8637d2270c61b26ed12de01a8d1e868b12dc97042378b7a170c25584e0846308dc11a822b046237bc4ca8127035626642178ef90a360d124ccc22b046a39dc11b82311df214647748997851a550a4cac237046a08ac1188e4b0a3a3be24bbc0351cb91a8630b8976868b3c1414687d50b7a17043ef83450a0a14742b98ef51c96146439c876d0daa3ba42f896b708663bb2315c42f0c561a847a249918b7a16fc719498d81ae16a41e5498b8a3239fa4bdc03512f652f2199c3331c5d25ee982886886670a947bc428d86660f4c14643e7808a4b6c2d595bc86670ccc4bd851b0a523c4c74783030ce50cce1998e9b1e360c0c7bd851d1cd10cce19983e692f709f41464869806a55ca1f3ce7b06124dec7264333860a0c1c7b98e3c851b25ec4c68f05051a3b941828e76851b25ec1998ed5131a3c1473b83091c96045c1f382e1046a1f7c434834705b617ec146982d1e010a364bd8e77051a0a64760486984e60f9a37dc86907f10a364bd898d1e0a39dc1848e4b06663b5417082350fbe0e2ca338947068e17ec14643e792f639dc37d897b131a3c1402e860b00a616fc2e083331daa56fc77a86d507ce16f412983091c963a4c4ca82051c3a3ba42d8898b0912129c78095e513223bc237dc97b131a3c1402e860b00a616fc2e083331daa56fc77a86d507ce170c3c987b51e0239dc12983091c963a4c70e851d0b52376c98086fb1de254f449849958a4e392a4c9c02305252646a9e88b0931b146c4bd8345846e08d411582311df10cce4c68127057e0ccc28d8344931b25ec4c68e4b04fa19ca4c6c98d1ee5263e0089456931b14a4179940c931716f42df8f7e930f383479c84331ea1260e02380971e2d25ee4bd8983130e0bf4730498792f63a3c4c1c51b13063a6c1808e3c93070bf417f8e6892f714742948f7b05fe3a3a4bbc2f526d525ce21b954292cf042c1849508915f05e429747c58f8a010401b8de28f8b39440198df48f1f0ca4aaf471f8082304c45746d7865259fa354c88510a9169630d82fd0b49121611b8235045608c424246a19c0210cc7964159808e05620d2c26304ee0692315c5c10b865cc2301c60d1aa5180633186048be317042e184492e6117be30c82f32d95151e36a86d70a8e3a2a2d2d5e50b474fccac64547ab9639c2297c4550ae5121677c8e01030a3982233d58d0c364fccaf243eb81ca1acc9ef43a5807e347a1cdc61726e657921ccc67f2ec50e162b4837b0ee50dc6b09940686db08d4115875d0ebe06ba1adc16129b10d1676f82f11d1d0cce1998e691c7a0bcc72343338c563b8c1788e9a865f17ec2f686a480af016402d8056865b1b5436b8f292b963b62195c7eb27f90aa61ad83eb2bbe0d143e786a8841f599c184966283ab40dc1849050829342d414b91ec828303bc078814080bf017ca86402b8602061410740278c36565a012c1d50f1e40641ce86890f5a1e2a00fc01f043200ac01289af078e260a012c02b003e009c1e8821904be009412d825d002e038c0a48a71077a0f241d28a5113d603440de823f01860aa48308e1907a6088c831815b06560d04526414984320f1c0158219029208fc1964149805608640a483b9154905260158219029206f4196c3c514250526013828701c608641d182a902921f14a308afe8293009c1e8825f04b6088c0ad814906da2a320a4c25b04ba05240af832b065e278c1b891928553009c1438219074621fc45481e785761f0ca03414984320e8c01383d104be096c12e8385232222a4111815f065a278c1b891b681d71ddc1d0402b83ce03ac26c84dd00561e4c00f8219004e0ccc35a8149138a091ca5c89fb078a295a075c0eb055200aa1bec69d1c810aa63c982a90667007c53585f10bfe1a8410c91db07722652154c01f0432009c4e289ab05520f1430042a987760862015c2190746009c4c989a50d6a4c544ce802b1321)) (q (ReplayFast.packedGroup 6 0x2876611812f191d286e08d87e294334b6c05683bb0515285e31195450d45279600d89e487270e4c9c14a15848a586a509d0ad0e8242c2508c0c318a116f63fc85bc941f1fe43224a0d804e10aa505c28108d1282611493690be611a217ad15d22820bd485e4a05940a3e6421b90a2940f014401649eda2b627b487c4a05a132427421a8f969407345c603834d1a7d2806391834f1fc90b1e9389225240649b416391aa8f8b5eec3e29179231127feb398f9c80bf1d0402f49fd8aca1dc24e3c9c7204127ee99a8f9c93f3444488d49f7a06240dc2459032885314c421447338e661cc430249f58c66416a149c29313e717ec16f46858d0a06924f8c5250ee106260c4950093df247c7a649ed85e247d24f5d15322b210c48aa49e9a30a45bc218917693cf3f248c2843722dd2796011817693c70e6495249e1872206024efc7570ece06920c9c9c51ff901c6038819293bb02c407949dba43649543a0925893b3092410449d7915a1db24eac0c9018e2ca24dcc00d137248f24e9cf9f210d0b1e3a0860b058d274605681310515273e05580d0939b4b5485349c7830a44724e2c1852205270e3f987b693831f5c3e7876c83eb07fc0fa8180937f0bf4a8449bd809a12bcade49b9a49610dc7fb49af8612550a4d5d221061243d24d4c625095a545a4d2c625095a1a924d1cb29076e2e124d0d165086e3f024cec309212d246e02c86331235266e9a08862933306640d38180932f0c048b4499588e203524c8c8c30301262e08b802c8f3f06fc3bc879e930f261c8288609209d261e3078615216525f63f29316926f2d7cb238bc691ef02ec01648af85fa0c048c4488985920d1c31c866c8257186409548578e56589a420c915013d07560ea90b48ffb0c2492c47e387320b6a0e9c1d30fc6429414b91e28fc70a6415290688fbf0a8c3eac2a1215d11e623c80ba8f8b5eec18482f1241d150617882fd23e1074e823917b053e44d20e8c1d303a200b20cdc76f0e4e0b6a0c9c541287905b67fe84332491051e0258193033611c40a380d303da0a32092c16d02491e3e11493e88ebf05a40c047558d6a5a6239fc0ef09d11bbebfc897d217d0aa616583b90551051e00f84710096051c06946eb834a009c72c4559849e05ac2ac46a1877260f2339c61b2bc91956174878e8c5701bc03581808247048c37795988be3016c21a8185006602122f1c61726f9170e0f681808b8334f41a88c008b7f02d40c045bd8e5a57e22d1c77b075e5d822bcc24b039e0eec1044547aae235dc34e8d9086bb0d7444444d5877a341a036c4d51f91009e013806c8a63009c49b40e9804e03a227dc0272e3d138601397be898f009caf144c3804e4b5a25fc0272ca512960139574890f009c4e94485804e5bfa238c0272cb511be013971888d3009c8eb443f804e5c821d2c02725e10e6e0138e9e8733009c375436d804e528208ec02702390cce0138856865b009ca0b428d804e4cba140c02726a108e60138754846f009c4204235804e4b8a118c02725e508ae01392d88227009c08941a5804e1f8a0c0c027047104ee3da81dc813f22b43b7405d804e07b4a074057804e01b42144027804e10bc55940538dd256a2013c05d00a6115c013405380a6017401395950b7a17042b981a30a3614140bc8057051a04ec04f95431c7904ee02b828d1c5638542708e10813f015c146813b013e3a6a09dc057007a0a3430d82a126ee4de41528f0f03b226447b6405d80ae0a34aa18e8e80a706041bc81810faa1f7ca7b818102f21ce402b8027051a1f543ef850f034a01743b980530c1a068c339804126ee565409d8e2b1eaa1234a2241a58a520db20c0c0270faa1f7c0c0851b2b2a38bca7d85c30b82009cada8f450e720a340d2875f1d6a3a3c02e8e930c6a0e920c0c7390faa1f7c0c0876f0a3a141402b828d2a863a2c71e96b91d35060601387d50fbe06041a5873900ae1da428e805d0ce6014c306804107f222cc95d865506de009c03b828d0b7a17046878d111f0e2f7a0eec4b10d550606140876a80af015c01385bd0b8612ac22884e280af39fc79680571c42009c22b85bd0b86138c2588468827716f42e1849b09c5029631a885280af009c2598486804f015c700802700ae029414685191329009e09d80571c02146428e80571bea0294706842f004e0d2c14682350b7a170411585c3035615cc28287391bfa1b547b0839a80af0294013834b051a08d43ea85bd0b8208ac3ef80350276060402b842f0a3a146428281ab0ae61ce43b685f1130e1864a7c832d0daa10cc7a04057830204ec01380a5051a147428c95431ca23ce40c28027014a0a34aa1861929be25dc004805700b6542402e8471087e149c72a41818276009c052803506960a347bd82370c32550c1308f2d10b6149c41684851cc225c4a6f413b8302149409d41818a3608da09dc0a5051a550c2bc40a59d1e379c01380a50276061428c8739051a39fc350805d0be21d747418e9b0866151cb5b40a5814a04ee28e8e3c814b379c013834b051a08d42de85c10456049c0c281ab0a3615cc74d85190a0a10bc73f809fa6b63a2a013c33303ba262c0ee8de7066608c414680270e721da43b0805d1d3610dc2a396cc804f07746f38333004e385404f805d0be23a0c219851d1c7a0a342de85c10a36141474d8e8b0c2e) (q (ReplayFast.packedGroup 6 0x38ce51987eb0fe2374a70ece1d034925d607789749c5f1384b6d81a49c57046c2524e218426185c9b64e1d85021b022f7c91f0bdd23de273842109a2132447b4e19a2be47e417992468ddb1bb4a4f44fb85ae13ec16c811b09a64d0220fc45b083e139a70bc3d12eb9385635995129c2340bc24691009c1b12c42754e09a5a659fa177ce0905d70bac177964a85d7483c17591889c1349648fd82f322c5381624684912505264e343839713261292700c51b036137f634495fc9bf32e2c0618c76831b091c0c64df59bea0c0417490e49beb442417391fe8e031a743804df190661eda2dfc0b10b7d37be0cb8deb88e251226f3c117090d27564ea933a9bc71cacae9402b8e82182c0154dd79fe2378c91240f3803a03cc08d4b9f8e522e7a2bbc6d50aed29fe04080e3270e587253ac081048e4e1ca80417394fe29d203ac17300e9290e5218dd6945b02a45164de3886648aa36ec7230db901d60788074923324640d64a6394c636a26efc2ef060e438a6edc23f16312a361238241160d2a1634e877b151929de8e2922694bb146c3db471594ba29dc54243c187820c92384c7090e2a18126ebc31d2aaa0c920b6c16d248137563d781dc9aef168406b4d538f5e1aaa69ec13b263934d61019392856f0d6415b82609a1f5aac8434d0b8b3e1aaa65ac11b05b52b7e25a95bc95bb2b7c56e407180e2135a61cc3d70726069260bc2292721304e31d8a0c980344dc825829f23052fae07193868e671ccc1a34bdf8d12429a5e4c2a521352e7e395842a95e30a64ab491d894e72bc453982a305324742582c29923b12bc6578918696073f2421a91769603271c151806c8d6f127c06a45458a861adc2a24ad58e660d0a2fbd0530bee44fa53bc29d054644ba538c2072725293e5278a7721112976538915a94b7296c56a8a5d22b5080610080d695ff300c34c8c0695fb0f5c1ea83932a52591495181a5067e278257dc4b501ad2be608d82de95ef1a646c64a5b95aa296cbb94703876e1fa434c80c90322210c422892712b2500436443ed8ef60fb237ec7030bb21bf257ad4b5245a375a513c157144d2bce20e84e695e344e414e916295db1a6c9d385cc95d3136406b4ae387662b8c6ec4ae78d321b2a572c9c700da0bf414c90dc95c71f0c2774ae187661a6427793130d952b7ebdc916305f646224d5c9ab22a12b768ab921b060a48da56dc11b05b92b6606b8ad78ff2320256ad07d22a20a9490f4ad395760b722a5c1090216482a044c54b01120bc418491c0959f0a848594a57a15a295c9444aabad4e496a3efc5fb15551f563ea8acf0fbd177630786330bb92b4634d8ac6959f0a9cc1246198c324a3253cd13114f12b3635a86b318711bbe377830505d6481a377d17505de4512323c6470ddd2b2e92696dc95930a8484d4ac781920ab2553c22d154d287e3ee8a1e8bd317a49ba4ac585ba4d042434ac38fee5e024fcd04905fa27da044c089227d27de4fb89f9091e12448854ac18c4613843d286a2957f599408dc11f0236060255ed34108dd1a163408684922b245449f4abb822e5a3255cc5e92ab12ac60218ab0956f1324a9c8f6e956b1fb4bca4293872a0a4a559cd1f24d9140601e8500956300ec01f90308ed71f5c3e7876a955f1ad4b4a4aab8bda1a8a554d66f00724132553c2270411237610c88dc8f7b1fb43de4aa5876e5e22519c7ed1465129e253973e935311444d4464d847e1932551c24925fd2a861f29814953f08f4bfa4a9d84aa567254dc7ed29752a661e7955a820b0f3c08240f9877603e254bc7e72c052a56181830521f5230e46194808927124cb4585ce8b0f14442c348a7ac66229a51fcbe7184a2fdc51f8c269527385c881916305e247ea548ccf7196233d4652962d19792a3e5478f9b09163e82547c491091a406a546c7eb271a587235dc7eb29c10ebe1d786ba87830c841e082de816f02dc24041258a0a14740924a8b8a622832544c2971fc12a1e02190408a030104813416f82de140253eca7d054629f414c91d294eb3f3453a8fe6950b470c8a88299243d1d1e3a3912a823b044c08e852c9507010c7b44a8185320a948374a7f94fe3eec14e8fc094ff0a641518fe094fb5bb489d4a7b862a12e253cd6a32eea0a6c150913c8fbf41343ef909094ef418c14e907c805700cc0154a75852a4002539d6bd23d129c68e48295243d29be3f2802d022606ba535c6872705299e02d80592341298e34381a48fab495c3ea918694bf3e4c7df82a51fe52976150908894b70a8c152907c94b30a949134a5194a2423a52bc2a523092956827829f2275294e14589e5097d2946247923e949f293c153829b2391293e90f829f2385291eb6f8a47053e5b8a523d0410532418a1c8c16b0e6d015e1c98531148e0e4402b4a4d9af21be46bd4a4b8c721cda523d383051617ccb244a438dda0c720bbc72b02ed28feb168bee9443090c5984937926e28841a98cb4944328845ec4a3b80460a2a51cc4750d1514062808544946f18745114a358c3a1a923a5c7ed0e9528ce3f787e71b9d28c630b861b2bde463a517c61f08de1c62516c0af09ad28ae0c2813c94531f743e9876e8f131e243c68006944f05140164a1f8fae287a4f0c9e1097d28964cc92e69447138435146458c8a1db4396826c94430d3c5e443938d0e0e4a50fc68b0e65) (ReplayFast.packedGroup 6 0x87a778c59f03b92a2602795cc91ef5b5447b82a11511078e11f80c503c53bb634c97fc87ff0ffc028453f8a7e15ca774d3e52dce5042772c51d279d3b8e28e87d4933b40bc4ce90429dc30b8423346758f8e19d206dc63f01b53b7e55384bf154e0db274bc3391d2e060276cc5d10ff9150e28685428f935dc46d786991b550476296811d0b2a07d43e485029dab18c431a91b09d97417c31990b29d8b345c68986971a193b063e087449c334da4bd684be88fb11f426b45318a6210aa547ca8f1c313af69ae874a9d6b1ad475a4eb99c560c8275ac241183128c6afb8324836b28c40da4ea3854e3f0274fd6f926aa11a274dc65123ba10dc52a4e97816a0e54ab38ada9c0b046c7024a5d8fa21f5c52e416b8aa605ac0d74e05996a4d043f145858ca2477421981d2816f161405b49c39c0a123c934415d82ba270a528ca5124a12b063eb87cf158128163dd8a05054226e2747ca550ca210d40e94e8b9f620a0a4f9c38b13e6582a0eac29705320752304c60f0c1618248c74a81854e413a52ad6c515022952741c6252b5d2a0654096c48c330984b5986189ccf0604149c11b0525376e11e8dda9cb329ac53c4e33853241ca717c299239938668069007091e3e5a4cac0d703fe2652708c1dd0f5e384255dcabb0fc51bbe3778e189c230ddc1e980ba9bc7030c64c4d2b8f6a02ea34fc69f09cd340e140826c8f371f9c3cd48d7892e1e8446b895690831fb43f48c988cbf22b42b296210cbe2102651c6630e11326e70890fc87d71fa41f54a1586a62852579d4950125244ea928912852702d41494ab7888e2ada569c5c51c6528263fb8de293170ef4ad24787845e282212fc25f13150cc61e683308b0f1e1c2c34acb847e4f32326c3d10c990176112805c85bb595c16e4ac9923e1bf255ac09328324a4a54dcedb18c123deb698fc08e6b030c627457788ae5aba249c0131eb9107eb2b81a482a7054c0a1802c82af0c3cb1b41458cfe4da205dc4b100431aac2cf8021017605140ab86ab06d64d34114822509ce12f424980d70a4e0b843c9832f085e1cd428e88f7083e111c13885110aed2a369f68d148aef035c56585772a862b222bbc577230923de00f88631d15107e35587f5065e23dc20f82a928111cd624980d701761a2428e82b48aef45dc8c49181225201842bb462f8192031c59844938176055401042dd9326069205dc02106d60c94010c6ab0b9e124c05d812725860cbc355868d0b3e149c16e835f0c5e1a3435592c30176049c249859f05ba0d7c1a5854f156a117401042dd96be4d3411d8ab50fde396416e97fd185e2ce406481ca89271aac24985cf86ea172a249c6ab0b3e02ec9618493065e1aac2e794192526149c317c7f504fa09ec20f45cf86be4d349498225128e3c5c9a280132921124e28e80bb8176159c04b83750361072e4a982152ffd02ee355859f258602ec31295af0a32035c15a40bb8d1a1aac9618af30176072c3fa868d156a11741a5832f0d5609f413d80210a9e107e3d3841e88bb0914546402196be2ad43f78e590b9e399c7478c9b00420b7448293392fb25ff447695ab27b6328a0e5cb5f269a4c7411d8ab50fde396474785cf05ba326c1a88a9b03964ce43248077024b098c14140bb95e61aac961835f269a4c7411d8229024a189405d412596be1a3455a87ef0d561fd4352867d09c21cd42e78905120e23b4493812481772bcc5af868d25860d7c98e8ab50fde1aac3fa934d045208ec30e80bb28121a243c285cf120a241c4768927024a153c39a948f04e238ba092cb5f0fde3a0c695845d1d1d02ee3038af306be4c74355934d0452089c112823b0d1a4b0c06b832f085e4d1405d80230926049415a449396be1a3455a87ef065e1aac569854f1cb23a3c2e78593120a241cbbd88ed124e34ac22ed5eb08120b74bec96932ffa1ab426b8ca085bb2d741328ca681774d145af8ab50fde0c9c3c9801f05ba4c1c1a0826904e2396474785cf1f120144483802d124e02ec695845d0c5e124caa183f9116222d4441891f2abe5b248a74af38d560cbc323809306be0b6c16c8023023e52449a24a95818e2c8a4d5d07f2a8641021b2c3652df11cde2f98736883f38bc22d841f15e61cda049c093132f340c4d58997217d26ae17d82f92199024e4d58a9522ba0c1c85e408d812602340164e93812e4ffa747cbe92ffa2f1a745c4e71d0f111426b4171811e09a40b884f09d07327ca7a8d1c9a070bf417b82ff2211326e64d97fd1a0523de00f88f708b537d66fa965e9cff09cca474e7b82360b5a3fec7fd24ce539c8634e418d661ad45e847fda2061ff48b141fb803e10ec72084e683df07ec0f7828c988b174470640219cf62d7c55a8c452946086c01048398e46057c41c4c459772313cafa8c449cf72d6cafa8b4e9227007cac089129cef3fb49018433241133fe3918cfe9ce320bc09b4e6f84865052734c72126a5399e5af8ab50fde173c4828a9b12820cdc6814d2b994653d469544858f4a1eac2424e658f865a4a72ecbad1cba2d6a730c24b11b9087e122821e9cb3396455a4e5d975e2da4b168b749cb33474bfe8c9e9cab1fb43664ab596be32946278d2f1a362ad45ad4e518ada116a726c03700823e92725d78d09cd082611782290411391e268845a9c5f38bc22d4e4192ea135a71ecacd2d25)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x146488149c59f56433c85f89c5085e10cc87f91030c7655ec3ae8769142f024c23349c5a17e186c7d580590d1a3a9cab485c711620b8442f827d21ea024c4e2834d0eba59fc50b90ff08921212027c04f1e2d3f6e13783d507260f5c14089dd08d22bf41c5930713c21d7c19f8c390c82136426d8572854f3f6c1539169054a497a153c2a1054e463a7edd053216a0a8c84b42e385ee0b8c17c90ba9faf022c0d54fd190ba04aa3dcc7b90f39218e431893e9f9b1544bac4fc7af66455a7e2c74101b13ede30a89769f6b022c048802c9f671834a224fa9821204ca7d2c39b0ee53b7e3a0959e853b0a74151829521bd0a76865829d217138be71796c0910f115479540d3815e132406984e30b1e12020ffcf110a023c3208ec1ff015e160444380b30bf6141408e47999ffa408c3cc90209d831fc4bff44118c1a10421f1c67d093a1a92052c3e3014908261048ede9c5f3b041518e2e9d8344cc14e915e8ecb1c340ae4335866a21ea107d645187107566ec86990fd24e52044c08903aa17dc3b2829f041d3a8e7c58ea31f99376ea089791055929ae0db934480e31a2425f8a6b2c8a01c40d242bd8d6a0af26b0c5a91ac1270e2b2984a8f731ee4760448f8d122952065c0cb0916123c6ed89c321393e3e18a87969bb7032c2458f8f1bb64e4c10382a324853e7e34e96c89f1f12246ed8519054655fc92a4ddb8196122c8b885192309270e28c90ac8197032c854868d1bb6270a065d39324fe032c28d9284860f115cac140cb9bb649a4103924f03b234d488c80410c260c1c3cc80cb0a0a49f2704d4712a4e05540084ddb8a3249fa380c3090c221b5497488e112621c024eec22f1f1d264e306956a8b871f3c4c9450189363e7a0fdc04903f501c63ee807088f70fc428040ef81de11ea1c0c2411bb507e603589dc81a3012c06881f90b850cc61c083309bfb29ac6fe4a85875a2a124c9c7d9132506b670481ac91cf0854b4048478ac6211a262c3cf0fce1c8c3e6445f81ca06fc22f81e3107a236447984c50f86239a4fec5bf051d246e1bd87708cd31154abd46018cd2180247ec7ed0fd2364a388cf412b5d075e1e281d681ff03fc96e89888ccb1c4433289fc805f00bc0688f8881b3447c48d911301b2448c47e8489092240e406c91232afe433415191089f3f110c26494ee91fb23f48664f8380b200dc3098ea1086e18cc4588f6926e2171c7c1885f0d8a090cb0695a291fb3e947db891b2226036489186131f5210bc22a84431d4e448488b88b30c623e7c02d92bb2ad223f487d83530b8d3ea67d490391f5b12ccaa04fa981b23eb27d2cfa5117640e27d2c0d91f52448a419c8330455036606c834b1f4a40e47d7cafb2fba530a741c5a713a903667418fb721f609f406c91209d073a0c77c90391f4b3e9486640d9a1f609bc06c90cc9f5b0a948914fa9854a43327d3c0af003e011448995830fca07d27cfc26f01b13a0e22b911e9237146488f40d98c9201dc06c9039054215ac88440d99236434c324807701b2448c25a8f9e81b30a6415190e1137a444ca3f80d89237434c324807709123e9c48d90391f3e448c1518a712211246e244860f006a031c15282971236448c87084371d06444a7d3c4890d36448c7cf90391f4b0a8409d91089f3f1aac57d85a709d638441414f9b85ca01727ccc4c921ed1b761a886dc9f274c7427546b7815e1ada51bcbd5184e3b6c5fb4899a7ea062a3bec77d058a511a242c62309091d8e30e96ef0ec619b2046c249003e2764090808d26590cce00f83331131066e94f819a8ec71d8c3a98a369f2329540e9843123b93e3e11689e09f1b3e3415282a320b13e368d282a120bd12a617084a901253e1e0498b5e9d731fe449f85bd1d713dfe38689fc942f265c50b910693cb27942df43638ff20d8cc184f7b8ef61facb8d93d09ef308a411981ae9c8b002403c950495934bbc1808ac9116937be2a995b494571244b2843c380e63ec2148c2fd1455021e37f81850522021a0fdc06908820262026c4ad15f6530c0268e4509465614b6885a703f5017602e907b078629c48ff43c3a29e0a8c14a92130786470202ed14f054a484c150805c87875c4457d83c329852b7e0228ade833f067c6f74f7388865e7a04ec8ef0446027429b413f827e0c3a02ec13b23fd00464c78063002201740fc828c8a0f01140f9850701520e94973480d8c662314963880d10ba245c1338261069e01ea7b6c49f2a41377e6ef966121f5392e72584ea9be308643f986610cce37c2382c705000d3d863e898088a7b14f45454803ab5a136c4014f5daaae55ea7aac3772fb901c611980709e833d047a8ce111de93d067788f411c193a2ea8e8e8a9e9b08fc061939c83af0ee40eb4ce38d661ad46714f459ba251546484f4183ba187431187711a553cf625994ee82ef10fc0bb4f3588be4ee2195c7eb1e6a0caa79cc90704364eda79ac21b27e13cc60b0947c9e5b038c35a865c9e531fa434b94b487d3039495083e910353c96c008821120e5e92790d15314b3296483f441fa8f6107a2ffc5ff305a086278dd029206e0a64813450195621402789d4fd1d15036606c90fa86e30f3407183709e1f4ac407d4f098c761114bce4f059706030c6364ed59daa46bc93b4f01895a1aaa77ccafb096a530c2d384ea9deb3bc4706421f8fde) (ReplayFast.packedGroup 6 0x7fe7ef8f568143077c7ef88cb00760284115803904723c8c49d8f3b027607fc201c2a11d0908e601d88cb1fbe077c050860b045626a409d8f07054239f2115cc451c5902860508e310c3a12c451a955726fe19ec1158e2c814302847ad84b10c3a28d4aab937f0cf608ac7ab40a18782028479784b10c3a16ec2db86ab146a4dfc3c9866f0cf65dbc23987390472233c773891f06021bf21e0c6171351077e01d88cb03be3f7c20181270c4a16e4b6884ad2aca573400a882f1d2228d4355976f065e19ec11c87f309865edc3ed81b100da39d41e0830117c520be184812b10b2247c42a92c9095a18944d286ab2b5e1e4c37e87392ede3d6c0538ecc8807100c5448e0e880712b431287ff1c7656bc14b8e4283bf2a240ef85191cbd077e4658fdf095a573431295650a3214347168625007616dc2018f6325d2077c474974b1d09077e2db92e911d22394417885d119a077cb9c80a71cf256c47364403880637ea4d4c48d30425ca23bac61704261dd495e493b88625cea415c82b0825155e2ab87f70fb5232e05e868d0af72beca6182118f9616dc10882210f7e16d42d3859b1b8a4bac5d140878862104a01dc93b1f0a00ec0438ef91c6d12ee271847f0ba610a2043ce99010e0a5c768893b1f0a00ec6228710810f3a6449d8f85091212b479b849d1ebe12d471b9729259260da026d2c7116253fa01dc93b1f0a00ec7af804d1fba382a026c03b1ebe3eac74c893b1f0a01347a797551f323b4414b8e36809b01347c08e99006a183c217893b1f0a104c46292c7102e217448b956d2a6a567c39c835301760f4c781404d80763d7c7d5893b10223e1201dcfab12763e140268f3700763e0422c84450c3a382c7a78f6f117e2334ad780a71da100ee01d8e37085e24ec7c280871c16111c56f8f4f1da2104c46580a6810f00ec71b8e9912763e140438ed1052a12ec78c40879d32013479b861b007638dc7d5842f12763e1406b95bd1c2207640258f0301b20bf47858e45010d013601d8e37127601347c2403b9d3210bc49d8f850b7200ec7c68f37135210ec2278e0b1e9e3e04209857b117e233406397289f573a64217893b1f0a12d4256849d1c6e3cdc7af8f8d8c361c3a7c1c7cb0b6e084411087bf0b6a36745d1830b1b892ade24f8ab6927724ec74c4e678c26564a49dce6712753dbe2dd85b900b610cc20a4ea1891611aa733c2a314e23c6249dc2a51c6d1ade02286b6866b0cd449d46878d0e130a6f7c45909d50e469c1820f097e17cc2fd816907213696b208d1d0d3a34da134c36d15b501be03782691ccd2766a679174839b012c10192da811b27640e6808c8a830b942a090ec8f4b007c048808b0f4932be00f84d100d21e923cfc23f0f3d041e1bc8097020d2f8612180c3037a0eac07d818503c12b1611f830a954706fc5654a838fd24f4a353cf8d2075186678d829f054a42e217ac6a70c310bce88e9035054a431a0f2c2f503ca0364178805c83cb0bcc0f24a2b8762285e097807a938b31b46ae8d8f17064fe4668499985ca0bf487790e7086243a24c8c2ff01b103ce562802301e5242e0618c6a91872cfc0618c349123136c26f94cc910b090c9f143858ff25c2c396827307090da61b4872d0fee15bc1279851287119d660c86530ce91b461af86d116ca3514442859f1a852216a0f8cae8da316b41b583750da22f845898c0d177a0ec42cf93bb18151b461bb836b0da216b42cf8b5f18f60ec45c78dab2776369a368c89106d61b4468e859f1b4a1fbc34994d48da32244368888491230914121823d1716169c595488586d62d542cf8d1b283e327a368c59f0fda102c1e98cd70b5a2e2c07186b501ae31dc6fc83b128a63454821881b05321b42423c5a109cd1eae2178a2a8f4b09244c8479d8ace3a4a31ac1b1012229ba2e3c24f108d10669c5879c81a7188c12d86e92d1218143d287ab050101ee8818fe100f63eac13890cf00f63eac4e29107217e171c06990ff11864414152902f008a0b0c24495bd11090b0e31a80610086095430983e11d4e2a0c7d9956911621a4414c92c710be214c485841924f259fca08834f0586058c4488e9c81a701ec7d584470b8e42fc02189c5220e184c152902f008a09ec87a899907ee122424580d32201266603d8fab088e01a44e29107054a40bc23288b910ba563414c82e5220643646f790e5034e5cbc268811a918701ec13f8faa8b8f01ec7d585c704fe44122e3d0bf138a441c2e38885853243622e3c43121fe440c03d8fab00d210bc4e291070432171c26882a5205e01140568465118626622e3c07b1f5601a44e2910704323dbcada85f3054a40bc9b480ad08ca2a8ca40407ba17e440c2e39105110a10dcab489c5220e01ec867826f0a36024a03dcea111664aec458843704a6184c1f08a830c663e0c03d86912e6d22164e291070532436424586892201171e8818fe3138a441c30983f104fa115487a8a170c3e1d74139866d219e18ec02c90ff08663a9cab485c711620d344424fe38912174422a84ea9fc3146487e4993abb2264a7efc3e3188a3d027eec4571e820f8a50bd0fd142e42fa64dd4c315f609ecbee49c5a17e3f744e2910521fa37548818c451c22110c05d809321fe1ce478f49c59fba18741f1827f04e6271477c94c3096a19ac3d78020938b43f464d89c49fbb)) (q (ReplayFast.packedGroup 6 0x21c1e0803b04ea0fd413c85231c7d0fd61388eb684eb3dbc1838de084b7238c45e83c11ede23a442e80a1023a096c7018de908aa07fc13b8e071bda184c2258de484b7010405088e3117a0f04474885d04b63adc13a8e911df6186c225425b88ae0f0400c827903fe3aec1f183fb1d56122420141ff80761d7400c8669096a121455c411d9bfe3acc13c8f70803300ec0ff811d0442096c21185d107ea12ec20a8e5f2e4a028447192bf1ee222f445a8f6f0782252c6ff8eb31eee116400c44158076096c287841487eb00ec12d850f0ba23d8c01d825b0846132424d847f0ba6175405b80270852354c21785d1044204740ff8e5f1eee12441fa44bb84b617447a1442384b617440ff811d007a00ec7ab83e31baa3dda12dc5b70b6a108c12d8c8903fe030c5d144238b22096c0ff85b5084637e224ec51b0075108e21180c903fd108e12d85b5166207fc2da825b018e31da12dc5ab0076096c3d78623023a07fc2db85b50b2a3674246851b2a323d5a12dc595023a07fc01d85b70b6a3674248851b1eed006631e825b2af6127433e87050031104e24d84c900d212ea08ec11d0076146c79541f583ea2304b958f62860f148c01d4239882607d470142218a5200ea087c6df021e55f20ffc03b0a3638b208ec52500750286218882b0bbd017e23f85d3034900ee05081ff00be00ec2868e28807702840ff811d1c1e00ec2db92e911d221740958e1283ff017c28c805f0a1a017c95b81ff1ee2047401d8e5f1ec65ccc474885d2e723a320ffcf63023a017c257803b1bfe1144ab295830c0e05e472f89671d1907d62dd85b92e450476293805f80be047479541df815e02b40ff411d80be1474727803b1cfa16dc2828f2725d23f44474405f823a147408e822103be08e418381f50a02017c6f084331ca5017e266805f007616dc28284230866381c6fd972d0e023792211c50100be00ec2db8f4b08465cb43808e8083eb077c110811d060e133401d85b703ea13f472b85051ea65cb43808e8489fb13341f141f5860e08e42178f3d00be381c21984371e963df4268863b2a9a07d49c94307847210bc02295830332265211cc5d10b7216d411c8457060e154c6bf42398ba2017c01d85b90b6a13349cc84fd0846110c2808d751afe08e429d848b1ed513f601d84cd273213f42828e5a89fb178c4588505258e3dbc6fd44238a0a3cfa08ec22103be00ec08e8dff006e13f472f84230bfa4e642f18f631162160496393011ede13247a145fd885e10cc21b8f43095a3dc227ecdff006e017c7bb83e3094e3d5a266c03700823782256c4c91e1202dc27185d5004d047611081df023a10bcac181470806108e02f8f771cbe3d5c02083e28807244c7d385a1099a138a08ec05f1eee088400f804503be00ecae38e5f00824e641f18f631eae047448942218142387c1108e0f1c5a028402f8e35008200ec2db85051c525cb43808e1287c73a8497e95dc8443028428e8e2c83bf028402f803b091212cc24d8e351c3e389c75088cf25924afc45892ef1c1e5cccb9a40a180761efc2dc85b5014218440ef803d09225cb498f89a911624b1c1108f5309363d8c2e885011b363cfca558fcd080624ec1e08d431b4e25346054221807602840ef83e30c2212444d497470f9616dc11085b5093616046ce85a118ea367ca2a8b8887c712442db85b507c6126c2c08da30b3e36721f1c61113525d1a0efc3e3014214640ef44158ba23d8a201c5532fad0f8e73e82a501410f062dd85b90845028602f8f770142146479940a180be3ddc01e803b0c2e028402f85051ed65ccc95f88b5263e084e24495408143017c0508213089a3ccc1528e7c8427017c7bb81df854a3a32050c42f00be00f40ef821301423ddc7a1882b1ccd02860ef80a1085e00ec01e805f078224ec7a543c18c2e1c3c01e84911cce22c496384131e7616dc2da85810ba2126c6ce421383be028401e842f00be00ec10988b1258e0f8c1e084911efa3d2c22c8f6f1c0d0f8e2dd85b70b6a137c26c85911b610f062dc85b5078213747c184fd1b350f062dd85b70b725d346ca41df814210bc221803b0c2e1c3c02f85bb0b6e3ddc7ab84910992160424d8d96814310bc01d803d2732017c7b58e6711624b1c0508f3f08863d8a050c42f08263dbc7b384591bf5017e01d88cb014210bc1e081df0c2e12c402f83e3007a1c3c9cc8f530cfa20443528f671e823a242218f3f08264b1c2fe43e3885e16ec2dc8e2927325ccc000803711c6377445e8447082a388a02fc03b119602841e081df07c6185c2dc8e111c3638b422a844308ae38c4711805f1bb90f8e05084b107c619f43528f412a9613742c08f8287c700ec1e081df0c2e0284217870f09621aac3da84031e190f06050844d0c4a02841e083e31ead0f06227843b085e3d0c31284ad2aca16ec2dc83c10826105402d8e02878312b445f88cd014e1c4476441ff9d86029c79141df9e56028401d85b908aa110c22b8f2f1e3a37cc305805f1c223b9a050c1df03fe0f04050851d1c9d07fe0ff803b0c2e26a41e080a11196147470743c19e8212c40ff80a103be232c01d861d0a220f04793973311ca233405395af1d850f0601d88cb03fe0f04716461d9c9e0f0470742398b7216d49cc97451afd07fe7ef80a11cae14740ff422b8c3a1aacaab937f1065) (q (ReplayFast.packedGroup 6 0x34c4483892718f2194c4648c36862334c448389270ca62b9a12ec34d06b50516112984e81a7051433f93832922008c05a825d1e821a8c1de80d284bb524405a80230cfe4e0c0a2825d03ba034e3fa80d3269d0976a4880b5003619fc9c18145077a13041eb86ab2ec609743228fda84bb0a0c2bb8a2481a719fc12e8311263a0f7411384b50e2e188c386966501a61cca25ac67f096a12c47068a351efd0c461ec8377062212d62cf8d2b1c19127612681690b651216343800688df1f4c3ee84e1146911b62b08525145111ae78797a4887716b49c944259f423e2c1518f9481a3018c26b4009a5ce0024a38806301a1108e255852c828f051c70441fd806a5ad20f9d2e7008a11940f981fd0519106e17e8990882b0cfc0c0406f80d601ba1fdc24f0ebd0fd61238beb2f490f8e22782828783591451d848686e302b4a40431186223a5c55f4345899e1092198cc9d1a222d4ca0f8d128007000c262409d80060272183c00306e109e60018e1684ef000c19842758006508211cc0030c99088e0018a9e8443000ca2541ff80062a620fac0032599077e0018848820b000c0824123800653ca087c003290502ae0018910814f000c41340a18006212a043c0031099014e00182228077000c405401980061f32008c003125d002e001890e80130194a3840058c3e11bc30240038076000c30f80050c760024183875d089219b2004c49d04723ddc002800300760474294850f1cbe002402084c907c63d5a004c0050006111431d88572e610016002803b0a363d0a001c005003200ec0048f4300063c7431392ce800700140048f430076142400280091e8e000c79f83f50442394a004c053000600ec008827900123bdc7468f63052214a472f400984f2004402980030076021c0048efb1ece0a442918e628013021c22182790022014c0018077014e10dc01b85bb0b6e16e4050894312e622c445c88b32592238440b92bb09ee13d400580090bc2176c0428473267e0d4c77740a7af3e0a0a050cf5304ee09d2043c2790022000c01d8e911d120fd42918e3a802300ec1838011010e14247934087860e004479780031cfa183c0298ee7014200ec1838011010d028617e81850a29014e00180190076028418380111e5e39f42918e4f01563c9cb9288e911ca2174466953503ea0c0c1788f071dae08e4ac28f3300a60a6476140a1800612747b88e8d01423d8c1fa82211cbd028601d810f128625cc45882e105e2217c76e87ad02460c9cad18eb28007000c13d80a68007077c0028019007616dc0508ef71bda3bac22b8069078202a4aa98eef068a392425a85091dfe3bcc001972481430284053c49d1bfd02860ef83fb0c1a001400c80a11e863a3422380a711a62174ac6844b05ee397c2838f10814f00640028f4307823d5c0538ea103fd02861fd81df000a00ec05084150a46394a20ac3fb000a077c0508e8100761bfc42a88e12e4a142479f40a18032115c054801f008a00ec03483c104220d14aa9802d02f212d408185090142010420a8e8507c63a52050c019003e011471d80a11cb5105630689be87f7077c00280191ee23d1c7018e91088601a4022861b2aa6026400f80a91cc605e40d4802d1df6040c4df41df800a006401d830707f6147c78e8e7d08ae01a410881df2aa606a44698e4f1dce217437f8f2e87f70c1c01d851f1be50c1e01d8f2b0c4e0c1a1fad72712850c1e00280191e860c1c7954345803e0844223804506890f060578ab683bf006400f8211008a077c0fa83458fca17942d08caf09c50c1e21d834484f3143c01d4277a9ba4bf47504211888e01a4232411d8c3e18ecac440a1800a00642dd85b70b72122424f867311624b2447084f70016040c236802d00d23cea026c2e12a850016050804d000a00ec7b1810f8a2e397a050c10f023a01340508f7083ff3ddc56f8ec8821f043c0268f2a823b01340878f2b003207fc24f8211009a047445f88cd1eee3a847ab411d8c9201347b783c10239084625a801883ff07fc0268f7703fe006405e821083ff09fc026810f1e56184c0ff80050076088426683f911624b1c7b7850f1bf507fe026810f1e5601342198dfe809b00ec284804d085e043c00280191e4e10c42198f671bf607fc13c8f6b1d5e0f0445f88cd1d423d4c12dc49f08ae100a026c005021e02ac793804d1ea609d412d8e8884eb006405e857b1ed5084657d82110d55096e2458ea125fa3a9a026c00501560064057849f009a4c8c6fd404d800a043c0558f271d1201347b74239919600620fac019091212d424f8f3308d63c8a055c509007502a605480ab1449043e01d851f007600142898f62800b006401d84ed000a189c087852b095e0d1472f9565085e07d46ff410f800a004628f803a800b001401d8f2b0022021e2918e4e80230014795810b2e4a238c45e8011000a3cac217888708ae08e2008c3c11d4a004413c81ff04ee37cc7998ee7030a39f430a89be80230f0475285bb1e5e569c1388df2800b001445892c711c23dbc1e080872e4a09d2002c03b0b7616dc2dc825b2e4a043c27b84f50016001400485e10bb2176c1fc931f083610bc2198489117e23342398011060e148c6f0430780320c1c2018e568023006401d8e5f1bfe3b740258231062e051c008825e84b7238c45e8f6f0782096c0438275823a) (ReplayFast.packedGroup 6 0x5765e786d1181605746088c0d136a2c4a387c3b704821a644d987c3271d1b465898c0d02ba30443f485a100065c7434c80c3282a2f3a0aecb130da2057460546d18da25f740018b13181a4c741de8bf327f22f3a0aec247181a057460787ed283a2f3a0aecc0d02ba0ddc58997dd00062f3c9fc8bf3077a3e4a0aec70f17e61c340ae85b51315057658985ad0006303460593f71626302c60689cb02ba1a3470897850c923dfa387c5ad0b3e302c00183ab181a4eec58945d590465e5a271c519279d10a63288a47030a07d2212cd0b0a3216dc2754383884a3a8c15282a12001009e26484e3016e11fc2ea85d3004e10a2199c697150507b627e8303243d04fe18082ff21950336066897d049207b409f8332857b1ad440d882325f624ac15e86cf04c60e0a384d35f0e62251a2a1c54316b91c1e23a84ea8e0b16e4a56470185d240fa37ec5510fb51bb61b98aac89eb1bf43768527006313d475f8fc30062411237ec6fd04f61bb413f984c8dfb1474376c47b00721464b37803f155100e65589045007243020f3d2fb1142079a36fc61900da1b7c57889c68dbf2b9430c46a59fe60a8c5388fee8d471cb445342358e0e21c411a469f8d0e034c52d4687948e00840ee4083901e22c404180c707ed07fe16081fe8cff160c9c0467d88a212aca8b86270a4e146413f827b0cf9097e9ab80ad03da097c4e8467d864a276c3b88f868cf701ecb2682fd05ce450a33ccaab0cf22b3c8c5467985462a02045c08b14dd034603480d08cdf4c74abb82b58faa034c15a447789d213ac23b84d68cc71ad407192a927d60aea31cc385061e599230ac63b0c2918763a08774865f021c43e82ba800b1874197931d0fea007c3358663133602ec34f80048c3b0cbc9a682290fea007c33586630176187433c87088c3b3a1c33e8004898705a48cf446f849a12747bc8abe865f16a43d38f5d08de130c30e40218b52186419787b50f5e31147bf802089772a54001432f8c720cbc3da84ba8c9b11542db463989621432197c6190b521e9c3da82190f5e130c19788628c4b102c6aa46218fea0ef403842f985f60be406c46198c32187625885b71a7a13aa30cd157246a0a9484282a314e2486a02fc4dd00bd1856224954c8c0f2a944c288728bff168400145fd808639322f2c041007e526a2e3c69b1bb5150e1238d371a26329c53f8be888db34445ad8ca51a6634bc5f380e325724b74442439ba6420e6a203c4ab002f09f42f2844f0c42101c00a95170ffe005c2a185a10ac21fdc0d885250b3e11b42c4876f06c61c9c51887e30b8e1f146d289c716162ee45f68be92f162f922e3c1e51b4a48d22a1c44f09d5005e22784eb0c42113c00b866d2dd20ee43fd83c70736162499041f58c323c6c865829721bd02266148d8f01022ec200bc27d089e1884336863d0c7618e431b976f0bca101c00b801500261ffc95b86490a4a13ac14785c7263a1fec1cd838f0eee2b5404481f50a9a150a0facb5f19fe291c5f889370fda0f4435a81f48bcb113c355850d8b3e13aa211c3090836143208dc11b0f5a0b6c21185ed2a2d17862df82dc890f0b5c37682da871f06941c784868bb30c0c18280d88b770c4ca0c45b985fe3e6a2dbc4b11aa616cc708984a8b6b167cafd45b38d56354c3da802085a70b4c62986008b03287c1a1457b8f12130a2aac489139915260de805311520e2228acc2d17b23b6c5fd40ff848e03fa289c75b0e8d026e255851901365592286c519246d08ae2ff84b1045513f628684fd205914362868faf21f1143627e902d096655fc87a82a32179104e22384128a0f220400844fda17a0a9487c829701a6435a27bc38b03c913d601e803700863e2a20cc9690fd610621f1c45107c512ee3d780ba83cf06f414381e6896b0eeca4f43e982c2090c04083e886b708f41a98554814350ec0504003896a12ec1ad8bbd165613d463c800318ae0d7c61b8f2d18ca167c2af8c7d0d561a6491a400389760d6c5de8b2b0486000c6248c790fda13d4349859f12aa31f437c83b31df913d627e8c7680072cac63c836b0976000c63987210fda13d498e83b9186e317c35a80e3050e0aec44083c707a200443bd8c7c89eb13d463b44b5897612d462b8c7906b62ef41a98c49055230dc62f8edb18fa167c595941f18ed12d625d835109ed000e595800318ca12ec1ad8bbd096a31e227bc35b1779000e63c800309ee31da001c59f000631f225dcb2b097613d463c44ed8f124cc225dcc7b18ee31e425d84ec86b713f41ad8c7689fb31e427bcb2b09eb507c61b435b98f20d6c276c59f18f9000e63c869909ba31c435987e90976162463d8b2b18ea52d457a8779124e1024001854918ad13163f484c512821ee43a289570f8e45b2262c7e9124a2554baf435b897631ec1ad84dd18e21acc2628c490df213866ec83b3099b4c4c77e44c5897631ec1ad84dd18e21acc350983d18be0e8c3bd81d489770ddc98e8c370d6a376449189350d320e8c3f494750b1231d21adc35b18ca31e432987ed165630dc07196fd10ee249413189410e3a31ccbe193ab18ad0d6e63c8c65165630dc07196fd10ee2494490826312824bec98d835b050e317a1adc4bb177a0d2c1ad931d0ca61fb41dc83bd189231f41a786f918ae53a4be18c7289772cac25acf2d186d0d6e63b8b2b0fde)))) (q (q (ReplayFast.packedGroup 6 0x146c97c82350f1209fc11b806d1baa1f5c4e3870d09da0f741e5870b8b4220ca276c3d50546064a08ac115279d08de00f84ed0b8a1984335874f10ee09f430f86f109d213ac11b870b18562c6c5eb818d17822b5c1dd83a317f20a1c7bd859918391c2e33584ed0b8a13a430f874f0cc2007c11b875910ee09f4324870b163e2c2435a898912562024a3b8b07117a08ec1ee83bb117f3b6c58748bd8c9221dc58486b5131224ac404861f0e9e198400f823712d22c7a385c4ed0cd61714274861f0e9e198400f823710ee09f4324870b2efe0e8c5ed8ad70e1e2eda385c61f0e9e198400f823710ee09f437886492efe2f6c38788bd176e2f2c1dd8ad6846f1c2c11b48bd95ce1dec491893509dd13b6335875910ee09f445f83a309da308c58c84eb17aa23045fb85e7077a2efc45e8c2691830acc76d8c1b0b2e309a276c5a109da167433584e489db007c13e851b0c3e1ecc389823509da0f2a45fc8bf04fa4c7245fc27d15ae21dc5df8c230e9e09f428d8b19117a534c61348bda7c22f5207fc6b501c603fa459c6bd1d0d229e2c8839a910f11744438b1b1782063461548879c824ed23ebc27d0fad21de28d827d04fe14a40d848619fda4074430901290e7299c7db896f24890c5e18b84b88f1b1e341ce486394e623fc3ea4857a2520a8c8d9484d94e6543c3ea484b81ae0e0a401c0d70fa91fceb59885b102a3edcaa491a6853b0a7403d45e58bca430228bc51706351b3e35a87ed0d9d1a967df86a514bd1f5e28d8618811b052c04641c786ea3ed40d54189848e540479c8188832b0eb414394c9038e2b1a0abc203032a055a3e2c6331f6514c603485308f470ed450b4745870211745104249829609243e6898101222372380c7f31be2602a05cc0b10172135a37fd51d265228322dfc3530c31069e0d385bf1f691a863d794c28bbf127c26b44a18ade4a6a232c1270361112e9ee892088272e146c683ed9b22507c66943a197662e5c5a48b330f462dda0f7d7410346263a08dc7d51b5229ca02fd31d1a7a1fec2d08f7903621274126976709421a841de805f0a4a026c08d81e509760e8202fd31d049a12743fd8d3d036209fc2d083ed09420ef4350976709ca06bc2c481ef0826132c02f8a1b2466112a0f7c24d028a06bc7bc92c102ca16843fd8d3d2ece06c413f801f093a4c7425086a1077a0244446839313e62a2c0f785df08ca1c044f687b513a9177e25d8fcb1a191286bb384e500e24f3a232d31d0ff609340d781651ef2051496081b1003e127404b827f0a8e0244446839313e61c0454587c5054a14944f443a18742369485743a18742409c1738301207e11bc82943a1893a106c17e82e50e8a40aa0f7c5a12726167c2ce858903de0d2c0d8827f214e017e2d0834b263a0f2c12681af028a06c49c987fb093a200cb42841314360e843eb805f07da112c7e589e9133212ea225c1790a8e275483c904d1e9240da0f7c3750c3106a62fb82a51c650566ab7947103de0562068c4a10a32149c44681ae8133026406884e882071a24b2b80d0807f463c225810324ea4a2c01f884b2e82036485a81b504fe09ec946923b0dfe216c45b846524f610c40d4446588263b3c94341a9a4ea010c0da83f8820700fc4258465109600fc02281b52516068c0d4801f0152036491d802d0836040a01fc03f24ea112e28c928a807f213406c803f00d249ec30d827b2476112c42d88b7263e177c244928d2cf237ba426c51d2515212e22b928a8327064c90d48498c7655ea41cc5650c3120ce2d584ea8eeb09f473f475b86a220e2398c72b0ff20ddcb1144bb89761d7c3ba41e583ca1cc417f875a85f30be46fa482f8b3a0572415cb1b163e2c3c76d8b08904f06fc11c4811847e031419943fba652305c1fd419d8fd6239ca434195833a06546f545f9a8d24a9c4b5420d91de208c29b821b041a03f2014c5b9005217dc17485f8901f51ac9e547098e120d1a342c5fb14961a12081c1032ade05e4a84480ba80a18623ffc5b93031100e24f84028f9b059c7eb47658c163b7a31fc7291f49029612a80a48a7b1f5c29e42f985f2377a23dc2190ec900e623d8038868b18fc1a247cb81620a2a3dfc7b314f507f602181fc8f7308944ee4293845e0a4a1b7c34d02b906961b78eb882ef05dc0d246659c32060229ec7d10a79197e332865e89ef0b8455a4293844a0a4a1c7c4f701250cf63f1833d071d1d6e174830121751cc606c805d05ce079227cc4f9148d1c061c5856f07a61c041c5904120ea0bc4294902c8e030e2c38082fd05ca14a48154701871640fc1738529204d15be1e98029805216e4380905287db34e41d1875b0ade0ee41e3873100060fb40618b8d0d322e421f6c0c3171a2d045b883ed17211cc606380c916422ccc5938b370d2e0fb63f483ec8adf1d6c3988d390746035c2cf86ab0ade031c687875f0f7203245908b33166e1ad434b87e9099a1b223dcc59f0d560c0417f918b0ade1d6c24891710a4e43223dac99913d115be3ad859f00061dd42b780c3171a2d045c886b509c115be37887b50ade246a3dac0c3171e1be45c847a781862e3a3bac0c316a91d7e06484ba8ebb031c0648b348eb7035c2b190ac8e8b4a7c23747338ada06c2398c3d31a71118e1dc931c831b0634a3b821508c6240a388d5f125ea070a368c1bf2d01) (ReplayFast.packedGroup 6 0x144c921850f00f6550421786ab0f26146c2d9925d0e720c049b74543a5de22e442e8617008238948b245178b4a4592289c51924a9143e28e925484bf012c12f4403885e100c4dc45038a36079227fc4570c3113b634e8287018e376a242d3cf0a3e3e421c8c24d072112061c583c0846316ac99141e9872a12fa048c1e90649022e048824f01150026004814b04625202095c12b08ce216434e85ee88ff2e040df81d9047e5c5c485884310423454667432f87a20cba043c3d101da5a7c43e8086877f0efcbc9442b9f6210ac32193ca88cb11940c8447d89b635f2216c0c72909109626d8d7684d717d4135941880e701cc21642ed94222d72171c67b05c613f418182ed22810176212805d229611548a4442580ba452c21287632291109602e914b005a01748a58f510b52193409d934327260c7494984bb207d08d67a880d280bb12c4355847d08fe3be481f84eb084a45143248f5122821e4c7418437046a1ebc7de806922920174aa9848088ff11fc81f86ab08fa19247a891410b5a000c3d7805d0e823dfc3d344818e822b2485d447d891211f481f847f8d5616b457d447d89123d443558d5302760c7494985ad0ebd108e21184fc86f70dec2b4840713e1014e0de805288db399435d433986722afa1fcc42f004e407a1d7c03707f10e9e1d79477120620fcaf6829f12c907a619081e9147627ca1cdc6b30d6a33921a1c15d025e000a18bc5d1279d0bce2b080b795861cb401694d0816711fc05b84812d0a02cc0c0801b004605da166cb03230908ee3a385130e9106260408188846f14843b84235a29610c48a34219a46609fc6eb41d1874e456a0c9c2a513da05c617e82e521e105be3079347096d04d619283210772546a078c5b71c1900161bb974f0cd600b433380f1064a024c98e80050e021fe41ee823b15ae086432481350bf6027c0b793830af61ab423693b50a8504d620383770cd64c7427584e90cce00b407880050ff20f741148ad7043221c409a848502df4e4c53c41358ff21f6c09a801d02dd00161bb866b0ff20f74114931d01e200b42038219000a288c35587df0ec61cac09a801d09d205be514876f013e2e7c08ec47509ad03c6016851d06ee4c7451482b509665cf4abb84e7088a28b2077d14905d2462203ac20704060c6a016c23504fa187c16680f1005a4c743fd8a710a1e14a4292859d0f7e16842c483cb07360b8433684dd046d00b607882cd01de375443b827f046a09f428d8649005a13a4273842f089e122408e816f07aa0f5c5298abd27020c641e286df00e905be01684e704fa0bca08ec02d09d203c416680ef046a047413e851b02de13fc16f938102e2145c2a24171846a0b3408e802d09d2146c27f9381078a0c6417080f1089e10bc2738dd510ee09fc13e8649096601d403689fb054a550c4e38a5880eb20ac4438c2302e22f52016c52901e20b346ea82350a36187c016844f002e5dbc33688a707ae218a016c0f1059a03bc00f827f046a047430f827304fa146c0e884d9032601d40b7888b09fe0b7c9c0860106360f1406b805112ea11f4016419383a2136421782cd1baa21dc13f8235023a09cc13e851b062e0d0c170819286870b3411a80f11baa146caa2811a862f03c40778dd510ee146c1ea8a532afe4f3a0e8c0f1059a03bc6ea887704fe08d408e827d0a365dbc33f84eb27060b842448863078a0744a5681eb08ce2c120e8c619138a1b7c2e08c0716222eec7638c0281e3074413e80f105e7146c3ac42d38bf61b9417941d181e20b3411a861f07ae0ee433f871909b22af2078c2cd046a187c07883d707760ee433f8719145e1b9c55e84cb0f164cf2078c017059a007c13f861f046a09cc13e931d09d6139c1a180f12656547c9c0831705a608b40e784f101ae01440e843438fb21af443882f38dd23d92078c68904fa4c74275842f09ce005c1668dd5003e21dc13f8235023a09cc28d80b91d0e0a3c078954505c2289c0c9c6190326215c580815d09da1a74810918712f649ba166c7b30a3609f411a811d01de16a43fa801f269a4c7411484eb09ce328c45982cd0d0905c60b88bbe859b143c2a24171a7f22fda077c27d0a3605c407797dd059a4e4c15a42cd82e21ecc0774171889e152c00b40ef803e187c11a827304fa140c077976f09d62b543df931c81df140c30f827d046a09cc00f85811baa09fc08e851b05e64c7435c84e70dd212e4166887102e20aa407797070fa20d1c553950f14e503be00f80d701de281a179c5030c3e09f411a8273003e160413f811d0f7e2b541a183412a8a1f7417083c501ae014441480ef09ba143c11bcdd510ee09fc11a811d04e609f428d8619279e0bcc2aa823702b903be27380ef0b61140e30f827d046a09cc00f85810a06152a2c0c31715aa1ae418c95448a9709f430f823504e6007c08e851b2ede18dc4448ad504661efc98e84e90bbe0ad2281c61f046a09cc13e8dd5003e09fc08e851b0f122b5435c954505c20ee4281849f2a1e1602281c01f15aa17eca37842f0912523c01885910a061864179854b046e1c7c937900b0fe645ba3c4c61f046a09f428d87bf0eb312cc15a474f8d2e5e12276cc2b17b6309ca0f8b1e83273ff40c9916310e6468a11ac713046908de0c288611fb108d62948234822b0454539423584fa19ac00f861f0eb2)) (q (ReplayFast.packedGroup 6 0x157423d45f79a7a03c202ec05d229900fe01f902481d30c5407445ef82f21d12010cf5100411796afd80f08b6f16048534083806e020a254c4a903c9066e08b819a8a930f342a445138f9a144a2d9c60f1019079e1d581e68657020419544778e7e11da0a6c14d00a1169e12093c681d31ec407445a58b521392074cac10c461604b1a80e92d1112c677880f081a7034c34340f1896203c22aec1dd0b6a15722c3c7ed0d9103be07786188b0316dc77a40ef8ffe03ba2bdc6030c6227d22bace0d0b3a1aaa2b0c8af0836431a2aec5a901e11566329969a8aaf334c6668b3f1d8e30d2078c4eb01e215942d984ea8aab284c842454b8eba1e9c0014545819237e205ac0b51449150e26c8b9484b7096c8af444d86f6116a0c5cfc509f9047622684830239010e01e804320a105de2d5818b02ed08ae14f903e8317168404b84ea82ef1a3412581f7051a0f2428d83bb04960f5c9e7828b270612fcb228393004605dcaa240e78746137c2d0858909ba039c5cc8b67170e2e4c5cb87e7079e1c8c4b58779129e002c35a8b4281cf0e8c0c5822b0d66039c5c4877903a9062e0c58bb084571f9c1d18b8d16662e9495a88f3129e1a74a3a418b971e2cd49e18ba681cf1acc34b87e90746395498a8923165e24d4a788a9716e60ee45ac401196da062c0738011176a2ecc39189490e96194c5c283d30abe18620c5c0e7129224345b68011176a2ebc0c5822b163d0cde1268375012e48c2115c33704562e141ba85670c3108ae3298bb28317541c5d740e784562ebc5b68011176a039c58f818b16c2150c1e983d70a8a159c5c24545976619d449e824116f6179c59b418b84562ebc1e28b3716da00445da824101ce2c7c5d986752c9e2e12073cbb504562ebc41d889516da0044bde815f29621cbc122818b00b215140198109166e0d6c5b083b916f606f40ef89b1135a2d345d980e70cea20022a1c3d30c3108ae5b68011176a150c1e98895163e1cbc2a28b3704562d322a2c3c507762d841608b7a845708ac5d9454396da00442d08b3717662d341ba822b90ea22041d18d3d14e2291c142941115a2070e5cd84db172100465da8723079e0d3c5b0822b176a2ecc3f683b916f60f1459b890d03862ebc5a686b500221dfc2c48ba884570d3c5b083b916f60f1459b81bd17660e8c5a688ab11020a1cb4b875483fb17f40fe85e4803f007c115408b803e022a0d3c01f034d071e00f81c681a3007c06840cd803e033204fc01f013d145e00f857a8a27007c31a450f803e18020a9c01f02a513de00f865e8947007c5134491803e161a246c01f13ad050600f8140800f007c003448b803e22321aec01f06b9120e00f8870889f007c3f2444d803e1812213cedb1ad110161dd92990bcd0e5eae8826080a70f3402941d18946155a0b8c9ed02e20742115c6bd0d7e24520b6c01f115a5f0438384d6827b109c2ac84e8825712ac2269540801b00341c1823511ed00367e0800d1a6a01ec184812b200502ee34c8054801b04f40b680bb2002035c27585a7001a151a09ecfc1091212bc2338ff4801b05cc09e800d017640047e089bd1eda3fd47fc848b08cd05b67fe851d085e3ff428c8ff51f8201ec09589af200504ae28d8ffc817704ac77c86a1017504ae095807b0a3a3ff2095cfc102da3d440b996311ffa26f47fa816d1ea240043b087570ece277c8018a63061204ac1cb8fe882db12cc56c413d84fa04f422a844f088a3f047f7816d0a1d04f609e84071fe904f609e8fc10086186c0169003080a3e5424187691fde0bfcac6885b116e08ac8008491263d120e2028f95005a400c1f88fc104fa3fbc17f816d08ce12242468482880b00b48018fc11df240047d6840507e20bfc0b684670912122c241c4e509923fe209ec13d080b09f47f7413d9f82101c7fa861b008600b480182ff2b1a216c45b813d0c76212433690010a26120caee8ff8827b3f042038ff5005a400c17f958d10aa217c09e8ff72cfe09cc7e9413d869600b48018fc1080e3fd430d80430b060c9c27b813d2b1a216c45b84050a27122498f4405add213aa0b6cff502da604a09ec3271f82101c7fa858305fe2d7cac6835110aa3ff4964813d1fd2101419490011fa618f433444058ba23eb427484eb1f2a12f424d959b1ff104f6a0c87ad00f604f47fd400d9fee1014006450f805a400a0a4c5f703520522086c3d125f623ac9d185752cfe269ca63886500760434403450184de48ea251c02d141111fe3fc855d1391015623f8d891702091c2518d850a02364427589690b56240c02a8c6a8a0310f423fc4a31b0a1684635859f08fe3642251c5890946164c6c844a3970236242ca818d18d5100e0168282875f0a8c150909e8597199416584be85231b6436d800a815302a4a40425b8a32458a065c0cb052248747a896a524b5032e92a909309460a4490e80cb093e5cfc03d8f5124b61464921861322ca141412d850124a63ffc20183af116a247c28d925d06123e7a251c0cb09460a4490e80cb093e3d4492d92430a2e29f2065c0cb0a26490a065c291243a3d4492d850f019612cc28bd5bd009601ec2a1925d0a364952287c291243a3d4453e925a8523145c2a285132486143c03d84910196424c8b292550a0a096c92982911ffd151692a925b0962151228bc5132486143c28b807a8a8b) (q (ReplayFast.packedGroup 6 0x4c7c4f5915922b639cc45884090c961b0c3478853052214d20e8c8391a22052c3fc8379049a074431d821883a3313c6978b5b0c2634cc9f08ca4827713fc0104113921224aa029c23f00a502de1b1802d2f6102ce275802f8b3e038c35a8da5002a1fec5af87ed1caa514c49092fb2636517c142802f007a12ec7378bb8807b0eec2f380f92b0a040a017cbdd1e5a341200bcedb16a100563fd837704a24c7439c859f0ba229c409d80b7002a224400b877326620a0c3b882f30dc6340c505801b03ee04042948525005e044c22d927313aa151c4fd803d20a205c415b401791220ddc2e880b7263a04ec538859f005a02cc28881350f5a07942d08016816717441bb825111221fec01694d10e4e19ac27280150116199c04f8a29301a4c745388407016e04ec0e8859f0a5a08142dd80b30036263c174c3b9035f0a2c9e740b387463c4c05983b90946294cbd540b3802e128417489d4802f369425d90ae802b0ddc2e8827f0ee21c4c1bb85d104a21fec13f87710cbe02dc98e813b14e207442cf8525112216842c4852900be005426e84ff088e02cc00b89f900060dbc6a08d471a8a5e2c5b240158b3e3a2c00a9665002e05c42a380238f6a086200bcda509763f2c84f954320a1005600a80232ade113c00b81ae89a7134c360464394861eda021c0432bae45ca312d2e708050ce611983388bb713fc22b85db085e114420d86250e82550c9384625883618922edc4ff0836115c2ae842f08a2176c312d54324d9176eb36841b1a3e5a3c17a85db04e221644f791b4871f0794170838f2b6517fe6528bd5069a32c22e9cb1b16ba0d345b544b5992a030c5d84369948e0bf40fa42f3aa5a15aa13cd7a9117209e4ab142b996661a6459b4279818639c2110cb1f0d322c6a05dc0bb014d02ae39a8b5a814f2e140538c0707da363466980e300aa1ad41ba85a118de030c11f8221170a0fb46c680a7180e1684637823f06d2074469f8d8102c612d413c40a787da36340bc80a7069602ac98e83b91a2e280c1a982f31b2502ae05580a706960fb46c6931d05720f2a25ac1bf0b12361a110c8fd061616746bd41ff817a1a1a055c3ed0b423632053c3ed1b1a2e1402a8cd301c60ae468b85d31b0e029c6af81c901564c741d182b281572e14121835f06ee34fc0ff8d92814f174c6c38cd30572345c5c280e300aa1ad41e8824304420d7c1bb8d3f1b2623f4391815f0d2621ec05580a726361ddc0df8285096a31ba110c5d31b0e334c15c8d1707da36343fd8b8501c60f4412186190bce31bc09781bf0a9a08840b08d808ba70fb42c48d8c85730fb46c68b8500aa5ba41dc83c5057107861d181e087db0fb45c2435d8fa20d722c6cde31769160e2948e008adf30ac3128dd28a672c7c6158c2d184e14cc5ed45058966139a09fc41b027e463a11bc52b046d132e1db83b11a41022e04581b0894f25c40424415818e030c2ff43fb8a0a4f3a1fbc3af20890f9e2718e9a83f307e431584151a050e967d1803f054a3f3a1a2c609148e052432881d30e82257215cc24318de357c06193ef19a508d69178689148d00f683f89d30d0e08d48448285210e0154361803d04c6296c34c8afd07760ef46378b8519a608fc3c882b8807b015411a90892082094c01e90870c1a0fc41f09057050618cc03b8345245e420c1fb87c52ad219c452d86991162214c37a908b074a1ecc6bd43a58f662e142ce930315ed0d16843905700aa08d4844849b20825484840869b058500f601e8a8681a7026c01083451936034a1a2cf2107ce29da127c30909f9026e04d8021849e3fcc078859d049e3fcc01086aa849f1a34352416787a61bba0a0c3750115044e2e8901e8117158c00bc4e502a2022c7568127049e168460b81b326520fec0b381130006167c0a0801729fa0d143fb819b074a0ba469d8d7b16fa08fca278d57005a28a4c0684d7073a129c4ea856e85d3375c73b802d0b720ba44ec43a5a9fa16041d24345a9fa16042c1919f068a0e9668e8d0d2c8207aa1a2c67f0c920d1402a8d3b1af635e452683b5069e151c2624345a9fa1c146eb41418b3e1684089800301160fec0a88ead309a049c29385d30b1214a40a08b551a3a34840d0d78b1a3105060a0901f13ce1ffc1a28aba828335ec5be8d790b1a35ca089c5270b3e093c04581b3182e044c0a883fb1d5a05042e9858109ca4c742948a710b6e39ac2658dd7295a07ac3f185b91b4905062e9824f0116305c089815107f613942d0931d074614a453885b709961f8c4ea858109423b14857408b81160e940a084e4811706840d1822f263a022c0a8859f2b1518ee37f863b0c861dca334c5d1215d199606190ae8cbf198439487728c9b0a149e74439abd6231c21c463dab8617343e38ebc8c6b194c3f68635125a2524b8a969c8c6b209441d8885043651f2311c0e51c29037606e93888c3f1c84a1a821b1d81186e3e188f48c2f507c61746138aca10f223dc47b0a1b16a4286460fa69a4c6c11294328397030c3f881ca8bf30ea42fc460582d2203a161c4310585144e7bc85128c03268412d45fd8c2e5b220f4c22d03d1069e0cc81a6832b1a740ca455b8fd64cca023c04728b1040e7a88a78819f006c08140cd819e0332256c445095911fe13f9502866f156c19b437986f211fa013c49b004d067e0a5819e88f7) (ReplayFast.packedGroup 6 0x2f1a082c0330b4200cc00a8b5f0b3e34dc3f6801718aa08fc06181051956029ca0a84df2c81041600b823f006600545af859f1956030c07ad6fd25ba3452055c59d0065005e00b80150065005e00b8b5d0066167c5b08b390d6a07543bc80aa802f2d7c1d1801707a22ce200bc033263a2d742cf8b610fd20d7c59c8b4f0d6a254400b8723124e009400c877916b102ae2c48b58808f4cc4016980c806702ac5ae8033194e04145af804704ca3472023c03301562d74023810d17d2173c69b85ab01e9067e12394312a0d04360828b5f00661fbc0558b5d194e038c1238a6914da011c0788a752a0e0154480890725f6236441092a901fa01f403c80bd017e136469293e528220434142829f05360d44081921e820b02ac5ae8033008e11ec3fc83771a6e320407ac18d18a102ae0e88b39008e02ac23d8b5f006603d40e88b0b2a0e241c493890111b24bec12281050d362d541e886b52d3a067c5ab93e528224e8c076969f050a269c01d8a6b16a107460558033283e041434d85a9193d067e26c833082f7115c138857304f6523a099c0bd0fa903d605585a90266011c0788803020a1a6c07a85671a1904ce2d680aa81eb011c055847b16be00cc099817b1646090407a867482f7041434d813316aa16bc05541338066011c055847b16be194c123863d01eb0d2c2e540ab820a590407a80ab16c1041607a80330fe2011c0998247270a506c082847b1955041608280330266091c3f8938528362d7c2ac8c9c820b00cc0999385048e1fc4a0d8105193e00cc0999385048e1fc4a0d97f70d6613646504133820a03d45b085a916a9041601980f5001e0412088c61b12bd003e3f88247270a5fdcbc280c7266624144808903121a506c3e387c30d661ac435797ff114223cc43788d5042a086c06f80e110ce125424b83e5086e183408881330afa11cc55088d311a2049442782c50efa003c370413392f232a4239411184a6095c155400f8c1a10dc1f2813310ba0494a9a82ab04ae0dfc007817b08e6233c964891f116217f42f1811082f715f427989310bf904ce469893908e617f42be412590d621741449535055503d601987f10d3203d40928247270a4efcbfb978508da240ca0d83ad0d5e182c43788d5193e031c2ad842d092e037c4338437026625cc15541338df60a22092c0330d32041640c86b5167103d6019870f0f2602ac2d58b2281d7180c92240ab8b5600cc30b803301863b1c7698caa813b0eac9dd404780660e8c023809d0e1e02ac9dd8b60815703d405580eb077a02ac5a8809d008e1c4401940f5877a00cc04e87f1008e0e8c9dd83a316a22d640de877f278224044509407167103ae2cb8b54815700cc02383a3277602760238033194e2d7407181d905da09040c68d151a6e206c1de81e71a11011e0238b5d00660f4c62897dd1a6e0e8c1dd8d090ef60df468e87eb0156329c2cc8d2d29324d84454404787a602740238b232fba2d82023c09d00661fc405583d3008e5f74a0e8caa808f03ac1d1809d18aa0ef402340eb813a31541de8c470156165c25d93ef185d02761d18033277e2c8c1dd809c81570f4c019824716ba2c8cbee83bb16c2027600b8b38808f313462382b3185d00ce652809d008e34cc019834b1a5e2d6c35a80e312a23b6ca2a89211a0e313c97d8c81039e4c6c3e79432813b34bc0238d330d321fa45ad809d1a0e0eec62780ab047e5054652409d9a5e011c6998edb1949011e6528b5b00660d2cbee8c4f047e02ac6978d1527de206c68384d500834bec3c2860e806701040198d2f16b60f4c1ba837717ce2d7c65282430fda53d4a0a8921017a4beca098102808334bc34c8d330d3616a468d40338082011c30c8b5b004203ac5f380811a22153c6948d2f01ea2d7c3f684fd02f601e41218ca501c61ad40198a6101e20c2c68d83fd013a16a4699409d8e421fb407186b507a21a646ec8e69244e5054495864f013a020a07acb5b008200845f3808110723442075c6190ad201040108047049a06ac0ad8d2f194a1ad45ad83611a021e3c9aa92c11a521c9419a805902f2038c27e803316be03ac0428813033e4b947d481331d3a042c082889301ea0832075d3490e39011e5ad81d117ce090c023812701d61cc46948161024a4f5c43d412596b6329407181d117ce090c6978127008e03ac3988d2902c2077c07e80bd0249077e121889881d72d6c65280e303a22f9c1218d2f01d603f440d92fb1a6a049698d82850d0d03ae6978b5f0fda2d6c65280e30d6a0f440e88be70486049c0fb8263024a553c3678d29124a2484496948f111e4bec680931b0e461cbc0ef828504ee002c15f81b701d6341a0fbcd2f16be1fb45ad8ca501c65bec69780ab0d325f7469941258c92010409241d18296313c0cfcd2f16b6329435a80e327f2515468385c91a65011e5ad8041004234440408be7008e2d7c30c8197049a34bc329814b033e02ac84386872ede27f2023c37b03a1010603b84ff01a60fc410c804103a2011c0ac8ad68083086403b80d309fa1864020827f03ed086627f8b5f043234446978b5b0c6a2f9a10ccb5f1a5e13fc68886190aa634a438e8945124e5bf465241f789fe184c10c8d331a2201dc0698d2f14c229945ad80f10aa215a46948be71e6205840fb88308433122427541f791d60fc493987e908ce))))) (q (q (q (ReplayFast.packedGroup 6 0x5240fa820d0602138c057420d84de291a06acd0b01e102be7c48689091e05241f3861d23b9012e05780d5009629c4137809283ef119c91341e380760572035c06b04d9077e10381d19a6a06820e7cc8f1536324a0e6ccb119e61184666417582aa4e4a054c457015104c61ea8470815b02b41dd9392815b4e4c0e780ad06be0dac1ed81310b5656143f1963101f102b69c981cf0bce1f3c1cf88ff0fa21014c1f843b015a05d20d0c51b012502b605682a91c720b5400b954504be265c1c74175a726073c2f387cf073e23fc2f9824b08d207349c981cf0bce1f3c1cf80ad012608c4201409381260c9400b415f80660ec49dd8c272f16306a088cc43021b324ca0f8c96811700ec2d5815c811300ec0ae803d011216ac5e04089984600cc0ae818d0b5230aa01ec82f007700ec0458c2b0b5a00ec0458c2b006600f461180f117820434044847b1852164c3f786d11839022601d8033011630ac06383bd17f206f40448aca821b0ec41d5801717f203d638b898a811700cc01d803d1846091c06394850113038c5eb403d806600ec2cf8c2b0d3a005461487e70b422f04b758589183900ee01d808b0d3600cc01e8489011230945df84eb018a309c23d870d07a6270a062c7e9076e02ce4c2892b12b24ef2044c03b01161a6c01e8033002a2f0c04487e92dd602ca045c69b0fda00cc01e803b01162efcbca8bd48117122401e80d70066031c2cf86ab0cd100f62d0803d0076031201ec03b007a163c5ea80331db625445fb892127ba0f7a01ec03d0912211a01ec4890076022c60d87fb00662f4c76d895117ea24841dd92fb2dd24c6c142803c8117022c3f6869b0066031c01d877901ea02ac4b5931511ae25644ab86b51046249c07d86cb086e13745e640ab874602aa07ac7790fda1a6c5ea83d10d6a3b6c98a827517ee0ecc391801705522fba062c5ad184d02ce2c48c1e811700ec04583c90776145400a8a36811700ecc1f8c250112022c055c3b301475ba400b408b97b2309435a858f262a307a044cc2d0b3e309201dc033018e00cc34d80a3007602242d68bda811300cc34d80a3137626dc12389692f0e10b44d9855b08da240c57693bf002e037c35886af0c1621bc1d6970f024a2f64379885080771a6c01980c7006600ec76393bb0762003a01dc03301462eda019cb1b005e2c1c0198b17037e02240ae803b16320e043f885cd120620fc46a80c90d360444576895311e2125c306810b0762321c2754089805e2c1c58d803b16321c3c2d48b1e8077167c58f822116361fa40178b07076e00cc58b947512ae249c01d40338b1200cc2c98b1e806700bc5838b190e1e2c6a017c0890ff200bc2cd8b1f16362c241bb85e7117d00be01987930442168458c8b1701122c6c04586f10ff200bcb8486492d3500be58b808b0de2022438585650ef2168458c8363161a0f3c58d87f1162a1c9405585ab0496022c37880890e1600bc00b856506c62c343fc8b1b02ba17e458781cf0776179c002832d0ed60e7416d92a52b0a0482055c6ad04e9022e2d08b190ef22c6c3f894e481132c6c2d08b190fe200bc00b8b1d0b5a2c7c37c85ab02ba1a5c2ca8b170ef2538c3cd403b92a22c22017c5ab0b4200bc019c5ad163d00be58d815d16321fc434d970f163a00cc1d68b0f05522c342ca83cf0e462c5c3bc802f04e900ce58d8595162e4c54017c6b5161100661ba802f0b1216740198017076a0dd43f386f9007603143cf80190cee307201dc23f03b20d0c0ae895b0102367c6b984dd02ea365a019c01706ea00bc2c4859d002a00cc6d5978b1b4100ce1da801500762114019895909ba0224a15896b19e100ee06294ed032206fc0978c1e80670ed400a8843124e00cc6e38f291b6500ce4228959107a23cc4b592b51b7100be2c4859d002a167c00b802f185a36bc6e58081025e029c22f84dd1b7900be2c4859d047e167c0178da31842372404087ed014e137401d8db4805f16741af859f002e06fc017815d1a8e020405384dd1b3203942658222805f08fc2cf80c5005e04bc61587ed0066137460a803b81ca1acc18540338b3e30ac05380f517b500be0df835f047e167c0f1845f107a210c493802f014e020461596fd17b500be2cf84dd1a9230541e7815f0076038c6724019876a261434b8959152d005e0198017003202ac05985a10ac6314411f802f1a4a137408680770115043600c8033002e02cc2d08c510b1234b40df80ab1a3a03141ba8105847e4c741d1939e81170dd404540b3803202ac68e80330b3e1aac082801717d2090c0178d2509ba015404080b3263a09f413d85d10f3214941fc901681670e8c00b80190066090c0178d2509ba015404080ab1a3a16842c48c511a5a03140df939e805f00640558d1d020a00cc00b84bd108e31442c480c51a5a4ad447c8821285d0066019802f09be02cc00b8105003216240d040b3803200cc017858909ba00545af81050fce005c34b80b32dd6348a059c01700320314082823f0c450066019802f0b1216842af84dd0b3e179426f801516be04143f380170006312c62686970d6609643bc8f350afe236c39d8f75003100be019859d002e00cc0598c9f03a200ba059c01703a202cc0868105006600545af8017193a194c0408ae7018e5f420e8c4e50066158c0a0842506ea017a086c0170166) (ReplayFast.packedGroup 6 0x9bc21481f51f120c040158345056e061c600401b84e205cc137801b03f208840098139044605cc137801b03f208840a480130b3e02ec8288529044209bc00d81f902e6016c8ee8223041a5ed40fa405b844608840b9826f003607e40a4802d130e0834009859f04e2194407481d300b6077405d852b20a23c2c81b41dd84de006c0fc81730442004c138813881d3004c0b9826f003607e4110827101d204e60ee8733085204e2074c01302e609bc00d81f904420524138852b25223ec421484db01d1088e0b9826f003607e41108149005a09c41f342219de2004a0fcc26f0026167c0b9810b002a1fec128931d04e609c41d183930f72045c1408a0b002e128426085292a8a3a7c0b889fd067e387426d81e30f9227ec1a9855f0a3e5534b7280ba803705cc00d81f90342006c2948013263a045c00b827104e6042c00d81dd078607e42cf8173074a088415280bb231a10d48be4221a31e16e428041f98026167c00d857503bb004c0fc85b503b907e600987fb04a24c7457e83930f72045c1dd8a0b08a6124c20f84dd03f107760b981a18a520522074cead03c5006e00d810b02e603a4258814881d3146c00d810b02e6068407493ce83434c74009410b80264c741c58afc8037004c2cf80db03ba042c28f801b0026167c06d81dd02e2068405d8271032600b40d8806d059a078c26d92908343004c06d859f00360774085827103261ccc28f806d0273137c0f1410b84e2006c0c9817101b600b428d80130b3e06c403689e703c6137c57f401b81b600b41298173002e09c400d8117027206c425884290076042a09cc5d10025045e1dc8afc821749cc0b981f51d361944214827923b9006e06d80170a3e004c2cf8f0104a609c40d88173077212ac57e842903c5004e1398173003603c4106810b14aa1d040098148821709c40858173003603c411081f5041a06841e9822305c219442148f8906b222744168815094e09cc217801b01e205cc7478fb10a764f3a085c173003603c411081f5041a088c170811706b2227444d882d10b2042c138928e821704e40858c012d66479c14b90aa822f06841e98221003603c40b982710851004e0b9801b01e208840fa826f04e210a4139822305c2004c244811723ba49cc74d93772ad20fec600405da25a08ac02e41178a3e045a111c117002e088400d80f102e608340fa83010a36052208bc01b022d088600d80f102e63b920d0c01b01e205cc53c40ef9456057c044404b87ee423200dc01b02e603c43ea826f0036068407881731dc6006e1378afd07720e2c025801a80e71474402404b802e14a400fc51d01dd006e1ea83d707260a043dc846904de09cc00d843f003e190200dcafd07160ee400b826f01e205c413883d507ae0e4c14087b908d20d8406d80130c564c1c47d83bd04e605ccaa289fd067e387426c80bb0ae627fc0c982cc8027004c00d804b15fa0e2c039952d07aa134426789e1067e30e2025c01309ce134402584cf1c96045e078806f82e64f3a00dc01302e609bc27584430569004e07881730096139c27584bd04de09cc1388117044601bc00983d507ae0e4c3dc83b9077a0a045058017003612a41108493051e17ac24885b0844313ac0a9c5671009006e0b980f109ce12f4137827304e2045c11184eb00261ee41c983bd00de012ca5785b08027012c13780130036135c05c822f045208cc9b487872f5e4d341ee85eb05961fe425c401b8096088c00982d302e609bc52d827100de212c13987d32cae120c1ee801b0c4e09343f0845b03c60aa40c280170a4627dc5158002802705cc025826f14b609cc33c806f0446024c153874102a6135c3e987d90d06595c1ee8f650026006c1268f172fa61f820a9c22f045208cc3c382cb0b7a005c2a582fb05fe410a037c22304de05cc1258579080a179c03787d30172054a08bc65103a61a1c52a8a79022e569c11081488447012cb2287cb09ad074614c82e505fa43520b9ca7104de02b4a8782231a6a094c3748271005a08c498e80f124e602b47178715053a074424481730482061449488b9113e095c1708e7103b20c3c16f832706a9095e05687970b560c3a129c31b05c6005a0e8c271263a03c469a829d0e2a05cc0c281e303a206c2120c1731c5e10dc53e80cb23d60a54ae242318a4a088e1378a712726080c0494219a4de2c148b740db8642079400b40d58ace0222057c323002d012e24d804b0a5202bc06d80d704e209bc025802d01aa1a2421481e3036213947b984e70a3e3942057c04b01aa09c434480db01ae083405784bd022e13240e94117805a03541f3865114aa18c4ad388c5258e205c48b85f103ea14ac18c92730062005c32c83532a91036e057827104de012c06a8689040e0814214858303c502be13780d50d1229cc06a8a7903be035a025c04b01aa1a241398a55015e08341a5814914f20f5c13886510432005c0148117067a09ac34086c101b612f40e995a704434b143b242198d1209cc13880d50292083452a87410c1229e417083c5078e086419385bd06ae152c3e4889b20a221641cb42198d12035453c83c7078a0b8413982710ca20f9c0a4820d14aa1d04a9681d30c6212dc10c854b0f92414210cc68904e6035452a82710ca254b40e98149041a1d9448b92c72b4e12f400a84e6815f09cc13880d50d12)) (q (ReplayFast.packedGroup 6 0x1c04fc02d01320f4c048c0130505001e00f809f2e1e02641dc83d501220f4c07484b10026036c08f8135291e0b2439682cf04fe304c1198007041e1612003c01f002a035c27485df0d7a001a09ac09907a6036c00f809f077202441ea87f9002a03a425881350a5a04e411986151c56591413f95770b0904e604c83d301b6007c048809f026a14b43a987f907aa178408f81812e1e03a4258827f027228c41a4830f09a2161209cc09101320f5400f8661023e06041e980db0ff217ec2698398823f02641e980db003e027cb8783b907aa02443fc8013045a08bc08f82c915f2129414985fb04fe5b6c04c80e90962161406b89cf0b225f3204fc09907a6007c009801703ca027c11682c92cb1027e00f809101320f543fc83d3002e079424080e90cce09fc25881390bf6027c37e8c130b0a02b40ef898c827302641ea801f0ff202441e9801703ca120407484b1002609fc3308139196a2b6c0c08363015a55342c24139800e08cc16487ad05b60b6429683490d7a145a048c09907a6007c3fc8015096224fc4e085bd0c52036c24684e909d611d43458091090102d63898016815f0be405740b1816202d204cc0990a3604e404c827b02cd026625887d5027209fc00f80450d6e062400a83772e9e5ab404c4189917604e600f80050271061e25887d482db004c20141678a3a024a085c31d2526005a084c4b12ede046a020cdb90d3236f2017c67d0962096c84682a52489007e00f827b003e0f4c13e80e9005e02b4020402f81d2007c017810906d6005c1e984b10faa042c0a7c51b0c8d042e00f83d3096203a413e81030faa0d7c1ed83d903d2170c085812b1409042e29e86ea82130dac00b837506be0f6c1e9827d096234d42498103070619e43ea85212cae10dc29189e302cd00be00f83d304fa03a4258802f0212080c771410987a60f6406080410412040a020c4b12a1e090428c8a72805f09ec00fc01f021600bc0208bad16962cd435a895f171e1c3c2d48bb4808300bc074801f0216042435a80e30082507c7a2404181d2007c01781090216053c99b8c91047e4fe468a8d6910360ef4020414f81d2007c0178109283e042a084c10b19ea31043f8870f01863d6467e8bd9017f4fdc2e7402f81d2007c08597dd017e00bc084818719fa33d45ec87e91eb1042608597dd005e052c0608109198233f467a83ad277d04260718ec1029d00be5a58bb5005e3b6c0a58b79018302b42bc40bf817a5f740ec80e9003e042c0b6802f018202fc0c38cfd19ea28f45208bd90fd21a64123893303120cac53a89012d26049c10a80e111421f0c2bc8cc1075a0e1c08482e72611061e074802f01c6022c040824328da37443f88a74805f2eb45a58bb5005e1a64557416d817a5f7400f810b029615e40b68b4b176a3b6c5bc416d817a09240a5857907465f7400f810b02da33f49df8cf482db507c0a7c4271ba1042e6e68bb119f2091c071810b2fba374c21681178b5636aa085cbb101c6091c25a814e803f168400f8cf9096a32545d8823f01c6167c68a881b103a079c4378d6d08c602b400b810b0b3a1f22085d31d074612c415682af21120a141b482ff034103f62318016818b2d2c620978b19e1007e07485a1003e4c741d180fd018a310435a81d50ef2162464640fd96961ad40ea87790b122e9a062c6990fd2031411f80c32f165054678858b19b5007e98e83a30b3e33f464c8dd30b1a2ed411f80e3003e03f440e883f021601dc0408c2d0ba21192085c59f1ba633f45da823f01c603f440d92fb26360a1440e883f015a118c00b931d074609440858c2d0ba206440828127036e06fc289805f1ef211e46e5410b825e03da074c05501d2167c053810b002a1fec08b85e71aba3b6c668411781d200545c1859f014e02ec02a8c6d1e0a031411f83eb08fa35e2085c0e90b3e029c13e810b001b09ec1e980ab0019042e1bb83d301d22e0c02a859f014e1fa405d84b1002602ac1ba80cb234a459c6688c05006a1ad40718243061635e43e284ab248903a6085811701d101ee17e807a822f60fc258970f002e0ddc2d680bb00261fe42f3811702da100c102813e82db005c0ac956f027e1e5c0b84117802e12c41c2814b027e54440b840e98216045c38686f101d201dc02a816d0aae029c02a84cd12a105b60538055076e268c6348c35048e51b208bc0e904f6042c13f8771127e12c42de87f90eda1c9c08b81872e8208dc031862902da13a20c3c4b1017605cc51885692add05ce00b81ef027d045e309877081d3042c25881730c9200b413e800507aa03a405d86f71316061c21d8116830f0f5431085a4822f005c02a8699096200a452381a912c60c0417f84f503ea300429386d51c42419a074c43d01d100a60148a4681d30e8c02a85570d6a045c07480ad0772061c00b40e981d2029a0c3c4b1027e164428e89d5215d04fe09f915b049e48ea0b9c10b0273004c1bb8282822f029c05d8055063e360c6338ec716fd042e6c58b83048e01543f8938528363342074c0551db6356c3878c5c80df01546658edb1ab1016e26d8c7e80570a1c15681e710d9007e67e801b993235c49fc8bb48027004c778801b0de209bc009802b0216036c98e8117003e005a015c02b0026157c037402b82e64f3c28e801b02e608341398a550e821bc430482710ca2) (q (ReplayFast.packedGroup 6 0xdac0eec1010c31076e5738c3e83a71fac18841bf9812005a0dbd70f002d06ae2cf81ab19a506b626d8cc68357137467241a98fda1f9c67d4167802e059c56e41a5848e0914019419d87720e420cac7392ede582a0b2c5610c31053639c866b000d02be3ba852e80a301440a88051085e0dd498e84e906ea09343c781ab07ba1f4c98e842f015e135c27584770932127c0a6844e815f09341ba87cd085e05ac789405186ea09341ee87d3085e19bc98e85cf032a06acb7c81652b820144aa685f50bd20b6c05740518f1e10bc26b84eb08ee126424f8051089d065621783750a3a19ba09ac135012504e620d842281671fa434b80b2826b5bc412941018ace146c28e8101069604e404941018a36147409c81010646191c00b41018202159409c854f026905661b58016826b02b409a8395015a1a7c1ed83d906be2794b2b828f05ba0cb439b4135896229e2081c4b1029207d41808a468203040421d854f0ace04d41e983d906be294c0814101805603cc2b3856508ba2b4c0ca8159034a067464a8b33187e0994080419d876e51dc4808903114220fc0d480c3033a4ecc26c8d6283532ddca648b48834b06940c683a716ed06966318b3318fe34c448092fb2d3e30fa0acc195005603cc2b3845d0d3205647638e3d032a00ac0ac8ec7283e03cc6198a850201056601580f3032a1a642b28ad30a9e1c3c5938b35165a2c843bd8158832b00ac079856708ba153c0d28195174200cc5bd8161037a06a45cd8087169906a62b28ad316f65d4426c8b90832b00ac2b280f30a9e159c56981a9034a4e14a0f80c312023b0497d80e519ca330c569975109b206520d4cc971766370c0448d6f079a06f4ba88dad09b2617c6dd41a58b8a03cc088c111166d0686593941f186500ae2af802a832b359466e8b9128be36b20c4cc4301db2cdc64b884100061ad40718243061500ae2b2802a81d30ef423d402b831200ac0de83cd0a9e159c1c080ed17aa2d1c67380c302c2043c0c48b47018633cc07984b1002610bcb3d80e509b2035c0748cd681db153c01581890ace0e041d5819501e612c414381a50342038c0768bab172a136406b854517161a6c8389095043a1ee46fe8ba2834b00cc9fc808883430a1c1d581a10f861ad42a481611b7d068614381bd0756004c15d832f10f2056c6a588a306be0d0415f838c805706540c4802b1ace35ac5ba8d69197a08fc3f686b501c60c2c6b04195831200ac2a784b10ace06541c08cf71b822ebc6e88c2702c206840d2836b002e147451541a5975e33dc0718dcf0d6a030c05684b1034a005c1548d5106a2293c83e8285065e14740ed84fc834b0ec41a9907c8343058406183b9002e0d6c6938836831300ac07984b11926062463081958a36262a0c4c0f3166230f40718c8f0d6a153c641802b19260a1c2b38565177e32442f781610fda0c2c19780030392165c64441818d6a0f443f4877b0a0e517a015c02b01e6157c5988c3d01c6323c35a86990fd2153c64185670aca2efc64885ef0616000c0ac87790b2232220acc7210d6a0f4413a402b8abe00aa06ac23f047a00ca015c02b0ace0e02015c5670f2600ac986815919e62eac2a78dbf011205842c888271b8900ae0ac8bab19e6038c06185651b9a0edc258802b1ace02b484a83d30772422400b835301a9056634c815903022d1c0c483b701e612c4244862f032a035c84a8b750772146c94a8016831306045c581590a9e06045a38b9d0e421ad41e887e912a2248400587790b222e8a0c0c6990aca030c2b383b70962004c22b8455050615ac1b5835f212a005c3c9851d015a1e8c51f41598d321fa42b280f319ea2eb499b9414829f0d7ca47411f978200cca0f8bbe81e7047c07984b114f2092c28e820881e7004c1dd80f30272001c39c938305160e44bb792e70ad504e61e98135802615da079c51b078a005c1dd83d307ae0e8c08f824b0962004c27c823b005205240798301097a07d40a58de728ce251c19385ed026a10bc22b81ad050611240e941358026001c0ac87390c6e0a0a08fc11f09665614056950f1a6a005c0ef83d306be121c0a7411f86d6077a080c4d9000503a634d905f0886246485240b1a77600ca04fc2bf26bd02662588fc3054a4032032c4b121e242ec152902a808f0f1c00b40238b52078a00fcbaf0d322eaa003c0071a6a12c400f809f279d007e01180071a6a02641e9801f0ff203a40098065005a0c6400b84810a46011c3b9828301621cac29840b1896248cc4f48fcb05ca0a949064065803e02641e980650ee2027e28e800680cb001c13f851d000e026400f83630ff20f4c3b787270b76011c31f87db00460f5400a80e90f72283427494ad00e21ffc031c3b9002d008e2938007800e02641ea83d3003e1fe4031802301b612041c587cb080e0692011c023013d018e011800701320f4c00f801300c600b42b5406380c6146495b877080c70dec25884290956078a011c09907aa007c003837b07a61fe407484b1002609fc024847f2b2207ec0f992e70d461c9c0328063051a2784080848501b5001e04c83d3003e1fe407484b1000e00b408f8135002e02c409c8773279e008c0f982070c7104e628d8006816304d400b811f000e00b404c83d3003e1fe4074848100461dcc058841e80471d44be08022826b007c3898006823f) (ReplayFast.packedGroup 6 0xac9c9909081c3044c037859f2fba30f41d5802b001603ac67a80f10fea03843db89db0f061e0428740e180de167cbee8c3d001603ac67a83c701c103ae39c801506ee33dc38680070056612a051c3770e7233ec38689c3000d01be0bc80a30e7201bc00340a3813e003c0e5406f86ee19ac7bf866b06ee002c080984b2f62186465b834d0169002e0bc8113079a1e4c3bd806f01e2028c3f48699075a06b405e82452cd21ce41bb87f9000e10bc33587310202612cbd893312d5a1dcc378871b09de25644a784f7155a202400586b30d6206dc1fe81d3079603ac06541d38496294c51c85992952337a0dbd385168106b608983ad00de028c3f4877b02f20f340d6873906ee1fe4003866b0e6200acc2597b10ee6339c3788cb10e3613bc4aa894f111e002c3598ce1036e30f4b8780170bfe59520dbcb47075a02cc26c8cd6835b01bc5a3824302260eb4051869919ea06b461e80c301660fac66b8ce109b2076c66641ad8f2601bc0d68113075a028c34c80f101e606dc1e29256836f077467a41ad86be0dac54840a399e602f41bb8739000e19ac080984b2f621bc465985a30c3230fc1a681b680df044c00a806f169233e412187e701463364063869d27a6168461f40a389b6005467c87e71692090c2ce8cd9108e031c34e93d3187d01be08980a30ef601bc00a800709ba338c0ea406f8d321fa408980a302f206b425885a10b3a1624a78895912ae211449381d300de13740f48acd0d9907a60de971683a72c845a080d52c2101be037865301024a2413f902080df30d4bc5806e835b044c05181790abe153407981d30486076c61a88c310220fac0d641db8fd2194c3658923126a53c20e9cb4516422cfca9b80d51686136c5a080c9066506b60d68cc481470e8c1d480a2824b255c49389551282194c3634113824a330404f8cbd03d2044c65c81251982074c04f8cbd198632fc59e80ab09be02cc65d4113824a33040e9809f197a330c65f8b3d0ca602ac061811315cd074e0928cc10b3e027c65e4125824a076c661412583de32ec65f8015197a2cf439c81d3024907be0ed81ef198507d6083800683b7076c7aa8c3283b711ec1d18015197a076c59e41ef967a005465e85ab031a30ca0f4c5a11865074e59e8cbf197a4efc1d183b5307e30ca0e5c0bd19f9048e67c800f0246074c2e793f71881003e04f800f0b5a3102007c12317b233e40078017025e072a007c09f05c2048c3c98cf90b52336c34d800e83c3136467240e1802e037609783530265027e09180bd013e33ec3f780dd1886030c0708bdb2a0e3d6476089051206241c053821b106a20fc410810106b6005c1b5861906a22f8465b82a9198503861ba824d013e02f409180dd1886030c67d8a451492091c9c28ec108d624144818907042a086c06f80e100ee219c4768941107e249c4b68ceb0e42187c29b81e90ace0fb43298c190f7a014420686cb0d5e184498881e083d30dd430c96e1100a005c1a78cb681bb02f404f80f303d203745ed41e9813e02f407981230fde091ca83890503d2005c3498353196e0d7c30c41e981e607942e280f102aa030442641e5878a0f4c0eec5bf002d037605e809f19f6048c1ba80dd1d26186465b866f069e07261e28016813f027c00b83c71d621fd42e280f10e2e16a44c587b701ae396205fc3c7269a089c0788a5d068d027e3f78123013e0d4c2d680bf0762573a099c6190a3a13f205fc353187e04cc31a835f03ba30d204fc123017e027c0458bb6813f0dd410585cb0b9230fc1d18c3300264e1448088a1013e164c61d409f83921dfca348387013e30c205fc1230046164c1ba85cb07461fbc06180bf296633ba0edd3bb197d04ce2058c3082472d2c05e8b4d0246171407885ad1642076c481883f120a20d400b83b103d207942e7803302660d4ca1141e58b5a2c845a487ed077a2cf4ba881e483d32d2c05e8b4d0b5a2c840ed8907124e2d240808b3f0ca61b2c34d81e58b522d020edcb490fda4f02091cb4b16921fb405e8b4d1d622c842e280f10b521c5c5a0898b2ea22cf205ec5c501e202f45a486990246076c07983c524ae0eb459e81df815a1f520edcb490e1e2c82091c0bd16962d2434c85c501e2005c37c83b30246169c590412381e6005c5a58b492516495c01683d3251218643298353167e1e7401940bd824602f467c81db024a16ac66d4125800e10bc34c82470e9e52e42e680c7085a156c9df846d0d5e1ac448180df075a182c32c886f024a24720edc0bd2f0e33e20e9c3750f3a001a05ec12303a6052c06080bd197e1dec1d6837d0b56336205ec3750296091c3f58699270a5a4c48189070f8624d441081db017a03ec03b80f30361076e12483a30f4103760a5816906c201dc06e87a483a7048c0e981df002e1be404581db2a0d077e091808b06d6077c079861883bf074c34c9507120e249c48189350fd61b2c36687410f861e6a0e9c5c501e22f5c0e98017078a0dac00980f30c320d4465983bf1099074e1d98a14824706346208c3f03a630d409183a300260ecc1d6801718660dacb279793176e087c618412383ca048c0ef801683cb4e1461f41df8df230fc0edc903120e24d44938ae2824730fc0e98c35048e1facb278bb72a0e2404483892703b6077c3a0873d06a230c41548c330ef6048c361841883bf)))) (q (q (ReplayFast.packedGroup 6 0x1ce38781a080a73b6c005403b812e054c19b837501e2014c01d8b7502021a64bb28e931a6a1994630403b80a601cc01d8d4f2cba060204ed64f002d00ee080828703023a4c01d8723192101ceb278e5c80a72ebc6e08d511ad6038c0b1945f020221fc7498053192501be126807306c900ee98d944d281500360068489002604042d0803b01ae0dd41f1800f0d1216da006c0150b3e004c08085a109be000c9c9815d06ea025c98e84030746003c1c8838b001a02c45c8801701861282007c4b1279d00361ba931d0746004c04b840308a64e4c00a8391071602c400b84a10186039a005c00b00de027a005c09f013a0034007800b0162005c05682510ff60054244803b0b420dd42b68453012e137498e9765182e0e8c09385291c0a12842a580c72c0e2c8204fc00d085e003c00a859f19f62d3467e81ab0fda168426f86b301ca310c5628cdc813b003400780150b3e027467d8b4d19fa1fb412184df09ba3374672839b01ca0c2a04ec06f001e002c0588017001a16842c480bd0df2167c0d484dd0cee30fc56684e080df003c00685890b42137c5a0800319b25e2c66a400d801a003c00580ad0b42027c04e806e813f003c00580ad0b3e027a02fc59d00bd027e5ed809d8b3a0dd402fc5630282017a006c007001e002c05880170b3e027c00686f901450036005800f0b3e027c04e800d014502762ce800e801b003c0058ef5015a02742e8800d018e1a74857400d82f2027400785a1001602c400b8343001902f60078015018a33e2058c3b92dd1028e67d80a70c6a2d32006c2430016003c2cf8013000e06a4b06809f2aa20034664814f19590036007800b013e004c2cf80810c6a33ec6598ce9001a523a04fc34b06a603f204ec00f002a167c5a48b4b169a2cfc32986991692003c00a8b4b0fda167c5a6809d124a248c4a089352c1e1d0a04ec6cb169100663768016801f027400c800b001e0eec1de83b90e72005c04f80a318861fc4070800702022f6c398866b2f6204bc675825d196d027e00780e1013e027400583bb074600645db80b117ad02ce33583850ae2025c179844c813f002c04e83b9002e0eec00787f906ee0064075866b2c4215943968619069a30c46598ec71675027600c809d017a027c1b3862c813f027c00c809d0f26002c05e80b3002e0ddc3fc983f07ba009411280f501f2057c5eb40f9802e002c05e80eb0f4613dc2b2819b0f1903d661f9787164103ae05e80e98e72001a059c019013a02f400280bd06e61ce46048006813f006404e974f017902760058019001e1ce41bb87f9014603a4c1f974f000a0f743f88c4317b6089c00980070592040465b86ed285a005a007c019013e003a00cc00b168e33cc00c83a307760ef461e8cf72f1602cc676859119ad006607c800b015a2d1c078809d187a030c84a83b1076e005c07580f5003103e667986990d3603ac00c85a919ad027600580ad01e203040aa81430b5616b42938595002e03e466b95ad19ee0ecc528400f99ea048c007401999ee003e04f81ca8017002c08980190b3e003c04e83751d52173c00b80e1072204145a38c3d19ea030c0818cb1020e0d3c16081012eca34d4a3390748207005c00981690c0a1c243d9830f0205041e00c859f0226002c04e80e1020a33cc6668cf50ca6003c2e783911d52005c1268375096232c41a782c10d0e0c3c78a8d3505ae05ac8db91f523e60a64203827f29fa5292082c09f02450386009873903e90276007859f00662f5c5ea809d176d003e2cf8f550416003c5ea40198016006407080f301160dd40a58e93093a001c3378739013e0f1454840e18032002c070803317ae2f545ed8ec7176d038600c801301c2001c08381cb19e9038600c81130e72027c0d48cf7168e33cc61e823f01861a649e940df849a0dd4258801326be05a432b84bf0fa20f741d183cb062a1b4c18981c726325bdc2388101015713e4050c14914aa1d0400340198b42002c00c80a10ac62f6a050c56300df00cc5eb81e3176e035406183eb09b62f4200cc00b00de02841b58375001a00cc00c8bb6814301bc0559393002a12c40058113263a037c050802b176d037e258800b005600ca050c1bd0ef612c40618909115219341c4406fa7260054258800b17b60dd498e802b87224f3a005c00b00de03ac0708cfd169a33ec67b87fb00260424170836b2dd25c1c62180c3005632dc1a88461014e29c41f189aa80570384005811300de03ac67e8cf7169a1fec084836b2e0e310c06181bd2dd20e8c25880130486292467d83cd291e33ac0b080a10056334c3298081275a10e40878f4d19ca103c20680df025a04a426d8a9d19ba035c34d905e8143002c070811300de33dc009810906d6523c6758161169a1fecb838c43018606f4b7483a30962090c67d83cd14e242bc08280a10d3602040728cdd03c2029a084c0e10016044c03780eb19fa33dc00b8109196e0d7c98e83cb01e60792084c0eb19fa33dc5a6824319f6118416080a70e5e224c26f85a1108a0624b0493b281c3002c03780eb0b3e33d46798b4702f2044c00980e1199a0734329863506be523c2d683530ae630f400b83ab078e042406540e180de167c078802b01c20f4c42640e1801601bc075859f19ea03840d683c7002e0d4c27f816c835b044c037859f2fba30f41d58b470186) (ReplayFast.packedGroup 6 0x147413d8ef5000e1554152880a808b09ec017801700ee011404d8525083501160178ef5002e011401c8a5a808b0114074827f005e3bd400b804b00923de40a2824d07ae11bc960817106d2064c1c883930b922a2c05d89992dc9012e0178ef501d2005c973804506d20f5c240828f05161ee49a795448093146c022c02f1dea005c20d803b827e13f418482a5211500e617b807a805f00e40a880390a4e00bc138827b04fe00e4170803b085e115c98e83130632550c163403b805e167c13d803b04fe00e40a392e70d56118c98e828b07460c64055402f807600bc22884ea80872f7c9e7402f807200ec0218d35011e10bc07882e10946550c22384e723ba0ebc05c802f07725912021c4eb007700ec1fe803904fe09ec138803b08ae1224170842f2ad234d42ae8043075e00ba021c31306320b1a01dc59d095600e427480f128e2002424482e108ce033c8ee403984f600e42288039012e00e402181e304fe115c2ae85db0de201dc09d842f05c209c422395430075010e01c842f05c21224ab4827f0bb61bc422b855d00ee04ec1388447004600ee936927300ee59b4887926524de46ac01d82610bba060c362875b0d5100eeb368ed5156500e601c803b008635dc02f404380724b9c231828b0076167c3558d77062d01063f686b52d6100ee2ce803989d600e42578039009200ec1bd80410a3e4c6433783b9072212642454041807200ec126804906f60c941dc839101a100ee292959125ce55bc19283d5051a16440eb4039891203c401c80ad2a1e0b842338e2f078a02a410c40398076122407882e10072119c8ee83af033a00ba01cc27f01e249cc170803904c2216444d803b02f2122403b873906b2119c069403baade4b9c01d8045290207cc056970706ba04d201dc03b25ce146c0c380f105d100ee973832503e60ee414580f104fe0b8401c82f510b622dc244867323b900a60ec939300a6030c2738043007600a4080801301e208fc00580311a2a206c41092fb120e012c14193cf0cd642bc142941126360104a838db68097002c244842f0186004c1e9827d0d4e29e41c1867907fa0a1403e804b26363da2029c0290186028c02980430076004c078823f00c20a0c1e98a79050a2a34005406189b2040433580f10016038c68a827d057a42bc569930c80a700a40ec8ae9008600ec01480f109b2014c0c680c309b236b403080b10202002c018819f2ee205b4c2540b1831a0ddc1ba836b06be15bc00b4061820242ba029c03b0052040406180f1261a42ba021c03b005210bc061801301e2076403b80b101f62074437805300c2373c1db80b308a2111c22c84d9261a417c82890b30086427c85282ad012e17744c982b1143a03da059c053014700a40ec8ae880c3014c03b80c301f6208c49580b1007600a40ec8ae9097a10bc00980f108a2111c22c84d9261a1b2c82f90511d96010c8528061082e16cc13d908880a7028c014805300ee0404078823f0016193433140a380a602c403b803b015a02cc0518d6a816708fca36800a80a702c401d8db701ca014c2c884e6816301dc01d80c301f6208448380b115a64f02058c029012e00a401d80f1020219acbd887f90e720764398827b001600c427f87730e3602cc18794810162590c09840b380ee030c07d881b25f6207c476818d020210bc22884470166370c6aa8d4d0a720d3452b904d1e3e426a059c0770186004cc1c931b01fe0a142bd91dc807700ec1e380170052008c097800b0746030c11f899f032100ee01d8029020203c43fa87b70f06262c08d403b8f6607649c9803a81630dc453940a380160276061823f01c634540f3881a807703c401481010fa900a621e80071466002c07180c3047e3454014803b104624acb7e84eb0b22014e6e783b701862a8c6e2403b8016015405d94148053030c00580e31e4a001a011c02306ea00c42e7803b0b920e44754800d01e2005c04b806f06ea0404bb28d3502da519c0144023804600c60068031011200cc005805301121ad401980e303c6309c3f486990b56514c5df4053834a5df2018c031007702ccba74031812e0dd40808e93100a05b4018964f002e0f2c579403186ea00ec08097651a6a025c4028e93001a03c40188c9518b618641a7801707721f52018c3750076025c080976502da34d44028013001a03c4217803100a6374c5d98d550186186485790b120ba3e741a7861112ee4132029c37502025d940938e93076e014c25a944280a70dd404b8101100a06345b58619069e0272018c097049a0dd401d81010366056cbb2816d1a6a049c009800d085e002c5d58dcf15d62bbc6e680e301860edc2aa84070062111411c80f72d7606e40dd811880770dd400680f1001600ec0568053013e028c6498baf02025d9409393cf050a4c6c43f884510462582051c09f015a002c35a809706ea040434c9765024e05b405180b1175a37dc7a240b18d32040400586b501e2202c32487030b0e4f3c8578df912420a1406192fb2822150a051c6b501e22cc4648880b0c92161c22593ce813f052c0604053807600340058053012e0dd4078842f0026040434c816d0c3246cc810928b00b2537c8c34053812e03c40808805015a507c00887d48077002c006803b00a6002c04b80f102022014a0f80111099014e005800d0076014c1ba81011d26)) (q (ReplayFast.packedGroup 6 0x5e9a047d63d002d02361688016810b0014899407f862a005a03ec0051f7101ee002912880eb00147dd4071800a4102034c005218d019e002916e80cb00148ad4061800a3f2202bc0052271014e002913c809f0014893404d800a4622025c00522b901260029176807f00148284035800a4582017c00522cd009e002825a804b09ec01a80270a1a001401f83db07b20f4c013815905c20ddc1af8375005e012401295450096147c3dd853f13fa0902012c0050c020b8432384fb004a0ecc0778110809300fc024851b0097001429289e68093056401f837507a600bc76c403f804e00fc21e8159004e0f4c053800501760ecc8b3403f82b2009c2cf80a70766001401383d30b3e029c02a869922cd00e60029186806b009c385402f800a1804170851d13ce14ac02782ea804f09ec01a802f02b21474013851b07a60f6c170864706be16ac06083c12b0a121a017c159006a009c28e83d907a6146c017403582b20b8401380390b4200d41ec8525007e0124374833904d101260ac8027006a080c1e98a92807f391c2824039804e00d410183db07b20f4c0ac82e10c8e0d7c06084fa806b009c2d083d3006a00e429485ab154e0ffc73084f109cd00e629483ff1cc214940334035804e0f4c1ec8159005e149c22d83d307b2023401785a106be16ac27381f11c8e107421084c6805f0b842bc81210c8e0d7c16b402782024e4c1e987d480430014826400f800a4612004d163000b003c0178009004e001403a80d6801f12cc004c4b1001200e42038ebf001e009c1708273005a06d4130885510be00d401f80210892402a01fc035085e013201ac02f007200240078027006a13ac23187fb04a2019432840358912002401c8407001e00fc04c8f96804300bc004800f004200147ea8feb0dae4012007c4b1001e00b401c400f809234d4007804b00ae018401a848900a5003e017800f00c200140858035091201244058771040242bc102875c80af003c0048061009607ac01382e1042d01360268026806b012c01a800f004e0b84233926e806b012c01c8273006a009c170851b036a098442a8883001e0124002850b00ae119c9029275235a19549354057805e009c17081f680870f5c1ea8064801f003c2448061009601240178005001205b408582010085003e00780610096012401382e12ad234d45e4400f80c201240348039005a0014017810b085e009c1ea8d3507ae0ee4007807100ad00e6017803880d3012c0048061203e10bc024802f004e0014016810b1a6a0f541eb83b9279e0196038938309d20054bb740618a3a0122029c4ad214d012e2938049805e0024002816d01b500fe7708026805f0dac013c027002e00bc28e8529007d00be0138017005e005c0028502807f00143ff402f800a150430c4027804e0f4c7a8802f0a3a055c3ea402f9ea2005c002803f015a543c017403f9ea2146c3ea402f853a0c0c178897e804f005c00283d30c8e147417740058092009c0178017000a0f4c01f40498a4a0012013c005005e009c29387fd002d00fe2938138805f0dac017403b82f20122017c0050a4a00140178527012500be0028407061a00e2013c12b000b00147a8802f002e009c01f803b060a012c94f8157054d012e1af8004807700fc01d8005005e3d440138157304d00fe01d8005005e005c7a8835f00960c0c2ec9511015a00fa025c02f0f5a00147a880270a5a5444056982680770014013802f0a3600ea01fc2a1054640da01dc51d1ea2005c2ec97cb054a26740799392805f0dac002c03f000a009c0048c81307e092cbee87cf005e059c20187a9253e551419d948d06d9001601d8027000a4a7c0b3803f8076009c01f817505690126011866e800b009c01c802d02ce00e401680272fa600142fb884c808b4d347b09670800b00b4be98273000a4c7405780bf01bd00fe28e803b804e00be049800902d9009e01383130a3a16041eb84811a6a4f3a013c3d3001205b453883d3005e009c217810102ca550a017c4b1007e009c217800903fa06d4130885b105a205401d80452d8621a4042804904e600ba024c97121a100be00496c3036a07f401f826110b62054217808510b2247c416926d12e200ba01fc41b049e48a201dc101004f009c20d8ef50075009e2588009007e06c40fe81b504c2216c41680490096119caa184330e9a18648538185004e00ccb0f8136809700240fe81b504c2216c45b84672a862a3c01381eb12963e72024c04900710116004900a807f00e4022803e8093001c0ca91dc808b03c42cf8762807f5504244800903fa06d4130885b116e19cc00b85d109d247741dc83d507ae01c201cc009012100be06c818b02dd002613d802f002e002403b813b008a00e469a800900ee04ec0178017008a00e417b82ff0a52157403b9097054a00fa022c02f008a005c0048077027601241028982809314a42dc4045801201dc09d802f002e106c2ae8095009202b450c80450f663e3c1e585ab2b0901260048077027600bc00b83d705fa0b942ae836909020192022c1d102e10026017801700ee09ec02280090092026ca75841a80930114004827104f600bc77a801700ee09fc024803904a6024c27e80d303da1ba418180cb233a1adc90a82c3242e0844034807f027a134426196650f4a0c3a024ca71008b0114294827f008a) (q (ReplayFast.packedGroup 6 0x404258801f00021a7401c400180260004141814d022d000604481010026000c13f84ff069a10bc03d800f0bae18cc48b885f04ce59fc00080490f8a1104033401f8202004c0018c95029a5ec41418c5b069a13fa00dc1010b7e000a00bc6990022040400c40118006001c0088017263a29c400d401da63a29c40038003003716fc02f803c802f004400387390016000c014801b002e0074337801f2fba17241c880bf0c320d3c62d401f8052325c6e793ff00ee0fd200ec0170022001c00f8002802f004400b866f003600a400387390016000c30c941f069e0074bee85c918b20e4405f401d992635440a5849c802f006c00387390016005cbee84131e5a14ca00dc01d0022006c3378003000e1be43c98029001612c40098039009a100c03b83f5191e4c3406680b28037004400380030036007e2df80888037005c34c801b0115007634c8011003312c401c40178052002c00e811e802300442b180170022167c07980070006006464b80dd18550066053800b01c6001cb7e8019125603542ea40178022158c00880f30006001c00f8055007a0d4c06e8133002e084c1a1401f802203cc00f81e300422eecbc5858b17fd008600180070df2002c32980410f822b8200fc6990037000c00384b106a60192008c0f3000e1ce400580e3000600a400e80a3002204342e585c9072202fc00d8c8f18b63c941a781fe803700a407980070016507c6348c61114a5bf2008c0f3001600740518029000e000c0088c8f048e0fd4500807700de316a008c003000e1be43f383b3005203cc005941f0d3231a409280410f8213ba006c34d0c3100160bc803080070564002931d03920e8c07e80150b3e002c001801f0d6a006c00887ed09be003426e80ed02f203540108b7b1aca038c1854021850e4fe45c88b9b0192171a00fcbb31ade027464b4011800a4c740088a71096203f400a802b00060014005931d039203f400a859f0042007a001c00500224c7400581c9074603f42cf802f09be137401683a1000602740568d628007318c00184ed18fd00be002931d14e2017c0038005263a004453884b101fa4f3c02180aa805b12c434c80388043167c07e80a7005a001c98e81c9003201dc2cf80a7002a0244203976f27060082016cbfd01022dea010c4b10b3e0a1c02980850d3610cc77493f90385007e05380070026002c35a86530032035400f827f2ede01f49c18075050e0ac432d8b7a803f12c4009828303e64b9c1458a5480331ad459b8bc501c6197200bcb330a9a32141f4805a80231744002c01101e200140168273002e09fc30c806b00f601840318059003e00642038067007201840368d35279e00843d58042803f09fc030840700ce00dc1f0827300f6016412a80f1001601ac03181c9074600b40268039036a192401480e30076025c086842f0046091cbbf842d0f2a0fcc0bf8c63060e22c40e281c0802303c4002802d04e6005c13f8649001603cc08080070e725dbc01d801f005e00cc01a806300222ddc5d983a7166500d612680931a6a065c4fe8a7880231ce400b806301be004476d8072805f0404003873901e6192400581790ae61dd401786dd16d500be1228179000e03c435a8c19006a02ec032401f81e22eac5d7801f16620edc76d802f00c62dd201dc00714661ce40058029003a028c01d977f04ca01540018d3100a224041d180631142318ca4c8591191500ee003873900fe01446344019811e00ca00bc0470fea01144c58016800b03c400280b50016001404680b901e2006439c8087006600ec0e4806301be015e1c880110072015c34c828716ed021e0788005011a002c05c80190c3200e40608245001e01ac3a083a30392018c04a82b902fa021c5d985a316ed021ec01869917222dec26c81bd010e2e6a060c0f1000a023405c801902f202ae009806b012202ac03181f30c4a06ba00cc00b000e008c1228019176a3bb45d840b98172011c078806a817303c400f8038811b0014005808d01e202d401480b9283e10bc014801301e2003c035828300f6072403b81110ab6104400183fd00cd02e60788097016b011c035409781e200e403581c902221a64647408d800e002c0718005011a507c3f7805507ea29d403b8089100a02e2046c0290cde01fe0e48063008e073a035c1df109900760718029000e0074a0f87ef14ea015200ecc691e5a323a002c0f1003a05e41268023002603cc04880a9033201ac25f8a79148e028411d807f000a0ca41aa88971106557c284809680d7068c07980a900c6094c53c808d034d007600580f1003a004c08080f30506001c97380a902f601ac0518351006a2dac0148c5a814700cc014811e806b1ad400385ef06a200d460c8f2d16d101ae52d8a4700c60a2a01ac00706a21704a0f8b62803b028c141801d0a461fe407885bd141e1db4a96806b0e4e06fc060401d816a1fe4322801d0069028e28e84572ade02d401ac7f90b7a1db439380a2804b09f40124027804e00d406540b9850654b405c4035886200d2060c4eb09d2100408e40939c02024a05fc2e1020502f617085d280bb0b840b94005800a017200bc643002d02e600282cc81670b840bb40b185c21202057c2e1022902b60028606815700147e340a39462005a04dc2e11cf502661708492812f0014600406d800a01b204ac017000a) (ReplayFast.packedGroup 5 0x962009400080050202001c00180091761000e003800502020004001801f016e02f430c400980121862003c0050056001a004c005002e000a003c00502021864002801f000a0404000800300660d3400c869900165f7400383b1025e12c4001800900d20ef404c828b015d002e002810100022ed405b8b6c800f00140808001164a02dc59a40058002000c003800500162eac00e80f30ac62ccc06e80328017001400380010962004c001800b0b7e1864019834f0cde2dac1eb849d26be34d405893ce8017001c002873900160004001851d01e62ccc06e8033049a0034b178bb30b9617241c88b77004202fc3c78b6b013600a2006c24d000614743e68005000203cc59983b100aa001c2588013069e2daca47806f26be195c215827f01521f4401380b1090a0282002c0070002000c002800d263a29c42df805f00650036002800d2fba004430c400d800a186400280070e72002c00084b100060d4c019866f001a052c04f849d00ad0036003800b000200340168005800e000400180f3000a167c98e83a30ac600cc1a980dd166e0ae459486f90ca61312002c0f300061474003873900160004002800f00220054019824d0b9617241c880bf003600843c7809b004600a45b78eb516e900a60c7800280472da475a8b62804303cc25880a9148d006e079800700062ca459881a1127a2c9200ac0f3000200140078011000e000c2f780dd165219d45984011800e1ce4005800100060d4c1a780330b9617241c880bf16d22d8c75a8b24801f03cc003800b001b029c5d78eb502210016258869900ca1a6407980070002000c1a9834f006600140378b690e1e2c92002c00301e612c428d805c800312c4009800300220004006859f002a4c7426f800514e20f8c3e4800f1b5a08d400bc3530045003e006859f0022137400084df000a1a6c6cc80150f921fb434a869100260f8c98e8a71085e12c4001800b0046090c1a988df0276013c00b80711e424f9403c86f5014a020a006c0110202000c010800f00220404001800d0045003e00d802900020044080800f2fba374c05b8d548037006c008802b8202000c010c5bf0045007e0bc80228037004408080030046003400580290002006c00f97dd283e324200fd41f1ba1006e008800b000204040a697b107de507c6a840018022004c00187930002005426f80050f921be400b83530061005e27f840300950016008931d14e2137c2588415007d00063c98011002e0004002801b011100063c98011000a0002007cc95029a3254bd88c5a8003005c04480290022)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36498 : (runProg 6 (evenMask 217) (s36498,get4 s36498 0) p36498).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1_H4_R1_H2_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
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
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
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
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z733 := (m.upC 14 0 [12, 30] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z736 := (m.upC 14 0 [10, 30] (by decide))
  have Z738 := (m.upC 14 0 [6, 30] (by decide))
  have Z739 := (m.upC 14 0 [6, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z746 := (m.upC 14 1 [15, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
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
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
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
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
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
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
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
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [50, 32] (by decide))
  have Z2517 := (m.upC 48 0 [50, 16] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2520 := (m.upC 48 0 [52, 16] (by decide))
  have Z2521 := (m.upC 48 0 [56, 32] (by decide))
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
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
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
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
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
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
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
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3894 := (m.poolC true [7] [16, 32] 0 1 (by decide))
  have Z3902 := (m.poolC true [13] [16, 32] 0 1 (by decide))
  have Z3922 := (m.poolC true [26] [16, 32] 0 1 (by decide))
  have Z3938 := (m.poolC true [37] [16, 32] 0 1 (by decide))
  have Z3950 := (m.poolC true [42] [16, 32] 0 1 (by decide))
  have Z3954 := (m.poolC true [44] [16, 32] 0 1 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4045 := (m.poolC true [7, 61] [16] 0 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4061 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4185 := (m.poolC true [13, 61] [16] 0 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4361 := (m.poolC true [22, 59] [16] 0 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4365 := (m.poolC true [22, 61] [16] 0 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4405 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4407 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4409 := (m.poolC true [25, 55] [16] 0 0 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4411 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [35, 47] [16] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4581 := (m.poolC true [35, 59] [16] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4709 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4711 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5967 := (m.poolC false [3, 18] [46] 0 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6111 := (m.poolC false [9, 20] [46] 0 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6175 := (m.poolC false [17, 20] [46] 0 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6185 := (m.poolC false [17, 27] [30] 0 0 (by decide))
  have Z6187 := (m.poolC false [17, 27] [46] 0 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6191 := (m.poolC false [17, 29] [46] 0 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6263 := (m.poolC false [18, 36] [46] 0 0 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6271 := (m.poolC false [18, 40] [46] 0 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6275 := (m.poolC false [18, 43] [46] 0 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6331 := (m.poolC false [20, 43] [46] 0 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6431 := (m.poolC false [24, 43] [46] 0 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6463 := (m.poolC false [27, 36] [46] 0 0 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6471 := (m.poolC false [27, 40] [46] 0 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6475 := (m.poolC false [27, 43] [46] 0 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6515 := (m.poolC false [29, 43] [46] 0 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 36] [30] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6681 := (m.poolC false [43, 53] [30] 0 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h22 h44 h82 h84 h86 h88 h96 h104 h106 h110
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u24 := (R u88 Z1182 88)
  have u87 := (R u96 (R u88 (R u84 Z1213 84) 88) 96)
  have u72 := (R u96 (R u88 (R u84 Z1225 84) 88) 96)
  have u120 := (R u96 (R u88 (R u84 Z1226 84) 88) 96)
  have u32 := (R u96 Z1606 96)
  have u40 := (R u104 Z2030 104)
  have u42 := (R u106 Z2136 106)
  have u46 := (R u110 Z2348 110)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u95 := (R u127 (R u96 (R u79 Z1589 79) 96) 127)
  have good : Claims4 f s36498 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3319,Z6837,(R u1 Z3 1)⟩,⟨Z714,Z4170,Z7589,Z714⟩,⟨(R u106 Z1755 106),Z5017,(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R u113 Z2537 113),(R Z6012 u44 44),(R u113 Z2537 113),(R u113 Z2537 113)⟩⟩,⟨⟨Z159,Z3543,Z6973,Z159⟩,⟨(R u84 Z1016 84),Z4452,(R Z7810 u44 44),(R u84 Z1016 84)⟩,⟨Z1919,Z5171,Z1919,Z1919⟩,⟨(R u113 Z2738 113),(R Z6199 u82 82),(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z3758,Z7120,(R (R Z379 u24 24) u40 40)⟩,⟨Z1304,(R Z4728 u120 120),Z1304,Z1304⟩,⟨(R u106 Z2113 106),Z5517,(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨(R Z2990 u42 42),Z6488,(R Z2990 u42 42),(R Z2990 u42 42)⟩⟩,⟨⟨Z576,(R (R Z3992 u72 72) u87 87),(R (R Z7278 u44 44) u82 82),Z576⟩,⟨Z1464,(R (R Z4865 u72 72) u120 120),Z1464,Z1464⟩,⟨(R u110 Z2326 110),Z5778,(R u110 Z2326 110),(R u110 Z2326 110)⟩,⟨(R u127 Z3151 127),Z6707,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3395,(R Z6876 u44 44),(R u65 Z27 65)⟩,⟨(R u15 Z739 15),(R Z4324 u87 87),Z7642,(R u15 Z739 15)⟩,⟨Z1798,Z5050,Z1798,Z1798⟩,⟨(R u113 Z2570 113),Z6064,(R u113 Z2570 113),(R u113 Z2570 113)⟩⟩,⟨⟨(R u1 Z201 1),Z3589,(R Z7004 u44 44),(R u1 Z201 1)⟩,⟨(R u22 Z1093 22),Z4506,(R u22 Z1093 22),(R u22 Z1093 22)⟩,⟨(R u110 Z1955 110),(R Z5423 u87 87),(R u110 Z1955 110),(R u110 Z1955 110)⟩,⟨(R Z2800 u120 120),Z6248,(R Z2800 u120 120),(R Z2800 u120 120)⟩⟩,⟨⟨(R u65 Z450 65),Z3826,Z7171,(R u65 Z450 65)⟩,⟨(R Z1338 u82 82),(R (R Z4753 u72 72) u87 87),(R Z1338 u82 82),(R Z1338 u82 82)⟩,⟨(R u106 Z2177 106),Z5558,(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R u63 Z3024 63),Z6537,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z605,(R Z4034 u72 72),Z7344,Z605⟩,⟨(R Z1499 u95 95),(R Z4893 u72 72),(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨(R u110 (R u106 Z2387 106) 110),Z5809,(R u110 (R u106 Z2387 106) 110),(R u110 (R u106 Z2387 106) 110)⟩,⟨(R Z3201 u46 46),Z6729,(R Z3201 u46 46),(R Z3201 u46 46)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3454,(R Z6905 u82 82),(R u1 Z44 1)⟩,⟨(R u15 Z762 15),(R Z4363 u87 87),(R Z7692 u44 44),(R u15 Z762 15)⟩,⟨Z1848,(R Z5100 u87 87),Z1848,Z1848⟩,⟨(R u113 Z2633 113),Z6108,(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨(R u22 Z259 22),Z3647,(R Z7043 u82 82),(R u22 Z259 22)⟩,⟨Z1236,Z4608,Z1236,Z1236⟩,⟨Z1990,(R Z5452 u87 87),Z1990,Z1990⟩,⟨(R (R Z2855 u87 87) u120 120),Z6304,(R (R Z2855 u87 87) u120 120),(R (R Z2855 u87 87) u120 120)⟩⟩,⟨⟨(R u106 Z489 106),Z3860,(R Z7215 u82 82),(R u106 Z489 106)⟩,⟨(R Z1388 u95 95),(R (R Z4804 u72 72) u87 87),(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨Z2235,Z5620,Z2235,Z2235⟩,⟨Z3086,Z6580,Z3086,Z3086⟩⟩,⟨⟨(R u15 Z630 15),Z4068,Z7422,(R u15 Z630 15)⟩,⟨Z1533,(R Z4918 u120 120),Z1533,Z1533⟩,⟨(R u127 (R u79 Z2446 79) 127),Z5859,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 Z3237 63),(R Z6753 u82 82),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3500,Z6933,(R u1 Z104 1)⟩,⟨(R Z888 u20 20),Z4405,Z7733,(R Z888 u20 20)⟩,⟨Z1874,Z5134,Z1874,Z1874⟩,⟨(R u84 Z2682 84),(R Z6152 u44 44),(R u84 Z2682 84),(R u84 Z2682 84)⟩⟩,⟨⟨(R u15 Z305 15),Z3697,Z7081,(R u15 Z305 15)⟩,⟨Z1288,(R Z4700 u120 120),Z1288,Z1288⟩,⟨(R (R u104 Z2077 104) u120 120),(R Z5484 u87 87),(R (R u104 Z2077 104) u120 120),(R (R u104 Z2077 104) u120 120)⟩,⟨Z2935,Z6440,Z2935,Z2935⟩⟩,⟨⟨(R u15 Z519 15),Z3882,(R Z7239 u82 82),(R u15 Z519 15)⟩,⟨(R u96 Z1426 96),(R Z4825 u72 72),(R u96 Z1426 96),(R u96 Z1426 96)⟩,⟨(R u106 Z2280 106),Z5676,(R u106 Z2280 106),(R u106 Z2280 106)⟩,⟨Z3113,Z6628,Z3113,Z3113⟩⟩,⟨⟨Z692,Z4116,Z7458,Z692⟩,⟨(R u49 (R u1 Z1669 1) 49),Z4970,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2518 49),Z5959,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3260 127),Z6782,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3326,Z6842,(R u1 Z9 1)⟩,⟨Z718,(R Z4178 u120 120),(R Z7600 u44 44),Z718⟩,⟨Z1765,Z5024,Z1765,Z1765⟩,⟨(R u49 Z2542 49),Z6024,(R u49 Z2542 49),(R u49 Z2542 49)⟩⟩,⟨⟨(R Z167 u20 20),Z3564,Z6980,(R Z167 u20 20)⟩,⟨Z1049,(R Z4460 u120 120),(R Z7846 u44 44),Z1049⟩,⟨Z1924,Z5183,Z1924,Z1924⟩,⟨(R u113 Z2745 113),(R Z6211 u82 82),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u1 Z414 1),Z3762,Z7127,(R u1 Z414 1)⟩,⟨Z1308,(R (R Z4736 u72 72) u87 87),Z1308,Z1308⟩,⟨(R u106 Z2165 106),(R Z5529 u120 120),(R u106 Z2165 106),(R u106 Z2165 106)⟩,⟨(R u106 Z2997 106),Z6496,(R u106 Z2997 106),(R u106 Z2997 106)⟩⟩,⟨⟨(R Z587 u44 44),(R Z4000 u72 72),(R (R Z7286 u44 44) u82 82),(R Z587 u44 44)⟩,⟨Z1471,(R Z4871 u72 72),Z1471,Z1471⟩,⟨(R u110 (R u106 Z2375 106) 110),(R Z5783 u120 120),(R u110 (R u106 Z2375 106) 110),(R u110 (R u106 Z2375 106) 110)⟩,⟨(R u127 Z3163 127),Z6713,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3412,Z6886,(R u65 Z31 65)⟩,⟨(R u79 Z744 79),(R Z4336 u87 87),Z7651,(R u79 Z744 79)⟩,⟨Z1814,(R Z5054 u120 120),Z1814,Z1814⟩,⟨(R Z2593 u82 82),Z6079,(R Z2593 u82 82),(R Z2593 u82 82)⟩⟩,⟨⟨(R u65 Z221 65),Z3595,Z7013,(R u65 Z221 65)⟩,⟨(R (R u22 Z1098 22) u24 24),Z4568,(R (R u22 Z1098 22) u24 24),(R (R u22 Z1098 22) u24 24)⟩,⟨Z1960,(R Z5429 u87 87),Z1960,Z1960⟩,⟨(R Z2804 u86 86),Z6260,(R Z2804 u86 86),(R Z2804 u86 86)⟩⟩,⟨⟨Z460,Z3830,(R (R Z7183 u44 44) u82 82),Z460⟩,⟨Z1343,(R Z4758 u72 72),Z1343,Z1343⟩,⟨(R u110 (R u106 Z2181 106) 110),Z5573,(R u110 (R u106 Z2181 106) 110),(R u110 (R u106 Z2181 106) 110)⟩,⟨(R u127 Z3049 127),Z6548,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z611,(R Z4042 u72 72),Z7354,Z611⟩,⟨Z1507,(R Z4897 u72 72),Z1507,Z1507⟩,⟨(R u110 (R u106 Z2391 106) 110),Z5813,(R u110 (R u106 Z2391 106) 110),(R u110 (R u106 Z2391 106) 110)⟩,⟨Z3212,Z6735,Z3212,Z3212⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3460,(R Z6909 u82 82),(R u65 Z65 65)⟩,⟨(R u79 Z785 79),(R Z4367 u87 87),(R Z7700 u44 44),(R u79 Z785 79)⟩,⟨Z1852,Z5106,Z1852,Z1852⟩,⟨Z2647,Z6123,Z2647,Z2647⟩⟩,⟨⟨(R u22 Z267 22),Z3661,(R Z7050 u82 82),(R u22 Z267 22)⟩,⟨Z1260,Z4618,Z1260,Z1260⟩,⟨(R u104 Z2004 104),(R Z5467 u87 87),(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R Z2881 u24 24),(R Z6331 u44 44),(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨Z497,Z3864,(R (R Z7222 u44 44) u82 82),Z497⟩,⟨(R Z1393 u95 95),(R (R (R Z4810 u72 72) u87 87) u120 120),(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨Z2240,Z5631,Z2240,Z2240⟩,⟨(R Z3095 u44 44),Z6592,(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨(R u15 Z634 15),Z4076,Z7432,(R u15 Z634 15)⟩,⟨(R u96 Z1542 96),(R Z4953 u87 87),(R u96 Z1542 96),(R u96 Z1542 96)⟩,⟨(R (R (R Z2476 u40 40) u44 44) u46 46),(R Z5867 u120 120),(R (R (R Z2476 u40 40) u44 44) u46 46),(R (R (R Z2476 u40 40) u44 44) u46 46)⟩,⟨(R u63 Z3243 63),(R (R Z6759 u44 44) u82 82),(R u63 Z3243 63),(R u63 Z3243 63)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3517,Z6937,(R u65 Z118 65)⟩,⟨(R u84 Z951 84),(R Z4409 u120 120),Z7745,(R u84 Z951 84)⟩,⟨Z1891,Z5153,Z1891,Z1891⟩,⟨(R u84 Z2689 84),Z6168,(R u84 Z2689 84),(R u84 Z2689 84)⟩⟩,⟨⟨(R u15 Z315 15),Z3706,Z7098,(R u15 Z315 15)⟩,⟨Z1292,Z4708,Z1292,Z1292⟩,⟨(R (R u104 (R Z2081 u72 72) 104) u120 120),(R (R Z5496 u87 87) u120 120),(R (R u104 (R Z2081 u72 72) 104) u120 120),(R (R u104 (R Z2081 u72 72) 104) u120 120)⟩,⟨(R u113 Z2947 113),Z6456,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u79 Z544 79),Z3886,(R Z7247 u82 82),(R u79 Z544 79)⟩,⟨Z1430,(R Z4834 u72 72),Z1430,Z1430⟩,⟨(R u106 Z2284 106),Z5703,(R u106 Z2284 106),(R u106 Z2284 106)⟩,⟨Z3117,Z6664,Z3117,Z3117⟩⟩,⟨⟨(R Z696 u46 46),(R Z4132 u87 87),(R Z7481 u44 44),(R Z696 u46 46)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z4976 u120 120),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2525 113),Z5967,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u63 Z3266 63),Z6807,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3352,Z6850,(R u65 Z19 65)⟩,⟨(R u15 Z730 15),Z4185,Z7631,(R u15 Z730 15)⟩,⟨Z1785,Z5028,Z1785,Z1785⟩,⟨(R u49 Z2546 49),Z6032,(R u49 Z2546 49),(R u49 Z2546 49)⟩⟩,⟨⟨(R u84 Z181 84),Z3577,(R Z6987 u44 44),(R u84 Z181 84)⟩,⟨(R Z1074 u86 86),Z4474,(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z1943,Z5188,Z1943,Z1943⟩,⟨(R u22 Z2757 22),(R Z6223 u82 82),(R u22 Z2757 22),(R u22 Z2757 22)⟩⟩,⟨⟨Z429,Z3771,Z7135,Z429⟩,⟨Z1318,(R Z4741 u72 72),Z1318,Z1318⟩,⟨(R u110 (R u106 Z2169 106) 110),Z5547,(R u110 (R u106 Z2169 106) 110),(R u110 (R u106 Z2169 106) 110)⟩,⟨(R u106 Z3005 106),(R Z6515 u44 44),(R u106 Z3005 106),(R u106 Z3005 106)⟩⟩,⟨⟨(R Z591 u44 44),(R Z4012 u72 72),Z7294,(R Z591 u44 44)⟩,⟨Z1481,(R Z4875 u72 72),Z1481,Z1481⟩,⟨(R u110 (R u106 Z2379 106) 110),(R Z5787 u120 120),(R u110 (R u106 Z2379 106) 110),(R u110 (R u106 Z2379 106) 110)⟩,⟨Z3175,Z6718,Z3175,Z3175⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3432,Z6891,(R u1 Z36 1)⟩,⟨(R u79 Z750 79),(R Z4350 u87 87),(R Z7673 u44 44),(R u79 Z750 79)⟩,⟨Z1821,(R Z5089 u87 87),Z1821,Z1821⟩,⟨(R u49 Z2597 49),Z6091,(R u49 Z2597 49),(R u49 Z2597 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3632,(R Z7030 u44 44),(R u65 Z232 65)⟩,⟨Z1141,(R Z4580 u120 120),Z1141,Z1141⟩,⟨(R u110 (R u104 Z1964 104) 110),(R Z5439 u87 87),(R u110 (R u104 Z1964 104) 110),(R u110 (R u104 Z1964 104) 110)⟩,⟨(R u63 Z2811 63),Z6272,(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨Z476,Z3842,(R Z7191 u82 82),Z476⟩,⟨Z1356,(R Z4764 u72 72),Z1356,Z1356⟩,⟨Z2203,Z5582,Z2203,Z2203⟩,⟨(R u127 Z3057 127),Z6560,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z615,(R Z4047 u72 72),(R Z7389 u44 44),Z615⟩,⟨(R u22 Z1517 22),(R (R Z4901 u72 72) u120 120),(R u22 Z1517 22),(R u22 Z1517 22)⟩,⟨(R u110 Z2398 110),Z5828,(R u110 Z2398 110),(R u110 Z2398 110)⟩,⟨Z3221,(R Z6743 u44 44),Z3221,Z3221⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3465,(R Z6915 u82 82),(R Z87 u82 82)⟩,⟨(R u96 (R u79 Z794 79) 96),Z4374,Z7710,(R u96 (R u79 Z794 79) 96)⟩,⟨(R u104 Z1857 104),(R Z5112 u120 120),(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨Z2661,Z6132,Z2661,Z2661⟩⟩,⟨⟨(R (R Z294 u72 72) u86 86),Z3668,Z7058,(R (R Z294 u72 72) u86 86)⟩,⟨Z1267,Z4646,Z1267,Z1267⟩,⟨(R u104 Z2010 104),(R Z5471 u87 87),(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R (R Z2885 u24 24) u40 40),Z6347,(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩⟩,⟨⟨(R u106 Z501 106),Z3874,(R Z7227 u82 82),(R u106 Z501 106)⟩,⟨Z1404,(R Z4814 u72 72),Z1404,Z1404⟩,⟨(R u106 Z2271 106),Z5649,(R u106 Z2271 106),(R u106 Z2271 106)⟩,⟨Z3100,Z6600,Z3100,Z3100⟩⟩,⟨⟨(R u79 Z656 79),Z4098,(R Z7439 u44 44),(R u79 Z656 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z4958 u87 87),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u110 (R u104 Z2491 104) 110),Z5871,(R u110 (R u104 Z2491 104) 110),(R u110 (R u104 Z2491 104) 110)⟩,⟨(R u127 Z3249 127),Z6764,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3531,Z6944,(R u65 Z129 65)⟩,⟨(R u88 (R u84 Z1002 84) 88),Z4418,(R Z7762 u44 44),(R u88 (R u84 Z1002 84) 88)⟩,⟨Z1896,Z5157,Z1896,Z1896⟩,⟨(R u49 Z2706 49),(R Z6184 u82 82),(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R u79 Z344 79),Z3724,Z7105,(R u79 Z344 79)⟩,⟨Z1296,(R Z4712 u120 120),Z1296,Z1296⟩,⟨Z2096,(R Z5501 u87 87),Z2096,Z2096⟩,⟨Z2965,Z6464,Z2965,Z2965⟩⟩,⟨⟨(R u79 Z555 79),Z3938,(R Z7254 u82 82),(R u79 Z555 79)⟩,⟨(R u84 Z1434 84),(R Z4840 u72 72),(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨Z2288,Z5707,Z2288,Z2288⟩,⟨Z3121,(R Z6679 u44 44),Z3121,Z3121⟩⟩,⟨⟨(R u110 Z704 110),Z4140,(R Z7573 u44 44),(R u110 Z704 110)⟩,⟨Z1712,(R Z4988 u120 120),Z1712,Z1712⟩,⟨(R u113 Z2529 113),Z5988,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u63 Z3272 63),(R Z6824 u44 44),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3380,Z6860,(R u65 Z23 65)⟩,⟨(R u15 Z734 15),(R Z4316 u87 87),Z7635,(R u15 Z734 15)⟩,⟨Z1789,(R Z5044 u120 120),Z1789,Z1789⟩,⟨(R u49 Z2550 49),Z6043,(R u49 Z2550 49),(R u49 Z2550 49)⟩⟩,⟨⟨(R Z189 u72 72),Z3582,Z6992,(R Z189 u72 72)⟩,⟨(R u22 Z1083 22),Z4498,(R u22 Z1083 22),(R u22 Z1083 22)⟩,⟨(R u104 Z1951 104),Z5192,(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨(R u22 Z2768 22),(R Z6231 u82 82),(R u22 Z2768 22),(R u22 Z2768 22)⟩⟩,⟨⟨(R u65 Z441 65),Z3794,Z7149,(R u65 Z441 65)⟩,⟨Z1333,(R Z4747 u72 72),Z1333,Z1333⟩,⟨(R u110 (R u106 Z2173 106) 110),Z5554,(R u110 (R u106 Z2173 106) 110),(R u110 (R u106 Z2173 106) 110)⟩,⟨Z3013,Z6531,Z3013,Z3013⟩⟩,⟨⟨Z600,(R Z4026 u72 72),Z7298,Z600⟩,⟨(R Z1494 u95 95),(R Z4881 u72 72),(R Z1494 u95 95),(R Z1494 u95 95)⟩,⟨(R u110 Z2383 110),Z5795,(R u110 Z2383 110),(R u110 Z2383 110)⟩,⟨Z3195,Z6722,Z3195,Z3195⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3437,Z6900,(R u1 Z40 1)⟩,⟨(R (R u79 Z757 79) u95 95),(R (R Z4358 u87 87) u120 120),Z7685,(R (R u79 Z757 79) u95 95)⟩,⟨(R (R Z1843 u40 40) u44 44),(R Z5094 u87 87),(R (R Z1843 u40 40) u44 44),(R (R Z1843 u40 40) u44 44)⟩,⟨(R u113 Z2622 113),Z6100,(R u113 Z2622 113),(R u113 Z2622 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3641,(R Z7038 u82 82),(R u65 Z239 65)⟩,⟨(R Z1151 u24 24),Z4600,(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨Z1969,(R Z5444 u87 87),Z1969,Z1969⟩,⟨(R u63 Z2821 63),Z6284,(R u63 Z2821 63),(R u63 Z2821 63)⟩⟩,⟨⟨(R Z483 u42 42),Z3849,(R (R Z7197 u44 44) u82 82),(R Z483 u42 42)⟩,⟨Z1370,(R (R Z4799 u72 72) u87 87),Z1370,Z1370⟩,⟨(R Z2214 u44 44),Z5586,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3071,Z6568,Z3071,Z3071⟩⟩,⟨⟨(R u15 Z619 15),(R Z4062 u87 87),Z7412,(R u15 Z619 15)⟩,⟨(R u96 Z1527 96),Z4907,(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z5835 u120 120),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3232 63),(R Z6748 u82 82),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3493,Z6921,(R u1 Z91 1)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4388,(R Z7726 u44 44),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u104 Z1863 104),Z5123,(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨(R Z2671 u20 20),Z6140,(R Z2671 u20 20),(R Z2671 u20 20)⟩⟩,⟨⟨(R Z298 u86 86),Z3680,Z7071,(R Z298 u86 86)⟩,⟨Z1283,Z4688,Z1283,Z1283⟩,⟨(R u104 Z2057 104),(R (R Z5478 u87 87) u120 120),(R u104 Z2057 104),(R u104 Z2057 104)⟩,⟨(R u49 Z2926 49),Z6412,(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨Z506,Z3878,(R Z7235 u82 82),Z506⟩,⟨(R (R Z1420 u20 20) u32 32),(R Z4821 u72 72),(R (R Z1420 u20 20) u32 32),(R (R Z1420 u20 20) u32 32)⟩,⟨Z2275,Z5667,Z2275,Z2275⟩,⟨Z3108,(R Z6612 u44 44),Z3108,Z3108⟩⟩,⟨⟨Z671,Z4108,(R Z7448 u44 44),Z671⟩,⟨(R u96 (R u88 Z1649 88) 96),(R Z4964 u87 87),(R u96 (R u88 Z1649 88) 96),(R u96 (R u88 Z1649 88) 96)⟩,⟨(R u49 Z2511 49),Z5918,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3254 127),(R Z6774 u44 44),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨Z146,Z3538,Z6969,Z146⟩,⟨(R u84 Z1006 84),Z4430,(R Z7789 u44 44),(R u84 Z1006 84)⟩,⟨Z1906,(R Z5162 u120 120),Z1906,Z1906⟩,⟨(R u113 Z2727 113),(R Z6191 u82 82),(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨(R Z375 u40 40),Z3738,Z7116,(R Z375 u40 40)⟩,⟨Z1300,Z4720,Z1300,Z1300⟩,⟨(R Z2107 u42 42),(R (R Z5506 u87 87) u120 120),(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨Z2978,(R Z6476 u44 44),Z2978,Z2978⟩⟩,⟨⟨Z565,(R Z3976 u72 72),(R Z7262 u82 82),Z565⟩,⟨(R u96 Z1439 96),(R Z4847 u72 72),(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨Z2314,Z5759,Z2314,Z2314⟩,⟨(R u63 Z3127 63),(R Z6684 u44 44),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z708,Z4152,Z7578,Z708⟩,⟨(R Z1736 u42 42),(R Z4999 u120 120),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u113 Z2533 113),Z6000,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u127 (R u96 Z3297 96) 127),Z6831,(R u127 (R u96 Z3297 96) 127),(R u127 (R u96 Z3297 96) 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3320,Z6838,(R u1 Z4 1)⟩,⟨(R u110 Z715 110),Z4172,(R Z7592 u44 44),(R u110 Z715 110)⟩,⟨(R u106 Z1756 106),(R Z5018 u120 120),(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨(R u113 Z2538 113),Z6019,(R u113 Z2538 113),(R u113 Z2538 113)⟩⟩,⟨⟨(R Z164 u20 20),Z3553,Z6974,(R Z164 u20 20)⟩,⟨(R u84 (R Z1020 u82 82) 84),Z4454,Z7815,(R u84 (R Z1020 u82 82) 84)⟩,⟨Z1920,Z5179,Z1920,Z1920⟩,⟨(R u113 Z2739 113),(R Z6200 u82 82),(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨Z406,Z3759,(R Z7123 u44 44),Z406⟩,⟨Z1305,Z4730,Z1305,Z1305⟩,⟨Z2135,(R Z5518 u120 120),Z2135,Z2135⟩,⟨(R Z2991 u42 42),Z6491,(R Z2991 u42 42),(R Z2991 u42 42)⟩⟩,⟨⟨Z577,(R Z3994 u72 72),(R Z7281 u82 82),Z577⟩,⟨Z1465,(R Z4866 u72 72),Z1465,Z1465⟩,⟨(R u110 Z2329 110),Z5779,(R u110 Z2329 110),(R u110 Z2329 110)⟩,⟨(R u127 Z3152 127),Z6708,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3397,(R Z6877 u44 44),(R u65 Z28 65)⟩,⟨(R u15 Z741 15),(R Z4330 u87 87),Z7644,(R u15 Z741 15)⟩,⟨Z1809,(R Z5051 u120 120),Z1809,Z1809⟩,⟨(R u113 Z2572 113),Z6067,(R u113 Z2572 113),(R u113 Z2572 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3591,Z7006,(R u1 Z206 1)⟩,⟨(R u22 Z1094 22),Z4508,(R u22 Z1094 22),(R u22 Z1094 22)⟩,⟨Z1957,(R Z5425 u87 87),Z1957,Z1957⟩,⟨(R (R Z2801 u86 86) u120 120),Z6252,(R (R Z2801 u86 86) u120 120),(R (R Z2801 u86 86) u120 120)⟩⟩,⟨⟨(R u65 Z452 65),Z3827,Z7172,(R u65 Z452 65)⟩,⟨(R Z1339 u82 82),(R Z4754 u72 72),(R Z1339 u82 82),(R Z1339 u82 82)⟩,⟨(R u106 Z2178 106),Z5561,(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨(R u63 Z3025 63),Z6539,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z606,(R Z4036 u72 72),(R Z7348 u44 44),Z606⟩,⟨Z1500,(R Z4894 u72 72),Z1500,Z1500⟩,⟨(R u110 Z2388 110),Z5810,(R u110 Z2388 110),(R u110 Z2388 110)⟩,⟨(R Z3203 u46 46),Z6730,(R Z3203 u46 46),(R Z3203 u46 46)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3455,(R Z6906 u82 82),(R u1 Z45 1)⟩,⟨(R u15 Z763 15),(R Z4364 u87 87),Z7694,(R u15 Z763 15)⟩,⟨(R u104 Z1849 104),(R Z5101 u87 87),(R u104 Z1849 104),(R u104 Z1849 104)⟩,⟨(R u113 Z2634 113),Z6111,(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨(R u22 Z261 22),Z3649,(R Z7045 u82 82),(R u22 Z261 22)⟩,⟨Z1239,(R Z4610 u120 120),Z1239,Z1239⟩,⟨Z1993,(R Z5453 u87 87),Z1993,Z1993⟩,⟨Z2860,Z6311,Z2860,Z2860⟩⟩,⟨⟨(R u106 Z492 106),Z3861,(R Z7216 u82 82),(R u106 Z492 106)⟩,⟨(R Z1389 u95 95),(R (R Z4805 u72 72) u87 87),(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨Z2236,Z5621,Z2236,Z2236⟩,⟨(R Z3092 u44 44),(R Z6583 u44 44),(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨(R u15 Z631 15),Z4070,Z7423,(R u15 Z631 15)⟩,⟨Z1536,Z4919,Z1536,Z1536⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z5861 u120 120),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 Z3238 63),(R Z6754 u82 82),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3503,Z6934,(R u65 Z115 65)⟩,⟨Z917,Z4406,Z7735,Z917⟩,⟨Z1879,(R Z5135 u120 120),Z1879,Z1879⟩,⟨(R u84 Z2683 84),Z6159,(R u84 Z2683 84),(R u84 Z2683 84)⟩⟩,⟨⟨(R u15 Z308 15),Z3699,Z7095,(R u15 Z308 15)⟩,⟨Z1289,Z4702,Z1289,Z1289⟩,⟨(R u104 (R Z2078 u72 72) 104),(R Z5486 u87 87),(R u104 (R Z2078 u72 72) 104),(R u104 (R Z2078 u72 72) 104)⟩,⟨(R u113 Z2940 113),Z6448,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u15 Z531 15),Z3883,(R (R Z7243 u44 44) u82 82),(R u15 Z531 15)⟩,⟨(R u96 Z1427 96),(R Z4828 u72 72),(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨(R u106 Z2281 106),(R Z5677 u120 120),(R u106 Z2281 106),(R u106 Z2281 106)⟩,⟨Z3114,(R Z6655 u44 44),Z3114,Z3114⟩⟩,⟨⟨(R Z693 u46 46),Z4118,Z7459,(R Z693 u46 46)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z4973,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2520 49),Z5960,(R u49 Z2520 49),(R u49 Z2520 49)⟩,⟨(R u127 (R Z3263 u95 95) 127),Z6783,(R u127 (R Z3263 u95 95) 127),(R u127 (R Z3263 u95 95) 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3327,(R Z6843 u44 44),(R u1 Z12 1)⟩,⟨(R u15 Z726 15),(R Z4180 u120 120),(R Z7618 u44 44),(R u15 Z726 15)⟩,⟨Z1770,Z5025,Z1770,Z1770⟩,⟨(R u49 Z2543 49),Z6027,(R u49 Z2543 49),(R u49 Z2543 49)⟩⟩,⟨⟨(R u84 Z175 84),Z3572,Z6981,(R u84 Z175 84)⟩,⟨(R (R Z1070 u86 86) u87 87),Z4464,(R Z7848 u44 44),(R (R Z1070 u86 86) u87 87)⟩,⟨Z1930,(R Z5184 u120 120),Z1930,Z1930⟩,⟨Z2750,(R Z6212 u82 82),Z2750,Z2750⟩⟩,⟨⟨(R u1 Z415 1),Z3763,Z7129,(R u1 Z415 1)⟩,⟨Z1311,(R Z4737 u72 72),Z1311,Z1311⟩,⟨(R u106 Z2166 106),Z5530,(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨Z3002,Z6500,Z3002,Z3002⟩⟩,⟨⟨(R Z588 u44 44),(R Z4002 u72 72),(R Z7290 u82 82),(R Z588 u44 44)⟩,⟨Z1478,(R Z4872 u72 72),Z1478,Z1478⟩,⟨(R u110 Z2376 110),Z5784,(R u110 Z2376 110),(R u110 Z2376 110)⟩,⟨(R u127 Z3164 127),(R Z6714 u82 82),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3417,Z6888,(R u65 Z32 65)⟩,⟨(R u79 Z746 79),(R Z4338 u87 87),(R Z7655 u44 44),(R u79 Z746 79)⟩,⟨Z1815,(R Z5055 u120 120),Z1815,Z1815⟩,⟨Z2594,Z6080,Z2594,Z2594⟩⟩,⟨⟨(R u65 Z225 65),Z3596,Z7025,(R u65 Z225 65)⟩,⟨(R (R u22 Z1099 22) u24 24),Z4572,(R (R u22 Z1099 22) u24 24),(R (R u22 Z1099 22) u24 24)⟩,⟨(R u110 (R u104 Z1961 104) 110),(R Z5430 u87 87),(R u110 (R u104 Z1961 104) 110),(R u110 (R u104 Z1961 104) 110)⟩,⟨(R (R Z2805 u86 86) u120 120),Z6263,(R (R Z2805 u86 86) u120 120),(R (R Z2805 u86 86) u120 120)⟩⟩,⟨⟨Z462,Z3831,(R Z7186 u82 82),Z462⟩,⟨Z1344,(R Z4759 u72 72),Z1344,Z1344⟩,⟨(R u106 Z2182 106),(R Z5574 u120 120),(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R u127 Z3050 127),(R Z6551 u44 44),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z612,(R Z4044 u72 72),(R Z7357 u44 44),Z612⟩,⟨(R u22 Z1508 22),(R (R Z4898 u72 72) u120 120),(R u22 Z1508 22),(R u22 Z1508 22)⟩,⟨(R u110 (R u106 Z2392 106) 110),(R Z5814 u120 120),(R u110 (R u106 Z2392 106) 110),(R u110 (R u106 Z2392 106) 110)⟩,⟨Z3214,Z6737,Z3214,Z3214⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3462,(R Z6911 u82 82),(R u65 Z66 65)⟩,⟨(R u96 (R u79 Z787 79) 96),(R Z4368 u87 87),Z7702,(R u96 (R u79 Z787 79) 96)⟩,⟨Z1853,Z5107,Z1853,Z1853⟩,⟨Z2653,Z6124,Z2653,Z2653⟩⟩,⟨⟨Z269,Z3663,(R Z7051 u82 82),Z269⟩,⟨Z1262,Z4620,Z1262,Z1262⟩,⟨(R u104 Z2006 104),(R Z5468 u87 87),(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R (R Z2882 u24 24) u40 40),(R Z6332 u44 44),(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩⟩,⟨⟨(R u106 Z498 106),Z3866,(R Z7224 u82 82),(R u106 Z498 106)⟩,⟨Z1394,(R (R Z4811 u72 72) u87 87),Z1394,Z1394⟩,⟨Z2241,Z5639,Z2241,Z2241⟩,⟨(R Z3096 u44 44),Z6595,(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R u79 Z645 79),Z4086,Z7433,(R u79 Z645 79)⟩,⟨(R Z1551 u86 86),(R Z4954 u87 87),(R Z1551 u86 86),(R Z1551 u86 86)⟩,⟨(R (R Z2477 u44 44) u46 46),Z5868,(R (R Z2477 u44 44) u46 46),(R (R Z2477 u44 44) u46 46)⟩,⟨(R u63 Z3244 63),(R Z6761 u82 82),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3525,Z6940,(R u65 Z126 65)⟩,⟨(R u84 Z952 84),(R Z4410 u120 120),Z7757,(R u84 Z952 84)⟩,⟨Z1892,(R Z5154 u120 120),Z1892,Z1892⟩,⟨(R u84 Z2693 84),(R Z6172 u82 82),(R u84 Z2693 84),(R u84 Z2693 84)⟩⟩,⟨⟨(R u15 Z318 15),Z3716,Z7099,(R u15 Z318 15)⟩,⟨Z1293,(R Z4709 u120 120),Z1293,Z1293⟩,⟨(R (R u104 (R Z2082 u72 72) 104) u120 120),(R Z5498 u87 87),(R (R u104 (R Z2082 u72 72) 104) u120 120),(R (R u104 (R Z2082 u72 72) 104) u120 120)⟩,⟨(R u113 Z2953 113),Z6459,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u79 Z545 79),(R Z3894 u72 72),(R Z7248 u82 82),(R u79 Z545 79)⟩,⟨(R u96 (R u84 Z1431 84) 96),(R (R Z4835 u72 72) u120 120),(R u96 (R u84 Z1431 84) 96),(R u96 (R u84 Z1431 84) 96)⟩,⟨Z2285,Z5704,Z2285,Z2285⟩,⟨Z3118,Z6667,Z3118,Z3118⟩⟩,⟨⟨(R Z697 u46 46),Z4134,Z7486,(R Z697 u46 46)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z4977,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2526 113),Z5968,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u63 Z3267 63),Z6808,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3355,(R Z6851 u44 44),(R u65 Z20 65)⟩,⟨(R u15 Z731 15),Z4186,Z7632,(R u15 Z731 15)⟩,⟨Z1786,Z5030,Z1786,Z1786⟩,⟨(R u49 Z2547 49),(R Z6035 u82 82),(R u49 Z2547 49),(R u49 Z2547 49)⟩⟩,⟨⟨Z182,Z3578,Z6989,Z182⟩,⟨(R Z1075 u87 87),Z4476,(R Z1075 u87 87),(R Z1075 u87 87)⟩,⟨(R (R Z1945 u40 40) u46 46),Z5189,(R (R Z1945 u40 40) u46 46),(R (R Z1945 u40 40) u46 46)⟩,⟨Z2761,(R Z6224 u82 82),Z2761,Z2761⟩⟩,⟨⟨(R u65 Z434 65),Z3773,Z7136,(R u65 Z434 65)⟩,⟨Z1320,(R Z4742 u72 72),Z1320,Z1320⟩,⟨(R u106 Z2170 106),(R Z5548 u120 120),(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨(R u106 Z3007 106),(R Z6516 u44 44),(R u106 Z3007 106),(R u106 Z3007 106)⟩⟩,⟨⟨Z593,(R Z4014 u72 72),Z7295,Z593⟩,⟨Z1482,(R Z4878 u72 72),Z1482,Z1482⟩,⟨(R u110 (R u106 Z2380 106) 110),Z5788,(R u110 (R u106 Z2380 106) 110),(R u110 (R u106 Z2380 106) 110)⟩,⟨Z3177,Z6719,Z3177,Z3177⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3433,Z6893,(R u1 Z37 1)⟩,⟨(R u79 Z751 79),(R Z4352 u87 87),(R Z7679 u44 44),(R u79 Z751 79)⟩,⟨Z1822,(R Z5090 u87 87),Z1822,Z1822⟩,⟨(R u49 Z2598 49),Z6092,(R u49 Z2598 49),(R u49 Z2598 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3633,Z7034,(R u65 Z233 65)⟩,⟨Z1142,Z4581,Z1142,Z1142⟩,⟨(R u110 (R u104 Z1965 104) 110),(R (R Z5440 u87 87) u120 120),(R u110 (R u104 Z1965 104) 110),(R u110 (R u104 Z1965 104) 110)⟩,⟨(R u63 Z2814 63),(R Z6275 u44 44),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨Z480,Z3843,(R Z7192 u82 82),Z480⟩,⟨Z1364,(R (R Z4765 u72 72) u120 120),Z1364,Z1364⟩,⟨Z2204,Z5583,Z2204,Z2204⟩,⟨(R u127 Z3062 127),Z6563,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z616,(R Z4048 u72 72),(R Z7390 u44 44),Z616⟩,⟨(R u22 Z1518 22),(R (R Z4902 u72 72) u120 120),(R u22 Z1518 22),(R u22 Z1518 22)⟩,⟨Z2401,Z5830,Z2401,Z2401⟩,⟨(R u110 Z3222 110),Z6745,(R u110 Z3222 110),(R u110 Z3222 110)⟩⟩⟩,⟨⟨⟨Z88,Z3467,(R Z6916 u82 82),Z88⟩,⟨(R u49 (R u1 Z821 1) 49),Z4376,Z7720,(R u49 (R u1 Z821 1) 49)⟩,⟨Z1859,Z5113,Z1859,Z1859⟩,⟨Z2664,Z6135,Z2664,Z2664⟩⟩,⟨⟨(R Z295 u72 72),Z3670,Z7067,(R Z295 u72 72)⟩,⟨Z1268,Z4676,Z1268,Z1268⟩,⟨(R u104 Z2013 104),(R Z5472 u87 87),(R u104 Z2013 104),(R u104 Z2013 104)⟩,⟨Z2912,Z6348,Z2912,Z2912⟩⟩,⟨⟨(R u106 Z503 106),Z3875,(R Z7228 u82 82),(R u106 Z503 106)⟩,⟨Z1410,(R Z4816 u72 72),Z1410,Z1410⟩,⟨(R u106 Z2272 106),(R Z5650 u120 120),(R u106 Z2272 106),(R u106 Z2272 106)⟩,⟨Z3105,Z6607,Z3105,Z3105⟩⟩,⟨⟨(R u79 Z658 79),Z4100,Z7441,(R u79 Z658 79)⟩,⟨(R u96 (R u88 Z1643 88) 96),(R Z4961 u87 87),(R u96 (R u88 Z1643 88) 96),(R u96 (R u88 Z1643 88) 96)⟩,⟨(R u110 (R u104 Z2494 104) 110),(R Z5872 u120 120),(R u110 (R u104 Z2494 104) 110),(R u110 (R u104 Z2494 104) 110)⟩,⟨(R u127 Z3250 127),Z6768,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3533,Z6945,(R u65 Z130 65)⟩,⟨(R u88 (R u84 Z1003 84) 88),Z4420,Z7766,(R u88 (R u84 Z1003 84) 88)⟩,⟨Z1897,Z5159,Z1897,Z1897⟩,⟨(R u49 Z2707 49),(R Z6185 u82 82),(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R (R Z349 u72 72) u87 87),Z3733,Z7106,(R (R Z349 u72 72) u87 87)⟩,⟨Z1297,Z4714,Z1297,Z1297⟩,⟨Z2102,(R (R Z5503 u87 87) u120 120),Z2102,Z2102⟩,⟨Z2966,Z6471,Z2966,Z2966⟩⟩,⟨⟨(R u79 Z556 79),Z3950,(R Z7255 u82 82),(R u79 Z556 79)⟩,⟨(R u84 Z1435 84),(R Z4844 u72 72),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨Z2293,Z5756,Z2293,Z2293⟩,⟨Z3122,(R Z6680 u44 44),Z3122,Z3122⟩⟩,⟨⟨Z705,Z4142,Z7575,Z705⟩,⟨(R Z1733 u42 42),Z4993,(R Z1733 u42 42),(R Z1733 u42 42)⟩,⟨(R u113 Z2530 113),Z5991,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 Z3291 127),Z6827,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3392,Z6861,(R u65 Z24 65)⟩,⟨(R u15 Z735 15),(R Z4318 u87 87),(R Z7638 u44 44),(R u15 Z735 15)⟩,⟨Z1791,Z5047,Z1791,Z1791⟩,⟨(R u49 Z2551 49),Z6055,(R u49 Z2551 49),(R u49 Z2551 49)⟩⟩,⟨⟨Z194,Z3585,(R Z6996 u44 44),Z194⟩,⟨(R u22 Z1084 22),Z4500,(R u22 Z1084 22),(R u22 Z1084 22)⟩,⟨(R u110 (R u104 Z1952 104) 110),(R Z5418 u87 87),(R u110 (R u104 Z1952 104) 110),(R u110 (R u104 Z1952 104) 110)⟩,⟨(R u22 Z2769 22),(R Z6232 u82 82),(R u22 Z2769 22),(R u22 Z2769 22)⟩⟩,⟨⟨(R u65 Z446 65),Z3799,Z7150,(R u65 Z446 65)⟩,⟨(R Z1335 u82 82),(R (R Z4748 u72 72) u120 120),(R Z1335 u82 82),(R Z1335 u82 82)⟩,⟨(R u110 (R u106 Z2174 106) 110),Z5555,(R u110 (R u106 Z2174 106) 110),(R u110 (R u106 Z2174 106) 110)⟩,⟨Z3018,Z6532,Z3018,Z3018⟩⟩,⟨⟨Z602,(R Z4028 u72 72),Z7305,Z602⟩,⟨(R Z1495 u95 95),(R Z4882 u72 72),(R Z1495 u95 95),(R Z1495 u95 95)⟩,⟨(R u110 Z2384 110),Z5803,(R u110 Z2384 110),(R u110 Z2384 110)⟩,⟨(R Z3198 u46 46),Z6723,(R Z3198 u46 46),(R Z3198 u46 46)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3439,(R Z6901 u82 82),(R u1 Z41 1)⟩,⟨Z758,(R (R Z4360 u87 87) u120 120),Z7687,Z758⟩,⟨(R u104 Z1845 104),(R Z5097 u87 87),(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R u113 Z2623 113),(R Z6103 u82 82),(R u113 Z2623 113),(R u113 Z2623 113)⟩⟩,⟨⟨Z244,Z3642,(R Z7040 u82 82),Z244⟩,⟨(R Z1153 u24 24),Z4602,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R u110 Z1970 110),(R Z5445 u87 87),(R u110 Z1970 110),(R u110 Z1970 110)⟩,⟨(R u63 Z2826 63),Z6287,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R Z484 u42 42),Z3854,(R Z7199 u82 82),(R Z484 u42 42)⟩,⟨Z1381,(R (R Z4800 u72 72) u87 87),Z1381,Z1381⟩,⟨Z2217,Z5608,Z2217,Z2217⟩,⟨Z3073,Z6571,Z3073,Z3073⟩⟩,⟨⟨(R u15 Z620 15),(R Z4063 u87 87),Z7413,(R u15 Z620 15)⟩,⟨(R u96 Z1529 96),Z4911,(R u96 Z1529 96),(R u96 Z1529 96)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z5836 u120 120),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3233 63),(R Z6749 u82 82),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3495,Z6923,(R u1 Z92 1)⟩,⟨(R u113 (R u65 Z853 65) 113),Z4400,Z7730,(R u113 (R u65 Z853 65) 113)⟩,⟨Z1868,(R Z5124 u120 120),Z1868,Z1868⟩,⟨(R Z2672 u20 20),Z6147,(R Z2672 u20 20),(R Z2672 u20 20)⟩⟩,⟨⟨(R (R Z299 u72 72) u86 86),Z3684,Z7073,(R (R Z299 u72 72) u86 86)⟩,⟨Z1285,Z4692,Z1285,Z1285⟩,⟨(R u104 Z2058 104),(R Z5479 u87 87),(R u104 Z2058 104),(R u104 Z2058 104)⟩,⟨(R u49 Z2929 49),Z6416,(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨Z512,Z3879,(R Z7236 u82 82),Z512⟩,⟨(R u96 Z1421 96),(R Z4822 u72 72),(R u96 Z1421 96),(R u96 Z1421 96)⟩,⟨Z2277,Z5668,Z2277,Z2277⟩,⟨Z3109,Z6619,Z3109,Z3109⟩⟩,⟨⟨Z677,(R Z4110 u120 120),Z7450,Z677⟩,⟨(R u96 (R u88 Z1650 88) 96),(R Z4965 u87 87),(R u96 (R u88 Z1650 88) 96),(R u96 (R u88 Z1650 88) 96)⟩,⟨(R u49 Z2515 49),Z5942,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3255 127),Z6778,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩,⟨⟨⟨Z150,Z3539,Z6970,Z150⟩,⟨(R u88 (R u84 Z1013 84) 88),Z4432,Z7796,(R u88 (R u84 Z1013 84) 88)⟩,⟨Z1912,Z5163,Z1912,Z1912⟩,⟨(R u113 Z2731 113),(R Z6192 u82 82),(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z3739,Z7117,(R (R Z376 u24 24) u40 40)⟩,⟨Z1301,(R Z4722 u120 120),Z1301,Z1301⟩,⟨(R Z2108 u42 42),(R (R Z5507 u87 87) u120 120),(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R Z2986 u42 42),Z6483,(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨Z567,(R Z3978 u72 72),(R Z7263 u82 82),Z567⟩,⟨(R u84 Z1440 84),(R Z4848 u72 72),(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R Z2316 u46 46),Z5760,(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨(R u63 Z3128 63),(R Z6688 u44 44),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z709,Z4154,(R Z7583 u44 44),Z709⟩,⟨(R Z1737 u42 42),Z5000,(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R u113 Z2534 113),Z6007,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u127 (R u96 Z3300 96) 127),Z6833,(R u127 (R u96 Z3300 96) 127),(R u127 (R u96 Z3300 96) 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3324,Z6839,(R u1 Z5 1)⟩,⟨(R u110 Z716 110),Z4174,Z7595,(R u110 Z716 110)⟩,⟨(R u106 Z1758 106),Z5019,(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨(R u113 Z2540 113),Z6020,(R u113 Z2540 113),(R u113 Z2540 113)⟩⟩,⟨⟨(R Z165 u20 20),Z3555,(R Z6977 u44 44),(R Z165 u20 20)⟩,⟨Z1023,Z4456,Z7816,Z1023⟩,⟨Z1922,(R Z5180 u120 120),Z1922,Z1922⟩,⟨(R u113 Z2743 113),(R Z6203 u82 82),(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u1 Z408 1),Z3760,Z7125,(R u1 Z408 1)⟩,⟨Z1306,Z4732,Z1306,Z1306⟩,⟨(R u110 (R u106 Z2163 106) 110),Z5522,(R u110 (R u106 Z2163 106) 110),(R u110 (R u106 Z2163 106) 110)⟩,⟨Z2992,Z6492,Z2992,Z2992⟩⟩,⟨⟨Z579,(R Z3996 u72 72),(R (R Z7284 u44 44) u82 82),Z579⟩,⟨Z1468,(R Z4867 u72 72),Z1468,Z1468⟩,⟨(R u110 Z2330 110),(R Z5780 u120 120),(R u110 Z2330 110),(R u110 Z2330 110)⟩,⟨(R u127 Z3154 127),Z6711,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3399,Z6883,(R u65 Z29 65)⟩,⟨(R u79 Z742 79),(R Z4332 u87 87),(R Z7647 u44 44),(R u79 Z742 79)⟩,⟨Z1812,Z5052,Z1812,Z1812⟩,⟨(R u113 Z2573 113),Z6068,(R u113 Z2573 113),(R u113 Z2573 113)⟩⟩,⟨⟨(R u1 Z207 1),Z3593,Z7007,(R u1 Z207 1)⟩,⟨(R u22 Z1095 22),Z4510,(R u22 Z1095 22),(R u22 Z1095 22)⟩,⟨(R u110 Z1958 110),(R Z5427 u87 87),(R u110 Z1958 110),(R u110 Z1958 110)⟩,⟨(R (R Z2802 u86 86) u120 120),Z6255,(R (R Z2802 u86 86) u120 120),(R (R Z2802 u86 86) u120 120)⟩⟩,⟨⟨Z455,Z3828,(R Z7173 u82 82),Z455⟩,⟨(R Z1340 u82 82),(R Z4755 u72 72),(R Z1340 u82 82),(R Z1340 u82 82)⟩,⟨(R u110 (R u106 Z2179 106) 110),(R Z5563 u120 120),(R u110 (R u106 Z2179 106) 110),(R u110 (R u106 Z2179 106) 110)⟩,⟨(R u63 Z3037 63),Z6540,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z607,(R (R Z4038 u72 72) u120 120),Z7351,Z607⟩,⟨(R u22 Z1505 22),(R (R Z4895 u72 72) u120 120),(R u22 Z1505 22),(R u22 Z1505 22)⟩,⟨(R u110 Z2389 110),(R Z5811 u120 120),(R u110 Z2389 110),(R u110 Z2389 110)⟩,⟨Z3208,(R Z6731 u82 82),Z3208,Z3208⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3456,(R Z6907 u82 82),(R u65 Z62 65)⟩,⟨(R u15 Z765 15),(R Z4365 u87 87),Z7695,(R u15 Z765 15)⟩,⟨(R u104 Z1850 104),Z5102,(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨(R u113 Z2635 113),Z6112,(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨Z262,Z3651,(R Z7047 u82 82),Z262⟩,⟨Z1254,(R Z4612 u120 120),Z1254,Z1254⟩,⟨(R Z2001 u40 40),(R Z5464 u87 87),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨Z2870,Z6312,Z2870,Z2870⟩⟩,⟨⟨(R u106 Z495 106),Z3862,(R Z7217 u82 82),(R u106 Z495 106)⟩,⟨(R Z1390 u95 95),(R (R Z4807 u72 72) u87 87),(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨Z2237,(R Z5622 u120 120),Z2237,Z2237⟩,⟨Z3093,(R Z6584 u44 44),Z3093,Z3093⟩⟩,⟨⟨(R u15 Z632 15),Z4072,Z7424,(R u15 Z632 15)⟩,⟨(R u96 Z1538 96),Z4920,(R u96 Z1538 96),(R u96 Z1538 96)⟩,⟨Z2454,(R Z5863 u120 120),Z2454,Z2454⟩,⟨(R u63 Z3239 63),(R Z6755 u82 82),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3505,Z6935,(R u65 Z116 65)⟩,⟨(R Z940 u20 20),Z4407,(R Z7736 u44 44),(R Z940 u20 20)⟩,⟨Z1880,Z5148,Z1880,Z1880⟩,⟨Z2687,Z6160,Z2687,Z2687⟩⟩,⟨⟨(R u15 Z309 15),Z3701,Z7096,(R u15 Z309 15)⟩,⟨Z1290,Z4704,Z1290,Z1290⟩,⟨(R (R u104 (R Z2079 u72 72) 104) u120 120),(R Z5487 u87 87),(R (R u104 (R Z2079 u72 72) 104) u120 120),(R (R u104 (R Z2079 u72 72) 104) u120 120)⟩,⟨(R u113 Z2943 113),Z6452,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u79 Z539 79),Z3884,(R Z7245 u82 82),(R u79 Z539 79)⟩,⟨(R u84 Z1428 84),(R Z4829 u72 72),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R u106 Z2282 106),Z5679,(R u106 Z2282 106),(R u106 Z2282 106)⟩,⟨Z3115,(R Z6656 u44 44),Z3115,Z3115⟩⟩,⟨⟨(R Z694 u46 46),Z4120,Z7460,(R Z694 u46 46)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z4974,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2521 49),(R Z5963 u82 82),(R u49 Z2521 49),(R u49 Z2521 49)⟩,⟨Z3264,(R Z6788 u44 44),Z3264,Z3264⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3328,Z6846,(R u1 Z15 1)⟩,⟨(R u15 Z727 15),Z4182,(R Z7625 u44 44),(R u15 Z727 15)⟩,⟨Z1773,(R Z5026 u120 120),Z1773,Z1773⟩,⟨(R u49 Z2544 49),Z6028,(R u49 Z2544 49),(R u49 Z2544 49)⟩⟩,⟨⟨Z176,Z3574,Z6982,Z176⟩,⟨(R (R Z1071 u86 86) u87 87),Z4466,Z7852,(R (R Z1071 u86 86) u87 87)⟩,⟨Z1931,Z5185,Z1931,Z1931⟩,⟨Z2753,(R (R Z6215 u44 44) u82 82),Z2753,Z2753⟩⟩,⟨⟨(R u1 Z424 1),Z3764,Z7131,(R u1 Z424 1)⟩,⟨Z1315,(R Z4738 u72 72),Z1315,Z1315⟩,⟨(R u110 (R u106 Z2167 106) 110),Z5542,(R u110 (R u106 Z2167 106) 110),(R u110 (R u106 Z2167 106) 110)⟩,⟨(R u106 Z3003 106),Z6503,(R u106 Z3003 106),(R u106 Z3003 106)⟩⟩,⟨⟨(R Z589 u44 44),(R Z4004 u72 72),(R Z7291 u82 82),(R Z589 u44 44)⟩,⟨Z1479,(R (R Z4873 u72 72) u120 120),Z1479,Z1479⟩,⟨(R u110 Z2377 110),Z5785,(R u110 Z2377 110),(R u110 Z2377 110)⟩,⟨(R u127 Z3165 127),Z6715,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3418,Z6889,(R u65 Z34 65)⟩,⟨(R u79 Z747 79),(R Z4346 u87 87),(R Z7662 u44 44),(R u79 Z747 79)⟩,⟨Z1817,Z5056,Z1817,Z1817⟩,⟨(R u49 Z2595 49),(R Z6083 u44 44),(R u49 Z2595 49),(R u49 Z2595 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3613,(R Z7028 u44 44),(R u65 Z226 65)⟩,⟨(R (R u22 Z1100 22) u24 24),Z4573,(R (R u22 Z1100 22) u24 24),(R (R u22 Z1100 22) u24 24)⟩,⟨(R u104 Z1962 104),(R Z5433 u87 87),(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨Z2806,Z6264,Z2806,Z2806⟩⟩,⟨⟨Z470,Z3832,(R Z7189 u82 82),Z470⟩,⟨Z1349,(R Z4762 u72 72),Z1349,Z1349⟩,⟨(R u106 Z2186 106),(R Z5578 u120 120),(R u106 Z2186 106),(R u106 Z2186 106)⟩,⟨(R u127 Z3051 127),(R Z6552 u44 44),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z613,(R Z4045 u72 72),Z7360,Z613⟩,⟨(R u22 Z1509 22),(R Z4899 u72 72),(R u22 Z1509 22),(R u22 Z1509 22)⟩,⟨(R u110 (R u106 Z2393 106) 110),(R Z5815 u120 120),(R u110 (R u106 Z2393 106) 110),(R u110 (R u106 Z2393 106) 110)⟩,⟨Z3218,Z6738,Z3218,Z3218⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3463,(R (R Z6912 u44 44) u82 82),(R u65 Z68 65)⟩,⟨(R u96 (R u79 Z790 79) 96),Z4370,(R Z7707 u44 44),(R u96 (R u79 Z790 79) 96)⟩,⟨(R u104 Z1855 104),Z5110,(R u104 Z1855 104),(R u104 Z1855 104)⟩,⟨Z2655,Z6128,Z2655,Z2655⟩⟩,⟨⟨Z282,Z3665,(R Z7052 u82 82),Z282⟩,⟨Z1264,(R Z4638 u120 120),Z1264,Z1264⟩,⟨(R u104 Z2007 104),(R Z5469 u87 87),(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R (R Z2883 u24 24) u40 40),Z6339,(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩⟩,⟨⟨Z499,Z3868,(R Z7225 u82 82),Z499⟩,⟨Z1397,(R (R Z4812 u72 72) u87 87),Z1397,Z1397⟩,⟨(R u106 Z2269 106),(R Z5640 u120 120),(R u106 Z2269 106),(R u106 Z2269 106)⟩,⟨(R Z3097 u44 44),Z6596,(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨(R u79 Z646 79),Z4088,Z7434,(R u79 Z646 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z4956 u87 87),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R (R Z2478 u40 40) u46 46),(R Z5869 u120 120),(R (R Z2478 u40 40) u46 46),(R (R Z2478 u40 40) u46 46)⟩,⟨(R u63 Z3247 63),(R Z6762 u82 82),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3527,(R Z6941 u44 44),(R u65 Z127 65)⟩,⟨(R Z969 u87 87),(R Z4411 u120 120),(R Z7760 u44 44),(R Z969 u87 87)⟩,⟨Z1893,Z5155,Z1893,Z1893⟩,⟨(R Z2694 u120 120),(R Z6175 u82 82),(R Z2694 u120 120),(R Z2694 u120 120)⟩⟩,⟨⟨(R u15 Z320 15),Z3719,(R Z7102 u44 44),(R u15 Z320 15)⟩,⟨Z1294,(R Z4710 u120 120),Z1294,Z1294⟩,⟨Z2083,(R Z5499 u87 87),Z2083,Z2083⟩,⟨(R u113 Z2956 113),Z6460,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u79 Z550 79),Z3902,(R Z7249 u82 82),(R u79 Z550 79)⟩,⟨(R u96 Z1432 96),(R Z4837 u72 72),(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨Z2286,(R Z5705 u120 120),Z2286,Z2286⟩,⟨Z3119,Z6668,Z3119,Z3119⟩⟩,⟨⟨Z702,Z4136,Z7488,Z702⟩,⟨(R u113 (R u65 Z1704 65) 113),Z4978,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2527 113),Z5983,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u63 Z3269 63),(R Z6813 u44 44),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3357,Z6855,(R u65 Z21 65)⟩,⟨(R u15 Z732 15),Z4188,Z7633,(R u15 Z732 15)⟩,⟨Z1787,Z5035,Z1787,Z1787⟩,⟨(R u49 Z2548 49),(R Z6036 u82 82),(R u49 Z2548 49),(R u49 Z2548 49)⟩⟩,⟨⟨(R u84 Z183 84),Z3579,Z6990,(R u84 Z183 84)⟩,⟨(R u22 Z1081 22),Z4480,(R u22 Z1081 22),(R u22 Z1081 22)⟩,⟨(R (R Z1948 u40 40) u46 46),(R Z5190 u120 120),(R (R Z1948 u40 40) u46 46),(R (R Z1948 u40 40) u46 46)⟩,⟨(R u22 Z2766 22),(R Z6227 u82 82),(R u22 Z2766 22),(R u22 Z2766 22)⟩⟩,⟨⟨(R u65 Z437 65),Z3774,Z7139,(R u65 Z437 65)⟩,⟨Z1321,(R Z4745 u72 72),Z1321,Z1321⟩,⟨(R u106 Z2171 106),Z5549,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u106 Z3008 106),Z6524,(R u106 Z3008 106),(R u106 Z3008 106)⟩⟩,⟨⟨Z594,(R Z4016 u72 72),Z7296,Z594⟩,⟨Z1490,(R Z4879 u72 72),Z1490,Z1490⟩,⟨(R u110 (R u106 Z2381 106) 110),Z5790,(R u110 (R u106 Z2381 106) 110),(R u110 (R u106 Z2381 106) 110)⟩,⟨Z3182,Z6720,Z3182,Z3182⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3434,(R Z6896 u44 44),(R u1 Z38 1)⟩,⟨(R u79 Z753 79),(R Z4354 u87 87),(R Z7680 u44 44),(R u79 Z753 79)⟩,⟨Z1828,(R Z5092 u87 87),Z1828,Z1828⟩,⟨(R u49 Z2610 49),Z6095,(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨(R u65 Z237 65),Z3637,Z7036,(R u65 Z237 65)⟩,⟨Z1148,Z4584,Z1148,Z1148⟩,⟨(R u104 Z1966 104),(R Z5441 u87 87),(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨(R u63 Z2815 63),(R Z6276 u44 44),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R Z481 u42 42),Z3847,(R Z7193 u82 82),(R Z481 u42 42)⟩,⟨Z1366,(R Z4766 u72 72),Z1366,Z1366⟩,⟨(R Z2211 u44 44),(R Z5584 u120 120),(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R u127 Z3063 127),Z6564,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z617,Z4052,(R Z7391 u44 44),Z617⟩,⟨Z1519,(R Z4903 u72 72),Z1519,Z1519⟩,⟨(R u63 (R u15 Z2411 15) 63),Z5831,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u110 Z3223 110),Z6746,(R u110 Z3223 110),(R u110 Z3223 110)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3488,Z6917,(R u1 Z89 1)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4384,(R Z7724 u44 44),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u104 Z1861 104),Z5114,(R u104 Z1861 104),(R u104 Z1861 104)⟩,⟨Z2668,Z6136,Z2668,Z2668⟩⟩,⟨⟨(R (R Z296 u72 72) u86 86),Z3672,Z7069,(R (R Z296 u72 72) u86 86)⟩,⟨Z1273,Z4680,Z1273,Z1273⟩,⟨Z2015,(R Z5476 u87 87),Z2015,Z2015⟩,⟨(R u49 Z2920 49),Z6404,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u106 Z504 106),Z3876,(R Z7229 u82 82),(R u106 Z504 106)⟩,⟨(R (R Z1415 u20 20) u32 32),(R Z4817 u72 72),(R (R Z1415 u20 20) u32 32),(R (R Z1415 u20 20) u32 32)⟩,⟨Z2273,(R Z5651 u120 120),Z2273,Z2273⟩,⟨Z3106,Z6608,Z3106,Z3106⟩⟩,⟨⟨(R u79 Z660 79),Z4104,Z7442,(R u79 Z660 79)⟩,⟨(R u96 (R u88 Z1646 88) 96),(R Z4962 u87 87),(R u96 (R u88 Z1646 88) 96),(R u96 (R u88 Z1646 88) 96)⟩,⟨(R u110 (R u104 Z2495 104) 110),(R Z5886 u82 82),(R u110 (R u104 Z2495 104) 110),(R u110 (R u104 Z2495 104) 110)⟩,⟨(R u127 Z3251 127),Z6769,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩⟩,⟨⟨⟨Z139,Z3534,Z6959,Z139⟩,⟨(R u84 Z1004 84),Z4422,Z7768,(R u84 Z1004 84)⟩,⟨Z1900,Z5160,Z1900,Z1900⟩,⟨(R u49 Z2712 49),(R Z6187 u82 82),(R u49 Z2712 49),(R u49 Z2712 49)⟩⟩,⟨⟨Z364,Z3735,Z7107,Z364⟩,⟨Z1298,Z4716,Z1298,Z1298⟩,⟨(R Z2104 u42 42),(R Z5504 u87 87),(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨Z2969,Z6472,Z2969,Z2969⟩⟩,⟨⟨(R u79 Z557 79),Z3954,(R Z7256 u82 82),(R u79 Z557 79)⟩,⟨(R u96 (R u84 Z1437 84) 96),(R Z4845 u72 72),(R u96 (R u84 Z1437 84) 96),(R u96 (R u84 Z1437 84) 96)⟩,⟨Z2295,Z5757,Z2295,Z2295⟩,⟨Z3123,(R Z6681 u44 44),Z3123,Z3123⟩⟩,⟨⟨(R u110 Z706 110),Z4144,Z7576,(R u110 Z706 110)⟩,⟨(R Z1734 u42 42),Z4997,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u113 Z2531 113),Z5992,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u127 (R u96 Z3294 96) 127),Z6829,(R u127 (R u96 Z3294 96) 127),(R u127 (R u96 Z3294 96) 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3393,(R Z6869 u44 44),(R u65 Z25 65)⟩,⟨(R u15 Z736 15),(R Z4320 u87 87),Z7640,(R u15 Z736 15)⟩,⟨Z1796,(R Z5048 u120 120),Z1796,Z1796⟩,⟨(R u113 Z2568 113),Z6056,(R u113 Z2568 113),(R u113 Z2568 113)⟩⟩,⟨⟨(R u1 Z199 1),Z3586,Z6998,(R u1 Z199 1)⟩,⟨(R u22 Z1085 22),(R Z4502 u120 120),(R u22 Z1085 22),(R u22 Z1085 22)⟩,⟨(R u104 Z1953 104),(R Z5421 u87 87),(R u104 Z1953 104),(R u104 Z1953 104)⟩,⟨(R u22 Z2773 22),Z6236,(R u22 Z2773 22),(R u22 Z2773 22)⟩⟩,⟨⟨(R u65 Z447 65),Z3800,(R Z7165 u44 44),(R u65 Z447 65)⟩,⟨(R Z1336 u82 82),(R Z4749 u72 72),(R Z1336 u82 82),(R Z1336 u82 82)⟩,⟨(R u110 (R u106 Z2175 106) 110),(R Z5556 u120 120),(R u110 (R u106 Z2175 106) 110),(R u110 (R u106 Z2175 106) 110)⟩,⟨(R u63 Z3019 63),Z6535,(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨Z603,(R Z4030 u72 72),Z7332,Z603⟩,⟨(R Z1496 u95 95),(R Z4890 u72 72),(R Z1496 u95 95),(R Z1496 u95 95)⟩,⟨(R u110 (R u106 Z2385 106) 110),Z5807,(R u110 (R u106 Z2385 106) 110),(R u110 (R u106 Z2385 106) 110)⟩,⟨Z3199,(R Z6726 u44 44),Z3199,Z3199⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3451,(R Z6902 u82 82),(R u1 Z42 1)⟩,⟨(R u15 Z759 15),(R Z4361 u87 87),Z7688,(R u15 Z759 15)⟩,⟨Z1846,(R Z5098 u87 87),Z1846,Z1846⟩,⟨(R u113 Z2624 113),(R Z6104 u82 82),(R u113 Z2624 113),(R u113 Z2624 113)⟩⟩,⟨⟨Z247,Z3644,(R Z7041 u82 82),Z247⟩,⟨(R Z1154 u24 24),Z4604,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z1977,(R Z5450 u87 87),Z1977,Z1977⟩,⟨(R u127 Z2846 127),Z6288,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R Z485 u42 42),Z3858,(R Z7200 u82 82),(R Z485 u42 42)⟩,⟨Z1382,(R (R Z4801 u72 72) u87 87),Z1382,Z1382⟩,⟨Z2223,Z5613,Z2223,Z2223⟩,⟨Z3080,Z6572,Z3080,Z3080⟩⟩,⟨⟨(R u15 Z621 15),(R Z4064 u87 87),Z7414,(R u15 Z621 15)⟩,⟨(R u96 Z1530 96),Z4912,(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨(R u127 (R u79 Z2437 79) 127),Z5837,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u63 Z3234 63),(R Z6751 u82 82),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3496,(R Z6927 u44 44),(R u1 Z100 1)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4402,Z7731,(R u113 (R u65 Z856 65) 113)⟩,⟨Z1871,Z5128,Z1871,Z1871⟩,⟨(R Z2673 u20 20),Z6148,(R Z2673 u20 20),(R Z2673 u20 20)⟩⟩,⟨⟨Z300,Z3686,(R Z7077 u44 44),Z300⟩,⟨Z1286,Z4696,Z1286,Z1286⟩,⟨(R u104 Z2061 104),(R Z5480 u87 87),(R u104 Z2061 104),(R u104 Z2061 104)⟩,⟨(R u49 Z2930 49),(R Z6431 u44 44),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u15 Z513 15),Z3880,(R Z7237 u82 82),(R u15 Z513 15)⟩,⟨(R u84 Z1422 84),(R (R Z4823 u72 72) u120 120),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨Z2278,Z5670,Z2278,Z2278⟩,⟨Z3111,Z6620,Z3111,Z3111⟩⟩,⟨⟨Z682,(R Z4112 u120 120),Z7451,Z682⟩,⟨(R u96 (R Z1655 u95 95) 96),Z4967,(R u96 (R Z1655 u95 95) 96),(R u96 (R Z1655 u95 95) 96)⟩,⟨(R u49 Z2516 49),Z5955,(R u49 Z2516 49),(R u49 Z2516 49)⟩,⟨(R u127 Z3257 127),Z6780,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨Z152,Z3540,Z6971,Z152⟩,⟨(R u88 (R u84 Z1014 84) 88),Z4436,Z7805,(R u88 (R u84 Z1014 84) 88)⟩,⟨Z1913,Z5164,Z1913,Z1913⟩,⟨(R u113 Z2732 113),(R Z6195 u82 82),(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z3741,Z7118,(R (R Z377 u24 24) u40 40)⟩,⟨Z1302,(R Z4724 u120 120),Z1302,Z1302⟩,⟨(R u106 Z2110 106),(R Z5508 u87 87),(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨(R Z2988 u42 42),Z6484,(R Z2988 u42 42),(R Z2988 u42 42)⟩⟩,⟨⟨Z568,(R Z3980 u72 72),(R Z7264 u82 82),Z568⟩,⟨Z1447,(R Z4859 u72 72),Z1447,Z1447⟩,⟨(R Z2318 u46 46),Z5766,(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨(R u63 Z3137 63),Z6703,(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨Z711,Z4156,Z7586,Z711⟩,⟨(R u106 Z1749 106),Z5001,(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R u113 Z2535 113),Z6008,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3317,(R Z6834 u44 44),Z3317,Z3317⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3325,Z6840,(R u1 Z6 1)⟩,⟨(R u110 Z717 110),Z4176,Z7596,(R u110 Z717 110)⟩,⟨Z1761,Z5020,Z1761,Z1761⟩,⟨Z2541,Z6023,Z2541,Z2541⟩⟩,⟨⟨(R Z166 u20 20),Z3561,Z6979,(R Z166 u20 20)⟩,⟨(R u22 Z1025 22),(R Z4458 u120 120),Z7817,(R u22 Z1025 22)⟩,⟨Z1923,Z5182,Z1923,Z1923⟩,⟨(R u113 Z2744 113),(R Z6204 u82 82),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u1 Z411 1),Z3761,Z7126,(R u1 Z411 1)⟩,⟨Z1307,(R Z4733 u72 72),Z1307,Z1307⟩,⟨(R u106 Z2164 106),Z5528,(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R u106 Z2994 106),Z6495,(R u106 Z2994 106),(R u106 Z2994 106)⟩⟩,⟨⟨Z582,(R Z3998 u72 72),(R (R Z7285 u44 44) u82 82),Z582⟩,⟨Z1470,(R Z4868 u72 72),Z1470,Z1470⟩,⟨Z2347,Z5782,Z2347,Z2347⟩,⟨(R u127 Z3162 127),Z6712,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3410,(R Z6884 u82 82),(R u65 Z30 65)⟩,⟨(R u79 Z743 79),(R Z4334 u87 87),Z7650,(R u79 Z743 79)⟩,⟨Z1813,Z5053,Z1813,Z1813⟩,⟨(R u113 Z2575 113),Z6071,(R u113 Z2575 113),(R u113 Z2575 113)⟩⟩,⟨⟨(R u1 Z213 1),Z3594,(R Z7011 u44 44),(R u1 Z213 1)⟩,⟨(R u22 Z1096 22),Z4512,(R u22 Z1096 22),(R u22 Z1096 22)⟩,⟨(R u110 Z1959 110),(R (R Z5428 u87 87) u120 120),(R u110 Z1959 110),(R u110 Z1959 110)⟩,⟨(R (R Z2803 u86 86) u120 120),Z6256,(R (R Z2803 u86 86) u120 120),(R (R Z2803 u86 86) u120 120)⟩⟩,⟨⟨Z459,Z3829,(R Z7176 u82 82),Z459⟩,⟨Z1341,(R Z4756 u72 72),Z1341,Z1341⟩,⟨(R u110 (R u106 Z2180 106) 110),Z5564,(R u110 (R u106 Z2180 106) 110),(R u110 (R u106 Z2180 106) 110)⟩,⟨(R u127 Z3045 127),Z6547,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z609,(R (R Z4040 u72 72) u120 120),Z7353,Z609⟩,⟨Z1506,(R Z4896 u72 72),Z1506,Z1506⟩,⟨(R u110 Z2390 110),Z5812,(R u110 Z2390 110),(R u110 Z2390 110)⟩,⟨(R u110 Z3211 110),Z6733,(R u110 Z3211 110),(R u110 Z3211 110)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3458,(R Z6908 u82 82),(R u65 Z63 65)⟩,⟨(R u15 Z767 15),(R Z4366 u87 87),Z7696,(R u15 Z767 15)⟩,⟨(R u104 Z1851 104),Z5103,(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R u113 Z2636 113),Z6120,(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨(R u22 Z263 22),Z3652,(R (R Z7048 u44 44) u82 82),(R u22 Z263 22)⟩,⟨Z1259,Z4616,Z1259,Z1259⟩,⟨(R Z2002 u40 40),(R Z5465 u87 87),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R Z2880 u40 40),Z6316,(R Z2880 u40 40),(R Z2880 u40 40)⟩⟩,⟨⟨Z496,Z3863,(R Z7218 u82 82),Z496⟩,⟨(R Z1392 u95 95),(R (R Z4809 u72 72) u87 87),(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨Z2238,Z5624,Z2238,Z2238⟩,⟨(R Z3094 u44 44),Z6591,(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R u15 Z633 15),Z4074,(R Z7429 u44 44),(R u15 Z633 15)⟩,⟨(R u96 Z1539 96),(R Z4952 u87 87),(R u96 Z1539 96),(R u96 Z1539 96)⟩,⟨(R (R (R Z2475 u40 40) u44 44) u46 46),(R Z5866 u120 120),(R (R (R Z2475 u40 40) u44 44) u46 46),(R (R (R Z2475 u40 40) u44 44) u46 46)⟩,⟨(R u63 Z3241 63),(R Z6758 u82 82),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3506,Z6936,(R u65 Z117 65)⟩,⟨(R Z941 u20 20),Z4408,(R Z7743 u44 44),(R Z941 u20 20)⟩,⟨Z1886,Z5152,Z1886,Z1886⟩,⟨(R u84 Z2688 84),Z6164,(R u84 Z2688 84),(R u84 Z2688 84)⟩⟩,⟨⟨(R u15 Z314 15),Z3703,Z7097,(R u15 Z314 15)⟩,⟨Z1291,Z4706,Z1291,Z1291⟩,⟨(R (R u104 (R Z2080 u72 72) 104) u120 120),(R Z5495 u87 87),(R (R u104 (R Z2080 u72 72) 104) u120 120),(R (R u104 (R Z2080 u72 72) 104) u120 120)⟩,⟨(R u113 Z2946 113),Z6455,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u79 Z543 79),Z3885,(R Z7246 u82 82),(R u79 Z543 79)⟩,⟨(R u84 Z1429 84),(R Z4830 u72 72),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u106 Z2283 106),(R Z5702 u120 120),(R u106 Z2283 106),(R u106 Z2283 106)⟩,⟨Z3116,Z6663,Z3116,Z3116⟩⟩,⟨⟨(R Z695 u46 46),(R Z4130 u87 87),Z7477,(R Z695 u46 46)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z4975,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2524 49),(R Z5964 u82 82),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u63 Z3265 63),Z6791,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3351,Z6847,(R u1 Z18 1)⟩,⟨(R u15 Z728 15),Z4184,(R Z7626 u44 44),(R u15 Z728 15)⟩,⟨Z1774,Z5027,Z1774,Z1774⟩,⟨(R u49 Z2545 49),Z6031,(R u49 Z2545 49),(R u49 Z2545 49)⟩⟩,⟨⟨(R u84 Z177 84),Z3575,Z6984,(R u84 Z177 84)⟩,⟨(R (R Z1072 u86 86) u87 87),Z4468,(R (R Z1072 u86 86) u87 87),(R (R Z1072 u86 86) u87 87)⟩,⟨Z1934,(R Z5187 u120 120),Z1934,Z1934⟩,⟨Z2755,(R (R Z6216 u44 44) u82 82),Z2755,Z2755⟩⟩,⟨⟨(R u1 Z426 1),Z3765,(R Z7132 u44 44),(R u1 Z426 1)⟩,⟨Z1317,(R Z4739 u72 72),Z1317,Z1317⟩,⟨(R u110 (R u106 Z2168 106) 110),Z5545,(R u110 (R u106 Z2168 106) 110),(R u110 (R u106 Z2168 106) 110)⟩,⟨Z3004,Z6512,Z3004,Z3004⟩⟩,⟨⟨(R Z590 u44 44),(R Z4010 u72 72),(R Z7292 u82 82),(R Z590 u44 44)⟩,⟨Z1480,(R Z4874 u72 72),Z1480,Z1480⟩,⟨(R u110 Z2378 110),(R Z5786 u120 120),(R u110 Z2378 110),(R u110 Z2378 110)⟩,⟨(R u127 Z3166 127),Z6716,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩⟩,⟨⟨⟨Z35,Z3420,Z6890,Z35⟩,⟨(R u79 Z748 79),(R Z4348 u87 87),Z7665,(R u79 Z748 79)⟩,⟨Z1818,(R Z5088 u87 87),Z1818,Z1818⟩,⟨(R u49 Z2596 49),(R Z6084 u44 44),(R u49 Z2596 49),(R u49 Z2596 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3620,(R Z7029 u44 44),(R u65 Z227 65)⟩,⟨(R (R u22 Z1102 22) u24 24),Z4576,(R (R u22 Z1102 22) u24 24),(R (R u22 Z1102 22) u24 24)⟩,⟨(R u104 Z1963 104),(R Z5434 u87 87),(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R u63 Z2808 63),Z6271,(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨Z471,Z3837,(R Z7190 u82 82),Z471⟩,⟨Z1355,(R Z4763 u72 72),Z1355,Z1355⟩,⟨Z2189,(R Z5581 u120 120),Z2189,Z2189⟩,⟨(R u127 Z3056 127),Z6559,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z614,(R Z4046 u72 72),(R Z7365 u44 44),Z614⟩,⟨Z1510,(R Z4900 u72 72),Z1510,Z1510⟩,⟨(R u110 Z2394 110),Z5816,(R u110 Z2394 110),(R u110 Z2394 110)⟩,⟨(R u110 Z3220 110),Z6739,(R u110 Z3220 110),(R u110 Z3220 110)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3464,(R Z6914 u82 82),(R u65 Z70 65)⟩,⟨(R u79 Z791 79),Z4372,Z7709,(R u79 Z791 79)⟩,⟨(R u104 Z1856 104),Z5111,(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨Z2658,Z6131,Z2658,Z2658⟩⟩,⟨⟨Z291,Z3666,Z7057,Z291⟩,⟨Z1265,Z4644,Z1265,Z1265⟩,⟨(R u104 Z2009 104),(R (R Z5470 u87 87) u120 120),(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R (R Z2884 u24 24) u40 40),Z6340,(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨(R u106 Z500 106),Z3873,(R Z7226 u82 82),(R u106 Z500 106)⟩,⟨Z1398,(R Z4813 u72 72),Z1398,Z1398⟩,⟨(R u106 Z2270 106),Z5648,(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨Z3099,Z6599,Z3099,Z3099⟩⟩,⟨⟨(R u79 Z647 79),Z4092,Z7435,(R u79 Z647 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z4957 u87 87),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R (R Z2479 u40 40) u44 44),(R Z5870 u120 120),(R (R Z2479 u40 40) u44 44),(R (R Z2479 u40 40) u44 44)⟩,⟨(R u127 Z3248 127),(R Z6763 u82 82),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3528,Z6943,(R u65 Z128 65)⟩,⟨(R u88 (R u84 Z1001 84) 88),(R Z4412 u120 120),(R Z7761 u44 44),(R u88 (R u84 Z1001 84) 88)⟩,⟨Z1894,Z5156,Z1894,Z1894⟩,⟨Z2700,(R Z6176 u82 82),Z2700,Z2700⟩⟩,⟨⟨(R u79 Z341 79),Z3722,Z7104,(R u79 Z341 79)⟩,⟨Z1295,(R Z4711 u120 120),Z1295,Z1295⟩,⟨Z2095,(R (R Z5500 u87 87) u120 120),Z2095,Z2095⟩,⟨(R u113 Z2958 113),Z6463,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u79 Z551 79),Z3922,(R (R Z7252 u44 44) u82 82),(R u79 Z551 79)⟩,⟨(R u96 Z1433 96),(R Z4839 u72 72),(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨Z2287,(R Z5706 u120 120),Z2287,Z2287⟩,⟨Z3120,Z6672,Z3120,Z3120⟩⟩,⟨⟨Z703,Z4138,Z7567,Z703⟩,⟨(R u113 (R u65 Z1705 65) 113),Z4987,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2528 113),Z5984,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u63 Z3270 63),Z6818,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3359,(R Z6858 u44 44),(R u65 Z22 65)⟩,⟨(R u15 Z733 15),(R Z4314 u87 87),Z7634,(R u15 Z733 15)⟩,⟨Z1788,Z5043,Z1788,Z1788⟩,⟨(R u49 Z2549 49),Z6040,(R u49 Z2549 49),(R u49 Z2549 49)⟩⟩,⟨⟨(R u84 Z187 84),Z3581,Z6991,(R u84 Z187 84)⟩,⟨(R u22 Z1082 22),Z4496,(R u22 Z1082 22),(R u22 Z1082 22)⟩,⟨(R (R Z1950 u40 40) u46 46),(R Z5191 u120 120),(R (R Z1950 u40 40) u46 46),(R (R Z1950 u40 40) u46 46)⟩,⟨Z2767,(R Z6228 u82 82),Z2767,Z2767⟩⟩,⟨⟨(R u65 Z440 65),Z3793,Z7144,(R u65 Z440 65)⟩,⟨Z1324,(R Z4746 u72 72),Z1324,Z1324⟩,⟨(R u106 Z2172 106),Z5550,(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨(R u106 Z3010 106),Z6528,(R u106 Z3010 106),(R u106 Z3010 106)⟩⟩,⟨⟨Z595,(R Z4018 u72 72),Z7297,Z595⟩,⟨Z1491,(R (R Z4880 u72 72) u120 120),Z1491,Z1491⟩,⟨(R u110 Z2382 110),Z5791,(R u110 Z2382 110),(R u110 Z2382 110)⟩,⟨Z3188,Z6721,Z3188,Z3188⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3436,Z6899,(R u1 Z39 1)⟩,⟨(R u79 Z755 79),(R Z4356 u87 87),(R Z7681 u44 44),(R u79 Z755 79)⟩,⟨Z1834,(R Z5093 u87 87),Z1834,Z1834⟩,⟨(R u113 Z2621 113),Z6099,(R u113 Z2621 113),(R u113 Z2621 113)⟩⟩,⟨⟨(R u65 Z238 65),Z3639,(R Z7037 u82 82),(R u65 Z238 65)⟩,⟨(R Z1150 u24 24),Z4588,(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨(R u110 Z1968 110),(R Z5442 u87 87),(R u110 Z1968 110),(R u110 Z1968 110)⟩,⟨(R u63 Z2820 63),Z6283,(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨(R Z482 u42 42),Z3848,(R Z7196 u82 82),(R Z482 u42 42)⟩,⟨Z1369,(R Z4767 u72 72),Z1369,Z1369⟩,⟨(R Z2212 u44 44),(R Z5585 u120 120),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3068,Z6567,Z3068,Z3068⟩⟩,⟨⟨Z618,(R Z4061 u87 87),Z7411,Z618⟩,⟨(R u22 Z1520 22),(R Z4906 u87 87),(R u22 Z1520 22),(R u22 Z1520 22)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z5832 u120 120),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3225,Z6747,Z3225,Z3225⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3489,Z6920,(R u1 Z90 1)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4386,(R Z7725 u44 44),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u104 Z1862 104),Z5118,(R u104 Z1862 104),(R u104 Z1862 104)⟩,⟨(R Z2670 u20 20),Z6139,(R Z2670 u20 20),(R Z2670 u20 20)⟩⟩,⟨⟨(R (R Z297 u72 72) u86 86),Z3675,Z7070,(R (R Z297 u72 72) u86 86)⟩,⟨Z1282,(R Z4684 u120 120),Z1282,Z1282⟩,⟨Z2029,(R Z5477 u87 87),Z2029,Z2029⟩,⟨(R u49 Z2921 49),Z6411,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u106 Z505 106),Z3877,(R (R Z7233 u44 44) u82 82),(R u106 Z505 106)⟩,⟨(R (R Z1416 u20 20) u32 32),(R Z4818 u72 72),(R (R Z1416 u20 20) u32 32),(R (R Z1416 u20 20) u32 32)⟩,⟨Z2274,Z5663,Z2274,Z2274⟩,⟨Z3107,(R Z6611 u44 44),Z3107,Z3107⟩⟩,⟨⟨Z669,Z4106,Z7444,Z669⟩,⟨(R u96 (R u88 Z1647 88) 96),(R (R Z4963 u87 87) u120 120),(R u96 (R u88 Z1647 88) 96),(R u96 (R u88 Z1647 88) 96)⟩,⟨(R u49 Z2509 49),Z5890,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3253 127),Z6773,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩,⟨⟨⟨Z141,Z3536,Z6960,Z141⟩,⟨(R u84 Z1005 84),Z4424,(R Z7788 u44 44),(R u84 Z1005 84)⟩,⟨Z1901,Z5161,Z1901,Z1901⟩,⟨(R u49 Z2719 49),(R Z6188 u82 82),(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R Z374 u24 24),Z3737,(R Z7113 u44 44),(R Z374 u24 24)⟩,⟨Z1299,Z4718,Z1299,Z1299⟩,⟨(R Z2105 u42 42),(R Z5505 u87 87),(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨Z2976,(R Z6475 u44 44),Z2976,Z2976⟩⟩,⟨⟨Z562,(R Z3974 u72 72),(R (R Z7260 u44 44) u82 82),Z562⟩,⟨(R u96 (R u84 Z1438 84) 96),(R (R Z4846 u72 72) u120 120),(R u96 (R u84 Z1438 84) 96),(R u96 (R u84 Z1438 84) 96)⟩,⟨Z2313,(R Z5758 u120 120),Z2313,Z2313⟩,⟨Z3124,(R Z6683 u44 44),Z3124,Z3124⟩⟩,⟨⟨(R u110 Z707 110),Z4150,Z7577,(R u110 Z707 110)⟩,⟨Z1735,Z4998,Z1735,Z1735⟩,⟨(R u113 Z2532 113),Z5996,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u127 Z3296 127),Z6830,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3394,(R Z6875 u44 44),(R u65 Z26 65)⟩,⟨(R u15 Z738 15),(R Z4322 u87 87),Z7641,(R u15 Z738 15)⟩,⟨Z1797,Z5049,Z1797,Z1797⟩,⟨(R u113 Z2569 113),Z6063,(R u113 Z2569 113),(R u113 Z2569 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3587,Z6999,(R u1 Z200 1)⟩,⟨(R u22 Z1086 22),(R Z4504 u120 120),(R u22 Z1086 22),(R u22 Z1086 22)⟩,⟨(R u104 Z1954 104),(R Z5422 u87 87),(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨Z2787,Z6244,Z2787,Z2787⟩⟩,⟨⟨(R u65 Z449 65),Z3823,(R Z7166 u44 44),(R u65 Z449 65)⟩,⟨Z1337,(R Z4750 u72 72),Z1337,Z1337⟩,⟨(R u106 Z2176 106),Z5557,(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R u63 Z3023 63),Z6536,(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨Z604,(R Z4032 u72 72),(R Z7338 u44 44),Z604⟩,⟨(R Z1497 u95 95),(R (R Z4891 u72 72) u120 120),(R Z1497 u95 95),(R Z1497 u95 95)⟩,⟨(R u110 (R u106 Z2386 106) 110),(R Z5808 u120 120),(R u110 (R u106 Z2386 106) 110),(R u110 (R u106 Z2386 106) 110)⟩,⟨(R Z3200 u46 46),Z6728,(R Z3200 u46 46),(R Z3200 u46 46)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3452,(R Z6904 u82 82),(R u1 Z43 1)⟩,⟨(R u15 Z760 15),(R Z4362 u87 87),Z7689,(R u15 Z760 15)⟩,⟨Z1847,(R (R Z5099 u87 87) u120 120),Z1847,Z1847⟩,⟨(R u113 Z2632 113),Z6107,(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨(R u22 Z250 22),Z3645,(R Z7042 u82 82),(R u22 Z250 22)⟩,⟨Z1235,Z4606,Z1235,Z1235⟩,⟨Z1989,(R (R Z5451 u87 87) u120 120),Z1989,Z1989⟩,⟨(R u127 Z2849 127),Z6292,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨Z486,Z3859,(R Z7201 u82 82),Z486⟩,⟨Z1387,(R (R Z4803 u72 72) u87 87),Z1387,Z1387⟩,⟨Z2224,Z5616,Z2224,Z2224⟩,⟨Z3082,Z6579,Z3082,Z3082⟩⟩,⟨⟨(R u15 Z622 15),Z4066,Z7421,(R u15 Z622 15)⟩,⟨Z1532,Z4917,Z1532,Z1532⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z5857 u120 120),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3235 63),(R Z6752 u82 82),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3498,Z6930,(R u1 Z101 1)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4404,Z7732,(R u113 (R u65 Z857 65) 113)⟩,⟨Z1873,Z5129,Z1873,Z1873⟩,⟨Z2681,(R Z6151 u44 44),Z2681,Z2681⟩⟩,⟨⟨(R u15 Z302 15),Z3688,Z7080,(R u15 Z302 15)⟩,⟨Z1287,(R Z4698 u120 120),Z1287,Z1287⟩,⟨(R u104 Z2067 104),(R Z5483 u87 87),(R u104 Z2067 104),(R u104 Z2067 104)⟩,⟨(R u49 Z2932 49),(R Z6432 u44 44),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u15 Z518 15),Z3881,(R Z7238 u82 82),(R u15 Z518 15)⟩,⟨(R u96 (R u84 Z1425 84) 96),(R Z4824 u72 72),(R u96 (R u84 Z1425 84) 96),(R u96 (R u84 Z1425 84) 96)⟩,⟨(R u106 Z2279 106),Z5671,(R u106 Z2279 106),(R u106 Z2279 106)⟩,⟨Z3112,Z6627,Z3112,Z3112⟩⟩,⟨⟨Z688,Z4114,Z7455,Z688⟩,⟨Z1659,Z4969,Z1659,Z1659⟩,⟨(R u49 Z2517 49),Z5956,(R u49 Z2517 49),(R u49 Z2517 49)⟩,⟨(R u127 Z3258 127),Z6781,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩⟩,⟨⟨⟨Z156,Z3542,Z6972,Z156⟩,⟨(R u88 (R u84 Z1015 84) 88),Z4448,(R Z7809 u44 44),(R u88 (R u84 Z1015 84) 88)⟩,⟨Z1918,(R Z5169 u120 120),Z1918,Z1918⟩,⟨(R u113 Z2733 113),(R Z6196 u82 82),(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z3756,Z7119,(R (R Z378 u24 24) u40 40)⟩,⟨Z1303,(R Z4726 u120 120),Z1303,Z1303⟩,⟨(R u106 Z2112 106),Z5515,(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨(R Z2989 u42 42),Z6487,(R Z2989 u42 42),(R Z2989 u42 42)⟩⟩,⟨⟨Z573,(R (R Z3990 u72 72) u87 87),(R Z7270 u82 82),Z573⟩,⟨Z1452,(R Z4863 u72 72),Z1452,Z1452⟩,⟨(R Z2319 u46 46),Z5775,(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨(R u63 Z3140 63),Z6704,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u110 Z712 110),Z4168,Z7587,(R u110 Z712 110)⟩,⟨(R u106 Z1753 106),Z5016,(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R u113 Z2536 113),(R Z6011 u44 44),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3318,Z6836,Z3318,Z3318⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36498 ok36498)
