import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1_H4_R1_H4_R1_H4_R1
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
private def s24782 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1135014318951071772) (lf 57349) (lf 57349)) (node (lf 127005875364007) (lf 7822239238048180518958) (lf 127005875364007) (lf 127005875364007)) (node (lf 64327135043605) (lf 1098999268176199772) (lf 64327135043605) (lf 64327135043605)) (lf 8389615723)) (node (node (lf 13624500363) (lf 116553870327843) (lf 13624500363) (lf 13624500363)) (node (lf 130303739125925) (lf 105014500835336) (lf 130303739125925) (lf 130303739125925)) (node (lf 139103053766869) (lf 738667311682322444) (lf 139103053766869) (lf 139103053766869)) (lf 1056865)) (node (node (lf 5838659603) (lf 6863008534118911098904) (lf 5838659603) (lf 5838659603)) (node (lf 11437512780695877238806) (lf 122605479460884) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 66527500754985) (lf 8707628904894762926116) (lf 66527500754985) (lf 66527500754985)) (lf 3522871)) (node (node (lf 221199) (lf 9297942731852075089960) (lf 221199) (lf 221199)) (node (lf 47834057990151) (lf 105015306682418) (lf 47834057990151) (lf 47834057990151)) (node (lf 2007157) (lf 990902974870536260) (lf 2007157) (lf 2007157)) (lf 3285391))) (node (node (node (lf 1089541) (lf 1135014319756378152) (lf 1089541) (lf 1089541)) (node (lf 57727112241161) (lf 837769592691966006) (lf 57727112241161) (lf 57727112241161)) (node (lf 12618104422856248573974) (lf 828743699054886920) (lf 12618104422856248573974) (lf 12618104422856248573974)) (lf 2072701)) (node (node (lf 1171595) (lf 117660831187030) (lf 1171595) (lf 1171595)) (node (lf 131403384971407) (lf 12818645000) (lf 131403384971407) (lf 131403384971407)) (node (lf 1827031) (lf 1062926485121695756) (lf 1827031) (lf 1827031)) (lf 3260681)) (node (node (lf 31337759285257) (lf 1116976278525575192) (lf 31337759285257) (lf 31337759285257)) (node (lf 3825541145) (lf 1004413778584485924) (lf 3825541145) (lf 3825541145)) (node (lf 16846250187) (lf 1062939679261245476) (lf 16846250187) (lf 16846250187)) (lf 3260741)) (node (node (lf 1826959) (lf 963862685677174824) (lf 1826959) (lf 1826959)) (node (lf 1053962173196812426) (lf 1062954527768805432) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 16443662549) (lf 1099008059235991622) (lf 16443662549) (lf 16443662549)) (lf 3375485))) (node (node (node (lf 1006706695) (lf 1135014320024813612) (lf 1006706695) (lf 1006706695)) (node (lf 12349415590) (lf 981901273039798350) (lf 12349415590) (lf 12349415590)) (node (lf 104575551798932480008470554) (lf 1062940778772611080) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (lf 16980484317)) (node (node (lf 12013707411) (lf 6346382606463792283672) (lf 12013707411) (lf 12013707411)) (node (lf 11289920815357227327522) (lf 122604942295052) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 1925351) (lf 8117306064141126238228) (lf 1925351) (lf 1925351)) (lf 3522845)) (node (node (lf 3959644171) (lf 783712103512260636) (lf 3959644171) (lf 3959644171)) (node (lf 1414197357163462682) (lf 105014501097510) (lf 1414197357163462682) (lf 1414197357163462682)) (node (lf 138554371768492) (lf 8707691956389057855526) (lf 138554371768492) (lf 138554371768492)) (lf 3277139)) (node (node (lf 417827) (lf 8043564137036567134252) (lf 417827) (lf 417827)) (node (lf 12322920488879339946054) (lf 111063492804678) (lf 12322920488879339946054) (lf 12322920488879339946054)) (lf 7986798647) (lf 119859854393379))) (node (node (node (lf 1138699) (lf 878304194132918326) (lf 1138699) (lf 1138699)) (node (lf 8633913991695816810658) (lf 1117010363386036310) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 53332555816989) (lf 1098993765584617480) (lf 53332555816989) (lf 53332555816989)) (lf 2023663)) (node (node (lf 10182981044251920580612) (lf 9297915701458217795608) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 16443138197) (lf 1004396185324437524) (lf 16443138197) (lf 16443138197)) (node (lf 7852564549) (lf 1098959680724041748) (lf 7852564549) (lf 7852564549)) (lf 3162411)) (node (node (lf 10478164982626875817996) (lf 6420241649148895789096) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 138550948757660) (lf 990896932791222314) (lf 138550948757660) (lf 138550948757660)) (node (lf 7852679219) (lf 990893079265853496) (lf 7852679219) (lf 7852679219)) (lf 3440993)) (node (node (lf 1368103) (lf 94565516820524) (lf 1368103) (lf 1368103)) (node (lf 133605361344659) (lf 122609103339594) (lf 133605361344659) (lf 133605361344659)) (lf 70926621122617) (lf 107212585173016)))) (node (node (node (node (lf 155659) (lf 783718705078321192) (lf 155659) (lf 155659)) (node (lf 8486322021408760414342) (lf 9150422825756193669166) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 14295916693) (lf 134153237332072) (lf 14295916693) (lf 14295916693)) (lf 8255266907)) (node (node (lf 3020136461) (lf 13087014990) (lf 3020136461) (lf 3020136461)) (node (lf 11611185293) (lf 105015708942344) (lf 11611185293) (lf 11611185293)) (node (lf 138553297944788) (lf 747674510937079820) (lf 138553297944788) (lf 138553297944788)) (lf 3187075)) (node (node (lf 12282175639) (lf 9297978751853001097240) (lf 12282175639) (lf 12282175639)) (node (lf 135801968418983) (lf 1099000914557960212) (lf 135801968418983) (lf 135801968418983)) (node (lf 13282196222757368004648) (lf 8117396144929766834212) (lf 13282196222757368004648) (lf 13282196222757368004648)) (lf 3506491)) (node (node (lf 1319063) (lf 819747497601056808) (lf 1319063) (lf 1319063)) (node (lf 12027736550504384708614) (lf 1098983324385181746) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 68727597867109) (lf 990907372917112900) (lf 68727597867109) (lf 68727597867109)) (lf 3195253))) (node (node (node (lf 4630585349) (lf 878304193461829676) (lf 4630585349) (lf 4630585349)) (node (lf 31338833158153) (lf 9150539923744552026166) (lf 31338833158153) (lf 31338833158153)) (node (lf 1761493) (lf 1062930883167813640) (lf 1761493) (lf 1761493)) (lf 14020102025499227619436)) (node (node (lf 11745222791) (lf 119859854573658) (lf 11745222791) (lf 11745222791)) (node (lf 1071961176664260750) (lf 134153237331976) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1585337444088922144) (lf 8117477196528920117260) (lf 1585337444088922144) (lf 1585337444088922144)) (lf 3178773)) (node (node (lf 10268893333) (lf 6715371533333206204444) (lf 10268893333) (lf 10268893333)) (node (lf 12416639145) (lf 1004423674189283364) (lf 12416639145) (lf 12416639145)) (node (lf 7584194667) (lf 8707773020082839044132) (lf 7584194667) (lf 7584194667)) (lf 3260743)) (node (node (lf 270365) (lf 9298140890235679752232) (lf 270365) (lf 270365)) (node (lf 7315628107) (lf 14965850180) (lf 7315628107) (lf 7315628107)) (node (lf 16712114389) (lf 9003002010946742485066) (lf 16712114389) (lf 16712114389)) (lf 3506557))) (node (node (node (lf 4764852231) (lf 954858784151855150) (lf 4764852231) (lf 4764852231)) (node (lf 32438613270539) (lf 7516979278) (lf 32438613270539) (lf 32438613270539)) (node (lf 138003542139091) (lf 101162049536008) (lf 138003542139091) (lf 138003542139091)) (lf 1007735)) (node (node (lf 12013756563) (lf 702645112269930520) (lf 12013756563) (lf 12013756563)) (node (lf 12282388627) (lf 1004418175020449804) (lf 12282388627) (lf 12282388627)) (node (lf 1925315) (lf 828743699994705940) (lf 1925315) (lf 1925315)) (lf 3473695)) (node (node (lf 12550643867) (lf 9150404801462079504412) (lf 12550643867) (lf 12550643867)) (node (lf 16845856939) (lf 990896932522786854) (lf 16845856939) (lf 16845856939)) (node (lf 7449960495) (lf 1062942977796128810) (lf 7449960495) (lf 7449960495)) (lf 3408215)) (node (node (lf 1466531) (lf 9297942734051098345516) (lf 1466531) (lf 1466531)) (node (lf 50033618231379) (lf 120959097602118) (lf 50033618231379) (lf 50033618231379)) (lf 16712130775) (lf 878294296514854936))) (node (node (node (lf 2885804043) (lf 981891933365026870) (lf 2885804043) (lf 2885804043)) (node (lf 1417261) (lf 136347495825504) (lf 1417261) (lf 1417261)) (node (lf 6241869853) (lf 129749620686856) (lf 6241869853) (lf 6241869853)) (lf 1958079)) (node (node (lf 10537312403) (lf 7822194189957278826520) (lf 10537312403) (lf 10537312403)) (node (lf 12416491669) (lf 1004403881905946644) (lf 12416491669) (lf 12416491669)) (node (lf 15906676901) (lf 8707773011286746021908) (lf 15906676901) (lf 15906676901)) (lf 3359023)) (node (node (lf 14832345243) (lf 7822194198753371848744) (lf 14832345243) (lf 14832345243)) (node (lf 175930450837536) (lf 1062954526829281322) (lf 175930450837536) (lf 175930450837536)) (node (lf 8255332403) (lf 8117513249515194957880) (lf 8255332403) (lf 8255332403)) (lf 3539297)) (node (node (lf 56628540137479) (lf 9298113870836938735660) (lf 56628540137479) (lf 56628540137479)) (node (lf 8929206032956583854226) (lf 1099000918181838922) (lf 8929206032956583854226) (lf 8929206032956583854226)) (lf 13872528070710259417144) (lf 878296495806578716)))) (node (node (node (node (lf 1138821) (lf 107213658636328) (lf 1138821) (lf 1138821)) (node (lf 31338833174565) (lf 9298113871936450363438) (lf 31338833174565) (lf 31338833174565)) (node (lf 16443482325) (lf 666609712007053320) (lf 16443482325) (lf 16443482325)) (lf 16980599003)) (node (node (lf 10537246853) (lf 981901273039798307) (lf 10537246853) (lf 10537246853)) (node (lf 1062944631225090188) (lf 12818366472) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1135028616763703452) (lf 828739301813977100) (lf 1135028616763703452) (lf 1135028616763703452)) (lf 3293443)) (node (node (lf 12282159239) (lf 1134990677303214104) (lf 12282159239) (lf 12282159239)) (node (lf 9076653869361651925142) (lf 1004400584444756004) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 7315742763) (lf 90164651655204) (lf 7315742763) (lf 7315742763)) (lf 3408193)) (node (node (lf 1269911) (lf 7822257249148155150376) (lf 1269911) (lf 1269911)) (node (lf 5302214667) (lf 105015709057080) (lf 5302214667) (lf 5302214667)) (node (lf 13724936103172250681444) (lf 1062970465587003460) (lf 13724936103172250681444) (lf 13724936103172250681444)) (lf 3252619))) (node (node (node (lf 2483200005) (lf 94568939520044) (lf 2483200005) (lf 2483200005)) (node (lf 7046897705) (lf 1135007169977778230) (lf 7046897705) (lf 7046897705)) (node (lf 2040021) (lf 90164517175304) (lf 2040021) (lf 2040021)) (lf 16980599021)) (node (node (lf 1204243) (lf 10939662432) (lf 1204243) (lf 1204243)) (node (lf 925743) (lf 860277698176778252) (lf 925743) (lf 925743)) (node (lf 876647) (lf 8117513225325939146764) (lf 876647) (lf 876647)) (lf 3326229)) (node (node (lf 828750302635278484) (lf 9150341751067296202780) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 136901614297257) (lf 1062972118612672548) (lf 136901614297257) (lf 136901614297257)) (node (lf 7584194605) (lf 8707854084876131860516) (lf 7584194605) (lf 7584194605)) (lf 3490125)) (node (node (lf 794657) (lf 1116985074618597416) (lf 794657) (lf 794657)) (node (lf 6241689613) (lf 120959097602116) (lf 6241689613) (lf 6241689613)) (node (lf 9298276040563618513108) (lf 8707854110164899299410) (lf 9298276040563618513108) (lf 9298276040563618513108)) (lf 3408255))) (node (node (node (lf 11208417415) (lf 95668451147822) (lf 11208417415) (lf 11208417415)) (node (lf 90068884532266470469812234) (lf 981901273442500692) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 8191345281055680184474) (lf 115454224400392) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 2105595)) (node (node (lf 1220629) (lf 6420223625954293252120) (lf 1220629) (lf 1220629)) (node (lf 1515699) (lf 1062954524816015372) (lf 1515699) (lf 1515699)) (node (lf 1876069) (lf 828743702276407316) (lf 1876069) (lf 1876069)) (lf 3195173)) (node (node (lf 14698373275) (lf 9298113862040845713436) (lf 14698373275) (lf 14698373275)) (node (lf 2072763) (lf 1098983323579875366) (lf 2072763) (lf 2072763)) (node (lf 131407344877742) (lf 909824986230325298) (lf 131407344877742) (lf 131407344877742)) (lf 3391835)) (node (node (lf 88255274378863047984037892) (lf 8043600165833586163756) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 63227757748243) (lf 129755190755398) (lf 63227757748243) (lf 63227757748243)) (lf 16577781975) (lf 878297595049787416))) (node (node (node (lf 9597722763) (lf 1135014320695902262) (lf 9597722763) (lf 9597722763)) (node (lf 24741897609229) (lf 105014367084580) (lf 24741897609229) (lf 24741897609229)) (node (lf 53332555767837) (lf 666609715228344332) (lf 53332555767837) (lf 53332555767837)) (lf 8658067569)) (node (node (lf 14295441557) (lf 774702706307989528) (lf 14295441557) (lf 14295441557)) (node (lf 2007205) (lf 122605479182356) (lf 2007205) (lf 2007205)) (node (lf 7449944167) (lf 990873288862040084) (lf 7449944167) (lf 7449944167)) (lf 3260721)) (node (node (lf 121506572181645) (lf 774711502401011752) (lf 121506572181645) (lf 121506572181645)) (node (lf 614467) (lf 105015306387506) (lf 614467) (lf 614467)) (node (lf 16443662547) (lf 9003002001051137835064) (lf 16443662547) (lf 16443662547)) (lf 3309923)) (node (node (lf 88859811120682653817520134) (lf 981879283209945132) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 64327672045651) (lf 1062964973599031378) (lf 64327672045651) (lf 64327672045651)) (lf 16712130745) (lf 878304192388087836)))) (node (node (node (node (lf 1204359) (lf 107213658783784) (lf 1204359) (lf 1204359)) (node (lf 2751782921) (lf 1135002771931267118) (lf 2751782921) (lf 2751782921)) (node (lf 1098999269653364884) (lf 909804095508938760) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 16846250203)) (node (node (lf 1171471) (lf 116561319690324) (lf 1171471) (lf 1171471)) (node (lf 61026049777679) (lf 115461539381256) (lf 61026049777679) (lf 61026049777679)) (node (lf 778331) (lf 76970512121868) (lf 778331) (lf 778331)) (lf 3449251)) (node (node (lf 1253401) (lf 9298140881439586730008) (lf 1253401) (lf 1253401)) (node (lf 3825655849) (lf 122606552907812) (lf 3825655849) (lf 3825655849)) (node (lf 15906726091) (lf 90166933356580) (lf 15906726091) (lf 15906726091)) (lf 3522881)) (node (node (lf 1237135) (lf 954855486422417448) (lf 1237135) (lf 1237135)) (node (lf 58829979607051) (lf 990896933730746424) (lf 58829979607051) (lf 58829979607051)) (node (lf 139104933028083) (lf 1099008059235991620) (lf 139104933028083) (lf 139104933028083)) (lf 3506553))) (node (node (node (lf 11074117765) (lf 94565516730412) (lf 11074117765) (lf 11074117765)) (node (lf 101166412513444) (lf 102262098362426) (lf 101166412513444) (lf 101166412513444)) (node (lf 1794139) (lf 1062939679260966920) (lf 1794139) (lf 1794139)) (lf 17249050845)) (node (node (lf 3422740499) (lf 138551552344160) (lf 3422740499) (lf 3422740499)) (node (lf 1369155862459154472) (lf 860285394758287372) (lf 1369155862459154472) (lf 1369155862459154472)) (node (lf 1925349) (lf 1062926485121990668) (lf 1925349) (lf 1925349)) (lf 3375389)) (node (node (lf 3959660571) (lf 774704904257503260) (lf 3959660571) (lf 3959660571)) (node (lf 1531963) (lf 860285396503117862) (lf 1531963) (lf 1531963)) (node (lf 1135037413930598572) (lf 9003074047650059616292) (lf 1135037413930598572) (lf 1135037413930598572)) (lf 3457359)) (node (node (lf 1335331) (lf 6862972516317008347180) (lf 1335331) (lf 1335331)) (node (lf 1495245658788495372) (lf 129755190755396) (lf 1495245658788495372) (lf 1495245658788495372)) (node (lf 8121147479) (lf 1098999263142936668) (lf 8121147479) (lf 8121147479)) (lf 107212852977692))) (node (node (node (lf 1188972292462395396) (lf 1116988376039227438) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 102816082649227) (lf 1135023662652325972) (lf 102816082649227) (lf 102816082649227)) (node (lf 1810525) (lf 134148203773960) (lf 1810525) (lf 1810525)) (lf 2105535)) (node (node (lf 46731190542357) (lf 7822176175558769311768) (lf 46731190542357) (lf 46731190542357)) (node (lf 1466517) (lf 860277698713649172) (lf 1466517) (lf 1466517)) (node (lf 7047258149) (lf 945837291111743508) (lf 7047258149) (lf 7047258149)) (lf 3326245)) (node (node (lf 51129505521685) (lf 1116978477548699676) (lf 51129505521685) (lf 51129505521685)) (node (lf 1417373) (lf 105014769516586) (lf 1417373) (lf 1417373)) (node (lf 8657969257) (lf 990893079265837112) (lf 8657969257) (lf 8657969257)) (lf 3539291)) (node (node (lf 11342749829) (lf 9297978762848117375020) (lf 11342749829) (lf 11342749829)) (node (lf 133605092925651) (lf 1004418179181199434) (lf 133605092925651) (lf 133605092925651)) (lf 2039929) (lf 963859940656201752))) (node (node (node (lf 11476787339) (lf 107214866743354) (lf 11476787339) (lf 11476787339)) (node (lf 7315234853) (lf 105013292728328) (lf 7315234853) (lf 7315234853)) (node (lf 8389369941) (lf 6272631652368769122316) (lf 8389369941) (lf 8389369941)) (lf 8658034785)) (node (node (lf 1237015) (lf 6862972505321892069400) (lf 1237015) (lf 1237015)) (node (lf 31339772796967) (lf 1004418175557320724) (lf 31339772796967) (lf 31339772796967)) (node (lf 7449927719) (lf 1098959680724336660) (lf 7449927719) (lf 7449927719)) (lf 3326259)) (node (node (lf 270363) (lf 6862972514117985091624) (lf 270363) (lf 270363)) (node (lf 6778691653) (lf 909832140035276850) (lf 6778691653) (lf 6778691653)) (node (lf 16846315731) (lf 115454224416836) (lf 16846315731) (lf 16846315731)) (lf 3260777)) (node (node (lf 100616656707719) (lf 1135001672419639340) (lf 100616656707719) (lf 100616656707719)) (node (lf 64327135158293) (lf 120959097700444) (lf 64327135158293) (lf 64327135158293)) (lf 17249018041) (lf 981891931620196380))))) (node (node (node (node (node (lf 286725) (lf 774711505823563816) (lf 286725) (lf 286725)) (node (lf 6715398561535624495238) (lf 819750796135940142) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 12544308438262509879316) (lf 1099000919389798492) (lf 12544308438262509879316) (lf 12544308438262509879316)) (lf 8389615707)) (node (node (lf 7453250302387237781643) (lf 116561319460942) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 11611234445) (lf 105014769303560) (lf 11611234445) (lf 11611234445)) (node (lf 121510733455517) (lf 8707601870102859120652) (lf 121510733455517) (lf 121510733455517)) (lf 17249050873)) (node (node (lf 5838921751) (lf 7822239225953552613400) (lf 5838921751) (lf 5838921751)) (node (lf 101717107957927) (lf 1062954525352886292) (lf 101717107957927) (lf 101717107957927)) (node (lf 66528037642281) (lf 801730898189238308) (lf 66528037642281) (lf 66528037642281)) (lf 3326265)) (node (node (lf 188431) (lf 6863008542915004121128) (lf 188431) (lf 188431)) (node (lf 56630687883271) (lf 122607492726834) (lf 56630687883271) (lf 56630687883271)) (node (lf 68727597867123) (lf 111057654333508) (lf 68727597867123) (lf 68727597867123)) (lf 3457393))) (node (node (node (lf 872488965) (lf 783720904101576748) (lf 872488965) (lf 872488965)) (node (lf 3825541157) (lf 9150422830154240180278) (lf 3825541157) (lf 3825541157)) (node (lf 16577650899) (lf 81368424022024) (lf 16577650899) (lf 16577650899)) (lf 70926889558125)) (node (node (lf 1171591) (lf 117660831318102) (lf 1171591) (lf 1171591)) (node (lf 131403384938639) (lf 14966128648) (lf 131403384938639) (lf 131403384938639)) (node (lf 1585337444088922204) (lf 1098955282677530636) (lf 1585337444088922204) (lf 1585337444088922204)) (lf 3293449)) (node (node (lf 10330320810210796666888) (lf 1134990677303492632) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 8120639529) (lf 945860936114782244) (lf 8120639529) (lf 8120639529)) (node (lf 16846250155) (lf 1098968476817080356) (lf 16846250155) (lf 16846250155)) (lf 3293509)) (node (node (lf 8191210140627507527822) (lf 963862686750916648) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 6241738821) (lf 1098983324787834936) (lf 6241738821) (lf 6241738821)) (node (lf 139104933028069) (lf 945866979402203210) (lf 139104933028069) (lf 139104933028069)) (lf 3391869))) (node (node (node (lf 2617319431) (lf 819750800632234030) (lf 2617319431) (lf 2617319431)) (node (lf 12349415588) (lf 116554675683406) (lf 12349415588) (lf 12349415588)) (node (lf 104576584825608357357961242) (lf 1062942977795899400) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 9445872513900345131228)) (node (node (lf 14161191059) (lf 6715317487938654404632) (lf 14161191059) (lf 14161191059)) (node (lf 11289920813158002606098) (lf 122604942311436) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 1990887) (lf 8707601874500905631764) (lf 1990887) (lf 1990887)) (lf 3359007)) (node (node (lf 6107127819) (lf 783712104586002460) (lf 6107127819) (lf 6107127819)) (node (lf 1414197357163397146) (lf 122606687141926) (lf 1414197357163397146) (lf 1414197357163397146)) (node (lf 1957999) (lf 909818389160558630) (lf 1957999) (lf 1957999)) (lf 3342675)) (node (node (lf 1351843) (lf 783720899605282860) (lf 1351843) (lf 1351843)) (node (lf 12322920488879339945998) (lf 122609103093830) (lf 12322920488879339945998) (lf 12322920488879339945998)) (lf 7986667575) (lf 13087014947))) (node (node (node (lf 1812045835) (lf 107214598160438) (lf 1812045835) (lf 1812045835)) (node (lf 8633859947400709554314) (lf 119854284406874) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 6241869909) (lf 120953259130888) (lf 6241869909) (lf 6241869909)) (lf 2023647)) (node (node (lf 10182981046450943836164) (lf 6420241640352802766872) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 1515685) (lf 860285395295158292) (lf 1515685) (lf 1515685)) (node (lf 7852564517) (lf 1062930883168223252) (lf 7852564517) (lf 7852564517)) (lf 3195179)) (node (node (lf 10478164980977407000588) (lf 6715389554328785485864) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1564859) (lf 1004423674591936554) (lf 1564859) (lf 1564859)) (node (lf 7986896979) (lf 8117477220718175928376) (lf 7986896979) (lf 7986896979)) (lf 3473761)) (node (node (lf 30239724216359) (lf 954857685445673004) (lf 30239724216359) (lf 30239724216359)) (node (lf 8929206034056162730178) (lf 1062960575552520266) (lf 8929206034056162730178) (lf 8929206034056162730178)) (lf 66528306077753) (lf 1116999920173121560)))) (node (node (node (node (lf 286739) (lf 878297596123529256) (lf 286739) (lf 286739)) (node (lf 8486322024707295297670) (lf 954858784957300782) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 134705007206611) (lf 134155384815720) (lf 134705007206611) (lf 134705007206611)) (lf 8255135803)) (node (node (lf 9887652997285959254020) (lf 13087146062) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 15906218149) (lf 122607894986760) (lf 15906218149) (lf 15906218149)) (node (lf 121510666338460) (lf 8707610877302113878028) (lf 121510666338460) (lf 121510666338460)) (lf 3195139)) (node (node (lf 14429659287) (lf 837753100017549336) (lf 14429659287) (lf 14429659287)) (node (lf 135801968320663) (lf 860278799299035172) (lf 135801968320663) (lf 135801968320663)) (node (lf 13282196226605860028456) (lf 828752498369429540) (lf 13282196226605860028456) (lf 13282196226605860028456)) (lf 3522875)) (node (node (lf 1319055) (lf 819747498674798632) (lf 1319055) (lf 1319055)) (node (lf 1663051) (lf 1099000916571226162) (lf 1663051) (lf 1663051)) (node (lf 68727597867093) (lf 115455700910148) (lf 68727597867093) (lf 68727597867093)) (lf 3277173))) (node (node (node (lf 1409392645) (lf 954870334929666092) (lf 1409392645) (lf 1409392645)) (node (lf 57728185999397) (lf 963870383332311094) (lf 57728185999397) (lf 57728185999397)) (node (lf 14430150809) (lf 1098959680723648520) (lf 14430150809) (lf 14430150809)) (lf 14020102025499227619420)) (node (node (lf 1171597) (lf 1117012567442522202) (lf 1171597) (lf 1171597)) (node (lf 1071961176664227982) (lf 134155384815624) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 843877) (lf 909804097522712588) (lf 843877) (lf 843877)) (lf 3195157)) (node (node (lf 12416393367) (lf 7822176177757792567324) (lf 12416393367) (lf 12416393367)) (node (lf 12416639129) (lf 105014367158308) (lf 12416639129) (lf 12416639129)) (node (lf 62129722712109) (lf 8117513238520078680100) (lf 62129722712109) (lf 62129722712109)) (lf 3293511)) (node (node (lf 6509830173) (lf 92366493712424) (lf 6509830173) (lf 6509830173)) (node (lf 6241738765) (lf 111063492804676) (lf 6241738765) (lf 6241738765)) (node (lf 139104664461525) (lf 1062960569982451786) (lf 139104664461525) (lf 139104664461525)) (lf 3539325))) (node (node (node (lf 4764917767) (lf 963865988708352046) (lf 4764917767) (lf 4764917767)) (node (lf 58827831877675) (lf 8043744303011894837332) (lf 58827831877675) (lf 58827831877675)) (node (lf 121510733439131) (lf 1062950674377408520) (lf 121510733439131) (lf 121510733439131)) (lf 1007727)) (node (node (lf 14161240211) (lf 9150287705672744402968) (lf 14161240211) (lf 14161240211)) (node (lf 16308953267) (lf 1004423672578670604) (lf 16308953267) (lf 16308953267)) (node (lf 1925283) (lf 7453313349478921994260) (lf 1925283) (lf 1925283)) (lf 3490079)) (node (node (lf 14698127515) (lf 8043735265026314502172) (lf 14698127515) (lf 14698127515)) (node (lf 9224227823600260169882) (lf 1004423674323501094) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 7449731119) (lf 1062942977796407338) (lf 7449731119) (lf 7449731119)) (lf 3424599)) (node (node (lf 1351717) (lf 6863008545114027376684) (lf 1351717) (lf 1351717)) (node (lf 63227757764691) (lf 122610311200838) (lf 63227757764691) (lf 63227757764691)) (lf 16712130743) (lf 774708756306296856))) (node (node (node (lf 5033287691) (lf 107214598307894) (lf 5033287691) (lf 5033287691)) (node (lf 3020251173) (lf 138546787516512) (lf 3020251173) (lf 3020251173)) (node (lf 68725718605853) (lf 1099008059235991560) (lf 68725718605853) (lf 68725718605853)) (lf 9445859000902036996286)) (node (node (lf 86321931657349) (lf 7895981166252251250712) (lf 86321931657349) (lf 86321931657349)) (node (lf 16443187365) (lf 105013293121556) (lf 16443187365) (lf 16443187365)) (node (lf 16443547813) (lf 8117513229723985657876) (lf 16443547813) (lf 16443547813)) (lf 3457327)) (node (node (lf 10805813389) (lf 7895981175048344272936) (lf 10805813389) (lf 10805813389)) (node (lf 1597507) (lf 1062972119015325738) (lf 1597507) (lf 1597507)) (node (lf 7718199347) (lf 9002956965054864048184) (lf 7718199347) (lf 7718199347)) (lf 3162467)) (node (node (lf 88858040197222780681601030) (lf 963864884700430380) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 8929206034056095482002) (lf 1004423677276291154) (lf 8929206034056095482002) (lf 8929206034056095482002)) (lf 13872528070710125199416) (lf 783715955829489692)))) (node (node (node (node (lf 1204357) (lf 954870334661230632) (lf 1204357) (lf 1204357)) (node (lf 22542605918217) (lf 981880383795314734) (lf 22542605918217) (lf 22542605918217)) (node (lf 14832803989) (lf 738667307118723080) (lf 14832803989) (lf 14832803989)) (lf 16980598971)) (node (node (lf 11610988677) (lf 981901280086278228) (lf 11610988677) (lf 11610988677)) (node (lf 1433647) (lf 14965850120) (lf 1433647) (lf 1433647)) (node (lf 138553297895580) (lf 7453313345080875483148) (lf 138553297895580) (lf 138553297895580)) (lf 3318163)) (node (node (lf 14429642887) (lf 954846691403137048) (lf 14429642887) (lf 14429642887)) (node (lf 9076653869361651826838) (lf 860288694903832612) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 7181262891) (lf 909817289648930852) (lf 7181262891) (lf 7181262891)) (lf 3440961)) (node (node (lf 1269903) (lf 837761896110571560) (lf 1269903) (lf 1269903)) (node (lf 7181393995) (lf 122607895101496) (lf 7181393995) (lf 7181393995)) (node (lf 13724918087124272316500) (lf 1098999263142838340) (lf 13724918087124272316500) (lf 13724918087124272316500)) (lf 3375481))) (node (node (node (lf 4630683653) (lf 107213927219244) (lf 4630683653) (lf 4630683653)) (node (lf 7046766601) (lf 1116992771199991862) (lf 7046766601) (lf 7046766601)) (node (lf 1745049) (lf 909817289648668680) (lf 1745049) (lf 1745049)) (lf 16980599005)) (node (node (lf 1812111379) (lf 7516979267) (lf 1812111379) (lf 1812111379)) (node (lf 368681) (lf 1004392886252634124) (lf 368681) (lf 368681)) (node (lf 942183) (lf 990868890815528972) (lf 942183) (lf 942183)) (lf 3375385)) (node (node (lf 1269787) (lf 9297915703657241051164) (lf 1269787) (lf 1269787)) (node (lf 12416524441) (lf 1098983323445657636) (lf 12416524441) (lf 12416524441)) (node (lf 8389500973) (lf 9003001990056021557284) (lf 8389500973) (lf 8389500973)) (lf 3359055)) (node (node (lf 10805813401) (lf 1134999473396514856) (lf 10805813401) (lf 10805813401)) (node (lf 7315431437) (lf 122610311200836) (lf 7315431437) (lf 7315431437)) (node (lf 2023543) (lf 9003002015344788996178) (lf 2023543) (lf 2023543)) (lf 3441023))) (node (node (node (lf 91269532598407) (lf 107214061436974) (lf 91269532598407) (lf 91269532598407)) (node (lf 102816082665643) (lf 116555749523540) (lf 102816082665643) (lf 102816082665643)) (node (lf 9224371956933029675162) (lf 120952453627912) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 2105591)) (node (node (lf 15944596496403) (lf 6715371531134182948888) (lf 15944596496403) (lf 15944596496403)) (node (lf 12416606373) (lf 1062972117002059788) (lf 12416606373) (lf 12416606373)) (node (lf 7315726437) (lf 8707691946493453205524) (lf 7315726437) (lf 7315726437)) (lf 3227941)) (node (node (lf 8043618171440365453450) (lf 981870487116922908) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 12550774941) (lf 1099000915765919782) (lf 12550774941) (lf 12550774941)) (node (lf 7584211049) (lf 1062947375842918450) (lf 7584211049) (lf 7584211049)) (lf 3440987)) (node (node (lf 10773348921001831055364) (lf 819749696624312364) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 102158438002440724053245970) (lf 129757338239046) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (lf 16577781943) (lf 878301993096364056))) (node (node (node (lf 10403029131) (lf 954870335869190202) (lf 10403029131) (lf 10403029131)) (node (lf 59926403964965) (lf 134153237332063) (lf 59926403964965) (lf 59926403964965)) (node (lf 8389402717) (lf 7453151215494289850380) (lf 8389402717) (lf 8389402717)) (lf 8658067553)) (node (node (lf 10537312389) (lf 9150359763266782461976) (lf 10537312389) (lf 10537312389)) (node (lf 2007189) (lf 909832138022010900) (lf 2007189) (lf 2007189)) (node (lf 7986815079) (lf 8707854076080038838292) (lf 7986815079) (lf 7986815079)) (lf 3162419)) (node (node (lf 14832345237) (lf 9150359772062875484200) (lf 14832345237) (lf 14832345237)) (node (lf 680003) (lf 122607492431922) (lf 680003) (lf 680003)) (node (lf 16443662515) (lf 1062950674377801784) (lf 16443662515) (lf 16443662515)) (lf 3342691)) (node (node (lf 100617059377319) (lf 981879284283686956) (lf 100617059377319) (lf 100617059377319)) (node (lf 51132995624981) (lf 1062972121699680338) (lf 51132995624981) (lf 51132995624981)) (lf 17249018101) (lf 107212853329948)))) (node (node (node (node (lf 1204363) (lf 92369916395560) (lf 1204363) (lf 1204363)) (node (lf 7046766631) (lf 1116988373153480750) (lf 7046766631) (lf 7046766631)) (node (lf 1761367) (lf 990868890009567240) (lf 1761367) (lf 1761367)) (lf 16846250171)) (node (node (lf 5301723147) (lf 1117009268907638868) (lf 5301723147) (lf 5301723147)) (node (lf 11142328842320922066958) (lf 122609640030216) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 778327) (lf 909804095509397516) (lf 778327) (lf 778327)) (lf 3383707)) (node (node (lf 13745439023113) (lf 83570400690200) (lf 13745439023113) (lf 13745439023113)) (node (lf 3825655833) (lf 105014366879780) (lf 3825655833) (lf 3825655833)) (node (lf 15906726059) (lf 1062939679261229092) (lf 15906726059) (lf 15906726059)) (lf 3547567)) (node (node (lf 1564823) (lf 954855487496159272) (lf 1564823) (lf 1564823)) (node (lf 128657491845314) (lf 1004423675531460664) (lf 128657491845314) (lf 128657491845314)) (node (lf 16712114419) (lf 990902974870536262) (lf 16712114419) (lf 16712114419)) (lf 3539321))) (node (node (node (lf 11074183301) (lf 107213927350316) (lf 11074183301) (lf 11074183301)) (node (lf 101166412513444) (lf 1116994970223116346) (lf 101166412513444) (lf 101166412513444)) (node (lf 51133398278219) (lf 1098968476816801800) (lf 51133398278219) (lf 51133398278219)) (lf 139104664527069)) (node (node (lf 5570453523) (lf 136352529055856) (lf 5570453523) (lf 5570453523)) (node (lf 1466419) (lf 860288693293219852) (lf 1466419) (lf 1466419)) (node (lf 1990885) (lf 9003074034455920082956) (lf 1990885) (lf 1990885)) (lf 3391773)) (node (node (lf 6107144219) (lf 774704905331245084) (lf 6107144219) (lf 6107144219)) (node (lf 32439015923739) (lf 860288695038050342) (lf 32439015923739) (lf 32439015923739)) (node (lf 130307833233580) (lf 828753595465138214) (lf 130307833233580) (lf 130307833233580)) (lf 3490127)) (node (node (lf 303139) (lf 783720898397323308) (lf 303139) (lf 303139)) (node (lf 1495254456089526284) (lf 129757338239044) (lf 1495254456089526284) (lf 1495254456089526284)) (node (lf 8121147447) (lf 9003074078436385194076) (lf 8121147447) (lf 8121147447)) (lf 95668450910254))) (node (node (node (lf 9740061028098481635332) (lf 1116999921649516590) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 129205167055019) (lf 981902372954128470) (lf 129205167055019) (lf 129205167055019)) (node (lf 53332555817045) (lf 111057654333448) (lf 53332555817045) (lf 53332555817045)) (lf 2056439)) (node (node (lf 46730922074117) (lf 756688306724732952) (lf 46730922074117) (lf 46730922074117)) (node (lf 2007219) (lf 1004392886789505044) (lf 2007219) (lf 2007219)) (node (lf 7852630117) (lf 990873288056537108) (lf 7852630117) (lf 7852630117)) (lf 3162407)) (node (node (lf 51129237020685) (lf 1134992876326617116) (lf 51129237020685) (lf 51129237020685)) (node (lf 2072749) (lf 122606955561002) (lf 2072749) (lf 2072749)) (node (lf 13577380161132323242088) (lf 101162049634360) (lf 13577380161132323242088) (lf 13577380161132323242088)) (lf 3318163)) (node (node (lf 15369314469) (lf 837764095133827116) (lf 15369314469) (lf 15369314469)) (node (lf 120410819158163) (lf 990902981514461258) (lf 120410819158163) (lf 120410819158163)) (lf 66528440393833) (lf 963877532842246168))) (node (node (node (lf 13624270987) (lf 107214866874426) (lf 13624270987) (lf 13624270987)) (node (lf 7315234829) (lf 122605478772744) (lf 7315234829) (lf 7315234829)) (node (lf 6241820701) (lf 738667309266403340) (lf 6241820701) (lf 6241820701)) (lf 1056889)) (node (node (lf 1677910035) (lf 7822203197156533583896) (lf 1677910035) (lf 1677910035)) (node (lf 65424633258023) (lf 990896931314827284) (lf 65424633258023) (lf 65424633258023)) (node (lf 6912794663) (lf 6789149506826970382372) (lf 6912794663) (lf 6912794663)) (lf 3359031)) (node (node (lf 270359) (lf 7822203205952626606120) (lf 270359) (lf 270359)) (node (lf 5704818693) (lf 945860937054306354) (lf 5704818693) (lf 5704818693)) (node (lf 16846315699) (lf 120952453644356) (lf 16846315699) (lf 16846315699)) (lf 3309929)) (node (node (lf 127005875314855) (lf 1116987273641852972) (lf 127005875314855) (lf 127005875314855)) (node (lf 64327672045637) (lf 122610311299164) (lf 64327672045637) (lf 64327672045637)) (lf 1153058410315284664) (lf 107212853477404))))) (node (node (node (node (node (lf 90119) (lf 774711499381112872) (lf 90119) (lf 90119)) (node (lf 8486322024707362447522) (lf 819750797209681966) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 14832804051) (lf 129755190755432) (lf 14832804051) (lf 14832804051)) (lf 8389615675)) (node (node (lf 1155085) (lf 117660831105102) (lf 1155085) (lf 1155085)) (node (lf 15906218155) (lf 105015306240008) (lf 15906218155) (lf 15906218155)) (node (lf 139103053766813) (lf 9002749775282748817420) (lf 139103053766813) (lf 139103053766813)) (lf 17249042680)) (node (node (lf 10268893331) (lf 819738702581776408) (lf 10268893331) (lf 10268893331)) (node (lf 101717107859607) (lf 1062972117538930708) (lf 101717107859607) (lf 101717107859607)) (node (lf 108807751488355205487820840) (lf 828752495953510436) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (lf 3359035)) (node (node (lf 10551960966120767406094) (lf 819747496393097256) (lf 10551960966120767406094) (lf 10551960966120767406094)) (node (lf 12027736550504854511682) (lf 1062954527366152242) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 66528306159701) (lf 1062960569982206020) (lf 66528306159701) (lf 66528306159701)) (lf 3482023))) (node (node (node (lf 1409359877) (lf 783720897659125804) (lf 1409359877) (lf 1409359877)) (node (lf 2751766537) (lf 954863183003811894) (lf 2751766537) (lf 2751766537)) (node (lf 14430134423) (lf 945837291111350280) (lf 14430134423) (lf 14430134423)) (lf 68727329366109)) (node (node (lf 1433743) (lf 1135024766928781398) (lf 1433743) (lf 1433743)) (node (lf 855780147877691534) (lf 129755190755336) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 12987084341976450695200) (lf 990868890010042380) (lf 12987084341976450695200) (lf 12987084341976450695200)) (lf 3326217)) (node (node (lf 10330428900450345598996) (lf 6346436651858344083484) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 8120639513) (lf 1004418176631062564) (lf 8120639513) (lf 8120639513)) (node (lf 15772246187) (lf 8117477209723059650596) (lf 15772246187) (lf 15772246187)) (lf 3342661)) (node (node (lf 1318945) (lf 981877084186689576) (lf 1318945) (lf 1318945)) (node (lf 7315480645) (lf 1099000916973879352) (lf 7315480645) (lf 7315480645)) (node (lf 16980582645) (lf 990902975675990090) (lf 16980582645) (lf 16980582645)) (lf 3416479))) (node (node (node (lf 4764803079) (lf 837765199141748782) (lf 4764803079) (lf 4764803079)) (node (lf 1400875) (lf 117654187327566) (lf 1400875) (lf 1400875)) (node (lf 104576584825608357357895706) (lf 101159633616904) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 1056887)) (node (node (lf 12013723795) (lf 8043483061248158040088) (lf 12013723795) (lf 12013723795)) (node (lf 11289920815357025861650) (lf 909832137485139980) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 1892547) (lf 9002749779680795328532) (lf 1892547) (lf 1892547)) (lf 3408159)) (node (node (lf 6107389979) (lf 819740900531290140) (lf 6107389979) (lf 6107389979)) (node (lf 12550824107) (lf 909832139229970470) (lf 12550824107) (lf 12550824107)) (node (lf 7584211023) (lf 990883183661203494) (lf 7584211023) (lf 7584211023)) (lf 3424597)) (node (node (lf 1368227) (lf 783720900679024684) (lf 1368227) (lf 1368227)) (node (lf 12322920488879339913230) (lf 115461539381318) (lf 12322920488879339913230) (lf 12322920488879339913230)) (lf 16712130803) (lf 138551552344099))) (node (node (node (lf 2885787659) (lf 954870335600754742) (lf 2885787659) (lf 2885787659)) (node (lf 8633913990596238000266) (lf 1135026961187078234) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 51133398294557) (lf 1062970465587003400) (lf 51133398294557) (lf 51133398294557)) (lf 2023615)) (node (node (lf 86321931657363) (lf 6715389545532692463640) (lf 86321931657363) (lf 86321931657363)) (node (lf 1515669) (lf 1004400583371014164) (lf 1515669) (lf 1515669)) (node (lf 6778560549) (lf 8117477200926966628372) (lf 6778560549) (lf 6778560549)) (lf 3309867)) (node (node (lf 10478164982626875768844) (lf 6862963506918730334248) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 1564855) (lf 105014769811498) (lf 1564855) (lf 1564855)) (node (lf 7986896947) (lf 909828286778523704) (lf 7986896947) (lf 7986896947)) (lf 3490145)) (node (node (lf 30239321546759) (lf 954857686519414828) (lf 30239321546759) (lf 30239321546759)) (node (lf 8043744303020015894674) (lf 1062972121162809418) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 13872528070710259515448) (lf 1135014318682636312)))) (node (node (node (node (lf 77978150488493595035746308) (lf 878301994170105896) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1384489) (lf 954858786031042606) (lf 1384489) (lf 1384489)) (node (lf 121510330785941) (lf 1099008064269221996) (lf 121510330785941) (lf 121510330785941)) (lf 16980599027)) (node (node (lf 10537246859) (lf 136352529055822) (lf 10537246859) (lf 10537246859)) (node (lf 130303739076749) (lf 12818350088) (lf 130303739076749) (lf 130303739076749)) (node (lf 1135028616763703452) (lf 6789167508031340363788) (lf 1135028616763703452) (lf 1135028616763703452)) (lf 3219847)) (node (node (lf 12282159251) (lf 837753101091291160) (lf 12282159251) (lf 12282159251)) (node (lf 7010591510958326464662) (lf 860280998322323492) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1925227) (lf 8707691955289546227748) (lf 1925227) (lf 1925227)) (lf 3350935)) (node (node (lf 1564833) (lf 9150404808059149271080) (lf 1564833) (lf 1564833)) (node (lf 6107553867) (lf 105015709040696) (lf 6107553867) (lf 6107553867)) (node (lf 68727329300565) (lf 1098993765584617540) (lf 68727329300565) (lf 68727329300565)) (lf 3309941))) (node (node (node (lf 2483134469) (lf 963877534184423468) (lf 2483134469) (lf 2483134469)) (node (lf 57727112224777) (lf 981884781841825846) (lf 57727112224777) (lf 57727112224777)) (node (lf 2040023) (lf 747687700647411720) (lf 2040023) (lf 2040023)) (lf 14020102025499227553884)) (node (node (lf 1319053) (lf 1135026965952036954) (lf 1319053) (lf 1319053)) (node (lf 385069) (lf 860268902083624972) (lf 385069) (lf 385069)) (node (lf 876645) (lf 8707773006888699510796) (lf 876645) (lf 876645)) (lf 3277077)) (node (node (lf 12416393365) (lf 756690505747988508) (lf 12416393365) (lf 12416393365)) (node (lf 16711622839) (lf 122606553202724) (lf 16711622839) (lf 16711622839)) (node (lf 8389501035) (lf 9002956954059747770404) (lf 8389501035) (lf 8389501035)) (lf 3342663)) (node (node (lf 270361) (lf 1116985074618466344) (lf 270361) (lf 270361)) (node (lf 7315480589) (lf 122609103093828) (lf 7315480589) (lf 7315480589)) (node (lf 16980549845) (lf 1098989367538286666) (lf 16980549845) (lf 16980549845)) (lf 3359103))) (node (node (node (lf 4765048839) (lf 981880387217866798) (lf 4765048839) (lf 4765048839)) (node (lf 90068884532267570048622626) (lf 963886874932985940) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 138003407855771) (lf 4698177544) (lf 138003407855771) (lf 138003407855771)) (lf 974959)) (node (node (lf 14161436819) (lf 9297861658262689251352) (lf 14161436819) (lf 14161436819)) (node (lf 16308986035) (lf 105012756545548) (lf 16308986035) (lf 16308986035)) (node (lf 1990851) (lf 7748461254658811691028) (lf 1990851) (lf 1990851)) (lf 3522847)) (node (node (lf 14698111123) (lf 954848889352650780) (lf 14698111123) (lf 14698111123)) (node (lf 1532077) (lf 105014501376038) (lf 1532077) (lf 1532077)) (node (lf 16040943791) (lf 828760194950823986) (lf 16040943791) (lf 16040943791)) (lf 3490135)) (node (node (lf 10773096719422698307588) (lf 7822239236948668891180) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 63228026216531) (lf 12818645062) (lf 63228026216531) (lf 63228026216531)) (lf 16577880279) (lf 878296495538143256))) (node (node (node (lf 5033385995) (lf 107214598438966) (lf 5033385995) (lf 5033385995)) (node (lf 3020251149) (lf 1135043453861691488) (lf 3020251149) (lf 3020251149)) (node (lf 6510321749) (lf 6051198665889813790732) (lf 6510321749) (lf 6510321749)) (lf 2105473)) (node (node (lf 10537345173) (lf 8043555118842196099096) (lf 10537345173) (lf 10537345173)) (node (lf 16443187349) (lf 122605479165972) (lf 16443187349) (lf 16443187349)) (node (lf 134156258156708) (lf 945837292588253204) (lf 134156258156708) (lf 134156258156708)) (lf 3178801)) (node (node (lf 14832378013) (lf 8043555127638289121320) (lf 14832378013) (lf 14832378013)) (node (lf 565315) (lf 1098983323848310826) (lf 565315) (lf 565315)) (node (lf 16577896691) (lf 990893080071340088) (lf 16577896691) (lf 16577896691)) (lf 3195235)) (node (node (lf 88859811120685952419553314) (lf 963864885774172204) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 1744981) (lf 115461539561554) (lf 1744981) (lf 1744981)) (lf 16712130805) (lf 878297595318222876)))) (node (node (node (node (lf 1597573) (lf 963877533915988008) (lf 1597573) (lf 1597573)) (node (lf 57727112241189) (lf 95665028595758) (lf 57727112241189) (lf 57727112241189)) (node (lf 16443416725) (lf 828739301008310280) (lf 16443416725) (lf 16443416725)) (lf 16846315739)) (node (node (lf 11611119757) (lf 116554675683363) (lf 11611119757) (lf 11611119757)) (node (lf 3154468903) (lf 111063492804616) (lf 3154468903) (lf 3154468903)) (node (lf 1826911) (lf 828739304229896204) (lf 1826911) (lf 1826911)) (lf 3326211)) (node (node (lf 14429905047) (lf 9150539907251877609496) (lf 14429905047) (lf 14429905047)) (node (lf 9076653868811560468630) (lf 1004403882979688484) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 16040960235) (lf 945846087204765732) (lf 16040960235) (lf 16040960235)) (lf 3473729)) (node (node (lf 1564827) (lf 837761897184313384) (lf 1564827) (lf 1564827)) (node (lf 50033081278475) (lf 945860937456959544) (lf 50033081278475) (lf 50033081278475)) (node (lf 13724936101522781798484) (lf 129749620686916) (lf 13724936101522781798484) (lf 13724936101522781798484)) (lf 3424633))) (node (node (node (lf 4630814725) (lf 94565516541987) (lf 4630814725) (lf 4630814725)) (node (lf 57728185999369) (lf 954865382027067450) (lf 57728185999369) (lf 57728185999369)) (node (lf 2039961) (lf 990882084149297160) (lf 2039961) (lf 2039961)) (lf 141304224653533)) (node (node (lf 3422724115) (lf 13087146080) (lf 3422724115) (lf 3422724115)) (node (lf 925741) (lf 860278797688422412) (lf 925741) (lf 925741)) (node (lf 106994141370981130044981282) (lf 8707854071681992327180) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3424537)) (node (node (lf 1946378259) (lf 6420241642551826022428) (lf 1946378259) (lf 1946378259)) (node (lf 16711622825) (lf 1099000915631702052) (lf 16711622825) (lf 16711622825)) (node (lf 110016824881924623630630956) (lf 1062939679261524004) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (lf 3408207)) (node (node (lf 1319069) (lf 9298275998224501112872) (lf 1319069) (lf 1319069)) (node (lf 7315628045) (lf 12818645060) (lf 7315628045) (lf 7315628045)) (node (lf 8121147507) (lf 1098993765584797778) (lf 8121147507) (lf 8121147507)) (lf 3506559))) (node (node (node (lf 22541666164743) (lf 95668451278894) (lf 22541666164743) (lf 22541666164743)) (node (lf 96218878664843) (lf 1135023662652194900) (lf 96218878664843) (lf 96218878664843)) (node (lf 9224371956933029609626) (lf 6979878920) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 2105583)) (node (node (lf 46730922074131) (lf 6862945483724127797272) (lf 46730922074131) (lf 46730922074131)) (node (lf 16443187379) (lf 1098983321835044876) (lf 16443187379) (lf 16443187379)) (node (lf 7852597349) (lf 9002839851673342902292) (lf 7852597349) (lf 7852597349)) (lf 3260709)) (node (node (lf 1286173) (lf 9298140883638609985564) (lf 1286173) (lf 1286173)) (node (lf 16980074669) (lf 860285396771553322) (lf 16980074669) (lf 16980074669)) (node (lf 7584194665) (lf 909828284765208632) (lf 7584194665) (lf 7584194665)) (lf 3473755)) (node (node (lf 10773348923200854310916) (lf 819749697698054188) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 102158438020455122562727954) (lf 134153237332038) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (lf 16577650871) (lf 878304192119652376))) (node (node (node (lf 11476770955) (lf 963877535123947578) (lf 11476770955) (lf 11476770955)) (node (lf 59926403964941) (lf 105012755791880) (lf 59926403964941) (lf 59926403964941)) (node (lf 6510321693) (lf 8707529812508821061644) (lf 6510321693) (lf 6510321693)) (lf 1056893)) (node (node (lf 14295474325) (lf 9297933715856727310360) (lf 14295474325) (lf 14295474325)) (node (lf 16443023509) (lf 1004413777510744084) (lf 16443023509) (lf 16443023509)) (node (lf 7047274567) (lf 9003001981259928535060) (lf 7047274567) (lf 7047274567)) (lf 3195187)) (node (node (lf 14832345229) (lf 9297933724652820332584) (lf 14832345229) (lf 14832345229)) (node (lf 1663171) (lf 105015306403890) (lf 1663171) (lf 1663171)) (node (lf 16577880275) (lf 1098979471933636664) (lf 16577880275) (lf 16577880275)) (lf 3178857)) (node (node (lf 96218610196615) (lf 94565516967980) (lf 96218610196615) (lf 96218610196615)) (node (lf 64327135158341) (lf 1098993770618060882) (lf 64327135158341) (lf 64327135158341)) (lf 141303956283577) (lf 954870333855924252)))) (node (node (node (node (lf 1597579) (lf 107213658914856) (lf 1597579) (lf 1597579)) (node (lf 31338833174537) (lf 1135002771931398190) (lf 31338833174537) (lf 31338833174537)) (node (lf 12617996332616565440534) (lf 1062926485121237000) (lf 12617996332616565440534) (lf 12617996332616565440534)) (lf 16846119099)) (node (node (lf 5301723143) (lf 1135023667417153620) (lf 5301723143) (lf 5301723143)) (node (lf 96218744414351) (lf 120959097602056) (lf 96218744414351) (lf 96218744414351)) (node (lf 778319) (lf 990868890010025996) (lf 778319) (lf 778319)) (lf 3178761)) (node (node (lf 31337759301641) (lf 1116976278525444120) (lf 31337759301641) (lf 31337759301641)) (node (lf 8120639543) (lf 122606552924196) (lf 8120639543) (lf 8120639543)) (node (lf 16040943819) (lf 1098968476817063972) (lf 16040943819) (lf 16040943819)) (lf 3178821)) (node (node (lf 1826967) (lf 9150539916047970631720) (lf 1826967) (lf 1826967)) (node (lf 119860392116362) (lf 105015709335608) (lf 119860392116362) (lf 119860392116362)) (node (lf 139104664576213) (lf 1062964968028782662) (lf 139104664576213) (lf 139104664576213)) (lf 3187075))) (node (node (node (lf 90169886736517) (lf 1116987276527599660) (lf 90169886736517) (lf 90169886736517)) (node (lf 11342758052) (lf 1116994970223247418) (lf 11342758052) (lf 11342758052)) (node (lf 50033349713947) (lf 828753594659684360) (lf 50033349713947) (lf 50033349713947)) (lf 16980549869)) (node (node (lf 10134659219) (lf 138551552344176) (lf 10134659219) (lf 10134659219)) (node (lf 32439284424723) (lf 1004403881369075724) (lf 32439284424723) (lf 32439284424723)) (node (lf 1876163) (lf 738671707312914452) (lf 1876163) (lf 1876163)) (lf 3440925)) (node (node (lf 3959644179) (lf 9150359765465805717532) (lf 3959644179) (lf 3959644179)) (node (lf 67623924949035) (lf 105014501081126) (lf 67623924949035) (lf 67623924949035)) (node (lf 138554371817644) (lf 8117396146029278461990) (lf 138554371817644) (lf 138554371817644)) (lf 3539279)) (node (node (lf 319523) (lf 7822203208151649861676) (lf 319523) (lf 319523)) (node (lf 1495254456089477132) (lf 134153237332036) (lf 1495254456089477132) (lf 1495254456089477132)) (node (lf 7986896983) (lf 1099008059235991656) (lf 7986896983) (lf 7986896983)) (lf 107214597963811))) (node (node (node (lf 1188972293469052934) (lf 1135002774548742190) (lf 1188972293469052934) (lf 1188972293469052934)) (node (lf 129204361715851) (lf 117655261151318) (lf 129204361715851) (lf 129204361715851)) (node (lf 6510321755) (lf 1062960569982205960) (lf 6510321755) (lf 6510321755)) (lf 2056431)) (node (node (lf 10182728842672787832836) (lf 756688307798474776) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 12013838485) (lf 860278798225293332) (lf 12013838485) (lf 12013838485)) (node (lf 7315693637) (lf 81370840334356) (lf 7315693637) (lf 7315693637)) (lf 3211559)) (node (node (lf 85837127537679366701088780) (lf 1116978477548830748) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 2072733) (lf 105014769532970) (lf 2072733) (lf 2072733)) (node (lf 1990771) (lf 1062950674377506872) (lf 1990771) (lf 1990771)) (lf 3375457)) (node (node (lf 15369281669) (lf 837764096207568940) (lf 15369281669) (lf 15369281669)) (node (lf 133604958691475) (lf 1004423676739420234) (lf 133604958691475) (lf 133604958691475)) (lf 66528440393785) (lf 981891931351760920))) (node (node (node (lf 11476885643) (lf 1116999922454822970) (lf 11476885643) (lf 11476885643)) (node (lf 59926403915789) (lf 105014366601224) (lf 59926403915789) (lf 59926403915789)) (node (lf 68725718556701) (lf 7453223273088327909388) (lf 68725718556701) (lf 68725718556701)) (lf 8657969249)) (node (node (lf 3691192343) (lf 783709904489005080) (lf 3691192343) (lf 3691192343)) (node (lf 11437512781245968695318) (lf 1004423673115541524) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 16040911015) (lf 747687705076613156) (lf 16040911015) (lf 16040911015)) (lf 3424567)) (node (node (lf 270351) (lf 783718701655769128) (lf 270351) (lf 270351)) (node (lf 11953940565910645915652) (lf 990896933328093234) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16309182643) (lf 6979895364) (lf 16309182643) (lf 16309182643)) (lf 3342697)) (node (node (lf 127004935774343) (lf 1135001672419770412) (lf 127004935774343) (lf 127004935774343)) (node (lf 51132995510293) (lf 1062970471157170268) (lf 51132995510293) (lf 51132995510293)) (lf 2056315) (lf 107212853608476))))) (node (node (node (node (node (lf 155655) (lf 878296496611885096) (lf 155655) (lf 155655)) (node (lf 8486285992611741450374) (lf 7822257252446690033710) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 16443416787) (lf 129757338239080) (lf 16443416787) (lf 16443416787)) (lf 8255332443)) (node (node (lf 1946263557) (lf 119859854393422) (lf 1946263557) (lf 1946263557)) (node (lf 130303739125901) (lf 122607492284424) (lf 130303739125901) (lf 130303739125901)) (node (lf 139103053717661) (lf 6789149493632830849036) (lf 139103053717661) (lf 139103053717661)) (lf 3162371)) (node (node (lf 10268893319) (lf 9150404799263056248856) (lf 10268893319) (lf 10268893319)) (node (lf 135802102669479) (lf 1098983322371915796) (lf 135802102669479) (lf 135802102669479)) (node (lf 13282160193960349040680) (lf 828752496087728164) (lf 13282160193960349040680) (lf 13282160193960349040680)) (lf 3440955)) (node (node (lf 1319067) (lf 7822239234749645635624) (lf 1319067) (lf 1319067)) (node (lf 12027736546106338197510) (lf 1062972119552196658) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 68727329415253) (lf 1098989367538040900) (lf 68727329415253) (lf 68727329415253)) (lf 3178869))) (node (node (node (lf 2483101701) (lf 878301994438541356) (lf 2483101701) (lf 2483101701)) (node (lf 7046766629) (lf 954863184077553718) (lf 7046766629) (lf 7046766629)) (node (lf 1108007568553951382) (lf 990873288056143880) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 114852675792889672658419804)) (node (node (lf 11745222795) (lf 119859854442586) (lf 11745222795) (lf 11745222795)) (node (lf 1071961176664260774) (lf 129757338238984) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 12987084341976450695200) (lf 1062926485121712140) (lf 12987084341976450695200) (lf 12987084341976450695200)) (lf 3178765)) (node (node (lf 10330428900450345598984) (lf 6420223628153316507676) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 11511308765289750265880) (lf 990896932388569124) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 1941613) (lf 909817291662245924) (lf 1941613) (lf 1941613)) (lf 3162439)) (node (node (lf 2214830105) (lf 981877085260431400) (lf 2214830105) (lf 2214830105)) (node (lf 5033730061) (lf 12818366532) (lf 5033730061) (lf 5033730061)) (node (lf 16712114405) (lf 8707854105766852788298) (lf 16712114405) (lf 16712114405)) (lf 3441021))) (node (node (node (lf 2617368583) (lf 954858789453594670) (lf 2617368583) (lf 2617368583)) (node (lf 32438747504683) (lf 119853210615886) (lf 32438747504683) (lf 32438747504683)) (node (lf 121510733439179) (lf 990893079265738760) (lf 121510733439179) (lf 121510733439179)) (lf 1056879)) (node (node (lf 14161207443) (lf 702645111196188696) (lf 14161207443) (lf 14161207443)) (node (lf 12550856883) (lf 1004413776973873164) (lf 12550856883) (lf 12550856883)) (node (lf 1990891) (lf 828743699860488212) (lf 1990891) (lf 1990891)) (lf 3440927)) (node (node (lf 10537361555) (lf 819740901605031964) (lf 10537361555) (lf 10537361555)) (node (lf 12550758555) (lf 945860936248999974) (lf 12550758555) (lf 12550758555)) (node (lf 7449960527) (lf 1062942977796112426) (lf 7449960527) (lf 7449960527)) (lf 3359063)) (node (node (lf 1400995) (lf 9150368781461153497132) (lf 1400995) (lf 1400995)) (node (lf 1728595) (lf 122609640030278) (lf 1728595) (lf 1728595)) (lf 16712130791) (lf 878287699444989976))) (node (node (node (lf 5033271307) (lf 963877534855512118) (lf 5033271307) (lf 5033271307)) (node (lf 8633913991695749628042) (lf 1117012562409291866) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 8389369947) (lf 1098999263142838280) (lf 8389369947) (lf 8389369947)) (lf 1958111)) (node (node (lf 10268876947) (lf 6862963498122637312024) (lf 10268876947) (lf 10268876947)) (node (lf 2007225) (lf 860288693830090772) (lf 2007225) (lf 2007225)) (node (lf 16443613413) (lf 909808495569223700) (lf 16443613413) (lf 16443613413)) (lf 3326251)) (node (node (lf 10537361549) (lf 774711500119310376) (lf 10537361549) (lf 10537361549)) (node (lf 1564847) (lf 122606955855914) (lf 1564847) (lf 1564847)) (node (lf 8255332435) (lf 8707773031077955321912) (lf 8255332435) (lf 8255332435)) (lf 3514795)) (node (node (lf 56628540153895) (lf 9150539918246993887276) (lf 56628540153895) (lf 56628540153895)) (node (lf 8929188018558074372242) (lf 1098989372571549770) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 13872496543863466164280) (lf 878294296783290396)))) (node (node (node (node (lf 1106053) (lf 878304193193394216) (lf 1106053) (lf 1106053)) (node (lf 2751782949) (lf 9150539919346505515054) (lf 2751782949) (lf 2751782949)) (node (lf 134704470319253) (lf 1099008066416705644) (lf 134704470319253) (lf 134704470319253)) (lf 16980599019)) (node (node (lf 11610988683) (lf 138551552344142) (lf 11610988683) (lf 11610988683)) (node (lf 15906218125) (lf 14965833736) (lf 15906218125) (lf 15906218125)) (node (lf 138553297944732) (lf 8707628891700623392780) (lf 138553297944732) (lf 138553297944732)) (lf 3285391)) (node (node (lf 14429642899) (lf 9150422813661565763608) (lf 14429642899) (lf 14429642899)) (node (lf 9076653869361651925158) (lf 860285396368900132) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 7315742795) (lf 9002839860469435924516) (lf 7315742795) (lf 7315742795)) (lf 3375425)) (node (node (lf 1826977) (lf 9297978760649094119464) (lf 1826977) (lf 1826977)) (node (lf 7181295691) (lf 122607895085112) (lf 7181295691) (lf 7181295691)) (node (lf 112434676557187077582389332) (lf 120953259130948) (lf 112434676557187077582389332) (lf 112434676557187077582389332)) (lf 3342709))) (node (node (node (lf 4630618117) (lf 981891932693938220) (lf 4630618117) (lf 4630618117)) (node (lf 3825541129) (lf 100063075106870) (lf 3825541129) (lf 3825541129)) (node (lf 1761433) (lf 828752495148040200) (lf 1761433) (lf 1761433)) (lf 14020102025498824900700)) (node (node (lf 10738581644) (lf 7516979235) (lf 10738581644) (lf 10738581644)) (node (lf 385065) (lf 1004384090159480844) (lf 385065) (lf 385065)) (node (lf 942181) (lf 9002920912068589207564) (lf 942181) (lf 942181)) (lf 3293461)) (node (node (lf 12416458905) (lf 756690506821730332) (lf 12416458905) (lf 12416458905)) (node (lf 101717107875993) (lf 1062954526426628132) (lf 101717107875993) (lf 101717107875993)) (node (lf 8389533805) (lf 990882084955062308) (lf 8389533805) (lf 8389533805)) (lf 3391821)) (node (node (lf 6509830169) (lf 1134999473396383784) (lf 6509830169) (lf 6509830169)) (node (lf 7315628101) (lf 122609640030276) (lf 7315628101) (lf 7315628101)) (node (lf 16443547861) (lf 9003074068540780544074) (lf 16443547861) (lf 16443547861)) (lf 3383707))) (node (node (node (lf 11208351879) (lf 981891932828155950) (lf 11208351879) (lf 11208351879)) (node (lf 90068884478223274941366282) (lf 9298122900026426048596) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 9224371956933029675210) (lf 111055641018376) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 14093889000144529899614)) (node (node (lf 7748434236364146507923) (lf 6346436649659320827928) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 8929061901273685835922) (lf 122604942589964) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 8929278100447367282850) (lf 8117396136133673811988) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3178789)) (node (node (lf 14698111115) (lf 954848890426392604) (lf 14698111115) (lf 14698111115)) (node (lf 1532061) (lf 1062954526560845862) (lf 1532061) (lf 1532061)) (node (lf 16040911023) (lf 97861233049650) (lf 16040911023) (lf 16040911023)) (lf 3359067)) (node (node (lf 10773348923201055662114) (lf 7896026213243641315372) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 50033618214931) (lf 14966128710) (lf 50033618214931) (lf 50033618214931)) (lf 16577880247) (lf 783715955561054232))) (node (node (node (lf 5033517067) (lf 1116999922186387510) (lf 5033517067) (lf 5033517067)) (node (lf 7315234859) (lf 1135043453861691504) (lf 7315234859) (lf 7315234859)) (node (lf 68725987057749) (lf 6789068428839538032652) (lf 68725987057749) (lf 68725987057749)) (lf 8658067577)) (node (node (lf 10268876933) (lf 774702705234247704) (lf 10268876933) (lf 10268876933)) (node (lf 1351829) (lf 105013293137940) (lf 1351829) (lf 1351829)) (node (lf 1892455) (lf 9002956945263654748180) (lf 1892455) (lf 1892455)) (lf 3244337)) (node (node (lf 10537312397) (lf 774711501327269928) (lf 10537312397) (lf 10537312397)) (node (lf 581699) (lf 860288695843356722) (lf 581699) (lf 581699)) (node (lf 16846332147) (lf 8707854095871248138296) (lf 16846332147) (lf 16846332147)) (lf 3260771)) (node (node (lf 88859811084653856798556166) (lf 9150548925446248644652) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 51132995625029) (lf 122609640210514) (lf 51132995625029) (lf 51132995625029)) (lf 136905775554745) (lf 878301993364799516)))) (node (node (node (node (lf 1138823) (lf 981891932425502760) (lf 1138823) (lf 1138823)) (node (lf 3825541159) (lf 1116988373153349678) (lf 3825541159) (lf 3825541159)) (node (lf 134705007206549) (lf 76970377445384) (lf 134705007206549) (lf 134705007206549)) (lf 16846315707)) (node (node (lf 774704907278172292) (lf 116561319559252) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 25841409253391) (lf 122609103093768) (lf 25841409253391) (lf 25841409253391)) (node (lf 794719) (lf 8707691942095406694412) (lf 794719) (lf 794719)) (lf 3350935)) (node (node (lf 7896026202252887867526) (lf 981868288093667352) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1515577) (lf 105014366863396) (lf 1515577) (lf 1515577)) (node (lf 16846266603) (lf 990882084149559332) (lf 16846266603) (lf 16846266603)) (lf 3506497)) (node (node (lf 1826971) (lf 9150422822457658785832) (lf 1826971) (lf 1826971)) (node (lf 58829174300683) (lf 1004418177973239864) (lf 58829174300683) (lf 58829174300683)) (node (lf 13724936103172250566740) (lf 134148204068932) (lf 13724936103172250566740) (lf 13724936103172250566740)) (lf 3449251))) (node (node (node (lf 10000375941) (lf 94568939651116) (lf 10000375941) (lf 10000375941)) (node (lf 101716168335525) (lf 954865383100809274) (lf 101716168335525) (lf 101716168335525)) (node (lf 136353804877976) (lf 90166933094408) (lf 136353804877976) (lf 136353804877976)) (lf 17249050861)) (node (node (lf 5570207763) (lf 136352529055840) (lf 5570207763) (lf 5570207763)) (node (lf 925737) (lf 860280996711710732) (lf 925737) (lf 925737)) (node (lf 1892581) (lf 9003001976861882023948) (lf 1892581) (lf 1892581)) (lf 3490073)) (node (node (lf 1946378251) (lf 6715389547731715719196) (lf 1946378251) (lf 1946378251)) (node (lf 1116994424628641944) (lf 860280998456541222) (lf 1116994424628641944) (lf 1116994424628641944)) (node (lf 138554371817700) (lf 1098968476817358884) (lf 138554371817700) (lf 138554371817700)) (lf 3440975)) (node (node (lf 1319065) (lf 6715398563727063498796) (lf 1319065) (lf 1319065)) (node (lf 1495254456089526340) (lf 14966128708) (lf 1495254456089526340) (lf 1495254456089526340)) (node (lf 8121147495) (lf 1062970465587101788) (lf 8121147495) (lf 8121147495)) (lf 107212584542232))) (node (node (node (lf 9740061028098481635332) (lf 107214061568046) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 129204361732267) (lf 1117009263874408532) (lf 129204361732267) (lf 129204361732267)) (node (lf 9224371956382669815962) (lf 129749620391944) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 2105567)) (node (node (lf 15944596496389) (lf 756688305516773400) (lf 15944596496389) (lf 15944596496389)) (node (lf 1466533) (lf 1099000914021089292) (lf 1466533) (lf 1466533)) (node (lf 7047258181) (lf 909808493555908628) (lf 7047258181) (lf 7047258181)) (lf 3309861)) (node (node (lf 51129237069845) (lf 85769423945756) (lf 51129237069845) (lf 51129237069845)) (node (lf 16980074653) (lf 860288695306485802) (lf 16980074653) (lf 16980074653)) (node (lf 8657969261) (lf 945857082321043512) (lf 8657969261) (lf 8657969261)) (lf 3490139)) (node (node (lf 11611218085) (lf 9150404810258172526636) (lf 11611218085) (lf 11611218085)) (node (lf 120410953392339) (lf 134155384815686) (lf 120410953392339) (lf 120410953392339)) (lf 9150697582724241866934) (lf 107212584894488))) (node (node (node (lf 13624254603) (lf 981891933633462330) (lf 13624254603) (lf 13624254603)) (node (lf 3020201997) (lf 122604941836296) (lf 3020201997) (lf 3020201997)) (node (lf 68725987057693) (lf 6125057699778824273932) (lf 68725987057693) (lf 68725987057693)) (lf 8658034801)) (node (node (lf 7822122132367603810436) (lf 6715398552731947221016) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 1098979476094877844) (lf 945860935041040404) (lf 1098979476094877844) (lf 1098979476094877844)) (node (lf 7047274535) (lf 1062930883168501780) (lf 7047274535) (lf 7047274535)) (lf 3309875)) (node (node (lf 8117288054694580748428) (lf 6715398561528040243240) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1728707) (lf 122607492448306) (lf 1728707) (lf 1728707)) (node (lf 16577880243) (lf 111055641034820) (lf 16577880243) (lf 16577880243)) (lf 3211625)) (node (node (lf 127005338443943) (lf 1116987273641721900) (lf 127005338443943) (lf 127005338443943)) (node (lf 46734814781461) (lf 1099000918718709842) (lf 46734814781461) (lf 46734814781461)) (lf 16712114361) (lf 963877533110681628)))) (node (node (node (node (lf 7158066364012550996100) (lf 1116999921246863400) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 57728185999399) (lf 7822257256844736544822) (lf 57728185999399) (lf 57728185999399)) (node (lf 12618104422856248672278) (lf 738671705165299720) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 9298289549712696230074)) (node (node (lf 5301985295) (lf 981902379597906006) (lf 5301985295) (lf 5301985295)) (node (lf 131403384971431) (lf 122610311200776) (lf 131403384971431) (lf 131403384971431)) (node (lf 1827035) (lf 76972793823244) (lf 1827035) (lf 1827035)) (lf 3211529)) (node (node (lf 18143619751945) (lf 1134990677303361560) (lf 18143619751945) (lf 18143619751945)) (node (lf 66524279136281) (lf 909832139095752740) (lf 66524279136281) (lf 66524279136281)) (node (lf 16040943787) (lf 909817289648947236) (lf 16040943787) (lf 16040943787)) (lf 3195205)) (node (node (lf 1564815) (lf 9298113868637915480104) (lf 1564815) (lf 1564815)) (node (lf 128656485138570) (lf 122607895380024) (lf 128656485138570) (lf 128656485138570)) (node (lf 16980549875) (lf 1062970465587003462) (lf 16980549875) (lf 16980549875)) (lf 3219847))) (node (node (node (lf 1105927) (lf 1116999921515298860) (lf 1105927) (lf 1105927)) (node (lf 101166412513444) (lf 963886874261880910) (lf 101166412513444) (lf 101166412513444)) (node (lf 104576584825608357357961290) (lf 91266444738568) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 16980549853)) (node (node (lf 10403094675) (lf 1135043458626453624) (lf 10403094675) (lf 10403094675)) (node (lf 63225878470707) (lf 105012756250636) (lf 63225878470707) (lf 63225878470707)) (node (lf 1876131) (lf 7748371182666264117268) (lf 1876131) (lf 1876131)) (lf 3490077)) (node (node (lf 6107127827) (lf 7822203199355556839452) (lf 6107127827) (lf 6107127827)) (node (lf 1414162721943142426) (lf 122606687125542) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 1135037413930598572) (lf 828753597881057318) (lf 1135037413930598572) (lf 1135037413930598572)) (lf 3162451)) (node (node (lf 352291) (lf 7895990184446622285868) (lf 352291) (lf 352291)) (node (lf 43435743043599) (lf 134155384815684) (lf 43435743043599) (lf 43435743043599)) (lf 7986798679) (lf 117660831105059))) (node (node (node (lf 1188972293469052932) (lf 1135014320159031342) (lf 1188972293469052932) (lf 1188972293469052932)) (node (lf 6862972516324592599178) (lf 1135024762163822678) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 68725987057755) (lf 990907372917112840) (lf 68725987057755) (lf 68725987057755)) (lf 2056383)) (node (node (lf 83418980732527781374738436) (lf 9150341748868272947224) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 16443138213) (lf 860280997248581652) (lf 16443138213) (lf 16443138213)) (node (lf 7315693605) (lf 1062930883168206868) (lf 7315693605) (lf 7315693605)) (lf 3309863)) (node (node (lf 10478164982626875818004) (lf 9298275991627431346204) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 16979959965) (lf 1004413778987139114) (lf 16979959965) (lf 16979959965)) (node (lf 7852679251) (lf 1098979471933341752) (lf 7852679251) (lf 7852679251)) (lf 3408225)) (node (node (lf 8412490009117514285188) (lf 94564443078700) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 133605092909203) (lf 111063493050442) (lf 133605092909203) (lf 133605092909203)) (lf 70926621122665) (lf 107212585041944))) (node (node (node (lf 13624369291) (lf 1135014320964337722) (lf 13624369291) (lf 13624369291)) (node (lf 95119232770189) (lf 122606552645640) (lf 95119232770189) (lf 95119232770189)) (node (lf 8389369885) (lf 8117306059743079727116) (lf 8389369885) (lf 8389369885)) (lf 1056881)) (node (node (lf 5838675991) (lf 783709905562746904) (lf 5838675991) (lf 5838675991)) (node (lf 11437512781245968597014) (lf 105013293416468) (lf 11437512781245968597014) (lf 11437512781245968597014)) (node (lf 16577781927) (lf 8707610890496253411364) (lf 16577781927) (lf 16577781927)) (lf 3506487)) (node (node (lf 221207) (lf 9150368779262130241576) (lf 221207) (lf 221207)) (node (lf 56630687948871) (lf 1004423675128807474) (lf 56630687948871) (lf 56630687948871)) (node (lf 9224480056519836713138) (lf 129749620408388) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 3244397)) (node (node (lf 100617059360903) (lf 9298276000423524368428) (lf 100617059360903) (lf 100617059360903)) (node (lf 64327672045589) (lf 1062972122370768988) (lf 64327672045589) (lf 64327672045589)) (lf 8389615731) (lf 1116999920441557020))))))
set_option maxRecDepth 524288 in
private def p24782 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1ada006c70d00191b6638686d88d4b1c3435246f98e1a1be2348c75b0d211e0e3c287828e731e1439c46eb8f0a1baa3a2c7970e891d2e3cb874a8f171e943d147518f4a1d42397c7a50e5d1dbe3d7876e8d2b1ebc34a474f8f5e1d3a3a3c7af0e8d1cce3d787328e0b1ebc38246fb8f5e1bea3c0c7810f151bbe3c886ee8ed71e743b546878f3a1a1a39fc79d0e7d193e3d8864e8ee71ed432747718f66193a3b7c7ad0c9d12d63b784b48edb1db425a476b8ed612d2366c77309691b2e3b884b4830b1b2c0c246c98d920612363c6cd03091b0e36381848d2b1b0c0c2400d8d2a0032348c69100191a2e345800c8d0f1a1c00644438932110a20fc49b083d107624d841c8843126c21043c1893a0f021e2c49d07890f561b983d49d1b125c25244a3892e128a725c1b11ce539260e38e4a9c7b0ddc71e42518a260942708c3751c21384e2be8e129c0f0dd47034de789be379a705c3751c15371e2428dc6854f0d9c153425f838e097a131c1c704c509860e38260889f127c227439d86ea0e721cdc37507350c3e1b2830e86270d94189431586ca0c521f1c37707c50d2e1b1834a841307141044205838a0812105c1c5041509960e382649b8b01e46e243eb86ee0faa1f2c37707c9080e0e28202884f1284213430d86ca0c32188c36506210b3e0e482ce84cf071c133439f86ea0e7a1d0c37507410fa61bb83e888af127c22b4453893e114a228c49f08a1115624f84549c7313a47244e2b86ee38e270dc1c71c5537961b28de48d770b0c70d80e28133125c252875f0f4a1aec09c8ddf02c2026404280ae9d170494744c7610d6b1e5c35a42a98406082427e82a88d8b1b140c24e8780660df2742c0e31c47388c1be4e838dfe1d363b3874c8dfb1e5c37e4e81809e068a73fc5931cfb0df4391878c9cf702d47214e798d5e1e3273bc66b0546068a73ac0a9014e007a1bec36d06f939ce24b8681094939c6340847101b2396c7068e6c87cf0ddc1f34e6f896e077a736c1a91cd704e40af4e6987f236226c5c40107f2362a0a7c14f0142068a3a4c6790936398c1e4874f0ea21ebc3d2875d0e9212940bd841e9ccf19e42388e5b1ccb06ac3b4815f0d831c6c3604e63828a182c1e484429cc306dc0984e5f9a56345465e83f31a2d12a624b84a89cbb1d843cac7970f29396e24b81ab08e2129272cc323064a0c744694e5786460c943e44e55874a0ecc6574e5399ea364c1fb8db29ca3194c32d86429c870db401980e11c460df21f3c57d07cd38fe7218e3e9c9f2c245fb83f7177d0f9e06683e69c9b11ec2368958903f207c19087e29c970dd429284ce9c9300e414681de9c8f061c0c881309c8b144403284b5049e1dcc373c70d0dcd390e190831b131939060c7819d026138fe483831911bd38f606183e89c77128421b4e39893e12841f14e3789fe13f433542c383820b0a71ac1b3026138ce1bb80c307cd34ae6958cbf07de3302695c3fd07ee34aa718c37707cd38be27a80450a12016c716c77b0d471d6c351481190220c843eb4e2b8a4a020413242ab86ce0aaa65ac4d70a1132a62a7854d099d326e64d8ca9193a0e9465a4ca9993632a41d18ca09c53135c1be4ca98752326e6568ca9075e326a644c23304323222713cc41043631a2712c3ab074e3642128c1bf00de0942391c75b0e451abe3ad86ae9c471c94358c70d0d61317e62f8c6707ea314a710c4c10986187a70fc67506d1129e24b867d094d387626f8511037e01946f3824f0dc21b3a70dc6f30d51386630686830cd5385e037824e8de71e743794e158a6214bc4fc469b8d36138c26f8d988d37346c26d8d1c8d33125c3a3874b0d361a643ae8737094e05f41e24e13819a0faa708c0770739383e250810f003e051c0d146e98f5e1ba2706c75f0c1f1e9435d460d8c1e183426741df8386077a103c1c5040d382e03b839e9c1304ec2224e0780ee0e82702c5190a75380e38b87658ece1d92700c49f06c618743354dff880202d40714dfd89b2074a6fdc2131bf307446fbc0590f3f1b4434fc79f0d3d37d6022811900b537ce0dd86cf03a537c611681d09bdf190429e4ded844e09ac0e84deb8c820d826f4c62507fe16526f3c1bb005a09f40ea477f8f221dfa347c68f0f1616526f2c5d5022a0c426f1c3f9016e038a6f0c4e303a9377e0d58185094a1b0c3d7875c9bbb038c6edc6d50d5b1e043564dd9888a06143a887a50d89375e0c58189055619841894c13982609e413b8c1c9827304c13d8c388d270dd42928081073d1a3626a869f0d461a3434987890ef6164c25985089bab0bc41718cd49ba71bcc3ce87869ba30d9c154472b82120cac09847278eb61caa344c6890e4d373e08481a29b9b1c9c3ce87748dc31e7437047038216068a34bc6970e051d0634787409b9713d41c347778a121bd634687768dbb1b743cf86f48dc713a46ca42a586ce0a9236dc6dd0f3e1b8a2a0c79d0db5044e0da809102ed043e0878113003d14f62a084b90a793726088810d003d04160838105003d371e308814b08a5323e13c827704d6323a6e2c1c5053a097a642cd3904f632126e1cdc31ace0ecc6aa4dc3875a0e9c6ae458f89aa178c2c74dc187f60fbc6b541d18376074260fc04f00a2068a608cdc11822008c0138c6c9823370460f802d18213706012802b0062304a6dfc1b106d1) (q (ReplayFast.packedGroup 6 0xff459e4f5f85ce3e447bf8f7b16162cec5a6822b00623d7c5404f7f85ce2cec0908a809eb33e1c7bd8b0b00623dfc5a48f910d9e1b5c36a86f30d5e1e0407180e11f123e047ac8b509f0306a47c085950b2619d4192836916761c4c16886fd16723cdc1614f899ef63e245854f9184fa3dec585803103aa3e262728b3c84fb3dec585836304d209f459b827304e22d3c55a864102ea0d827bfcf7b161600c40dd8f5916a2138c7bf8f910ecd3dfe7ac8b511f023dec58584e31f0e00c436b86d50d5e1e0407187b50b2a3e245a74f599f0e3dec585803115023d6436b86af01c204847c94f5995023dec5858f7f044a3d627c9c2e716753e4615981d29f1318847c44f8f88020df27c6c1550c420d827c5c6ff0d6e04927bfcf7b16163dfc13ec2691ef62c2c7b48f7104f93e260aa836302b62ad414783609f0315847c08b389f0f02dc05a8b4716723e161b18365019a15f41674f838a3214da7c0c36306ca15742af82cf019a2d1a7bfc26b166d3df67bd8b0b03aa0734271822316a20bb459d4f7b9ef60bbc56e4f7b85e22d345a884d516a20b8c59d8b3d006610047b682d716713de617885fa9ed30d8c1b38f689eef100459e4f758cb219942fd4f738636275a7b8c36306ce3b5a7b6c561016a3db416186f70de61abc3c380e11edf0c942c94f6d863a0c6c0708e790b253dae29282669ed301d412f4ddb81c2376c3ad4f6789ea3d9602283889ec703846ed81d29ec313d465a427d969e09f455a4f5f8dae1a8c02f4e839d0610827aec6050edd15ee37d870e8aef15ec2bb4f5b8c0a18b27acc03103993d5e2ce85ab19513b8e04f8ee2896b1d0425a4f058b7203fc2104df38ce606ac7828df29eab009c11484e31ea7016c3cf81d29ea3049435a876109513d3e0a8861d08a53c1e3398f069e9b0284051801e9e9704e41a0c60506813d262e1810305fd3d1e23b81609e8b03fc2dc841e98d331a41128d349e8738a43174f419e8208cc1128d0a9e8331241138c2e9e7b06bc79e4f3f88e614bc3028e3e9e7b12a479b87018e021da279dcdc9003e0b241884f3180ea025a70acf311c2a27d279cc1ab0276118474b4ded827206ac6f986051bd93cde18f80fd0b760bfa79ac27b04f23202799cd3504ee32e2798ce150a6629aa797c5b91e4a1e643b2874d095205ec20f4f2d9c36071c22b807d029a0994264801e9e5704542134f298c0638fa793c1af024d3c962dc85e49b4f326c3d88d810766369a065c0cb018e068a791c5310a5e27fa4aac47308ea11744aa4f2191ea14bc4784f1f8a6614c449148cd88e611d4466495188e611d423689509e3b19e4744c1af1d113c6e0078017012d3c661b1814903453bfe0818efe9e2f01d478ac51b04c50d0e30581450e0a0d0a054c0a903fe0aaa704c49701fe38242544f13850a14f2788c52304c93c3e0d58df29e1b180c316495988e611fc4ac4f0b8e721d8a784c46f035e3c1e7468f059c5218aa71fc6731c7d3c0e73a82aa9e030ddc1ba84509dff170c17e4efb8f560582153c1f3054e0a943308efa9dfb07cc1558efb83320c4a77cc6910dc93bde28486f50e3d3bd67148e8c9de71d2c3b04ef18ea21d7a777c6bf0e2d3b0e761837c9ddb1d1c3ae84a89dd706d404a80ae9c1f02447074ee983c2090239ac7510e693b9e1c68733078517362e6866a9dcb0e34771c54b078515de2bb866a9dc3074c76e8cb49dbf142476ec6f50da13b6e3398e8c9db304e430283429daf146c1304ed583621a04254470389421c0a769c62d1da31e2c3884e8989523a240934ecf83c208f2766c2a5055615341324ecb82723b260b08ec78c1e1d7c7394ec583a63b0e36c87249d8306dc7578ebf833204c275ec60b071a111275dc3691d22049a75cc09f07893ade30e84569d6b024c047801e9d67115c22a8eb187ae124a757c1b7015d3ab6084831084a702941298dd08f571b043d54eab82961152754c60308891c3638687a89d4f03640af4ea5848a3742751c1ab1d193a8638b876509513a7e0528dd09d3b16ac3214e9b82720582747c6811d1d3a6603b80969d2f058474ace0d1d193a4e30884549d231adc38b4e8f864236fa73bc13b0c060f242214e638d621b3272bc6030885391607f841e9c7f3a343168e298f161d7a712c7651c95387639186ca9c2f1b9c3664e098d2a1d726ffc6910d9537f62708e7e9bf7180c3cb4df38ce611dc74647098e1219cc23b87651d1937b61a1870b0ed137a631584db0c5902660d580989bc313846f94ddf86ce39da6ebc1bf1c89372e24b8dde8553071415447498b721d2240fc0271bf5129633c84a48f6b136c6f4414f893e053a3d9c4991cc51ec61d68e248f5f00a471447ad9cae207a3d2ce591c7d1e8e13e8e1c8f3b144c70b4797893238223c8c18d1bad1e161b78dca8ecf00c46f0475b837637f23abc0331bfd1c6e26c8dec839b06ec0e6424d837e0932127c1bf049d0e161b7838487130dbc1c441f1837a07c20f6c1bd03d907be0de81ee83d706f40f541d38376074a0e7c1bb039d07560dd81d4858b070416242c183820b021e9c37307a50e1e1b78386888312642204445893211121e1c49d078510fe24c843e8d8f1c6c36347198e361c62385c71b0e151c0638d8700830b1d9c0c246bf8ece1afa398c7670e611cee3b3873a8e1b1d9c3ab46b78ece) (ReplayFast.packedGroup 6 0x7042b0876b16360d941b38bc10416130c7198e3d0836111c1c2838f163d2f06286803f002e0e1c1c78bc09ef70d941b382ed0c7616c42618f538486081273dc03306fa38761fb840107fa2c8c5998b270ae2139c5f1c63b0b612d7658d8be3041a2d7453e4bf186c60d9472180b1016a0b3c5874be387da15cc59d8b0f023203c473d8ad896bb01141f68b4186da1ebc39286a50052016259dc3650f4a0cdc58945a996362cac1b283670bb210d45a0833514fa080c10285730052003c00b80190982130c5878b3b07da16a41be8b330e4215843c0859296770d8c1b38267161a070402284f506da2d7438e86890712106c1cf8e31163e2c8c2898b3a96bb0db43d78b5d0bee2cca5aec3fb07ea10045938b2315b20fa407b844702e22c7c1d38ab09683176458d8b2b0cb2199458985fb14fa00a411a8e2f02420bcc56c4add880239ea393c0350e4e074a54ac04500b51b2e55485e315111596018812104523d4a294c3ed06f9142e2858ba7176a2c5c5dc84f5151a08b40138f8903a5142e2b28b410ac23e742948b1b17a21b2c116850a8d972f441d28fa3152a14447be8b5c8a533e742948b2f0d962a92393c6d10dea3d82365c03509ea15840e0836d008a08b47c08f7b0d121dac1be838707f60fd41c78bfd17e22f8c2238adc8a533e742b0836506ce14a453e86cb041a080c7cd82048d9713d40e0836d074a2c7c7be8b0d0a221c9c36545298ac20d8c1b283670a5208341168203040a3e8c00b84c10a22099c5414b418aca2d045958b81006a3e142b98bed041a38725a0c36d16822c6c5ba8bd1037600d47c28573178a08342af83f503a61b3c36b86d50e461e043d785951f3e2d3e296876a96832d047c28573041a2d3c5978bf1006a38761fa8de19d86074a5a7c573041a3e1427a836d06c60d941b385291646157c1fa8b4f0416130426182cf003603041338ad9161a00cc0df85111c3a0df25a7c36d06c60d941b3801700320b3c53e84c70f5e099c38e8b0d037e376a2b9c36306ca0d9c101820500322d3a294c035037613d41b681d31bc21b5c36887230dea0df47b085070b0a14a43b5456586c60d941b385651f522d047c88019059e130c2b98205177a2f545548b33181a08340148f929f232d047c88faa9f5f0114090805a9f230d8c1b283670416130c16780c1040608347c28fb11f222c6c5e28faf15dd3ec65978bf116063ebe01a875b1f5b0fdc7614f9186c60d941b3820b09860b3c06084ef040608347c28f9116462b641fb8f8780660df47c3871e9f2300d47c94b4186ca0d9c5b88b75161e2e1401a8b41040608343ad820d1f212d065a084c1006a0d8c1b3801704ce2a145aa822d1f2209cc0e84b41806a0d8c1b28367040a082c10680171f220744134827316813eae5de82db16e13ea660482db17013e9e391837c8acb15945da8f9d9f3a2a827d2c07504cd3e765e68045165600d4602822504f237e27ccc4c11c1515962b28f9d151a2a941d28a951efa3e642888a829f330e9454a8fa30aba15ac1b283671f3208341018205002e130454c83a1088e0ebc54e4f999efa00d41b2836715062a6413981d10dae1c8c1be83af07660fb454e8f9914e93e8e1d2803506da3e7c0e086cd0db23e84106875a9f430d941b38203040a005c260839f15293e7e27a8a909f3b29f42b2c36506ce1594106822d0406081458b8b2f1f37005c26083a517830e7c58f45658aca3e6c5d38b1b17a2142e28583a51781142e01a8f7d16ba09cc0e886d70da61b4435187230efe1bd41be83af179215541f68f7d16ba14440cd83650cca0d9c283850b0a6a13bc2ec8621041600fc02d8119086e122422384269f373e5c58b8b2f074a2c7c27a836f03823df458685110e4e1b2c2ae856b16460d941b383af07662c9c558840b1f33111c03b83e907420064260820a8e4f3df45868511005213d4022836f03821c9c35187230712016c1be841b02320fb41d78add164e111c59184370ad617643b587751ec13e5e02280271bee1d6a7bdc0271ef53e5639286a500b13e4e3ad8f9189ea3e263688f878dea29ca7c0c0270d9e1d6a7bec36306ce3dae292808104cd29ce2aa85068acb0d8c1b38bbd17aa29cc5998c0d06da00d42b28b6d07660e9456a8be700ee3daa7bdc7250db21d6a2b2c4f5008a0704288827303a21b3c36b86d10d121dac35186f50f0a0e242b585690aca016c28385090a8a3d1433b874d0ee53d7e7188bf49eb3009c3ad4ddb89ea0dbc3b585130a220e7c5f14b518a221daa5a7c4c3059d2d36286838f1c162a525a4c4d91dbe1d6a5a3c79f00b52d1624e809f03092d0612f8b54967b02d46ed4b3b8ad61daa59bc6910dad2c2e01881211bb52b761b2836707360e7455ac4c1002e082a540c5191c0d09f659e8f5915ba3dec585836304fa2d241d18b4507622ad403b8367075e2d3c28c8267166e09ac01a8f7d0dae1a8c5a08a81008a089402c4b39851e025a13ecb4d04fa3d6456e8f7b161613647af8b47167a00d40ea86cf0dae1b4437987230dea3e041fa8b5105da0b8459d8b39045602ec2b582c3063a3d845a04f819ef62c2c01a84d906f93dde76181d49ebf3d6456e8b3d081a3d7c5a284471c7a131c1cd4f5f9eb22b741d283a7169e2ad40b8864109253d667ac8f5f1eee2d427bfc4471c0d3d7e7ac8f5f1692))) (q (ReplayFast.packedGroup 6 0xc7465a4a91851229d414583b315491b2e0eb8584870b16141408ba7151a011411a86cb070a1dec3518289157e008c02c46cb85022a3411a8ba709ea1614285836306ca0d9c10182050ae6005c2608b7104ce07045ac86cb152214247178775004a008c5758abf05ea0a345de85611bb52a4618b819b031a0d942f18e59177a0bd409846cb862e19641b28665023204843d28aeb05ea17ea2c2c2810a162a841068585174e2a341c2877b0d463e6c01282ef15d50e165d384f5046e2e34106850b0a12178c1c24585954208dc10685850d9600a455a8585154208dc3658029041a3e6c02f812115212ad67cd8b9095430d941b38203001e2a82365c2f106ca0d9c55486cb156a003c0ec8202956b2b347cf8aa1041a32d43bd872306fa100455a4acd80662ad61778a7895430d941b38e6f04091616352877d0b0a00a40198f9f14f20ba454482f50d9608c465a45858e4e2b3455a820d046e0bc4352872506fa16145ea840115230bbc57745858d4a1c941be858507da1df434e868906da13d47b085070bc61b2c5b68045037e15541c48aa108362d7429d851300de131c3b58687079602c47af45858efa0db45d18b9116ae2a4427a8f61037e16143668bc18a1a14ea5aecf610bc638145f34acd86ca0d9c5664aa1981a2f442f18f6095232e845c884f514e50a062858bb515220a041b2836715422b3625b81db04092a865e68aa1008a00a455a820d00b10a061408b65159a2d340df8bcd15420114014836d06ca0d9c34e86a50e4a0df45ae820b002e025c0ba8bf907f60ff460482f515fd2d761f68689098613bc7cc838707122f7c1c7839108361dac34383cb016238c45f64b4d833e06340574acd833e063401c80ae956b0d941b38203001e077a548ca9105163012548cbb507660a2456642819efa2f7c14083a518091c9e1b1836506ce16a61308ab504bd0a061408f708a17142c5da84e105e23022285c4d709aa0e161788bbc82030404138c27109b2135c58b4271976a1394595410184fa16a40808bb5179a00d4550804504e20bb66fb81d284e30894550410184fa16a428586590cca04042ec82710bf6139c2d2838505da0e141b283670e4e13bc7a94a83898214da1c2c22b045a2a22138c27d04e217641b28367066a081427783850e4e08b42fb8aa88e4f00d4770438586ce09f41b28335040a12dc5de8a8d0b4a08b417642718bb219641b2866506ce16042fd8335040a13bc1388a8d045a3b7c7ac4271806a09c4770410184fa16a4285810116ba0db401a827103a61b3c36b86d10d121a8c39186f5070a1ebc1f6840107f61c9c7cd82e515dd1c9e01a836506ce1c9c27784f504162e445778bc9001e00fc00c8f55023205cc07b4727996a178c5c88045152a0e2408c841b086d0e1628585a904e23e7c01a81d30dae1c8c367868906da16040dd819f031a2a44393837d0b0a1b2c1f684010ed629e47c4841b070a2d340574271806a0db40dd836306ca0d9c106822d040608142b98f9f001e005c25b84c1150a099c2b08a8304e21b3c3b585131f4109c61b1836704ce2a0c0ea826904e214fc53a835d012d2d765ae8bc1039e09a47b8826b16b12f0636b86a3174e2a340138f9a820309f42d4850b06ca0d9c08083ed178200d41be87250db2074c0ea820d045a09a410284b709822aa42d6853e97832ef427385ad05da2d761168a8c85db09f41b2836705da1b5c35185370982082c01f8a8d004e0162176c1d3004e2a32080c27d0b52142c17681010efa1b640e9803500622ef41798aea85db0d941b3820d045608b4102857315122aa425b84c3151a2a1417683370b6229e408c863b016a2a741fe8e428203040413e850b177a18f458fc4e71f21040613e85a90a1600d40e986d70e460df40808bd5163e0bcc5774b1f89ce0fdc1fe8bc5179215c45f1410184fa16a401a850b03a61b5c391837d0d9e1a241b681bb06ca0d9c27a87270a0e2c7c1fb83fd16ba0c5c080803f008a082c5548a9d096e130431d8536820319dc1c383890a8a16e479287990e9a1cec20f818302020f0c1c8869096bb09f4285836506ce2d747a94b1f84fa142c2d4803503a61b5c3518f9b14f22c7c1768aa896bb12dc2608b3b8a6e0d6c29d40c186c60d9406082ce963f2aa47198a9d0746090c7d045a98a162c5c5958b1b0b522d7458f8bc10e5a1a24352871d1cf62b6459d8b3305da2c4c53e8029046a3d841928a9496772b6458d8bf1167629f408c8029152a08d40968b1297e32b6458d820d1ec2178c7bd4bc18a162c5c2d48b2b16ba2c6c7c08ad9006639ec39286a517822c9c1fe8bf1041a29f47cdc04500b12f062858b170b522cac5ae8bc11666139c31d8f918b62131c29b4bc19f022b642858b170b522cac5ae8b1f163613d42008bc1162629f4022838908362fc4199843697e30d941b382051676130c08c8bf09f03142c58b85a916562d7458f8b1b1f022c9c7c88b131c662ccc2f18f61046a29f27c8cb1b165613d453e80450712106c7c4c12d086d3e065ae8b1b05e62ccc1fd8bc11ef70b945894bc186ca178c7b0831914512c7e3bd87231cf62b645e08b2705e62ccc1fd837d005e0e8c5588b1f1c7b14647054bc196561dec3918e7b15b21dd45e08b331c67139c7bd4bc1963613d41b68bc10f5e29f25e0c68906da0fd45918f85161e) (q (ReplayFast.packedGroup 6 0xd8c1b28367143e280412389cc858302ec160457389ca00d40ea44f985f20cf614a8a00864f05d431f8492858315ac1ea41eb968a1dca0c2cf6916b102e638c879a80af030458b805716262c3c05c836305ca0b9c56c8b33016a00cc2b081eb05821e3435780e302aa06141b042c189c200cc1b185950c420d8414bc1551d0907ae2b084e100660db45588a71020206f4134828f05062cbc5868511052a0a5c3da81eb0d9a13ec58d41eb816a040435886e70df2003407180e1049a0b0c09c81a701fa07aa14bc511006602d41b681010f0e1e343c786e10de61abc006824f049a0b0c07180e1028203f40d383af03d71a5435c8160830b2ccc2b084e100661884023ce7d0b2900360de8069008e003205cc2e505ce2b642008b3280af2ac435d8057161e040417c831703c20d8c1b28367030a2b641fe8b2702ea02e20c2c317020207841b1836506ce05bc05cc36105062c3410b86f080af188405c8b2306ba015c17985a50e81015e02b83ed161e040417c831716660bdc27085610b2200dc061878f01ee1a5c08c8327043a29f205cc3f507de2ccc31f8b2680af0c942ec87410dde2cbc26e8b0f02020be418b836d14e20bcc599856107f6162c2f085dd164e05c453e8573008608743a1835b1ed22c34288805702020be40de869d0a821bcc3b581eb058613e405c82c102020a5c1b2833b067a091c3b98937035206123a1c10103c20d9411c898e8e830fb456c83f708020ff45918b33164e18fc2b88b0f02020be418b81e106ca0d9c2d884b916561d6c10f8b0d0de308ec14a89768ddf17641f686ef1c3a2b62377c36305e62ccc1fd8b2702e20a3c6f546bb961e040417c8ab10dde12bc26e84e1165e2ccc1b1863d051e0d84179815515b202d401986ba8ddf2c3c55886ef15b21bc408c8741064a0bcc587810105f200dc59985610b2605bc3c380f70de602c41614741961e1bbc56c86f1082a2ccc3a0840916451d062b0810105f202ec16186f30f0e3dba378cad902020be418b810103c20d9411c821711a603c44c346ef81a22c3c08082f9062e07840cd818d06ca29f40988239042e0484469465f83da12cc161423f9f4e1bda060c23f05ae030416d8b32818308fc16b8ab101822c34167c2831ed1030611f8f8505ae2c8c2af86ef15622c5c1fa8a9101822b641b18365059e004c058801b0066197c3788b2f150210e41ea87430d62038c0aa8b388de308fc7c282d71646157c3778ab1162e0fd454880c115b20d8c1b282cf01622a942ca86210b2600cc08087b5164e0b440ba8361162609a410b82950de21ab419280e08de31bc44e0465f96460fd42af8aa50b2a00cc32f819508ae1d04390837c8e83188401986ad0e82038c1ea815508d6123c5934aa580660fd473e4aa1851e14fa548ca9105b22b62548c0d1098e1d6c586810103c2066c0c6836705a22c4c10b829514fa04c411c812111a126362a081ee9307048472146ef847e1bbc27082d7162d1bbe11f82db05ae2cca11fc23f09ca138c4c64453806a2a640e9423f952200d416c8f8502020d8c11f821113062bdc55682db160e0fd42af81d30daa1b4c3c086ef0b2a1884229836104d20a0c1478adf16060a544e0c52f0571114e080865f032a0d9c04a81751ed2114c57d8adf08ce0a5413589c09307040411f8211152200d47c281d30dae1c8c7c7898307ee0b6c5fa4983820200d44c1423f95220b6411f8a99006a3e1457f8aa5154210046f04aa185aa3e140808bf515422aa2552c101172a2a24550c3f700860e1254cc20f02012a4611f8bb4930708446f0475b86c60d9c7d2423f85b208fa2b2c5e30b2508fe4c18035020208540e58f850aca2bdc54883f5160e0b543ad8ae70da21bd408084f703c2066c0c68365026208fc72c8cb4952300d40808a85842a3b0c3ad4565930600d408082150eb61b5c3918f8f006a040410a875b1f0a3eb45fa82d5172a2a6402185649307040410a89830eb600c416c8aea9307260c546498d85b62ef24c1c6cf0a822afc08084f7042a010c0f789831772263453cc29516b126361b183670a363e924c1c101042a13dc36886f5130615542824983839604040f0819b031a0d944c18bbd05c20b5411f81311cb22e324c1c5e305a22e32494c9290052008c55f4929951a00bc53a4729956e3df456246cb89ea141a2c2c5711c6115ce01a802914f9142e0b7809687a300d476181d0870b00a47ca837c84fb00d46f0426786b6124a080c27d020216140eb82668503101c7184267870a1614140850b06ca0d9c10182050ae6005c26083d1151a2a2454282e905d629e4554803304cd0f461c283d10d1f0b8c5c643d186ce0d9410284c10406005c1c285850502142c01483d104ce0b8c1788ba284cf0bbc0e0856105c60d8c1b3826717222d5c573840105160df46ed871c8cb31a3c39442518a26385c12843d180520db41b1836706ca08142608203002e099c27784c3003200fc2b983850a16197c0ca8b7516de2d5417482eb037e2b8c5c4840106fa1c74344838908360e7c5bc851300de1dac34383d116f638c41f5840508a90e162c2828106ca0d9c1c286cb0406081401f84ef152200a411a8aa1062e19641b2866512523de43d2492986ca0d8c4c1819b031a04c407680f1086a03444948987131a262409c8e6695430c6c02d86a50efa) (ReplayFast.packedGroup 6 0x24645f083a3176d037e21980de943f18ec24f8417091128462008bb6940f19042474a018942127c1ce839b0036131c1f54919893e24647088ace9383127c0408525074124fe31f848c923324643698c0692330ecc5db49118c7e123a462c621091d1d9e3738bee81bf127c3b388c50c42123c0aa848907da104c202841116022edc5f78c0b0066138405b8e2301bd23164628c0712222eda48bc49f09160d7424449118e820e945f048d38136027434348c5893e1b4c5f088c512320e3448848c58c821d9a424ced10c5120967088be08eff128424f86dc8ef339e42ca476797f61d9c1ae8779093e117423a88c48ef3127c4638469122d1d9e5fd876708ba119c48f476797f6127c48b847312311d6e24f817309151d0e5f08741893e38443698acf0766301a394c39b17c11c1e20083f718161bbc5f746f98f021de234bc697159d1bc631d84888dcf128424f86e68ddf15c471546e781860f9236ec3771c251a5e34b8231157a0b8c1138ab28d7305cc24646978dba135c34b87250e3e1b6437a86b90dde2af417186e68ddf178c56b82f10dcf074c55946dd806a00cc55982ef155d1a5e369869715961aec1f6841306fa00cc55746d3893e1af628c839a8d77127c32084888d733d84561469787460ec4563465f8ce618ba2b4c5690c0a0b12312c4730bca39747464623838a070c11d45e1892e11bc2c584a51cba17922eec32f06250a0606582808a6b08cc53944fb9bba379a27cc611089d12be28d82850a7d114e1a88264870f146c29d433d8a320e7a19dc119086d0c9e244814b092509ce2448493049b052c22b424b89ea01141c3424989ea14220f8c5d51e55079e0168027182d079600d809683c7083c0e8400583c6001402b81e509ca114a0f2c4e5006a0fb476141e3800a0fb402b80c102022dc455f8aeb03c60be45c681e503e22ee40f3803101822dc405a8abf059e2d6413981d50dae1abc07180e1034e1b543c086cf0de604042b085950f6a0cea0f8c0b502020a3c1738bbd0ac2083c12641e589c6079a0f1c101041e00c405a810103e20792002c057018204040f18b71157e2bac1678031016a2d640028a99052a07920f6c4e30ac2074c16186f30d9d07960f286cf03a612bc25582c30dba07b20f2c5410de6197a002c05703ca2afc0608b7102020be45c68249000a079e1738bbc800b040417c8b8d059e2d640de856107fe2ec40ba81e704d20a3c3b38bb90d9e144410786e10a82093c00281ef09f62e9a0f3c3ff1762138c08081bd06c60d9c1b08641177209cc28889350ece209406c86cf11c61dac19981e712c109260808abf03e30b3c53c41e5957e0c9c0608b7102022afc0f882f9171a0b3c5ac80b5037a0d8c1b38a0705ce0afc5de81e504d20a3c1ac835b0ece2ee449f8a110d9e06a431286f306750796271836710920d8c5038031020226f4126824b04920792193c2cf05f72d6414a8100849b00c427185e103a507c61678b5902020d941b3833c83c7015c0608101006a13941268ab9155a02d40f181f11575078e0f1840105f5078e0f182fb85ce2b520f1c0c11572078c55b8729016a139401a81010ac20bec31141e5837a07940f38dfe85f7178414283a515a1078e05a84e5006a040417d832715760b9c56a856103c6085459e81d30d9e1b5c36a86f30d5e1e040718595034e11fc19d432782020d941b384f885f702d4272803508022b5417d82e715750bee08081f185f208440e986cf0a821bcc16184b303e2010c53a424d820207841b18367059e0bec1268ae316aa0ff42008b7d171205d431f836105ce0a3c5b78b8504221aec5c0424d85f60c9c1268aff08020c9c54c8c09020207841b2836705ce0a545ce823b05f225da126c101042a13dc29a85dd15f605d41268ae70d2e0b9c583469789ca00d41b68101037a15841fa81d315ee1b3c3b5850d0a263dfc579424d820213dc10a84e5006a0be40e986cf0a821bcc0f880070586158412645dd820213dc10a84e5006a0fec58382e715ce0be40e986cf0a82177229ac101042a139401a83fd0802074c3678541049a05d460082e7020213dc34b8b98849b040410a84e5006a074c369877f0d9e150437086d906da0d8c12683610c421ae431f863d0a6a2ff235cc36306c218846008641181a14d613985110aaa14d2126c10109ee06f4134828f0d721af41738c0d0a220a54366824d057e07b235ec10103c20d9c5d086bb84760a542aa897c8d73040434bc2f90bbb0a540f64327859e04040f0836306ca2b7c1fe840116c22db40ba863f06c20b9c1478b5716ca2da411d82f9042215544c542fb859e139401a81010bba2b7c54282cf16aa02d4272803502020bec1938b5705ce2db42b085e10c47083c0e945e186c61b5c36a86af0f02038c7c68594864f04041b2836705f2280415689cc85f70b3c5aa80b509ca00d40808269051e07545b486cf0dae1b5437986af0f02038c1d78b6105f60c9c5b642fb8ac20b0c16285950b260be417d8ed90c4617a43ca87068bbb139401a826b1eed0cee16182c505f20cec0b08eef1c3d078e05a84e5006a0db408081bd06c60d9c2b085e10ece074c13485dd03ca079c0f18a070492092c6ff45e18ac202d436786d70daa1bcc357878105860b143ab80e10b2a164c17c82fb0676069c23f866f02c217a43ca86bc8bbb)))) (q (q (ReplayFast.packedGroup 6 0x1b5c35180bb08762a4c090805e81770674331831109ee13d45c984ab09de03443ad863f045602ec08c8a93004e074c36b86a31686016c01f8243041102ee27a80d10eb618fc0178ac3142202ec40f8395093e0e94708843c942303443ad863f09ea2e4c25584b30cae12843318bd70bf6178c21b83ed072a00d473f4a07845a3d62462c2e50a25225614382ab1e2d22462a0869c8e87144c0a1802f093e02ec5598a81143e2c8458c83a316511cb603a82628d2f0b84289440f8bee1d0a14bc6a50e5902ee025840f052e176426c84e7072a089c284877d0db2073c13580bb16b50a5e20785d90a2600bc025849f0d2e2a04113803509b2074c36886f50a1210f450f83a3052d1d0e0968890881f103c37c87430a25224620a8e3a8e872ea40258a8f004e13640e986d70d46105471d8df5151d103e37c804b09b2144c207802f093e00d434b81d315021b5c351872306fa0fb450f874307de2f2c71d8119152a2a7a3a1cbeb07462f62207c40f0dcd1be6113804a8a27050c017804b155e2b6c3a18b050a26136457680350df21c9436c84e7112a1c6c57046f9893e2a0457a837d07460fb43788afc8a272c240178aaf0e862c14025814315b6136457680350a2612ec37c889106f91be61f683f51c562be2289cadb006a2c2437c849f15022bd426c851306fa0e8c1f686bb15f9144e24f8a8115ea0dc426c81bb08761c743b5851315c2225628d82870a75224639286d9104b089c0e94743805e2abc24f88250e85220624f8e068e87384457a46f98942127c2af856115f21b7457241438eb61d0c0a1849f1c222bd437c8b05104b0e9457646f982ea2092282c5930df21412412c49f140d1de60b8849f0826122a3adc1430e8605c424f848b0826050a3a1c1a1031e02ba353c6971581191e0df84d316a1050e17781428b1f049474883688287050c017849f155e2c1457e8e1107522bd20a1c2f1005e0bbc24f8aaf15022bd4146803915fa012c32b866316120b5c1718ae515d217ec0e0856102860d7429e41438bc613541b8843b012e39344ac80750b1e2b8432387868117101c377402f82861b4c017808b07662bb2257c40b0ddd022e025802f02861d0c35c84d31382127c1d98b5b072a2ebc0df806504ea104c1b9875b0d4e122c54781550046022a017c04b005e135c5dd402f8096050c5828a0117e627045b5881f093e0e6c2868bbb005e1de438e837d07620fd42578bfe8ef306fc3bc481f89ea2f4a3bcc3730ed615ac2af8b8705c2303a3b3c043103d1d6e288876b0ad6157c5b982e1177d1d0e1d983b517651d0601684d904ee089c0e844af882e303a0a1c741095e1d6c0a147418286104c257473d89ee010c11081ee8e5313646f8441782e6127c20b893e8e0f146c13246b9881a1b9a323c5130ed518fe27a8b1c8acf04b454844af95ea0e9c576443b89ea2bc20a1c143076210ea21ec4f5178510ee1d58bac872b13d45d4438388122faa0a1c14317b90a5e27a8bca82870e9c5d9411d88760b0206fc4e7017718f4257406b893e3842025c297009610445394069893e18ec247404b80962eda031c63f0911012e14b86ef17de127c025870707de2c045fd863f0d71012e14b8063009600cc01a8a711601018e2728b2d05e20a5a025c2970dde2fbc02580b701762c041708b8280970df438e8741179e0a5c25086ef17de0dcc24f804b1482224452588d307021a1c031849f0942292c06f80ff148206bc24a86c70e7a382432383910785018e24f806300da2094567404b86fa1c745e782970dde2fbc034804b087a1d0a025c0df0e8206bc14b84a1023210dc2fb8b9f0dde2fbc24a804b08760efc739875d1546047434a404b81be06bc39f8689052e1bbc5f78373092a2f844e08b67037e234c03583d309660e240a18567009637620a1c2970942117c2d28a4e80d70dcc1e6839480d3037c14b84a1023210dc2fb8b9f00d22c040908aa280d30a5c3778bef094228fc1e680df01fe22041be871d0e822f3c0d78373092a127c0688069009201141c181230ed61acc2868695087a1ca2034c0d101be128451f80ff11020df438e8741035e0a5c08c84370bee1bbc5f78373092a1a1c0a1876702461acc34a806b00d223145f04767973e0a5c53a83848e830a5c25086ef17de0dcc24f8a51149a290c44a83cf079a2f3c1cac49f07020dfc343876b00c20e5428683a117c10a5e250849f18162edc3a084e117c20e8c1d38bfb159e0a5c3b3848b091205540b88621160200cc3bc8bef06ee384c7158b830aba28423bcc55f0ef2378a14bcbb70e822f841d18bfb1816138424f83ed154600a45238b01080a2fbc2af80b714b616543108297091d296e5db8aa3181600a41f684e11cf9291e5db874117c20e8c2098bfa918b27045b347599cba17a23a9c5950e170554462400d8ac21ac4270836d0eae02d42ca8593034e04ec2b482c5058611ac22180fd0ea61d6437e870b0d8e3cdc0068ed88d87128424a849f14b6291c0818f4511a61d2c3614a91882638ea48cc0ff035e19cc7458e8c81bf24645f080df074a2eda204c4090dcd2a1602186868ecf10041fa8767160129e624f8175091529d61148a7185ea2cb206fc0df14e1284624f8a110912122c5db862102aa13842ca8e790ead29c66038a710d762fea539ca7117f51bc624f86f094e3) (q (ReplayFast.packedGroup 6 0xb545dd874300560b545dd80bb163213640458baf00d2056405b82e1158218f40ad80311bba074a0adc49f02aa056c5d9841109190b8601580bb1632022c5d782d5177601a401880b703760034547804505c20bae34e805885c30034022849f15022eb41b7868904960e4434342d5805602ec58c80070dce2a3a05dc14302b201a4015808b001a2ebc05b8a8f004a0bac5c781211f5e1a8435680e080d30bc40158227163100ae1ca82f1005602ec03484d702b200cc05b837d0e4a1ac436c81d305c100ae17882d5045602ec03484d7156600bc0158159016e0df439286b105c3038c24f815512220b8216ac2e705a90b86559815b16510b56170822700d2135c16a803506762af4017815906fa1c9436c874086770b5401a84d7081e144c0ac8de085ab01a416a8ab305d62af216ac2d505c30bc458a42d5801a135c017815905d629fc08ec045070902ee03484d701162b24017802b02b20df439286d901762e5c3a082eb164902ee017802b09ae05641be87250db2047411580ba823b00ac0e980bb85e22c92034c00d00d202ec0ac808b1536135c0228233070902ee26b81430a261d0c204840f17e62c945cb803504563e4a034c39505e202ec26b849f02b200cc05b837d0e3a1c9439f86b10db2038c0aa82d5150201a417081d316422ca408e82db16210b86113823105ce2c5216ac825166102ee17380ba85a719e479c40bb817608c41198a8a8177135c00380bb028605647c340bb801a135c00380bb05a63e1c28942d389ae09f420a82d309ae001c1be87250e3e1a9437a85090bb238ec08c8a9514fd02ee00681590a2602ec169c029006a29fa05dc3ef07da135c1b7800705a602ec34482d50ed606ec0e082e116210b5600383cb0ad60e2402282e1150d02ee24f86cf03a602ec59442d389ae143428788811f262c820acc3ed072e1bbc16a803109b200342508159175e2a3c1f9822d09662ecc36b82d30d4617dc19d8a9482b30fb4377803109b212841fb8a9b02b208b425985f70dae10dc3518df4872f0b5401883ed001a001c250849f087a2efc1fc8baf07ca38ac058801b0aba131c1d08bad072e2a3a21ec2d500620fb4068800d000e128424f84011c9e0f9471580b10036157426383a117d22aac1cbc4d903760dbc02284b30d9e1a24343876b072e092a16ac2d5087a125458c8401166912561f680d10942127c24a85010802393c2798b528a030fb4250849f167e2ebc279c23707ca38ac00c84c309e512561f680d1023510f616a83ed001a1bbc5d78b2509ae00cc1758159972e034454d8e4102b10b561f6800d07ee0fcc1fc8b19177e2ecc17582d385a6134c3788bba85a72a3c01280d11c822e3c0acce3b046a04842ec8e2e82af00947d7411b8cae12843318e410bf610da006c00d09ae2ea2006cba906da10f41f68a930f5e1c843c087250e3a0b5458e81430c7e00942ef800d179610145e3811b16ee390c54982d5163a050c09082d31725046e1b687af0e3a1cfc37989831c86046c346400d97ae1ac43798ba906da0fb431f80d10942125424f845908320ddc1e38e130a022ddc0e087571cfe390c2ca82c302ae056400684770d85177e5d4843d07da2a4c16a8b1d0286177c09082eb1725177e31f8e42887b0b5458e81430bbe10f45d445df97520db454987af0e3e1bd400384a10bbe10dc2ec82331969177e16a8b1d0b27050c06882e31c810b5654986570cc6072c26c822d0bbe2f1c16a8bd70ee2164c34b88c5172617ec12185e31339164e2af80270c7e0fe40e98f630daa04643c085930bb238ea3b8ca93004e136425983ed0bbe2f1c1b98a930dae1c8c3d78ba88dcf009c26c853504f21df436c872885ab0e542ef8bc705aa0fdc5d442d58c7e177c5e38a93004e08b426c8b0b05aa2ddc59e81d302361b3c379873f0d190b56549822d0c7e2c2c16a8b928bbf177c0458bd68bbf128424f83771c262ddc37385df08022ea22efca93045a3d6436a8781004e18fc0f686d10dea1b3c379856109b2001c24a85930b2a2cf42ef85db1e6e15a437e87710aa6141a373c4090a251a5e0178ac30a26127c1f686e7178e2ea41f780bb17951a362b582c307a63d242e18e828c7f02dc05a863f178e15f45bb463f8942127c05880b707d62f1a280c4a1093e157c2b08bc71c262dda1cac2f30a25001e003839489e70824195832d086d12ce11681d2800f13d4280800707da10f620083f717ae1bbc5e340078a0212ac00384f509ee10f45eb85f7062e13cc2598a930c7e0b545bb463f80660df438e873f0de6128405a8e430586046408d82ff086e1bfc203874d178e10841e9443d8a0200cc21e863f05c6001a21ec4ab096610f2280c4f5000e12ac25981430a2618fc204840f006a2f1c5eb83f5087b39fc1be85011d8910ee34f86aa817705c4245400789ea2e4c25580bb0efe2a4c0038bc7072a02dc1fb8982800f001c34b80ba800f13d45c98a93046a02ec3bf84ab17ae001c0a1863f004e074c36a878108760e541fa8bc6800f13d45c98bd70bc6195c33185fb152608d425080d1004a0484720843707da207c003868d00b510ee25584b30ac902ee27a80bb087610f40128a92887b02ec21d84f517262ddc05a8a93087a207e25583ed13060e5221ec0bb087a18fc72086570cc63de471d443d89ea2e4c11584ab03a6) (ReplayFast.packedGroup 6 0x19fc04284bd097612e4334865d0cce06d404680911c1614bc2398e8d0ebe1cbc1dd838d12da13b40a5845703461154063840b021e38c20b1c16302f205923c8c65d0caa11642388abc8e073a3438184710b5625a2381ce8d1e1e11641c48974860b02940da808d02ce0d3c1828ecc828f19a43338dc91e32068c766814703fe007a275c17f02bd0c1632e86670caa19841828dde887b11dc7878e0d02c90f2e18e898a811719ec57a404995be012404583cb148e06dc4be84eb15461e743c8843c89d7291c0db897d0526195433084eb0bf62b6415a8aff0e061e74526827b182a321c64a8c9119122092381ca8104f609bc646408b95be022c1e5c1db0485022e024897d15be12dc32e86670caa198455780ad0f6a022c1e581090262377c118c0371575022e25c8e0b014a12f425d86690cba199c118870303462a9404884ed0866022c22b848b14811ed632a8661056a2b8c57f873b15b110f632a8661087a1ed458085fb0f4910f657187a5087a2be2580c7b50b4e1e92557c97d097a198401c82ef05ae2abc330865509d617ec56c82b515c62bfe1598ae1864a2372540cd7315022b8257dc051041129366b98c4b1aba29344128d4095f3237418d898a95ef0d3c04b4ad985662672551cad915452bd60d68eba95df2bbc68d4af39a36320c1d38d2895df09ec63d47db91ba26cc3ed89ab134e06bc3b84ae788ee29ca4bec2b512f92b960a8834a95c70acc570c65d0caa26ac346868103621c5c3b28e8d08b211b4239899b1d3a26ca520ca411a52346c1d18d3092fb0acc156897c843730b410d8c36860b01441824adf85c61562551cd0104da320a053c0a715452b6613d826f18f12b5e33d81ad0af52b563718a5295a329cc48d4231832608c41524acf855a28523cdca5b13551bde66e840919f10126024879b0dee2b3a2d7c5af09d92b3e1218971087a27ec1918f40887b1954330843d0a1d2b3633c81af09512b1618b833506520ccc4fd89d511e219ec0d683690e261bf47678f36879719a432e86670caa0f2c56282089593180c3b74ac5801e2aea36dc6db03dd0c16182820895870e946194abd9d3a25a255dc07302ce025a3cdc6f70092090c3cd4ab98562238a55bcd11074a347a2bdcf370af60da255ac31d11c92ac615889c68f371bdc024879b149e2ac42818d0b045e143a558c0490dee1e6c558811f149e19844b781b114b613b418e82db1d5a2aa2558ca4f064a1ed668685551a151e6e32a86610e77169c2fd46f78092156617384ec82f71e4c3cd86fb0e320bfc0bd836884630d1c03e8ecc81770d1c1324049817608c402485588aaf06b452d404989d6195433081db05c60bbc16b89710bf627ec1918d751ab633446a689e100921a344fa4049874a20d441c85430e2e1cec35f80b50ac2100401983c30782012404d88d30d221aa43c386f701c60ecc3da82c3058902ee1718559046213ac33086550bf6155c0ed81dd05de0b5c52780bb15620c9408f8ead063a2aa2558cd5b0766325205dca930cc219542fd8a4f097a134405d811f155f06dc75686690cba199c32a81311c8e0f2c552411f856e233a05dc325189235d46ad8cd11a9a00a408f8401016a2abc11f80ba955f16ec2f48aad8f361c641b44aa9856e258a552c199020a2a8e03a82a495270ac415b8960846315642aa81db12e208c44fa86e38362296a2acc55905c613ac6de86e309a235cc17782d719ee354c01984011ed915662ac82e31502076c4b84a81846208cc6254a75833202ba539ce4b14e3380c3464a5b8d023a843464a519c5a01622acc4eb0caa198417185fb03b60b5c2ac8a4f0a0625bc0d884a90ed21c641b4831d064a258c75688ce949f0adc4b94a4d8466389a525c11503e60c4a2eec1f30bb9291e25c84b7015e02942a84a438b7617a2520ca411a2e0ea46894a41874a0ebc6924a3f9cba12a250fc0a5054928463b187830ab5267615a89b093070a7c2a849119222344c1d68c7a92230ecc1d28c7c918b0ac449a4891830e064c05748819b3236bc1d38cba904b00a440fc0430e7a224402c47db8a6626ca3cec4b9096e1e723ecc2b5125d1ece0da80ae8f5f02d405d479d853e081c00b826289f700b427d428189ae260a045c08b050109461b8825084eb09d46eb456589aa159219dc45b0675178633785e08a6b134c29a477188be3ca23adcf351e651d5e0d58f468e8719cc784439583560e5216ac46105a91d0601881d28e53135c743471f813e3b92378c1451d7911962328e76894b125c252450984ea142224ac11109291b9e01387288bbb04242ee41e7806a079a361c36d0f5d1a5e0df879c8d1b1a046df463f850e3c5a2efc0d10eb515ae24f8dc68a1f3d041118231186d14260328511049d0e8622383a08a0316ec17e44f380ea01c46e843c59d1a3c2c1e244b38cfa14bc7a18f0e892b07e4189443d8bf613ac20ac22f1e81103e0da80a3034510261fd840119e10f9627b81ee879738dc10481071d01044e0c88112872f06b4092439588c23a321c8c7d90fb6133a089c1b502ee044c0468104871f01d413243898caa197432141b383663b04048808d020a04c216ac13b05a90cee3d98ef11ce50b860d5815e85ab06ac0b042c383523a6a0adc6791e4905661b786890ed60e3c12540bb8ac20b0a034c679035e3bb47a2402b8056))) (q (ReplayFast.packedGroup 6 0x2d0e52d8826967b166c2fd4aa9900e012433081f306620c3c18981c903322cca150c2a10dc60a9e1928f728543201c0f980490cc22aa4153830f038e0a84599c2cb058e32a400e8ecc95530ca4403483f83920ddc2be84ce907b0bc412147cd9dd23cf23e5c7cb0f9a133a419c83d107e133a418c8311066133a403cb33100e25c44fa8aa9086a27ea554c3230dc5201e5998433100d17ae2e181030cba19843a586fd0bd5201e15b804912de201c4b4846d155210d44b94aa98cc229cc18b831d15520b2c7564b39886227ea281c5030a1d2cce5998b3911e22cf44fa4b3f835e03647458e5a967b0c842ab4b39856e2cce0248971119e25bc4038a4f14b62ccc5544a5b835a0c6c52d4b338caa19842cd832d0bf5293e4b78971149e2abc4674b318c1605142214b2f838e071450f4645835e2b8c3b0874b0d6a16e407f84211e3a04941c0802500b117ae20f8eff078e0aec2bf45e78bd619142f348079006201c654450f8b7217a220ac4150a1d2c8e3398b22965b02241614b2b8c0a162c3154b2784a20a6a591c473094527a6239846d13d10b560d58e730ebe022430782d4963b0f1c22b4b1b80f2098a589ce3108ad2c3e0d7846d08022b8239ac6f10e6a1c7a586c1af01fa2b823d5c7ab02bd2c2e1928e1e96133bd47ad4b07880a115a107c227041e30fa582c473035e197a581c2330432089467e47b58cde162c3da4b018f163c32551cc8f15452bfe389836895eb03640b14485890a3aaa571c67909512b867458e7295bf0b1c6f24ac5822a0c52523cec705c1197e77a865e9487040c20f40a7814e3b324c6ce651d191e6e33c89b0852f01147b3829700b11a36339846f1d1915ee192831b14650c160d787da84770c74521413583e60ca411d40498af60c1402484e70caa198456282b3135604d456c879d0bf504d656282b3060a15ec024898d014a14f44d584e7097e1e6c0db8a47010a0f2c09a892e87971a040d886690cce11d4746875f0ed2183c38c81610d1a04cc6e783ca8f370acc4d581b10f361954330831715c217ec56c4ac58af60c1402484e909ce1954330897113ea06c43408ac50bf60c5c2168431086a27b44f288f101fe12a47448761044a08cc35a8d371a3210041cb4ac58af626344fa830512e2012425f89fb064614f456281b7148e059409a893a82cb1a040d88164958b25c44fd83230aae23c255ecd19044a315208fca4f056e25bc0d8811f064a296a4b6c0fd0a011a2e02c869f0d1515ee182804909ce1954330857b0bf60c5c15a82b712cf1b8c4b7457b860a263402484bf0972197415a82b70cfe293c4b3896f0a7a2abc08f81b7148e0214705857b026a24922bdc1b10a4e11d4746875f0c1e1cbc16183bb12ca0e344b681510af52abe1928556954b1154227814d1c61051e048808d028d0c1602484e904860cd4182898d009213a411e81f309d208f40f08243062e0ccc540ca810dc6246c56b8a68952719e479e4a81920a155c5174a718cfa12a2528c67d09450c1615a83048af7190422a4305809215ec27483048af7263402484e9047a07cc121833509d208f40f08243066615ea0bdc17b0bc915ee18b8a510cfe29340d6857a94a31b8c4fb4a4d8dc623ba2bdc6e30af6274a089c11312fa2a4c15789c48ab3238c15888f0818f0ad415688fe809312fc02481cb018e1564121498d897212dc2a84975808a207e52886ca900b16ec18f85e88fb719f450884a88f6b11e4317479d862e1b8a3c8c0c903451d066e18c9719220e94649473b8562270a381c32511c516ae01386e7008a37da294c1150625134601a81d2887b26343674305958a090a0bccdab19720e9c6ca40c7818e01240bc8279191e09dc3ce8c8b12fa0a4c0e5875b041e072c6098027103d05e6063817912e210f418288f0887b27d421e893b036a291a21ec681036211d474687690e323a3a205c1a91c3d05e615b80c712de05e418283170caa198446783250e76293a182c1b7148d05e652381b10cfe06d4492816588ea29c4746411392fa2a4c4b840c7818e012413582790226083c1128c430f3a3102089c049018e044c15a8279010a12e4268865d135624bc0d886811c1611d4746875f0c1e1cbc16a82c302c605841de89a7132a00c43a0813308aa1b5c1a887230a52124a089c0c712fa02940248279097a12e425b86690cba199c0da808d0122051c7058165026a059c0ba816f034611540898afb056a1f6c111820f1a81031e1828049018e088c15b89f5055e06c434089c502f204d42054179855e2714107822313fa1a3438b876502f2029425e84b70cd2199c0da808d0122059c0ba81a3028e2bec2398d3c860b01240638223060a0adc4fa82af03621a044e2816508170da449d87170eca3a3432e865508b211c432185ab13c90c1602480c704460adc4fa89fd055e06c434089c506d21c5c3b2816502f33c3c49d4165896e0c1209bc74f0de1031e02489710cfe02144b781b1018e04dc49287910e061d7c30782c306a2259209bca93026b029425e84b70cd2199c0da808d0122051c0b3835703462bec76640c792ce25bc0d8867f100a02140e581bb09a219742a18975018e249423b8f0f087a1d743af80310e66183c0e882d50eae1b3c4b68181026604d409b83c507861a1c1c5838108ae1154758896a818f2a4c4b381b1014a) (q (ReplayFast.packedGroup 6 0xda4389879506021bf43378661059628bc2dd80fd05fa168415d831514b90c063378a530b1627ac79285bb14ba0c04517455784f209dc63a40db80da036c197855712420acc46e866105962aa44824557865e036c0368661155e2b64165857b0aad0cc616882d704850cbe15a806c81b7036c198879d065e01245978ca900da0ad443685690fc10cc60248b2f19520a84036432f80922cbc052866103e60ca42f542a1856a22ea085cae30b721d6206dc06d00922cbc65480d5856a0acc40e406d8dda10d403684310dd901b608588f113ca042c0d682a1022608344e2854313ea1a0406a89d501fa0c6c03689e081ab1bb4150811306620a8408986ed0caa198441e85fa80db20e441a849709523d44744875d01aa036c03642dd82120cbc756813105ba090a376c80708661bb257fc1a906d1039e07381308ddb201c08582a1106e20ec4fd89f513ca044c376893b15730ccc07681b28ddb06dc0d886790cc2396c238875f0c1e0ccc55c86ed04812ae60848ead02620b1c0688e6d13b902e60d48e1f017227aa53ac4c3098e1542327c49d0de2182c327458f835a19ec07e858e89d703640d6847d1c3e1c4c38b86b50d7e13aa403c10b11e2042c40389fa9497062453a480782162abc4fa47cd93fa17862398a7286ff0dfc6ff45698cf21f32280c4751d19042e150810b0ad210cc55c410b854215a455c843502160a8457f82a115621cec2808a4b022615a455c833307b219f472d8761063a1782376c1b70cd2197433386551c6e082c02781071d5e068c0988085026603440ae45e18dfa0a8452585691572044c12081e11e9210bc39845018542044c2b48ab9066606dc33081091d5a0b64098410b85421cec2b48ab9086a0a841ec86ed08de19f424b85691572150c5588b330a0223140768a511c6a1d74085834f0e6217842dc8f5c8a030a842b48ab9166619f43308e5b0ec21d743af87950e0a1e2c2808807063a292a403c109100d2cce2378113062e0cbc52585bb13d61e643b28a508ad32d142b4406d8e66027c75c8ee30d2a0114036868a8ad32ccc1ae82a10dda1cec1ec846f022615a419a81af166619f4254875f0f160d3c2f086050ad2195433085fb0b0214bc3134b3396662d16218856896670a84462873b07b22ccc18b8b450ad22d4e32a866116a316942fd4b4585421cec46283d916660c5c33e8e5b0ebe183c3ae870508e2036433086ed16a2058c04280af03322d125a8c2a10e7623141ec86ed16660c5c33e8e5b0eba1c143308189168b201c5a1c31b1495201e4038310966719f41508569167e03fc21687308b3b197432a84870b3a190a57fc35d1189292e15889b6937f145429c49bb856226ea4dec1c503920c3a403c2bb058e3d2c2f04793834e3a343b0875f0d6a183c275c4eb0249193e3a8864e8e9b0bbc1214731856226fa376c2b11391178615889b88ad30a8439d82a1155e2ac2280c67d0b1611bc4f585e70c921554313442b804e37dc37343d9856226f215cc5150a750a86024880705420ae421889f513f620dc41d8ca90cc20f6447885dd0856275437d89ec87b327ec33c8837107632a40d7842913da17844ea831f14950ae640382a100920ae439889f5106e20ec654866107b22d0a15cc2a1100e083414982b90dda1bcc0248837107632a433089fb0ad227b428088f10bba27544fa86fb83622bfa280c9fb13ca27b44fa80ff13c212742a181af0cf217844ea831f0a022cfc59945e1906e20ec3a68ca88ad30a842b4842f11e115a615089e5100e01242a6854f0cc217844fa450181fa16ec4f587990f261adc37d876f024a140406a85688bc327ec33c81af0602275407e831f0b762cfc2f08b3392760d744fe4aff8d020c74525c4a90b421d824ffcaaf13f527ae337858b0bc91d3633082ca8e6310d447846ff802a007404b45eb96660c3a165c329059516863ca85eb0b023c921ecc331059707cc16543158cba19841ec85a10afd0a86403854d0a9e01241508831167a0a8440380a5062a23bc4fb86610bba274c21789eb1d5e040c18e85bb010a19fc21989e3066609040f08f490dfe1bec3a687310f26107c11d85e507ea15541f883bc862b012440382a10cfe0c544f58119086e27dc19281ad0a9e153441889ef13a616842f58afe93df07cc41fc329048120ce01b80f6862b0a844fb82a10852278c33080490a9e1534403830113a6106c19281ad0cfe083429d831515fd18be0148296862b16ec07e8325035a19fc35a8795024a049c11d85e5004a100414b85551afd0c060f98115062a20fc0f842a1900e01241508301086a15342a78b3d0f95167e0f9833104810c061508a4b0cc201242a7854d100e20cc5a281b114e21d7c3c587610dfa1d2c052867d0a9a19743308aa911e627bc75785c30206107c1e383010afe16042d0859f13d227fc791862e86030aec1668301071e078450f4b458cc201242a7854d100e20cc0d88a710ebe183c05288070a9a01242a18b4511ca275c75780850a761b8c5a889d90b3e0e241a8835d08b2272c161893696a329c43af878b0cfa14bc23987db0bc618ba5a2c66103e61b8c18b82cb85960c3a419cb2f10661f2c26785dd104e2aa618e86e294970a844038661085e23cc3718317063a292c47242a185422aa4403804916872cbc5a18ca9167b195433083351679) (ReplayFast.packedGroup 6 0x37e2210ca711de610825c0c3650b9619aa2e4c5c90bf52dee60f820a96f30d24788457999e6337c1d18ce88aeb15e42ba866a96ef0fec2008cc08adf32bc65b83a3194515b62b7856d0cd5171e2e385c5099d017e19a83ca80bb0f8422b400180be000402e4b7596ae362c37b4b6f821204c25abcb571b2d2db6290839a96d700ac025481f808a15542698233103d249e49382b1125d2da61fe83f719612d9e2008b1c8e93116c3a4458f8a3e163a57fc4e515fd10360b8840c8597173c165496d863e25b25b2c54b1d71121630884848a531754294415989ea0562312c66f0c492d7645188a9079222625abcdb507ee33e2567cb55159e33125aac3f5080232fa2cbc4e10066100473e859683bf13a40ef4b45855e0adc506491d86462472530c0a5015d029e1ad80a69423237415888d0930719f45088e8c8b1f13f44c1421d808a0bb210ac973063a258a06dc8cf064a25ca053c21505c62d5405380db043a163c530457d81fa0c560d580d9062908765aa80a705262d7414f806d182609e413d8b4481b7087406d8112843b2d54053829316ba0a7c04c806d0b4a304c2be821d16ad2d765aa80a714c12d5e69a8cff104a346a5aac04905712d4e1fd83ef18c12d1663d8c81104a31da581c2951049086e0828e60814f029c1ad821596a60262107cb03041e086a053c0db06ba0d441ad809902260cb42a780a5042a029a599c97b0562266a58ec57309ca00d47614b0989c234da531ccc719aa0fd46664a49816e0fdc721421d94c6292427184d91b79085678d8208842308741088c37185a087c6174211842a08ac1088c3e842b0854624421d961208d410e822919f92c265848cfb0442342a584c22d042634fa57fc4dd09ae34d226fc4d909be13946ca4215842a30f2571c21516912b860148dfc904b08844124ad995b210041fb8d6a95b3357c1fc8d5695a32b446118c2507ea30aa568cad108020fdc6304ad198b20fe46284acf87ee34b2531c21314c5103601b840d0185079600981e49573157c2ca4ab59a2a32f41fc8d1c9493084c5244aa983563b22405c80b056e0abc42b480b903a0ac44054a6780e6025a531c04305d9163e28f858e9493010c2cec4df05db009c176457d991609dc67f40cd8afa033206dc0db086a167206dc35b1492036a530caa300d9232e0e181d9003d230e1538ab511e521be465832511851f4e3e9886e94bb33ac1fa8cda85c304ec23082e08fa70c943e94a5785c60902091c1ad0245292632a8661066a2d424a0c1ab0112250251fc0250249252622a83ea918f06c40d681a9118d1eae30281390f5618b2465c9490636232a519c0a51dd5288e397875e921f243c18d8a2287b705341ed486f90de1f8a517c679147e056a516c51d073528ae24086429433162c2378f068f63326c6d387b1076a0ec46c2470d8cea1bc43868f5a942f0ca41214a0988fa3a9a501c52f1eb5268e231864e9317145429b494787ba0f7c21b46698f16189a0a3c6690cce051c740820a821719e4085494188ea3b2a066c0cd07d124060768e3482c71afc0b148c3863a230a47ec31d12011f4e18e87d290df0c6c43748cd87460ec465548b188ee2c2241cc4e70a6d201e33f83688f3b19ec1b440c3818603da3c9c52f1b751dc61d38cde8eb30ac450c46ed8a5e1dc21edc3db08ad07e62978e3e81ab167404c81d70dda08f412180a303f2078418b8eeb0eb202641ad80d48eb30c5c0f082b10dc623f450b8ad714050f6e22a83db09251d5e0138df88e6f0c7448245dd804e37dc0e6414780a2051a06ac0d50bba1b8c37dcad7145d17762ee88cd15a1044633e879280a7028c08880528ddb075c11e82430652051a2f5c2b11411177648d82b111f916860e381c30521167604c856986660f2e0eb82428543255c1588940828f19a432e86670caa0a8206ac6e314d101c603980710345026603682b50566036c0db8099009215a40528b2f15b203540578ca9010a10bc4d589a30df60f2c4c58147125d15a604c811285bb02bc0528112854338dc105409981b601b40248661056a0b742ee80a5165e026445a8a69149228bc654842f14ba0c7433d8eaf0b4222d40db86690cce150c389873715fe0da44ab817d012202341e18105071a068c0a58a628133036c16e80a5009201b415a8eaf165e19842ee81b70cba1a0419984330b3a0a845198a5719522ae4726842f12ba298408182d50486026453381d9147a025c12c85688b3b19842ee806d056a1674554886c8b3b06c434080a509521d843a5806d0a9a3abc199824303b2382c0428b2f0cc2177415a81b70cd219743338ab9085e025c03981a301f21b8c18e894714563ce42dc841f163a28b216ec06d056a036c0db8661159e0b7403682b5055a286c5548a0481cf0414073801e865f0b5c1a540db80da036c063806d055a0cba2c7c35104c115a61668ae4865f0cbc06d806d14362abc5674389864a059218ac47115c10c06230813b1b950bf623b8e950ead036e06d82fd065e246a17ec2fd065e036c036804914d20acc4d583250cf606b459788b519520c047ab83690e2e1afc15c859d0712255c22c84810112058409d8a6286032cbc45a8ca90cc2294c18082cb145d0c06192858f01b20d744ab42fd865e036c2a6854f00da01243308a69116a22c4535866f19520acc19281ad1356))))) (q (q (q (ReplayFast.packedGroup 6 0xe063f281af117e19e428084591d1a1d843ca874b0d6a1d744c680d301ae10a4175c7e5155a22fc33c81af0f8a125c1b588a51e0a223c19283810d2a3c9c28788d304660baa5dbc09f111d26360d7867908b22632280c7e5155a22fc0d7862506ee106406880f5100214043b086b516530c940924aad86ee03fc07e8b288c4b189445f87e50b022ab2280c679035e1402556c679035e0ddc1928aad0bca056c38cc5bb165118962c08719082206c45db8bb90f8e2b64192862497730dd41bb8ae708ee2ed419285fd0c06113c3ee4bb786ea0ddc3ff8477176a17f4301844f11552c2e214886695b30ddc2dc85bb15b107ae2a581ea8e33160420884731c962a0c339875f0ed21e2c38c8bb7035e2c2c5bf88aa976f2a0c3ee86030c551e76192879c8cd319a43af4bb597463c1c0d787c697671a0433a88b897631fec161887890ef1814301887697572e4443c4ba78a8a22225cdc54513052e4e447871f11592e361c68dfa96ff180c33a862a832f065c33544d189ca13425b8c5cb061d2d8e45c8467114d2d2e5a5881c96b319cc17e4b4f89c20e125a5c52f10412ca643881f111492b161ba83771725119623b81ab0ce611947788e8c957f2afc5628800962f0d3c7664b09860e082257fc0851d352bf60aa848e95e721ac0f888a095d72bac45b867d11752bae33b867911692b1656288b895b31fbc0f887f695970dd41bb8f01089e064c32e8dd0958b118445644f986ea0ddc27c494f8c0a253a55fcabf08d611dc4534abf8ff6117c3fc4a9f81ea1062546c3751b4d2a0e0a58f0094fb11e423188ac94c70dd43d84a53858e0632488c91115e50046009801102d2054a4e0c57507d1258609c847501122e824a5c45d08ea11b44a5494f88ee06ac71f49299a060b0468a492188e611b44cf481b90360ac440448f78a2a145c33547978f2e044a44ac0fd063e3c9a1e2c09f0a960f123d1c4b715050f4627283d08f2f026404e4791929e294c5738a588c0f19442bf45a386a214f22ccc5150a363a7a26fc2b3056a26aa220c25d0a9a3a7a1edc4df15fe346c2698d18878316642d184ce87770f6c24743b9850a3c52162c56105890dfe279809684fb139413e415d8c7620e204ec0a50555026e1c6813b0f2e0224220864b0c0e18241dc815d07760f3c1e183c109ba00cc04d809d06fd1d5628d8287071d1cf62ea8ac4873b005c1ce407b80f60e7239cc4db0abe2d3c55c471d83e60aaa2d5c22d0b551bbe14a873c8b9b12842e646db8846175a363c4731c7d1a3e25d853682fb0e3430581450de211143aa817d0e720f0a333c57b1241197e07e86c68c8f040410c8a7c8b4311741c684459d1a3bc4222450b89d2090a265c671140512fe0218b40887b029450f8dd10346153c57d438395b2298a066c0cd03e10db611f85a086c7139426c8d5a85f7137426b84e11b7909be26b8b0884db0c84490423f899612fc29b41a1899212f429b419f86ca04343c8818d8b960c420c2c2c9061901860cf80c116e22afc0c682fb030a01845dc810106ca0d9c5da8555140a0be45c6828905ca00120cfc18d030a018408080850522067c10b868e833f06345ac806117720bec28486e50d4602140808a8d1252010c02c418d859e2afc1b383631ed62eac03083ad177106160308bb9031a09ec1378185157d06360308bb9033e0bec0c6419f86c606820c6c18d171a04040cf836506ce26dc17c831b16e2238c0608239810a3aba11bc31b11e106361b18061177206340d0ce1b1ed22afc1d68baa831b01845ac82fb05ca2ee41718b170f460012030c10100c22d6417d8a8d008608640c68269051e0a2c55f8929087a2c5a0c6ca8d00c20bec5ac8101033606341b28367034209b413580c1162e2dc417782e315d604c45c6812105f223da0d0c101151a0864021806105f62d640d082e3162e009c172843d000906861b2836700c20bec4db8101151a08644b081e1033606345c6823906360bbc09888e280c30a147b8404d87062ecc11f8b29028600cc025800709ae0db41be871d0e421e040268b4b16d6300c36d8565173608dc0308bdd13821b4c5b1864717fd018611f8b29074e0e945658e3917fd01365d986670342127c0f0804d00c20e745ee83a7074a01bc5658bff112a2d8a1c1c23f1652050c5d983ed07060fdc2858c02809b2ecc11f8b29028600cc32f836d037a1a1c0268bca8a171bbc5f5423f97662a7c28584e5006a08fc1128df8870710041fa838315f9142e0228bca847f2e9c28580df047e142e1358b62847f08fc13b8aca847f01d41348bb3047e2dfc1a28707174d08fe2858c030cbe1b6c1348ba7080200c42718707067208fc162450b84d22bf413b8acb00ea00dc2854ba784f22ffa32fc0b7016a197a36dc5610abe197e5bf877f17d512c6339865e895b157c1ea443d80ca10f2255c14d019d10f621e84ad09561b6c127443d83a210f436784b10dc2093a373c4d9045a1b9c76e8248887b10f40e84ba388ee37ca5d0c1ab1d2d0b6e16d8de4973f3bec31549eb863a1e9c3ca89ea81730c7405c4b9d9da60da25caceef06d12e4e30884569723054475b46158c2a18642674a45851e29125c4c5170a32113a5c3c4c10a752e1600c80f6948b00dc5c2449d893a126c24b8a44845f08bc0004b8582de3a620f1c4e503c52e0e013809704d2) (q (ReplayFast.packedGroup 6 0x369a092c0030926022a085c37506ee115c193844e81ff3734124409b9c523c32045c003099a12f42d888bb0006226c1bb88bf034211e4297800b9b6236441fa8dba800710cc00188b70dc61eb4001808b10b610cc00587d303e6029c04e408b80060ac445d4003886610a404580030016133425e84c9098a0e44125889f159a1d743a7845d11462214378887506aa0ad4416408b82b2000e219800b049607bc00187dd0f8e022c399874f0fbe11840d580410ebe183c39780a70fae1edc26684bd09920dac262809b0de21c7c3e587d504a61f42045c00b04961f743ae87df008319e41ca400383de002c125837701fe16b400187f9034e0104359875d011610640688b288117092c22c84a5114d0106005824b03de000c3fc87471e8a092c453862107da0c9433c81a701fe3d44517810b01a612b426a873f0f0e2ae2001c0ff00060c9404540038b72126c005862107da0dac02086b30d6e1d1c3cc8f451e0a0f3402283250cf617942f4823309aa13d414c85950f0e1e343c486a30dea016436580030a8a1dac30487728083010400585ad01fe07bc2dc84cd097a1324262837506ee029c192867b072e034420c84590ff622241c68125116a2e9c327887904a620c437f853b011214c46564125899a12f426484c510a60ab41ad88308083002c2d680ff0b7218841f683770cf206bc0208325024e0494068841908b212943b0874b0f2a3d1478285e50bd20f3402284d5053216543c686a30466191214cc4d50cb21e12125c48109f107be005848706ee16b454f415b86ee16e438c4087814a1c72005c4330016021c3fd815b114e120c541415b810e002c3fd88b9116e19bc3ef84cd097a13242628439064a2d8c0d6835906d220c438885331601056621488a0827f0ddc2dc85bb15e503d624d8499113d021e00588b9001619d40d4847f02aa0dd43ef88b7064a0da438b870f0e221afc382878b010e0d3443c8bb11db23d6c04282450a4e1d04059c2e30521021e0aa84cd097a1324262837506ee20c40438b2d1756123a043c4bd099214fc37f8a8c80170dd41bb862505d6002c0aa80b3010e2e44247841901a203d41c488aa810f02cc175800b08ee19cc0d58e8d0ebe1e2c307875d0e0a05541f68ae7071221f43028e9b1e9639b45da8de9010e3db207dc37710c607c444240f588ee19cc0d58e8d0ebe183c17040b385d6002c3eb84770ce606ac746875f0f161d743a7837506ee2e343ee8b910faa132c3f0400b85d619cc312837700161f1c07a841908b2120c3ee87d709461d743a786f1069e1f52005c2eb0c4a0ddc00587ff01ea106422c8483115606bc44686731d1a1d743a786f1069e21f2005c00b00831ad43b08acc801706bc17586730c4a0fb41b5837506ee01040f8832502b203d420c845909063a343b0875d0f2a1d3c00585b50b6e16e43df889f0166179c2c480fb1e4e0494012813f0d521ab4344876b0e420e4c1be8f651aed04fe0718de3027e395a059c37703e216e43df85b70b6a19240d786731d1a1d7c3c5875d0e9e0dac2ed862709a614b407d876b1e4e1dd429a400b835e19cc74687610f2a1d2c1bb81f106ea17a40598003001606f40e087c10f7e03fc48c8f051e4e038c35486ad0d121c8412586c3071a35446a183031aa902ce33981af1d1a1d843ca85e50b12160c2f4875d0e9e1d2c1b5815b0c9613c407d8f27024a00940f78f45113e395c21f80b30726398c07141ef804a13c405b8de30d521a2439f876b07a6151c1258f0481f70dac0bf80ff01f6227c72b8ea907a60e4c25a415b8ce606bc74687610f2a17943ae874b0eca125c0ad82c503de049c07f8298858b06bc3398e8d0eba125c48c82999592227a0adcf4502b6227a0f7c0250eca02dc6f186a90e7e12b40adc6030ee505660d7867307da0dac1bb87b915b21fdc07f8f27024a0344012841908b23a343b0875d0e961e543998f051e8a0b142f285e909ea011405b85891bc61aa4344873f0ed61a1c3c284ad0732234c2a383c280831f4c0d78673092e0fb41b5837702b2106422c8e8d0ec21d743ca80410e9e225409387ef0f7a03e40bf80ff01f6120c4338869084e180c7548e570b661dbc1c982c50bca17a427883d30b1212d20acc0d101ea049407e87ee808306bc339849706d60ddc37e8041058a056407e85bb12da201479b81250bca070405a84d5044213dc02180d1004a378c20c86a908b21504379876b1d1a0f9414c875d0a923d720acc67300820b143a581af07da0dac1bb87ef0f7a03d420c84591d1a1d7c39781ef016e009407186a90d5a1abc39f87210f1a0f4c782815b0a1e13d439485890e7205641db42c58ac6160c2f241ef92322c2a020c6fd0e9606bc7a28041024a03f45854041835e19cc24b83ed06ee0344012841908b23a343ae8769008202cc07186a90de607bc1c0814516160a662dd896d058a17920f7c36b06ea0ddc5c884830fe21ee43f78141150a3cda020c74f08b200941f6837506ee395c1c08b9109061fc456c87ef1eba17a44b6865f1e6e0a6427880b5008208840f780e30d5e1b7a1c0c429113d0bae3f288bf035e19e428084591d1a1d843ae86b50e961e541c08801090622b43e284290fca2ab40d788bf114a3d141e782eb064a28fc79347c5900205141a7887e87030dd41bb8381027604e44568b9110fd) (ReplayFast.packedGroup 6 0x1f2a034c069013f10d40014069803a1f2415b87e0803b007404f8069063621b204fc31b10d501a600e80030862027c07a81af000610c4034831b10c22194438860508de07e207ac1af00d20ddc18d886110ce219419d8e7110d215ac3f7401d8006172c218809f00d20c5c04580f501f6167c09385fb0ca2042c09b88791172222444b88a7003a14bc3864137835a01a4538875d0e6604dc29788770d8d04de5c9885e824f000c18b85cb011620f407dcbb30642000c21880691696203c40c88211242051207ac00310f6228c45a8899117a06bc346833b0ce611bc302875f11521e2c08586510bf61604315409f885a000a045c68316a101a618d808b10d60c6c045837706ea2e44434886300d221b42a281ad14e23b9c3ae408b800601a41bb837517220c5c529835101f2022c5d9834f110e222418087f281170c5c19080690116000c1638b7103e60ddc1ba8b9102b2000c1a88bb3058e2dc40f981e114a603e41bb8375172207c407a81ad0672027c45088530f8622e42a58603069e1fec55f813b0d2a1b1436481eb055a1e843a886eb0b7a16fc6f48b271bf5027e00183511766294c07c830100060b1c5b881f3069a0d3c3f682ad0fd1022e001831714a603e41a8837706ea2e4440b88210cea2064180834f0fcd01a618d8321000601a4406886d00be0ad44134069823206b41908069062e000c163835116e207cc40888210cea0ddc0f88003058e2dc40f9881506ea2e4440b8351104220742a286030306060400184311032204c22f844507920efc34c841c80d30d44045806910a6027c158888a81172edc42f406980d2215c04f888a80d30ddc1ba8b9105621bb442740418b960c4a00ac6010bfe1db2005c5bb063a1792001c01506ea0ddc005887b172222a4001838d1115000e045804100162bac45a837706ea005443d8b91000601a45ae88a908c6128c3b08795024e03ec09b8d8080d3002c1bb8069114622d457580fb00820dd400a887b172222a4231808b0006128c3b08795024e362409bc3570911049e1bb81f110da16ec21787e101fa0c7c58785e480d3002c45a8aeb01f601041bb8375002a21ec5c888a908c6022c2dc8127094601a479787610fc20c5c3a58745083e100c07c80d11c69049e2c58357117903ee00588b500160ddc1ba801510f62e4445487fd0082118c04586791cb61d74399874f01f6215c38f888a81f70ddc1ba8b911152222c5c682d5117a029c129883a803b007423c81371001002e00a800b056a0d441ad88288017022c0208003099a12f41ba83770b62068407d8b9114fa1224093800b0a620d34420400b86ee002a093c58b0f2503ee26684bd000616c40458677008200541ba887910fe11cc2c5852f1b5e36646dd813f091217f4085409b9b1e327c1d58d828083005400188730082227444c8355056a20aa020c003002a21cc045866f01f60ddc1ba8b911126119c44b812701360102093c003002a21cc1a787f481f70ddc1ba8b911126119c31085270a6620ac44b84890f6203ec042813b174103ee1a987f4802b000c00a8127011619bc07d889708e61fd40b1853306b220aa0b1c897028b3d6c71287a8827f11cc1d28669164503ee093808b08f203ec0a2813f0cde051459589eb10d5056e4408e551b0e0eb465140fb82c603ec541815a81f70ddc0f8812708f2022c2c5866f000603ec24984370212051459588a10f4e1e5479283171201058e09384790116162c26684bd000603ec2d884c906ea058c6d48d93074e0e942b78aa11b75058e00180fb0911056e00a808b024e1fec00187f5028b18140d88a18826f11645418a7c824f03ec45c80fb0116000c44e8127115a223c22d8749114a051409b875c824f022c33c849701f60054400812702b62a0c22c888f09461d743b785451179051625281af085e1f92093c37506ee17f4305824d115900560a2860501f6055400180150922007426684bd0b62022c0b18145011619bc09c8003112e06ac45882fd0a4e021409341638cde0dd41bb858b1b5236cc6c9862b074e0fdc0b187a8828b03ec0018015003a022c45688b900821d743a786f1111d007623f847b113900560aa80fb0006007400a837506ee124c0858f010cb6064421381a10f62025c1418acb086e15a44054127800603ec0aa849314c503ee07d83770ad6007400a812706b6025a093c0fb11222b12092c3c9148503ee575800301f605140be80a5024a049c44988a70ff211b40d881391ce23b2411c87dc828b03ec0a2817d82fa15142a5885682fb2bac093815991520ac4427414581f62bac092812711520ad4519882e824f049c22e817c824f022c001813f1346225a092c64b0a8a22d445481b1028a168207dcaeb0116000c44188891116221c24b874908b6182c07d84a30b761d843b287730f2a154c11d408b80060dd444d88b708da049445d8a510eba1d7c3a7878b011621f426581268117000c1ba837717220564244808a82b30d5c0924127917e121445586f1111904963ff8127115604ec09288b70006226c2368158824f0dd41bb8b91024d05665758ba0824f21f409288b70ffe06ac001889b08da3b2a092c125116e1ffc001889b08da0dd41bb8e4b0ebe183c093848b17222b1443e81911ce239b453987e301a20c5c7304127916e000c44d846d099212f404283751676))) (q (ReplayFast.packedGroup 6 0x2c545c780d1009608b4109827d07da046a015c00d162a2a2c037804d09422ba4209802b086e04645c7805b174a010e0258b6b0086281a02dc06f009a1ae45cb83f504fa08b4025402b8bb2009c0258007045a2d22006c00d00b601bc202804c801b0b8c0068b9700de013424f802b05c600345d2805b07da157c5c784e108260f0409387210f021654310844515d1003607680e100b602d4006859307da00ac0258143046a0a3446f86a50bc61c943618bbe81c302d40908142816b00ac555804b0bbe178c0158aab00b60fb4037804d080a0f0454d855f07d5003602d83ed005601bc026804b028600342f18405044100360a1802b0cc60b8c32b85fb009608342c9805b07da06740de8121004a070416b83111716241c05a82f901c20034355869f02ad07061718143037a0484012804b041a13547178ee9001906f602580070056076c0eb820d00b60fb455584d5037a00341b78281150e07042b085650a0a1e1c2aa876b17822a9a140c04b00562aac26a8007041a016c1f682bb07ca157c2b287770f1106f6025802b1556135400381430cc60b8c32b85fb03b6075c106859300b60fb40ce81e1037a0c4c461828107ca0dcc2af85650a0a1e1c3b5850d0a5614ec55342818ac20be43d78dd30ac908865558bbf17ee02dc140405b85c60674250818f01da016c098843680b703b4037804d093e016c71d421f95562a6c1fa8a8e81db0b8c01586630cae17ea02dc0ed091500ae025806f009a104417181430bbe084c5c782e30bbe050c109821f00de01342578baf028602dc090802b04420f34012806f009a127c02d86a10d5a03740aa893e843f0b8c0a185df151e084e0c7819d026200ac003806f009a12bc250803309ae084c22d8a8b1536087c1fb83d3086d116e019818f033a04c400384a1079a088421b85d9196a1dec351872300b61b0c09083f7172d111605b87250d622bf4071442b80de1aec026441d89c22b721f5ca8f1bfa2aaa1f2c4a1093e2a1c36e8a9a80871e7c02143d38bb23bdc1be421380de10440264043804e010c109805a879f08941e8428d846a009402d815705190f061e08033005229ea1e0caed004a2a3a1dac55f0ac22c943bf8b1086eb00c4571428d80860032143c4c7097614ea135c63d0a7901be1ba804b076a0eac1d183c10d4e2a3c5d4804500de2d6c28d82870a7613a40b18b1880df012c11983710942127c0df806f04d62c640a1828d09d2009429d8059098e1a7434380b1016e0fac5d743758da60dd21dac04b076a2eb45f283b109ae2b1c54b8233079e2d7c28d863f050e0a4c29d882509ce00345f4804507f60e121e7c04b0466135c581826b001a00ac590804517d2050c1ff8384879b010c022800c84d7009c135871b0b561b3c00685410ddd0f0e2af8561175e1dfc5b943c186ea0ed45f283a317750ed61d783a917590dd624f8e1106ea2eec1da8ac086eb0ebc1d88ad282c33b3c0b042db85ce0b6a165c13503e60b2c0ec81db030a0c041ba43bf8b86290a1cbca1b086228321caca05056a26da1c9c5a70b360afa07fcf67046a03fa023c4e5006a0fd4023439186be0db21c6c67d1d450206040852504c50e06046809102090dde33086550bf5000e00183c086eb000c781436b800618521b4c0031c1d0d4e00185c68677000c46540e78006039a0d9c00303650c160018f4c8607000c79d4301800632a217ec0031d690bae0018e1885c3000c30642c580063722082c0030209043e001810e803f000c00f42bf8006133a14cc29919090af613b827919410a6613b8279197509d60e481c5065a2dc20cbc195032d09be0d58b5884a719d47ad415f82be206a128c6111455078e01a81e284970cb4529423b9532191a11cc4e504dd0616086818480bb053402e40f580ea03d210dc003052603c473a41ef864a1bea0f5c673160907a60d38a08837308b421541a18a8a0c120c1c473096505f60df825082c708b47cb414789fa051a0b0c31b15ad057e15780f082a32cdc503413b8ce612a2078cb2f01e104de0e181c5047903c60788823056a2152078c35b10ba0d643f580f1026e21541a6884502a204ec3e78333056e202209dc1a91c3e1c4c3ca867f0392071409d88430e7a0cb4194884b10b2140c404413b8352387c38787051db23d2c30281390e221e2c38b86bf0e261bf433f87bb03720af415f80fd0276035c23f81610c5a37a4032850904ea1b942e0869103d20bfa09dc1a91c3e1c5c35f813a82a306a470f87170d7e07240e182f701a204ee23f8e6c81e30d643f5885d026e07240e181c5062e0bdc07887cf064a0c6c09d885881e30d34422813901a206a4078884708fa057c360815110a104de09b83590fd504ee5b88842826f21541ad885d0b0219fc0d48137109a04ec235860302c504de0d4885506b621742c0867f026e211409c860508fe058e5cf808506d905460d584770ed23b6a09bc151026d05660d387091e950516001821a827f17b42f9866a826f07240e3861d0695049622b84510c22124a00ec99912562b9c4cf4003803a1b8c001409f869e0992001c1250006027c26684bd09921314418805f056e2062093c4e106f9049615a809e821701145a040fb8e023d2207ac28316f1027e45a801d0dc501a62e18124803b007418b84cd097a13242628069013e1f8415a824303ae) (q (ReplayFast.packedGroup 6 0x333a0dec1bb05c609040fa8269052603c40ed81d309e60cec17881d905de13cc12081f5052603c40a283d2805f117c12081f704d20a4c07881bd03760bbc274836705ae076423083b5086200bc6e884c70a32145c21681930332086c06783e31bde1152230c1bb03b20b5c22f824103e607dc134829301e206f417784611ba2064c0cc821b019e14f41b386310c6e00ac05a86da88c309a40dd84e9070d117e17181ba88b7174c2e782be889b1484015434386861d72222c25b057d0af615e8aee888310942bf441d852603c41a2825b07260bda10fc2b5150106ee14980f104d2087c0dd43e58aae31b413d8cc2837706ec12182e709da107414c82e518220b4419a83db014a3abc3d98a4b1122304c3ad8e9f062e08f40fa81f7041a0a4c078836704d21a4c222844104b20afc1b0855d0c420b841f283ed0b2a1e343c786a30e461b6402c837d140e01146884445807a0a4c078826916f2007c0678c1106ce0f9420287b0887b17bc2fa802a8857246c0f78a68883b090c17381bb06660b9419a8e9f01ea13cc18b823d03ea07cc052820d052603c41b3826907a6007c0108091015a1a4c1f283ed0852045c013834706c2054c2408a4104f2105e13e8d9507d7315c0b18d7e87cb0f6c21b841b081e124c31c802b08460dcc56883e505da09e402283eb052e10046bf43e587ca2b445aa8d1b1a22207c68c440f948209e41f5829707aa0dca14bcdbd18d60a5c6d043eb99ee30a414b8ce287cb34e461d8d23103e34da1eac40107fe36421e9c4f3014a0a4c0788367015a012c0f2836902ea0f3620c84368787146c15f43c18036045a1dac29301e20d9c28d829f005d06ee0dd82690b3208f40f981f706ce14ec29e804909ce18c431b802b04d20a1c6f78243062e083417283350bae09de20d8429084609dc1b9c2b515a909de6088b75024e397c568829704ee2da464c41bb86e606ea1ccc6310c6e00aa0ddc26903750dce134804906e50dd62f885f900550dce2798e9f0b461c1a1b8c367020a05421b2cc431a8e352c6a483538052135c4ba433f86a617ea189ca67112106f62a781bc85d713fc584402f805e14e2146c007085a0f8c093812115a1016e0f0810100b60c2407182be8503123c249836b160d088e1568325072d088615a819e843f01240e9421389d206ea0e9c099167a0c020e0c65b0ca217ea0dec6610caa012404c8515137e000c2fd402f86a600ba0ddc5990a75068e023820a833f15ec39b8666832f11340cb419d80c63c6a0c5c18b1d7d063e1b28109004d055e09981931d4a0cfa0a8c1b7014a009a027c051009e009a0a1c4d51f1d04fe200827c824f049c09f8cef07f6336209fc3ef07e23382093ca5d19e9046e03e802681db18145d14007800e04fa071c00711ed038600389c08197001c21e40b7800e067a038c00700e102d6003857480df001c2b6406b800e2dea033c0071701018e003840e80b7001c2bb404d800e3c62025c0070195011e0038e36805f001c175402b800e19aa013c007034500360d48b951cd9001e013800d151e001c53b802b04fa0fb4035402b8df20032003c00d0056088c0138a8f000e003413e83a7043e280454b400780de01342088417000d009e023802f005600341148027062e012c26886d70d46016c0318119152a2f5a031c6570cc6018a02dc02b001a08a413e849f00de013402384890c4200bc18b86570cc6010c200805b0232018e2fd8e3a80b7134436b86a3004e01bc0268a95178e1ae4578404b893e01bc026804709121884017802b001a08a40138bbf0786138c0e986d50f0216442f1804a808f00bc015800d045201bc02683ed082609f45768bbf024200ac0068f55079a012a021c55f008d00be037804d082e00ba003c18f033a00ac18b8131001a38ec0258b6b0a2617640038374805f01bc026802b001a08a424f802f04fa0fb4031402f801a00ac576812100850036025800d14fe00ac0178adb024203b2017c00d01a200bc0938ab2805700340338b1900b600340338ab314fe00ac05a85d90bee00bc59a83b508022b8205ac05b001a019c5598a7f0056012c0708adb004603b408c80e280cf046c05a811b004e00ac037804d00ce012c2898007045a04b40ab8a9080cf046c01381bb00b60034037804d093e050c35e8ac1175a0dc403381bd080a2ebc05b804b079a05420dec05b001a10ac0a1c06f009a127c0a183ed082210145608bbb177e1a6c5d78de7078602dc36a84fb0f021d4a0a1c06f122e013208dca8f00b629dc1d383b3152e1b4c553405b80b601bc026806b080a2a6c2088aab0abe2a3c0068a7f008e01bc026849f0c4205d4247406b80de29e4026405b801a00ac035804b079a001c250811b024e0f0428980e3037613641168a0700b61b3c36b86d90e7e050c21b81578bb22d220a1c37100de01341f68411080a2efc5d783c3016e0f5436683990d21038e037804d093e2c6426b814307da104420286c3166a2c943928721076a02dc35887810b2a1c2c071414380de0134250849f086e12242ec85f70c42165c59a412780de1de4026411b80960f34015800d023204b41e0851301da08b45a38a0681db01bc0268b1909ae292459284af0efe2cd420e8b1081c301bc2b3804c80d701ac0068a97175a2c8405ac04b00b713941e6822d05d900ae0158a8b001a) (ReplayFast.packedGroup 6 0xad451b8397048e0d92058c02f12fa0144171824103b60cc413482f10072070c024836114ce0d2c32d86510c36185c2fd82bf03f602c421982b5055a0e5450e8943143628342dd80b8816309a41b0802f12fa0cc402480510072299c1a586510c360bc4171865b0bf609040ed81c30c2e0afc0fd81e503c2040409f81fd0502019e1108117085210941c1837280a300bc4be823d04860ca419a8333062e078410f4049805e25f40a48a4b00a201241348081014e0d44198828101620b8c12f82611cc2090400b84c10a46082c0338de5018e10dc3a083ed056a088a0a4c05104d200bc03a835104bd04fe05680ab004d0146017897d00a220fc0a4802f12fa01440fd8269027e22440248081038e076c0ec87b3069e37120a4c02f04d225f402880b1027f01d412f8a1700722bda044caa507c50146017897d011200bc028804904d2020409f809f0f6104fe39388910f6606d458d84c100d502c6024802f12fa090c1348081041a0a0417383e505320af409f891080a300bc4be80510113295c11e4051805e09a439684c101623da4105805103390126017897d04d2146c1dc8f7104c2005c1a483870a7a12dc27480490c6e08f4121802b060e082a017c02f01120a4c07882691d3e198432a80990a9e153419683930bf500be044802f052603c41b38269014a3a7c50f82a90cba01240078051060205240ab806302ce1eca0abc0a706c105260ab81490625055e166834a813f0d84249848f080a2e42044c0a501123abc1348089036e01d40ab8097006e0774395809e83bb09a401784350f2d055e14980f102ce02441b8409f805e09a41b3808901ea3c6c22f820909820e3c21a83510d09022604f80a50f66022204fc0750112027c13480a5162d027e03a8269005e0224048829301e206d41b380a502ce009c1628afb0982027a044c1dd011212340ab869303ba0224242802f014a22441b380a705561a0c3d88633085a10c4015845f0916171400c8b12811300bc134848502ae107404c81dd06ce1a4c3d886330c7200ac2ea843709020acc16980890fb1055e0ee82691e360804246826903ba0d4470d802f015a3c6c03a80970072008401b820101ea021424282d302ae10dc1f68481148209e41dd841682af231c1a88269013200bc052836708360b6c2ea8115085200ac013866d0c72290413c85790776137c207829709520c5c1ea875d1bca264438282bb02ad0eee1138c68840303d403a802f014a0d9c100868308be029c155420184d200bc3cb82090982114a0eec20104d20d841a4825904b600bc0528485052603c41b38a4b0882092c04c8685015200ac22d85d50d26125c0ee87b10776007a24bc5af086d11060178201090a1074349821b0f61107619b87a5068f1a4c3a0420184d20d841a4834704b2096c1a280a506ce079404b8f1b007200dc22080ad004e125c2e5832d061e080420e449784d200bc1b380990f2e0c2c342802a888309a401780a5052603c41b380ad004e045c24b82ab0f2e1984024854f06020e4c2204497805e0d9c22f8491885a1a12246c5cb065a022a169c2b505660b4c26f40678d06019a169c9a7125e0b4c4d8448780b238b47b0445b852603c41b3802b0556116c27f8208890b00bc242835106ba0acc26f82b50d0224bc4b08994890b09a429e446b86ea0cda231c31b131d118649988e1136a0e244d7445f808e0822222c4451a2e0ffc68e444587fa100469943d387aa36ea170c3fd024d0b2e09384011ca50a3619d803c85030bbc172824284f70b441a5425d8a2e185c15f424d8b9a174415f41d985021ec20e9c46f1c7d06ee05a8418805f09a40dd802f052603c40ed81d31d3d067e30d82be823b049c56881210705037605a805d809638c2017c1bb05c6090414e8269052603c40ed81d303b20bbc0178eaf09e60512017c0dd03760b8c218826900ba0d740ed829301e20d4470d82cb05e2074c017825d07da08343a0819f10de14c40448ca1194e307417d811c81bb01740dd81db052603c4171824103ee0b8413481d306ce093431c802b03ea0d4470d835d05960bc4177802f041a0a3405a8269084638c42eb85d903ca09ec06e874084f71d040ad827b07a6022415a88c887a70ed42008c171942326464f802509b638ba13dc3d304f610ec090840118ad10ee3b88ce887a70ed40908401182d0ed66388c75074a31ca146c1d91e5a122a12ec1d906fd093602e81bb03b60a4c07882e3048207dc170802f05e2190c3418e51053a07d413483511c360d740ec82d705de0d9c189824d086e109401380ad0f6109360ec831303b60a4c078857f057e097419d80cf03ca292a0dec2b514b102c61a3816706c1017614980f1037609a40ed81d300ba06f41718241053a07d40fb87b30162086e2188492837b017401781558d261ec2058c1db05ae0bbc14980f106ce224452587b30d0a0d8412d8259057e0cec05a80ce80bb06ec171824103ea07dc14980f1059609a40ed81d303b20834279833b037a10d421880b101ea0a4c07881751d3212341b0805d088902c6178843105de086c05880dd856a244c18d8a26816302c407a84f3053a0d9c1348097015a05541a7804b0d260994126812715a2131c146802501ba10ec000421b85e20b8c177837304360ed41fe83ff1abd0ed66ac84011ae1086e6ea8cc707f6)))) (q (q (ReplayFast.packedGroup 6 0x89c61a415198a62c7461a414398fe32cc1cd8c9c825f08cc1138c30803b0a1400e4099894a363a00ec28f051600741ad8359069a04bc29388c7062e0cbc04c83350652050c70f87110f16128423c87b504a628ea0a1c365123d04be1ad834d06b2007417282e7086210a424e812f118e149c18b86e302a208f419481e10286192c1508369094505462938098825f149c18b8a1f1d3e07842a1812f0652050e371842b0dc6231c33f88070e261c3c38887150e961e2c3c1855b02860e3c1b2825302a228ea0a1c45908320f1c23189590286242c0a8c1611441050e3028f5d0bb60cc2097c8c701331b8c04c82b712ae29ac51c847f070d02664d78223072d00761458eaf01422d340978891149605442b4832b013204b41348317041e0b9c1ad835908660cf400e849303aa08641fe84970dae12640f3872318ce314c0a18c26894b35ec2d58c5289471d645354487808a121a250c29714e629541298a34893f17841cb449b860a3aba1f1c49b005509ee1f18e3104f62a9224dc0470aa1126611c84e309b2365a0f3c7670b5635120eac21903ce15cc0ea84d90135125e23d8479126512165a98c5107e23162241cd8f19660e9c6d2400f801e2e12126c65b0cc20932231ca31077e297a22fc3a7076636aa130c5211c1505a60b48492845308a411a8d2e84bf2d5c6c58ced07ea337210fc2610102097c263801b043d116e249848f080a115a08dc9cd063a279a03cc0790235115e08e80811721110618d8a288877230418d8936878323bc18d89d2855b10ec15683af078110ee6ae8d6f0746359a156cd590752355210ac2ad04290dc6220837087ff065c0134153802e054c0274303808a2d3a170c02700960c0a0b6cacf156905a60b68169004d05ae089806d0139059e0b58167004d0b2e50882b7055e23fa064c1270061031606280c8824f0b2c09383ff05c1052e0a5848300cd0ed61da843b075a0ecc66b439b805e089c1e842db889a0e6a0cbc19705b5105e34185fa87fb1bdc1fe8416889b1474226444b80da3a7c089443d8a46147c21e4409856225e21b4c47f06d10ff637b840907fa36e2220c321063224220e6c45715f100b62b9802d0399107620e82b7124d0c0e22583e885af0b5c17784aa8503172c18140f381e60a02136c26d08822372136c32304d900c65a28b32805b00b40188c7088af0ac44bb831b11a1115646b831b13090eee158898084ef0eec13b44538bda17cc071883882bf2cbc0af4451925e26cc4d5894f1329110619289b0883b249c1578942882f365c1ff8d8e881f12dc5c343f3898e1a3a1f2c0a707310eae6c18b1d1a4d086610c83e51a2e0eac63d43e587460e9c63f421998fa344c1d88d24828700cc0a1400b8cf6002a10bc217043105461b3815083c700bc0f1404783c2011a065c36701950c0e4de830280db00bc036439592a20e5423c895a852f25441ca894c81b70a5c06d426f9332267c137892a87a70f941e943b7876e288c74642e187e60b846c643e5864224721e9c9ad064a236a1e0c3a51ac503260648026842f085c080421982020864544427784ee23621ddc3210632240a1dccc47046635b21cbc19d06d10dc623188e084f309e41b8439588f611fc52a438f923e242c1c3c60506d10dc64d788db133213ac49643698cea2e721b2ca3102c229b2198c6751092387a197c95114e50c4e1898c19074a3072189c3b3074e3172165ce53059639a409342db8096038216ac233044b089469742d385763d2a126c24d00550b360278206857b0234048801e856b27a44f142b388921222079c32106322392074c0e901e6007a156c3230632275a14cc5d5086d0a5e191832111e50a06467831b12c5011e0808046844711cc111427b80360cf2116cc471ada08b4684427991b60c6c4c442778636261a123c47b1259088e23f892c843f115422b84051c61080e1fe83d284030d84168811c83f7148c13041dd94960b5c171831083b306dc0778e60837b18c428b853e837703f47c58f3681770cbc1b0406f857e1734037843680fb01f405d406f80de06ea0cfc27b06c106764c98605135d062e05180a101de062a0abc34b0c2e067a077c0ef01cd0526118813e819f0b4417280ce828f02341b440b98a4602e208ec61d15c901c60388096818f005c1e040b986920982058c0b51c610266027820280cf06d40bb40518c6618445b687b08093011c035402f805e25f4140833100a2292c02483291bca063476080c7086e0fb415a8223055a1b8c50a4049805e25f4140805100923b0406382b5055a285452d8a04809300bc4be8051009209a418b82e3066a0b9c11e8aa30132078429e86310c6e0a1c08080470056175c017805104d225f40248aa30a7a1904140820d04ed0146017897d017202c41408051091a02b45b780c7056a0ab450a8aaf14350146017826900a200e455d897d017209040f0810101620d7478d820b09fe022c09f84c3012e01dc0f2828105e2019c21784331c62049415a82ad142a250c509894b05a902e617180508163014401c81c3005e25f4171824103c20404058808d02ce02e4162813e817300bc4be828100a20b8c0e180b10366031c120816703c204040da804f011a0cec1a7817504d214f41788049041a051c03584c109fe0e7c055804b08a2388401586850bb210c408e81bd0a66) (q (ReplayFast.packedGroup 6 0x35401585d7098e02d403f809900a201ac05c84f518aa1d5c68c40b99a222e0c626409984fa0e14561806e81031a141068001086e124c1ca842b05da155406a832f0f2101f611c809504d2071417e820b0346012c2778e2104c210e40a6812507da01f4035827d00de2adc1d28d2706a630ca035c0810a0e01aa040c7750efa1cfc36c81cf125101f611c805104fa01bc2aa83a5075501be69a8d21021630e2028c0510aaa01ae6be8c55043a3462028cd9507d6346a024c65d01ea3a7a023c9c9056227f2016c20d05c608f419a802d03ee011c05287b305a222440e2800109da01241b08685013e055c12d829f069201ba024c351014e3a7c70d802f004e056c1da8911095a2d9c0228c991aee0eb46bf4047805a0b8c11e80b314962244000825703ee0cd40e2803d09da075415f8947019d00b601682e3047a0b4419a8329041a01241a78351005e00ec342889100d602e4040858f0346011c015801704c6131c2eb8eb3091e0142035c03b112204741ff819f00a3089c2518555085501265258891038a000402881b500ce0d74035812f096e130426180490c3e052c224824c80a316a455183610076078418b800101ca02ec02880ef00fa01cc082809908ea1cea04cc09902860ecc2154105825e12041ce81a280fb231c03e847b067a06ec08889d281df1ec40288027122204bc2ee803f034500b617182d104d20d64059835b069a3dac10682390f62009c0ad83b51222124c247840516ce00b43ab83ed08721b3c022873f1a9e0b046bc40eb88ea0da2073c55518c502ee01780ba80bb109402e40e5805e00042ac40138832004c15c853d050e14ec0de83990a32108c4a440b186de0114345407d805e0ac447180d9126901ce01783d88077000447889ff13e900060008073007605bc5a640738076066c0008e3500e60214171800480e72d3401dc001007605bc039403b836e02c401d800102623b0404a8381005e01f2058c07301560004095816680e7000401d87b3014a0d64089403b866600043118243036600ec07280730162041c15e4073800203940758073029202c625984ae80e7000404a839109350006000810103c201cc13480b101ce09045a68085042e0a24080827100ae083c3b381091539039e0008073025a2d3404282890009009e1898468800304dc039828f0512024c0478085000203bc21981b7015610540aa8493069a04e40af8497020a0514073842b004e0bcc01f849d02660bb45548555125d05561ad8072826f0004039835b036e02bc1b6818a825f18e434240b180e610cc133400180e60074095812d062e03bc21a82690866046417183db06560b9c1ad849302520214055813f050604cc05882a503c20aa401f812f000204dc4a8838f08fa0a5c1fd867b0b7605ea09bc16107fa0b52000c49304de125c25580010802309a097c493025e026424b826e816301cc0db80ef003a0b8c219835b092604a4095813f086a1a14173812d085e02c2094c1550521000601480010d4a1a7c39286d106fa074422281e681df15a403940998132345a066cd8f0aaa3642064c4091329026e24188cd013502c60648195032602c2065c3e705ed01f60e281c30422200a03bc0cd1bc901ce21a8137015601dc03e8039036e025c0398075031e032c089407d80fa01dc09b81b7082a00bc4b98803085e25bc4b58f1b1daa16e43b086fd00da05ac08984f303c203bc0ec8b6f01f2258c10a82fe80fb0b8c03b8137015604ac09680851e36001409f816b06560aa410484c100f9042623682468177231449d4077826e0ccc1218039036e09040f0810100e204a4055842f05e200bc01c809700ee01d40db81e1020201c40848191086602ec27982b509860174092848b024e046e08d83e2826f04dc0db82dc87b30f644f24137836e02bc05180a1149604dc19981d88163012c058413984de264409c892a88fb28c4512847d12890bb625584db1a5e0bb463144b59a7231ac0b18da0885731946988d9f02c636da03fc07f073d0ad60f0810116de391c035422d88560ad2114c229045902c602e8a7501610bee17d84b51b2e136c6ca44b589a613546cc40bb8cba029c05d44b38386126a22fc45f075a360a257c23d038a126a256c4e30ead08960b082248957319c699859d1b750da61b489f08947128c659444f9e9e386c1328619089d128e6db83ad1b49080617e8a4a833f067c1008b6c89430bf4057449d935614bc4d7409f813e1a4c1ff449984fa34d41d78d2e825f04bc55e4485875e0e94672446998ae313c1d68c1688c7049c1b2445b881e0a1c15c85d70731114e0d28177118d10ae4f4847913f10d961b288e887ff080424743e38dc6278a16ac02f05aa05421e1c45b06c108ae07183e2844b08946314223844608ac4994227844e25544ad846712a50e561ca829687370e9c6cd438f92b2257c23a8a6c845711d44d742298452318c1158c348503114c58f422788ea089a0e4c32d0501071e0e383c280a318c4028405b8392016a1c3cdc11abd0da6234893886cb278c4e68a9313cd0cf64eb88f3161a27da12ac48518bd075612a81d4866332946598c7f0dce306a113c47f044d08e624c82391a3a135468c432f824e0a86212842307fd09363428437049a109a113c46914c9083e03083d100ad079e5bb8cc483ab07d400f41618466) (ReplayFast.packedGroup 6 0x46204bc0970062046608c835b0232047c05280011dd6049448983210f21049615b811f8232025c4bd8999014a3bac495899b06b6267c297894f069a264208cc097005e279415b8968818b03143d94097812e0464000812513de047a092c37307c5047e01789cd063623a2073c0e718c9025e1ad811900be0d64000834d13de025c3c88097118e0a5c33f88070e2e1c443b2878b094e29545018a34823301cc02f800111f6283c19286e31415022e173807c80370cd40454005800a006a03cc00500f101c6002807080fb001403e4117800a0b32088c0050501042e00282a0821300140b440c5800a0312083c0050879041600281668203001422640f7800a0b6a077c00507c9001e002800681c700140714063800a018a025c005009503ae002814e8057001401540dd800a0372070c3011d3d034615b83ba806b001401a40bf800a0dd205ecf5b0f561e84068870505a60bda04bc097064a0c74481409788822452004c0050c760a02002cb4d010a002400282e3169a02140048005051204040f0810480eb000446e4039807209fc7984059808a016202ec741004e04841da403780ea05d41418096806b02f4419403380660e941d48d8f00660e9468c8033074a0eb464f803902ea0a2404b80ab00ea31540368dd105de3374072812105c6356a019c0331956149c22f40339b060ebc6d2803519ce02b4055803317be0fb420083f71b5a368c2b8805d05c100ce6c183af1b4a00d40178c5b00660f3c693403399ce316c26e803306fa1c94352803705c6359201bc121045d00d65ef803702e2000401a80bd817e02f2016c02d00023c8206ac19501a9037e1478dee81b707ec10f40d5830e065a062c1b5028d030e18f81ba8183000446740a988ee3c3c4a78ded0ebe149c122860f15fe0a4200bc285018600bc0368f1306ce000410980c50182005c05487070c2611ac079841512cd030678980c30426031420780a500da0aac01780c1009e037c000820901aa1054077896f01b6059206ac0c300da0d9c1758398818b030c1b380df00e1030e789828506a23b5a060cf1306be03041ab8ed681833c4c06083570ea903060da8a60811f14542a840618052207a00dc519088e0e84516801b07d2038425d86351f05016e6f2805b0a5101762b8805c80af015c1c38d7080af015c6b483f51ab1015e6e083f11aad00260cd80090002103433282f308260b942138f75086d00d620980f680130214177805700c20bcc01b816f001200d41f683fb07de2fd400080c2806b02141778057005e023c1e8806080130b3c080806103c61b3c370802f006a023c04280c105e630045be8b61052a1a5c5ed8a4517fa0b942888b99049e0be400481ec811f08ec174821680cf117423389ae80870f446178d070606343a01dc03b185e342c68284bf19f500ee1b183d1188a1d9c69d4013818a004c31184310c6e18c400886410002103c1438b4d00e2090427482ef042608ac15c853b00ce114c2d985191d2610a422d841901aa0f1c017803b009e03ac02184a701ca1d843a58e45011d004e06284310c82041c084821709d20bbc00981de82131054083c001005e293a062c43100220314040407180fa090a008c28f010a01c41a882e505c61d540028011089501c61a8828f00e20416120816a80e310a40f081010eaa10c431b828f015602b4082853b08b6038c184830b02ce04fc038823100720bda082c28f09d2090c2254079818e01e207ac26905fa00fc3ab40ef8b96105a06ac25d038e016c1a540cf8af2121466d83a919ad03165a6807c817b02f409f40b98382190a027c04f00022302027c0b9018a046403680bb013a07840f9804e8173031408c80bb0b3e10ec05c40c592760adc49240b98dc624e205ac0b50cfa1e6a05ac9ab0cee26b204fcb430133000411b89d4812b01cc07280d90175024e2d68250811f1cc44f64081800200bc08f803a80b30164716824880ff194c303407d85ca0042037c02f0e7627d2035c2b1106d013e49e893711822a4c49c4011802201ac171823d009e14f431b863100de0c1c115406f8022013c035840f050e14f46f7833507ca175c214842300a3049c039404f802201ac29e8637050e014444882e3047a07dc0f08599026a37bc000833506a20f9405385d71d3e386c1328e93003610a4070802f009d0146008806b00a214f2035c01d002101461a880a70eaa3a7a021c9c313be27c41b4873513b500b60008f1e8033271c15889fa8023006419a8329005a0b8c11e820d05a20044017803b04720144021806b07fa155421583fb096901ae13e84990aaa01ba027c41908c5010e0ba812f078618cc78d81a280230004171823d03c20ca419a8019005e00ec036802d015a02ac0e2820d03ea3a7c349823900a200440218365086e0a8409783fd0aaa12d41ea857880870fb4202827d14810046017803b00da02b40558001009e0dfc0088365024e097c0b68ad1013e058c2aa8621096a010c6ce401183ca00042148419022e04bc04f813f06a20944008404f800205d40a383cc803300b405680ab05c608f40e2801903ea0bf402580c50506012474f86610afe13b4180401985c600b419a8329062e0b441ad834d0d0a025405680ab047a071410684ed047201f401f8019009e07f40a9843906d6020421483ed011e024c04a8269041a))) (q (q (ReplayFast.packedGroup 6 0x3144ee8e71009e06d406882bb05920d0415e817f028204f406a83f9024602bc18289e1004202c45b240d5966227cc02685cb106e125416482bd036a292c07581c901d20a32068c5cb092a0c440cc810d057a1eca062c9c50b960ce41258adf058e03e44f6830f03c20314068841f0c9a16fc06a89f3023a0d3c122804f053606040f440d5888610fc0c0817d053503461e383c908ae27ca062c6490c06107c4f983c708ad02e6036804d013e026418d89d5091a27f44f2846d0262172c77e8e4b0ec21d143a180b90c0a0f1c4ee8403069e025205cce4b0ebe1e2c3a18b7f0c0a27cc4ee82c708ad027e4fd809d81320c9403c409994e6026423a804e81330d7423989fc80ff02741ae8067813a019c04f89b280cf019c061809d08b211cc4d586710002236c24e8431000e01fc38987110e961e2c04c8f4f033a18a42c08a9e813f013451980d0813b024c1114099878e0f5c7a289a081270d6c0264087965e0382040c19301a901fe0d6879c80f3000c0724069841a0132009c63d0025012e001809e808f042c06e40418f4a0b1c1864007809a01041ad800680730124498804b136a00e44cb89b10c0a06ac023404b809626741aa89728097265c024893106b625044b9404986b20132023c47303f101064d882b1146625fa01cc34d0099001e4d889b50a5e001a01bc0d71ed9001e0038931136a26b44a7834d132d00ce4ae8325119100b60178046804f0204020400988220022003c02f13f6001c558400b800e01ba001c04d000601f4017800706ba013c14985ad00160462012c2430099000e036804d010e000c000802f000e230c1ae8e9f0266090c01c8346800701b474f804d013a07dc5978007026601e40018683085a090c2d285fb0b8a0d74017800103b6392417785b30396013c0d485d9041a0bec01c805d004e0ed401988f111de23ac0128e2f02061082001c07d020e000a003c04d011601b40268087000e00bc01682a71d3e04cc3498037015a1d0201bc06d1d3e013404380070d2600bc01682a7026629840248091006e0ab2024c04d0072090a016c00700da01340438001005e230c526400788620004026802f000e23bc0d888f111ea176403c806d013a07d474f80a502662cbc149811908de00b4253875f0f16094c47382590092106c000802f11ea00b4477846f11e206c425387630f0619c4062804f09261b8c0c18e3f18ca1634325855b01fe367a024c001005e23d401688ef08de23c40d884a70ebe1e2c12988e70ec21d2c4758069077e0f1c227834f0925001e218804d000e0cd43a640078526046403c80fd009a01b40438133000e00bc116804f01b2124c6798e150d0233c459f85550131001e026806d036a029404e81f5165e1ecc15e804b01220a4c08c8e9f006e049c024800680f301340368087000200bc08783c100da0134043802f0226275c087800111ca0c5c74f8245026601e4027807f0d0616941a880b91396116473889cd0126392c1a189d080ff01340878317048600bc036804d010e276403c804f0226275c08783171d3e02740fb81f5165e0d840ed829304b2096c19d8393057e0cfc1a2807f07be0f841ee89cf13a2119408c407980da0134043802f000223940d689d5013a07d474f80a5165e0d740da80c50f66276403c82bd00961bb44e88175089d043e017806d009a021c0874113805e01b4026808700022394192810f8dc6274a07dc52f1306178c0f540f1854619840e281ff0622062407840f3985e0f4462240f1821a128206fc703138d019e033812d1351032611088c2818724844d78479133102f606480bd08390206029810d040101ae147889080c300041654045826e243a002ccc719a201846698c21010231bc0358233074e332c28c815d000a2d040228cc8800b01ac0308cd307da00141c140c1809a142c29d408180d6018406f8cd280d701ac6378ccf0762331a035cccf198e01ac6638ccf074638f4665406b875e334a030ccc7199230840308cd0809b00bc035816b0896044c0f0829d0526030c040812f018225c4190804d13ba03cc0278e7101e103ce017835d0f9901360d7802f04b203cc027835d036a1ecc048804d13fa0b14087813b13aa03ec4f640f3805e2b9c1a889fc818302040898293018203c621880968183030c0d682b7025e02040b581e102260004036802f085a25ac53880c10ec21d7c04284f308da1bf43078af5009e024407880f31e92258a060c2b7025e0204061816b0226112c14e8001005e1ecc525804f1ce2259412580f30181030e000802f0186233a09bc32511f904d6191832511c101a6476806911d504ce00b8e9e825b11cc4d240f183fe072201dc211007502e634180b880d703c4017806a825703a40bb400b825603640d3800b062e0ca4096812f805e04bc4b7412b805e04ac2388131862e29ca005c317005e002c095847114e5030e15b88f0801700bc18b800b0182030c097c2b713e9030e017831501fa0adc4ea400b862e002c0d380d9018604b618a847102fe291a061c0d9034e01b401789d3066a01bc06189f6801700bc005812b800223ba005c02f06662394238802f11e20e343b08795005e0cd4479800b0b0201f2061c09d03c2030a060c0c112de15f44b14125884600aa082c2c50156041208fc00106420c644824033806605e2018c0310526) (ReplayFast.packedGroup 6 0x2c00b800f03ae0d3402f8001118e1b8c0198015015200044868aaf147900560008923155e29ba009c2b7002a001c106800104da1b8a003c015000e0adc00b8007001a004c00083d3118e002c24e802a80270adc4d7400d8016022c1e540078016001c0eb80011236017c53483cb06523b3c0f7400794d619d400b8957115e22cc000891b0016003c190840b0e2e1c3c38886bf0e0a1e2c157800708fe0d3451c8ed9001a0b0c129824501ae034c042801d076602cc02a8c448017000c01780170016013c03c80130712006200bc02f002e0c5c00d83590116259a00bc017005e007c1ac801b0042008c04680910209008e00080151185007e1ac801b06ba007c0178021036a1ecc4488a4b0142028c09580e900f2017403d8447009a090c16b833a8043188c401401f86b214f200bc35906ba002c2f08016803708340244015800a0026009835900be001c218842d09260e5400a85cb003e003c07380cd00620de400d832d04ea000409480ab015a00d405b800901ea34aa00fc5cb065a105400dc28903b90056002801306b210c41ca8493000e017c2ec8001002a006c01b83b9004a0dc200dc39509260004463800f04f2039c066802700520dc422a82770a5e2e6c1bc80591b3d0056002801306b210c41ca8493085a001c02f800105c617dc2fc85f1044a003c0188129019a02b401a801f019e0ff42aa8202802700140178017004214bc002800b0d0201e40d784a90ebe1cbc0268335041a000c0178021002e006c2ec8013017611dc218821b00e6039c6cf8db7004600b2009c00500161a0403c81af09521d7c3c5872f009a0cd41068003005e008400b801b0bb210c4216801300e627a40d0802300760dbc27a802d01ce315c244832709ae3d8437a834f01b6310c0df801503a500b6243802c8077000c0178021002601e40d783c504a60d3c4dc402d9aba35fc0908059005a337a011c37b18ae008c1de401b8a7a0016218835d091a16941ad801b0be2013403882ef005e01e400180950096001200dc35b0036013201bc00704360e546b78db7046a3192016c3db05ea0bea015c07f069a127a013cd6d0aaa35ba012c52f023d007e00080f702020e7c06380ea803b019477c8508802f000c0164013805e26ea008c02100020ac403780df14e5003e049804d002224bc0078075035a26cc4d584771e1e2b9c3af860f069a265422880ed1cd6056426d8036801f26ac008800f125d0046017835912e1003e03a802f1ce225c41a68994801316140654007801e09ac147835b0f46003c273898b0266004c00883cb000e081c01f88390012101c5c48f8307da09a41ac8227051608a40a885dd0431001e1ad87a30026004421483f30862003c41c868501c6175c1e584e7131604cc004840717123e0c11f83ed04d20004293818500a60bf41ac88c7044e005c108803b069a120c228800707a60184230855301f5005e00982df14960c32008c00f0c7a0442007c0110516004400e801f0862010c0098011003a003c4c581330486005c00f8431082a030c14785d90a6e145c7c183f304d209ec198821901362ccc12a85ab0736129200fc0110026090c00e800f131604cc293841500ce02d40008359069a01442304017885a004414580110026090c00e800f131604cc3d18017040a084420d85370a2e3e0c13480010d0a1e94015803b00ce0fb4211827300d1005e248805a801f007400880130002149c2748243001e106c214842d002e0a4c5198097082a231c2498395000e01a409a83d30b1612c200bc013001e10b421484e9048600743d18527011e005c1028207022a07c403b85d501461a1402380811c0206d41ca84150081005e00e8013001e10a400884e90486084406185290f46023c216841b04d200043d280250d0a01a4249801702e60e0a00bc2b30249003e009801109d2090c00e83f30f4609a4000800f002e0814108801f086e07040128027007a010e1ac8492807b09ec02b402780020732012c00104ee00ea00fc24304d210c401240178026090c1348017000204cc1bb8415143e10dc3d2820907da010c079803f1ab606e4682400f804e004c00884e9048600743d18001051e01ac20a8a4b00ce007c21b8377031a04cc1f382070146018c084800f024e2cca00fc011069a004c218800109d2004420a82430a4e02d400383ed051e292c035801d047e1e8c1348017008204cc0528a61146603c40ff8543034a114423082c905b200f400f8083071601b41e9839680db1f6c25883b70bc6010a020c0b50002081c08b8063034a02f42304027802600442748243003a08fc13480170002149c108828f004e287c5258437000e02d41f6803b026a0f4c020835908e6014646380bc804b000421b87a507da00ea00ec35b002314f40088013003a0704143853d0c821a0c2e4806d0a32022425c8017010e0094177805080db004c06040699ada311c6b0862f1ab10076009853d0c8200bc000843701de175421180c900ae046a009c069003a0b9c036801180222244009406d80d20b9c03e800101de01b414c833680db01a40538631017d01a600e853c804327d4010809d1671008604f8435013201344f2846d013e04c4034806d106e20d4478831b13aa392c2e584950ec21d743af8efd0d6a1d2c37487050e661d3c30789c5091a27f405c85870b1a)) (q (ReplayFast.packedGroup 2 0x240eb801700de02ec23a802f0021000600481d70006000406486e300dd002603882e70485001e003800f0026002c00b8001069a231c00480151e7e002400980070002003400c88e0802b000400a88d500332abc01c401580020054371804513de17aa00ac001155e1b8c09b89ef056223e2007c013000e) (ReplayFast.packedGroup 0 0x70126001c002800113de))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24782 : (runProg 6 (evenMask 217) (s24782,get4 s24782 0) p24782).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1_H4_R1_H4_R1_H4_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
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
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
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
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z811 := (m.sepC 16 (by decide))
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
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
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
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1031 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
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
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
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
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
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
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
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
  have Z2753 := (m.sepC 53 (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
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
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2982 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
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
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3084 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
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
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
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
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3898 := (m.poolC true [11] [16, 32] 0 1 (by decide))
  have Z3902 := (m.poolC true [13] [16, 32] 0 1 (by decide))
  have Z3915 := (m.poolC true [22] [16, 32] 1 0 (by decide))
  have Z3922 := (m.poolC true [26] [16, 32] 0 1 (by decide))
  have Z3950 := (m.poolC true [42] [16, 32] 0 1 (by decide))
  have Z3954 := (m.poolC true [44] [16, 32] 0 1 (by decide))
  have Z3958 := (m.poolC true [47] [16, 32] 0 1 (by decide))
  have Z3970 := (m.poolC true [61] [16, 32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4255 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4301 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4303 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4621 := (m.poolC true [38, 41] [16] 0 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4653 := (m.poolC true [41, 44] [16] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4709 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4711 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5887 := (m.poolC false [17] [30, 46] 1 0 (by decide))
  have Z5951 := (m.poolC false [57] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 45] [30] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [18, 34, 45] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 45] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h24 h32 h38 h72 h88 h90 h94 h100 h102 h104 h108
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u15 := Z724
  have u79 := Z725
  have u26 := (R u90 Z1288 90)
  have u30 := (R u94 Z1500 94)
  have u96 := (R u32 Z1606 32)
  have u36 := (R u100 Z1818 100)
  have u99 := (R u108 (R u104 (R u100 Z1849 100) 104) 108)
  have u98 := (R u108 (R u104 (R u100 Z1855 100) 104) 108)
  have u116 := (R u108 (R u104 (R u100 Z1861 100) 104) 108)
  have u68 := (R u108 (R u104 (R u100 Z1862 100) 104) 108)
  have u40 := (R u104 Z2030 104)
  have u103 := (R u104 (R u100 (R u72 Z2063 72) 100) 104)
  have u112 := (R u104 (R u100 (R u72 Z2074 72) 100) 104)
  have u120 := (R u104 (R u100 (R u72 Z2075 72) 100) 104)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u31 := (R u63 (R u32 (R u15 Z1563 15) 32) 63)
  have good : Claims4 f s24782 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4188,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z961,Z5436,Z961,Z961⟩,⟨Z2156,Z6698,Z2156,Z2156⟩,(R u63 Z3126 63)⟩,⟨⟨(R u65 Z239 65),(R Z4621 u103 103),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1109,(R Z5966 u68 68),Z1109,Z1109⟩,⟨Z2380,(R Z6914 u116 116),Z2380,Z2380⟩,(R u63 (R u32 Z3274 32) 63)⟩,⟨⟨(R u15 Z525 15),Z4979,(R u15 Z525 15),(R u15 Z525 15)⟩,⟨(R Z1367 u31 31),(R Z6160 u116 116),(R Z1367 u31 31),(R Z1367 u31 31)⟩,⟨Z2656,Z7200,Z2656,Z2656⟩,Z3579⟩,⟨⟨(R u15 Z732 15),Z5221,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1783,(R Z6438 u116 116),Z1783,Z1783⟩,⟨Z2965,(R Z7744 u98 98),Z2965,Z2965⟩,Z3823⟩⟩,⟨⟨⟨Z35,Z4252,Z35,Z35⟩,⟨Z980,(R Z5594 u112 112),Z980,Z980⟩,⟨(R Z2214 u44 44),(R Z6736 u68 68),(R Z2214 u44 44),(R Z2214 u44 44)⟩,Z3177⟩,⟨⟨(R u79 (R u72 Z328 72) 79),(R Z4680 u112 112),(R u79 (R u72 Z328 72) 79),(R u79 (R u72 Z328 72) 79)⟩,⟨Z1171,(R (R Z6018 u68 68) u116 116),Z1171,Z1171⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6999 u98 98),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,Z3355⟩,⟨⟨Z579,(R Z5054 u120 120),Z579,Z579⟩,⟨(R u32 Z1411 32),Z6204,(R u32 Z1411 32),(R u32 Z1411 32)⟩,⟨(R u113 Z2743 113),(R Z7263 u99 99),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3637⟩,⟨⟨(R u79 Z755 79),(R Z5299 u112 112),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R Z1922 u102 102),Z6486,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u90 Z3001 90),(R Z7796 u99 99),(R u90 Z3001 90),(R u90 Z3001 90)⟩,Z3873⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4312,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R (R (R Z1021 u68 68) u88 88) u116 116),(R Z5818 u103 103),(R (R (R Z1021 u68 68) u88 88) u116 116),(R (R (R Z1021 u68 68) u88 88) u116 116)⟩,⟨Z2317,(R Z6777 u68 68),Z2317,Z2317⟩,(R u94 Z3223 94)⟩,⟨⟨(R u65 Z440 65),Z4905,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R Z1257 u26 26),(R Z6064 u98 98),(R Z1257 u26 26),(R Z1257 u26 26)⟩,⟨(R u113 Z2530 113),Z7049,(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3458⟩,⟨⟨(R u15 Z632 15),(R Z5098 u112 112),(R u15 Z632 15),(R u15 Z632 15)⟩,⟨(R (R Z1470 u30 30) u31 31),(R Z6258 u99 99),(R (R Z1470 u30 30) u31 31),(R (R Z1470 u30 30) u31 31)⟩,⟨(R (R Z2805 u102 102) u120 120),Z7341,(R (R Z2805 u102 102) u120 120),(R (R Z2805 u102 102) u120 120)⟩,Z3703⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z5322,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R Z1998 u40 40),(R Z6570 u99 99),(R Z1998 u40 40),(R Z1998 u40 40)⟩,(R u63 Z3036 63),Z3954⟩⟩,⟨⟨⟨Z194,Z4424,Z194,Z194⟩,⟨Z1071,(R Z5860 u120 120),Z1071,Z1071⟩,⟨Z2352,(R Z6873 u68 68),Z2352,Z2352⟩,(R u127 Z3257 127)⟩,⟨⟨(R Z483 u26 26),Z4936,(R Z483 u26 26),(R Z483 u26 26)⟩,⟨(R u90 Z1324 90),Z6112,(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨(R u49 Z2549 49),(R Z7136 u98 98),(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3517⟩,⟨⟨(R Z695 u30 30),Z5193,(R Z695 u30 30),(R Z695 u30 30)⟩,⟨(R (R u94 Z1550 94) u96 96),Z6334,(R (R u94 Z1550 94) u96 96),(R (R u94 Z1550 94) u96 96)⟩,⟨(R u49 Z2921 49),(R Z7656 u99 99),(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3760⟩,⟨⟨Z917,(R (R Z5394 u103 103) u120 120),Z917,Z917⟩,⟨Z2128,(R Z6620 u116 116),Z2128,Z2128⟩,Z3084,(R Z4112 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4194,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z967,Z5452,Z967,Z967⟩,⟨(R u108 Z2166 108),(R Z6706 u116 116),(R u108 Z2166 108),(R u108 Z2166 108)⟩,(R u63 Z3138 63)⟩,⟨⟨(R u38 Z267 38),(R (R Z4636 u103 103) u112 112),(R u38 Z267 38),(R u38 Z267 38)⟩,⟨(R u94 Z1119 94),(R Z5982 u68 68),(R u94 Z1119 94),(R u94 Z1119 94)⟩,⟨(R (R Z2395 u102 102) u112 112),(R Z6929 u116 116),(R (R Z2395 u102 102) u112 112),(R (R Z2395 u102 102) u112 112)⟩,Z3318⟩,⟨⟨(R u79 Z544 79),Z4990,(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z1382,Z6168,Z1382,Z1382⟩,⟨(R Z2671 u36 36),Z7234,(R Z2671 u36 36),(R Z2671 u36 36)⟩,Z3595⟩,⟨⟨(R u79 Z743 79),(R Z5243 u112 112),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R Z1789 u36 36),Z6446,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2976,(R Z7755 u98 98),Z2976,Z2976⟩,Z3843⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4268,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z984,Z5636,Z984,Z984⟩,⟨(R u108 (R u100 Z2270 100) 108),(R Z6746 u68 68),(R u108 (R u100 Z2270 100) 108),(R u108 (R u100 Z2270 100) 108)⟩,(R Z3199 u30 30)⟩,⟨⟨(R u79 Z343 79),(R Z4700 u120 120),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R Z1179 u88 88),(R Z6026 u68 68),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R (R Z2479 u40 40) u44 44),Z7012,(R (R Z2479 u40 40) u44 44),(R (R Z2479 u40 40) u44 44)⟩,Z3412⟩,⟨⟨(R u108 Z595 108),Z5060,(R u108 Z595 108),(R u108 Z595 108)⟩,⟨(R u90 Z1422 90),Z6220,(R u90 Z1422 90),(R u90 Z1422 90)⟩,⟨(R u38 Z2756 38),Z7270,(R u38 Z2756 38),(R u38 Z2756 38)⟩,Z3647⟩,⟨⟨(R u32 (R u15 Z761 15) 32),Z5306,(R u32 (R u15 Z761 15) 32),(R u32 (R u15 Z761 15) 32)⟩,⟨(R u38 Z1932 38),(R (R Z6536 u98 98) u99 99),(R u38 Z1932 38),(R u38 Z1932 38)⟩,⟨(R u90 Z3007 90),Z7814,(R u90 Z3007 90),(R u90 Z3007 90)⟩,Z3878⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4343,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1031,(R (R (R Z5832 u103 103) u112 112) u120 120),Z1031,Z1031⟩,⟨Z2327,(R (R Z6826 u68 68) u116 116),Z2327,Z2327⟩,(R u63 Z3237 63)⟩,⟨⟨(R u65 Z449 65),(R Z4918 u120 120),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u90 Z1264 90),Z6080,(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨(R u113 Z2535 113),(R Z7109 u99 99),(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3464⟩,⟨⟨(R u79 Z647 79),Z5125,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u94 Z1482 94),Z6278,(R u94 Z1482 94),(R u94 Z1482 94)⟩,⟨(R u63 Z2821 63),(R Z7459 u99 99),(R u63 Z2821 63),(R u63 Z2821 63)⟩,Z3718⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z5326,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z2084,(R Z6586 u99 99),Z2084,Z2084⟩,(R u127 Z3050 127),Z4056⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4452,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1076,(R (R Z5869 u112 112) u120 120),Z1076,Z1076⟩,⟨(R u38 Z2357 38),(R (R Z6881 u68 68) u116 116),(R u38 Z2357 38),(R u38 Z2357 38)⟩,(R u127 Z3261 127)⟩,⟨⟨(R u90 Z491 90),Z4945,(R u90 Z491 90),(R u90 Z491 90)⟩,⟨(R u90 Z1328 90),Z6124,(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨(R u113 Z2574 113),Z7150,(R u113 Z2574 113),(R u113 Z2574 113)⟩,Z3536⟩,⟨⟨(R u94 Z707 94),Z5201,(R u94 Z707 94),(R u94 Z707 94)⟩,⟨(R u32 (R (R Z1629 u30 30) u31 31) 32),Z6342,(R u32 (R (R Z1629 u30 30) u31 31) 32),(R u32 (R (R Z1629 u30 30) u31 31) 32)⟩,⟨(R u49 Z2930 49),Z7674,(R u49 Z2930 49),(R u49 Z2930 49)⟩,Z3764⟩,⟨⟨Z937,Z5402,Z937,Z937⟩,⟨Z2134,Z6628,Z2134,Z2134⟩,(R Z3096 u44 44),Z4128⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4224 u103 103),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z972,Z5493,Z972,Z972⟩,⟨(R u108 Z2174 108),(R Z6713 u68 68),(R u108 Z2174 108),(R u108 Z2174 108)⟩,(R u127 Z3153 127)⟩,⟨⟨(R u72 Z284 72),Z4653,(R u72 Z284 72),(R u72 Z284 72)⟩,⟨(R Z1125 u88 88),(R (R Z5994 u68 68) u99 99),(R Z1125 u88 88),(R Z1125 u88 88)⟩,⟨(R Z2399 u102 102),(R Z6972 u98 98),(R Z2399 u102 102),(R Z2399 u102 102)⟩,Z3325⟩,⟨⟨(R u79 Z555 79),(R Z5035 u103 103),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1390,Z6184,Z1390,Z1390⟩,⟨(R u49 Z2707 49),(R (R Z7248 u98 98) u99 99),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3615⟩,⟨⟨(R u79 Z747 79),Z5251,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u38 Z1875 38),(R Z6458 u99 99),(R u38 Z1875 38),(R u38 Z1875 38)⟩,⟨(R Z2987 u26 26),(R Z7764 u98 98),(R Z2987 u26 26),(R Z2987 u26 26)⟩,Z3854⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4298 u112 112),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u24 Z988 24),(R Z5649 u112 112),(R u24 Z988 24),(R u24 Z988 24)⟩,⟨(R u108 (R u100 Z2282 100) 108),(R (R Z6754 u68 68) u98 98),(R u108 (R u100 Z2282 100) 108),(R u108 (R u100 Z2282 100) 108)⟩,(R u94 Z3212 94)⟩,⟨⟨Z406,(R (R Z4710 u112 112) u120 120),Z406,Z406⟩,⟨(R u32 (R u24 Z1191 24) 32),Z6034,(R u32 (R u24 Z1191 24) 32),(R u32 (R u24 Z1191 24) 32)⟩,⟨(R u49 Z2514 49),Z7023,(R u49 Z2514 49),(R u49 Z2514 49)⟩,Z3420⟩,⟨⟨(R Z612 u68 68),Z5071,(R Z612 u68 68),(R Z612 u68 68)⟩,⟨Z1429,Z6228,Z1429,Z1429⟩,⟨(R u38 Z2769 38),Z7288,(R u38 Z2769 38),(R u38 Z2769 38)⟩,Z3677⟩,⟨⟨(R u32 (R u15 Z768 15) 32),(R Z5310 u120 120),(R u32 (R u15 Z768 15) 32),(R u32 (R u15 Z768 15) 32)⟩,⟨(R u38 Z1942 38),(R Z6554 u98 98),(R u38 Z1942 38),(R u38 Z1942 38)⟩,⟨Z3012,Z7838,Z3012,Z3012⟩,Z3882⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4354 u112 112),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1048,(R Z5843 u112 112),Z1048,Z1048⟩,⟨Z2343,(R (R Z6842 u68 68) u98 98),Z2343,Z2343⟩,(R u127 Z3248 127)⟩,⟨⟨Z459,Z4922,Z459,Z459⟩,⟨(R u94 (R u90 Z1315 90) 94),Z6094,(R u94 (R u90 Z1315 90) 94),(R u94 (R u90 Z1315 90) 94)⟩,⟨Z2541,(R Z7115 u116 116),Z2541,Z2541⟩,Z3489⟩,⟨⟨(R u79 Z660 79),Z5177,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u94 (R u90 Z1533 90) 94),Z6290,(R u94 (R u90 Z1533 90) 94),(R u94 (R u90 Z1533 90) 94)⟩,⟨(R (R Z2855 u103 103) u120 120),(R Z7589 u98 98),(R (R Z2855 u103 103) u120 120),(R (R Z2855 u103 103) u120 120)⟩,Z3735⟩,⟨⟨Z887,Z5347,Z887,Z887⟩,⟨Z2099,(R Z6594 u99 99),Z2099,Z2099⟩,(R u127 Z3061 127),Z4064⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4468,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1082,Z5887,Z1082,Z1082⟩,⟨Z2361,(R Z6891 u98 98),Z2361,Z2361⟩,(R u63 Z3266 63)⟩,⟨⟨(R u90 Z501 90),(R Z4949 u120 120),(R u90 Z501 90),(R u90 Z501 90)⟩,⟨(R u94 (R u90 Z1332 90) 94),(R Z6136 u99 99),(R u94 (R u90 Z1332 90) 94),(R u94 (R u90 Z1332 90) 94)⟩,⟨(R u49 Z2595 49),(R Z7167 u116 116),(R u49 Z2595 49),(R u49 Z2595 49)⟩,Z3548⟩,⟨⟨Z715,(R Z5205 u120 120),Z715,Z715⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z6410 u98 98),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2946 113),Z7684,(R u113 Z2946 113),(R u113 Z2946 113)⟩,Z3773⟩,⟨⟨Z941,(R Z5408 u112 112),Z941,Z941⟩,⟨Z2142,Z6666,Z2142,Z2142⟩,(R u108 Z3107 108),Z4144⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4240 u112 112),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u24 Z976 24),(R Z5505 u112 112),(R u24 Z976 24),(R u24 Z976 24)⟩,⟨(R Z2187 u98 98),(R Z6723 u68 68),(R Z2187 u98 98),(R Z2187 u98 98)⟩,(R u127 Z3164 127)⟩,⟨⟨Z300,(R Z4664 u120 120),Z300,Z300⟩,⟨Z1148,(R Z6006 u68 68),Z1148,Z1148⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R Z6992 u98 98) u99 99),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,Z3333⟩,⟨⟨Z565,Z5050,Z565,Z565⟩,⟨(R u32 Z1399 32),(R Z6196 u98 98),(R u32 Z1399 32),(R u32 Z1399 32)⟩,⟨(R u113 Z2732 113),(R (R Z7254 u98 98) u116 116),(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3619⟩,⟨⟨(R u79 Z751 79),(R Z5294 u112 112),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1891,Z6478,Z1891,Z1891⟩,⟨Z2992,(R Z7768 u98 98),Z2992,Z2992⟩,Z3863⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4303 u120 120),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R Z1017 u68 68) u88 88),(R (R Z5702 u112 112) u120 120),(R (R Z1017 u68 68) u88 88),(R (R Z1017 u68 68) u88 88)⟩,⟨Z2295,(R Z6762 u68 68),Z2295,Z2295⟩,(R u94 Z3219 94)⟩,⟨⟨(R u1 Z420 1),(R Z4720 u112 112),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R u24 (R Z1205 u8 8) 24),Z6050,(R u24 (R Z1205 u8 8) 24),(R u24 (R Z1205 u8 8) 24)⟩,⟨(R u113 Z2526 113),(R Z7034 u116 116),(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3451⟩,⟨⟨(R u15 Z621 15),(R Z5084 u112 112),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1447,Z6242,Z1447,Z1447⟩,⟨(R Z2801 u120 120),Z7292,(R Z2801 u120 120),(R Z2801 u120 120)⟩,Z3684⟩,⟨⟨Z811,Z5315,Z811,Z811⟩,⟨(R (R u38 Z1946 38) u40 40),(R Z6562 u98 98),(R (R u38 Z1946 38) u40 40),(R (R u38 Z1946 38) u40 40)⟩,⟨(R u63 Z3024 63),(R Z7850 u116 116),(R u63 Z3024 63),(R u63 Z3024 63)⟩,Z3902⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),Z4362,(R (R Z164 u8 8) u36 36),(R (R Z164 u8 8) u36 36)⟩,⟨Z1063,(R Z5851 u120 120),Z1063,Z1063⟩,⟨Z2348,(R (R Z6847 u68 68) u98 98),Z2348,Z2348⟩,(R u127 Z3252 127)⟩,⟨⟨Z472,Z4930,Z472,Z472⟩,⟨(R u94 (R u90 Z1320 90) 94),Z6102,(R u94 (R u90 Z1320 90) 94),(R u94 (R u90 Z1320 90) 94)⟩,⟨(R u49 Z2545 49),(R Z7131 u98 98),(R u49 Z2545 49),(R u49 Z2545 49)⟩,Z3496⟩,⟨⟨Z684,(R Z5188 u112 112),Z684,Z684⟩,⟨(R u94 (R u90 Z1543 90) 94),(R Z6310 u98 98),(R u94 (R u90 Z1543 90) 94),(R u94 (R u90 Z1543 90) 94)⟩,⟨(R u24 Z2877 24),(R Z7648 u98 98),(R u24 Z2877 24),(R u24 Z2877 24)⟩,Z3741⟩,⟨⟨(R u90 Z904 90),Z5351,(R u90 Z904 90),(R u90 Z904 90)⟩,⟨Z2112,Z6608,Z2112,Z2112⟩,Z3071,Z4098⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z4500 u112 112),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u24 Z1089 24),(R Z5958 u68 68),(R u24 Z1089 24),(R u24 Z1089 24)⟩,⟨(R u38 Z2365 38),Z6902,(R u38 Z2365 38),(R u38 Z2365 38)⟩,(R u63 Z3270 63)⟩,⟨⟨Z512,Z4954,Z512,Z512⟩,⟨Z1343,Z6148,Z1343,Z1343⟩,⟨(R u49 Z2607 49),(R Z7171 u116 116),(R u49 Z2607 49),(R u49 Z2607 49)⟩,Z3561⟩,⟨⟨(R u15 Z726 15),Z5210,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u38 Z1729 38),Z6418,(R u38 Z1729 38),(R u38 Z1729 38)⟩,⟨(R u113 Z2955 113),(R (R Z7735 u98 98) u99 99),(R u113 Z2955 113),(R u113 Z2955 113)⟩,Z3797⟩,⟨⟨Z951,(R Z5414 u112 112),Z951,Z951⟩,⟨Z2146,(R Z6690 u116 116),Z2146,Z2146⟩,(R u108 Z3116 108),Z4172⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4190,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z964,(R Z5439 u112 112),Z964,Z964⟩,⟨(R Z2159 u44 44),Z6700,(R Z2159 u44 44),(R Z2159 u44 44)⟩,(R u63 Z3127 63)⟩,⟨⟨Z244,(R Z4624 u103 103),Z244,Z244⟩,⟨(R u94 Z1110 94),(R Z5970 u68 68),(R u94 Z1110 94),(R u94 Z1110 94)⟩,⟨Z2381,Z6915,Z2381,Z2381⟩,(R u127 Z3291 127)⟩,⟨⟨(R u15 Z531 15),Z4984,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1369,Z6162,Z1369,Z1369⟩,⟨Z2665,(R Z7217 u98 98),Z2665,Z2665⟩,Z3587⟩,⟨⟨(R u15 Z735 15),Z5235,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1785,(R Z6440 u116 116),Z1785,Z1785⟩,⟨Z2966,(R (R Z7745 u98 98) u116 116),Z2966,Z2966⟩,Z3829⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4254,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u24 Z981 24),Z5596,(R u24 Z981 24),(R u24 Z981 24)⟩,⟨(R u108 Z2218 108),(R (R Z6738 u68 68) u98 98),(R u108 Z2218 108),(R u108 Z2218 108)⟩,Z3188⟩,⟨⟨(R u79 (R u72 Z331 72) 79),(R Z4684 u120 120),(R u79 (R u72 Z331 72) 79),(R u79 (R u72 Z331 72) 79)⟩,⟨Z1174,(R (R Z6020 u68 68) u116 116),Z1174,Z1174⟩,⟨(R (R Z2475 u40 40) u44 44),(R Z7000 u98 98),(R (R Z2475 u40 40) u44 44),(R (R Z2475 u40 40) u44 44)⟩,Z3357⟩,⟨⟨(R Z587 u44 44),(R Z5055 u120 120),(R Z587 u44 44),(R Z587 u44 44)⟩,⟨(R u32 Z1412 32),Z6210,(R u32 Z1412 32),(R u32 Z1412 32)⟩,⟨(R u113 Z2744 113),(R Z7264 u99 99),(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3639⟩,⟨⟨(R u79 Z757 79),(R Z5300 u120 120),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u38 Z1929 38),Z6490,(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨Z3002,(R Z7805 u116 116),Z3002,Z3002⟩,Z3874⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4318,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R (R (R Z1022 u68 68) u88 88) u116 116),(R (R Z5819 u103 103) u112 112),(R (R (R Z1022 u68 68) u88 88) u116 116),(R (R (R Z1022 u68 68) u88 88) u116 116)⟩,⟨Z2318,(R Z6791 u68 68),Z2318,Z2318⟩,Z3224⟩,⟨⟨(R u65 Z441 65),Z4908,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R Z1259 u26 26),(R Z6068 u99 99),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨(R u113 Z2531 113),Z7051,(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3460⟩,⟨⟨(R u15 Z633 15),(R Z5099 u120 120),(R u15 Z633 15),(R u15 Z633 15)⟩,⟨(R (R Z1471 u30 30) u31 31),(R Z6260 u99 99),(R (R Z1471 u30 30) u31 31),(R (R Z1471 u30 30) u31 31)⟩,⟨Z2806,(R Z7354 u98 98),Z2806,Z2806⟩,Z3706⟩,⟨⟨(R u113 (R u65 Z847 65) 113),(R Z5323 u112 112),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R Z2001 u40 40),(R Z6572 u99 99),(R Z2001 u40 40),(R Z2001 u40 40)⟩,(R u63 Z3037 63),(R Z3958 u112 112)⟩⟩,⟨⟨⟨(R u1 Z199 1),(R Z4440 u103 103),(R u1 Z199 1),(R u1 Z199 1)⟩,⟨Z1072,(R (R Z5863 u112 112) u120 120),Z1072,Z1072⟩,⟨(R u38 Z2353 38),(R (R Z6878 u68 68) u116 116),(R u38 Z2353 38),(R u38 Z2353 38)⟩,(R u127 Z3258 127)⟩,⟨⟨(R Z484 u26 26),Z4937,(R Z484 u26 26),(R Z484 u26 26)⟩,⟨(R u94 (R u90 Z1325 90) 94),Z6118,(R u94 (R u90 Z1325 90) 94),(R u94 (R u90 Z1325 90) 94)⟩,⟨(R u49 Z2550 49),(R Z7143 u99 99),(R u49 Z2550 49),(R u49 Z2550 49)⟩,Z3519⟩,⟨⟨(R Z696 u30 30),Z5195,(R Z696 u30 30),(R Z696 u30 30)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z6336,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2926 49),Z7663,(R u49 Z2926 49),(R u49 Z2926 49)⟩,Z3761⟩,⟨⟨Z922,(R Z5399 u112 112),Z922,Z922⟩,⟨Z2130,Z6622,Z2130,Z2130⟩,Z3086,Z4116⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4196,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z969,(R Z5490 u112 112),Z969,Z969⟩,⟨Z2168,(R Z6708 u116 116),Z2168,Z2168⟩,(R u63 Z3140 63)⟩,⟨⟨(R Z268 u8 8),(R (R Z4640 u103 103) u120 120),(R Z268 u8 8),(R Z268 u8 8)⟩,⟨(R u94 Z1120 94),(R Z5984 u68 68),(R u94 Z1120 94),(R u94 Z1120 94)⟩,⟨(R (R Z2396 u102 102) u112 112),Z6930,(R (R Z2396 u102 102) u112 112),(R (R Z2396 u102 102) u112 112)⟩,Z3319⟩,⟨⟨(R u79 Z545 79),(R Z4998 u112 112),(R u79 Z545 79),(R u79 Z545 79)⟩,⟨Z1387,Z6170,Z1387,Z1387⟩,⟨(R Z2673 u36 36),(R Z7235 u116 116),(R Z2673 u36 36),(R Z2673 u36 36)⟩,Z3596⟩,⟨⟨(R u79 Z744 79),(R Z5244 u120 120),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1871,Z6448,Z1871,Z1871⟩,⟨Z2977,(R (R Z7756 u98 98) u116 116),Z2977,Z2977⟩,Z3847⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4288,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z985,(R Z5640 u120 120),Z985,Z985⟩,⟨(R u108 Z2272 108),(R Z6747 u68 68),(R u108 Z2272 108),(R u108 Z2272 108)⟩,(R Z3200 u30 30)⟩,⟨⟨(R u104 (R u72 Z383 72) 104),Z4704,(R u104 (R u72 Z383 72) 104),(R u104 (R u72 Z383 72) 104)⟩,⟨(R Z1180 u88 88),(R Z6028 u68 68),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R u49 Z2509 49),(R Z7013 u116 116),(R u49 Z2509 49),(R u49 Z2509 49)⟩,Z3413⟩,⟨⟨(R u108 Z601 108),Z5066,(R u108 Z601 108),(R u108 Z601 108)⟩,⟨(R u90 Z1423 90),(R Z6222 u116 116),(R u90 Z1423 90),(R u90 Z1423 90)⟩,⟨Z2757,Z7279,Z2757,Z2757⟩,Z3649⟩,⟨⟨(R u15 Z762 15),(R (R Z5307 u112 112) u120 120),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u38 Z1933 38),(R Z6538 u98 98),(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨Z3008,(R Z7815 u116 116),Z3008,Z3008⟩,Z3879⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4346,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1032,Z5838,Z1032,Z1032⟩,⟨Z2328,(R Z6827 u68 68),Z2328,Z2328⟩,(R u63 Z3238 63)⟩,⟨⟨(R u65 Z450 65),Z4919,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u90 Z1265 90),Z6088,(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨(R u113 Z2536 113),Z7110,(R u113 Z2536 113),(R u113 Z2536 113)⟩,Z3465⟩,⟨⟨(R u79 Z648 79),Z5173,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1499,Z6280,Z1499,Z1499⟩,⟨(R u63 Z2826 63),(R Z7486 u116 116),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3719⟩,⟨⟨Z864,Z5340,Z864,Z864⟩,⟨Z2086,(R Z6588 u99 99),Z2086,Z2086⟩,(R u127 Z3051 127),Z4058⟩⟩,⟨⟨⟨(R u1 Z207 1),(R Z4456 u112 112),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u24 Z1077 24),(R (R Z5870 u112 112) u120 120),(R u24 Z1077 24),(R u24 Z1077 24)⟩,⟨Z2358,(R Z6883 u68 68),Z2358,Z2358⟩,(R u127 Z3263 127)⟩,⟨⟨Z496,Z4946,Z496,Z496⟩,⟨(R u90 Z1329 90),(R Z6130 u98 98),(R u90 Z1329 90),(R u90 Z1329 90)⟩,⟨(R u113 Z2576 113),Z7159,(R u113 Z2576 113),(R u113 Z2576 113)⟩,Z3540⟩,⟨⟨(R u94 Z711 94),Z5202,(R u94 Z711 94),(R u94 Z711 94)⟩,⟨Z1659,Z6344,Z1659,Z1659⟩,⟨(R u49 Z2932 49),Z7677,(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3765⟩,⟨⟨Z938,(R Z5404 u112 112),Z938,Z938⟩,⟨Z2135,Z6660,Z2135,Z2135⟩,(R Z3097 u44 44),Z4130⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4228,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z973,(R Z5500 u120 120),Z973,Z973⟩,⟨(R u108 Z2175 108),(R Z6714 u68 68),(R u108 Z2175 108),(R u108 Z2175 108)⟩,(R u127 Z3154 127)⟩,⟨⟨(R u72 Z285 72),Z4656,(R u72 Z285 72),(R u72 Z285 72)⟩,⟨Z1129,(R (R Z5996 u68 68) u99 99),Z1129,Z1129⟩,⟨(R (R Z2400 u102 102) u112 112),Z6974,(R (R Z2400 u102 102) u112 112),(R (R Z2400 u102 102) u112 112)⟩,Z3326⟩,⟨⟨(R u79 Z556 79),(R Z5039 u120 120),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1392,Z6186,Z1392,Z1392⟩,⟨(R u49 Z2719 49),(R Z7249 u98 98),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3616⟩,⟨⟨(R u79 Z748 79),(R Z5254 u112 112),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u38 Z1879 38),(R Z6460 u99 99),(R u38 Z1879 38),(R u38 Z1879 38)⟩,⟨(R Z2989 u26 26),(R Z7765 u98 98),(R Z2989 u26 26),(R Z2989 u26 26)⟩,Z3858⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4300 u112 112),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u24 Z989 24),(R Z5650 u120 120),(R u24 Z989 24),(R u24 Z989 24)⟩,⟨(R u108 (R u100 Z2283 100) 108),(R Z6756 u68 68),(R u108 (R u100 Z2283 100) 108),(R u108 (R u100 Z2283 100) 108)⟩,(R u94 Z3213 94)⟩,⟨⟨(R u1 Z411 1),(R (R Z4711 u112 112) u120 120),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u32 (R u24 Z1193 24) 32),Z6036,(R u32 (R u24 Z1193 24) 32),(R u32 (R u24 Z1193 24) 32)⟩,⟨(R u49 Z2515 49),(R Z7031 u116 116),(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3432⟩,⟨⟨Z618,Z5072,Z618,Z618⟩,⟨(R u90 Z1434 90),Z6230,(R u90 Z1434 90),(R u90 Z1434 90)⟩,⟨(R u38 Z2773 38),Z7289,(R u38 Z2773 38),(R u38 Z2773 38)⟩,Z3680⟩,⟨⟨(R u79 Z785 79),(R Z5311 u120 120),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R u38 Z1943 38),(R Z6556 u98 98),(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨Z3018,Z7839,Z3018,Z3018⟩,Z3883⟩⟩,⟨⟨⟨(R (R Z139 u68 68) u99 99),(R Z4356 u112 112),(R (R Z139 u68 68) u99 99),(R (R Z139 u68 68) u99 99)⟩,⟨Z1051,(R (R Z5847 u112 112) u120 120),Z1051,Z1051⟩,⟨Z2344,(R (R Z6844 u68 68) u98 98),Z2344,Z2344⟩,(R u127 Z3249 127)⟩,⟨⟨Z460,Z4924,Z460,Z460⟩,⟨(R u90 Z1316 90),Z6096,(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨(R u49 Z2542 49),Z7116,(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3491⟩,⟨⟨Z669,(R Z5183 u112 112),Z669,Z669⟩,⟨(R u94 Z1534 94),Z6292,(R u94 Z1534 94),(R u94 Z1534 94)⟩,⟨(R u24 Z2866 24),(R Z7630 u116 116),(R u24 Z2866 24),(R u24 Z2866 24)⟩,Z3737⟩,⟨⟨(R Z888 u26 26),(R Z5348 u112 112),(R Z888 u26 26),(R Z888 u26 26)⟩,⟨Z2107,(R Z6596 u99 99),Z2107,Z2107⟩,(R u127 Z3062 127),Z4072⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4488,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1083,Z5951,Z1083,Z1083⟩,⟨(R u38 Z2362 38),Z6893,(R u38 Z2362 38),(R u38 Z2362 38)⟩,(R u63 Z3267 63)⟩,⟨⟨(R u90 Z502 90),Z4950,(R u90 Z502 90),(R u90 Z502 90)⟩,⟨(R u94 (R u90 Z1333 90) 94),Z6138,(R u94 (R u90 Z1333 90) 94),(R u94 (R u90 Z1333 90) 94)⟩,⟨(R u49 Z2596 49),Z7168,(R u49 Z2596 49),(R u49 Z2596 49)⟩,Z3553⟩,⟨⟨(R u94 Z716 94),Z5206,(R u94 Z716 94),(R u94 Z716 94)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z6412 u98 98),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2947 113),(R Z7685 u116 116),(R u113 Z2947 113),(R u113 Z2947 113)⟩,Z3774⟩,⟨⟨Z948,(R Z5409 u120 120),Z948,Z948⟩,⟨Z2143,Z6668,Z2143,Z2143⟩,(R u108 Z3109 108),(R Z4160 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4242 u120 120),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u24 Z977 24),(R Z5506 u120 120),(R u24 Z977 24),(R u24 Z977 24)⟩,⟨Z2189,(R Z6727 u68 68),Z2189,Z2189⟩,(R u127 Z3165 127)⟩,⟨⟨(R u15 Z315 15),Z4668,(R u15 Z315 15),(R u15 Z315 15)⟩,⟨(R Z1155 u31 31),(R Z6008 u68 68),(R Z1155 u31 31),(R Z1155 u31 31)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6993 u98 98),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,Z3341⟩,⟨⟨Z567,(R (R Z5051 u112 112) u120 120),Z567,Z567⟩,⟨(R u32 Z1400 32),(R Z6198 u99 99),(R u32 Z1400 32),(R u32 Z1400 32)⟩,⟨(R u113 Z2733 113),(R Z7255 u98 98),(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3620⟩,⟨⟨(R u79 Z752 79),(R Z5295 u120 120),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R (R Z1918 u102 102) u103 103),Z6480,(R (R Z1918 u102 102) u103 103),(R (R Z1918 u102 102) u103 103)⟩,⟨(R u90 Z2995 90),(R Z7772 u99 99),(R u90 Z2995 90),(R u90 Z2995 90)⟩,Z3864⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4304 u120 120),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R Z1018 u88 88) u116 116),(R Z5703 u112 112),(R (R Z1018 u88 88) u116 116),(R (R Z1018 u88 88) u116 116)⟩,⟨Z2300,(R Z6763 u68 68),Z2300,Z2300⟩,Z3220⟩,⟨⟨(R u1 Z426 1),(R Z4724 u120 120),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1235,Z6054,Z1235,Z1235⟩,⟨(R u113 Z2527 113),Z7036,(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3452⟩,⟨⟨(R u15 Z622 15),(R Z5085 u120 120),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1464,Z6246,Z1464,Z1464⟩,⟨(R (R Z2802 u102 102) u120 120),(R Z7333 u98 98),(R (R Z2802 u102 102) u120 120),(R (R Z2802 u102 102) u120 120)⟩,Z3686⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z5319 u103 103),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R (R u38 Z1948 38) u40 40),(R Z6564 u98 98),(R (R u38 Z1948 38) u40 40),(R (R u38 Z1948 38) u40 40)⟩,⟨(R u63 Z3025 63),Z7851,(R u63 Z3025 63),(R u63 Z3025 63)⟩,Z3915⟩⟩,⟨⟨⟨(R Z165 u36 36),Z4364,(R Z165 u36 36),(R Z165 u36 36)⟩,⟨Z1064,(R Z5853 u112 112),Z1064,Z1064⟩,⟨Z2349,(R (R Z6860 u68 68) u116 116),Z2349,Z2349⟩,(R u127 Z3253 127)⟩,⟨⟨Z474,(R Z4933 u112 112),Z474,Z474⟩,⟨(R u94 (R u90 Z1321 90) 94),Z6104,(R u94 (R u90 Z1321 90) 94),(R u94 (R u90 Z1321 90) 94)⟩,⟨(R u49 Z2546 49),(R Z7133 u98 98),(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3498⟩,⟨⟨Z689,(R Z5189 u112 112),Z689,Z689⟩,⟨(R u94 (R u90 Z1544 90) 94),(R Z6312 u98 98),(R u94 (R u90 Z1544 90) 94),(R u94 (R u90 Z1544 90) 94)⟩,⟨(R Z2880 u40 40),(R (R Z7649 u98 98) u116 116),(R Z2880 u40 40),(R Z2880 u40 40)⟩,Z3756⟩,⟨⟨(R u90 Z905 90),(R Z5359 u112 112),(R u90 Z905 90),(R u90 Z905 90)⟩,⟨Z2116,Z6614,Z2116,Z2116⟩,Z3073,Z4100⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z4504 u120 120),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u24 Z1092 24),(R Z5960 u68 68),(R u24 Z1092 24),(R u24 Z1092 24)⟩,⟨(R u38 Z2366 38),(R Z6907 u98 98),(R u38 Z2366 38),(R u38 Z2366 38)⟩,(R u63 (R u32 Z3271 32) 63)⟩,⟨⟨(R u15 Z513 15),Z4959,(R u15 Z513 15),(R u15 Z513 15)⟩,⟨Z1356,Z6154,Z1356,Z1356⟩,⟨(R u49 Z2610 49),Z7176,(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3572⟩,⟨⟨(R u15 Z727 15),Z5215,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u38 Z1730 38),Z6426,(R u38 Z1730 38),(R u38 Z1730 38)⟩,⟨(R u113 Z2956 113),(R (R Z7737 u98 98) u99 99),(R u113 Z2956 113),(R u113 Z2956 113)⟩,Z3799⟩,⟨⟨Z952,(R Z5415 u120 120),Z952,Z952⟩,⟨Z2153,(R Z6692 u116 116),Z2153,Z2153⟩,(R Z3119 u116 116),(R Z4176 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z4191,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z965,(R Z5440 u120 120),Z965,Z965⟩,⟨(R u108 Z2163 108),(R Z6702 u116 116),(R u108 Z2163 108),(R u108 Z2163 108)⟩,(R u63 Z3128 63)⟩,⟨⟨Z247,(R Z4628 u103 103),Z247,Z247⟩,⟨(R u94 Z1111 94),(R Z5978 u68 68),(R u94 Z1111 94),(R u94 Z1111 94)⟩,⟨Z2384,Z6916,Z2384,Z2384⟩,(R (R (R Z3316 u96 96) u112 112) u120 120)⟩,⟨⟨(R u79 Z539 79),(R Z4988 u120 120),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨Z1375,Z6164,Z1375,Z1375⟩,⟨Z2669,(R Z7228 u98 98),Z2669,Z2669⟩,Z3589⟩,⟨⟨(R (R u15 Z741 15) u31 31),(R Z5239 u103 103),(R (R u15 Z741 15) u31 31),(R (R u15 Z741 15) u31 31)⟩,⟨(R Z1786 u36 36),Z6442,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨Z2968,(R Z7746 u98 98),Z2968,Z2968⟩,Z3830⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4255,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u24 Z982 24),(R Z5634 u112 112),(R u24 Z982 24),(R u24 Z982 24)⟩,⟨(R u108 Z2219 108),(R Z6742 u68 68),(R u108 Z2219 108),(R u108 Z2219 108)⟩,Z3194⟩,⟨⟨(R u79 (R u72 Z334 72) 79),Z4692,(R u79 (R u72 Z334 72) 79),(R u79 (R u72 Z334 72) 79)⟩,⟨(R Z1176 u88 88),(R Z6022 u68 68),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R Z2477 u44 44),(R Z7005 u99 99),(R Z2477 u44 44),(R Z2477 u44 44)⟩,Z3359⟩,⟨⟨(R Z588 u44 44),Z5057,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R u32 Z1413 32),Z6212,(R u32 Z1413 32),(R u32 Z1413 32)⟩,⟨(R u113 Z2745 113),Z7268,(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3641⟩,⟨⟨Z758,(R Z5303 u112 112),Z758,Z758⟩,⟨(R u38 Z1930 38),Z6492,(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨(R u90 Z3004 90),(R Z7812 u116 116),(R u90 Z3004 90),(R u90 Z3004 90)⟩,Z3875⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4322,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1023,(R (R Z5824 u103 103) u112 112),Z1023,Z1023⟩,⟨Z2319,(R (R Z6819 u68 68) u98 98),Z2319,Z2319⟩,(R u63 Z3233 63)⟩,⟨⟨(R u65 Z446 65),Z4916,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R Z1260 u26 26),Z6070,(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨(R u113 Z2532 113),Z7052,(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3462⟩,⟨⟨(R u15 Z634 15),(R Z5123 u112 112),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u94 Z1478 94),Z6262,(R u94 Z1478 94),(R u94 Z1478 94)⟩,⟨(R u63 Z2814 63),(R Z7366 u99 99),(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3710⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z5324 u120 120),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R Z2002 u40 40),(R Z6578 u99 99),(R Z2002 u40 40),(R Z2002 u40 40)⟩,(R u127 Z3045 127),Z3970⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4444,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1074,(R Z5865 u112 112),Z1074,Z1074⟩,⟨Z2355,(R Z6879 u68 68),Z2355,Z2355⟩,(R u127 Z3259 127)⟩,⟨⟨Z486,Z4939,Z486,Z486⟩,⟨(R u94 (R u90 Z1326 90) 94),Z6120,(R u94 (R u90 Z1326 90) 94),(R u94 (R u90 Z1326 90) 94)⟩,⟨(R u49 Z2551 49),Z7148,(R u49 Z2551 49),(R u49 Z2551 49)⟩,Z3524⟩,⟨⟨(R Z697 u30 30),Z5196,(R Z697 u30 30),(R Z697 u30 30)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z6338 u116 116),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2927 49),(R Z7664 u116 116),(R u49 Z2927 49),(R u49 Z2927 49)⟩,Z3762⟩,⟨⟨Z925,(R Z5400 u120 120),Z925,Z925⟩,⟨Z2131,Z6624,Z2131,Z2131⟩,(R Z3094 u44 44),Z4120⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4204,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z970,(R Z5491 u120 120),Z970,Z970⟩,⟨Z2169,Z6710,Z2169,Z2169⟩,(R u127 Z3151 127)⟩,⟨⟨(R u72 Z275 72),(R Z4644 u103 103),(R u72 Z275 72),(R u72 Z275 72)⟩,⟨Z1121,(R (R Z5990 u68 68) u98 98),Z1121,Z1121⟩,⟨(R Z2397 u112 112),Z6934,(R Z2397 u112 112),(R Z2397 u112 112)⟩,Z3320⟩,⟨⟨(R u79 Z550 79),(R Z4999 u120 120),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1388,Z6174,Z1388,Z1388⟩,⟨Z2700,Z7236,Z2700,Z2700⟩,Z3613⟩,⟨⟨(R u79 Z745 79),Z5245,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u38 Z1873 38),(R Z6454 u98 98),(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨Z2982,(R Z7758 u98 98),Z2982,Z2982⟩,Z3848⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4292,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z986,(R Z5644 u120 120),Z986,Z986⟩,⟨(R u108 (R u100 Z2276 100) 108),(R Z6748 u68 68),(R u108 (R u100 Z2276 100) 108),(R u108 (R u100 Z2276 100) 108)⟩,(R Z3201 u30 30)⟩,⟨⟨(R u104 (R u72 Z394 72) 104),Z4708,(R u104 (R u72 Z394 72) 104),(R u104 (R u72 Z394 72) 104)⟩,⟨(R u32 (R u24 Z1184 24) 32),Z6030,(R u32 (R u24 Z1184 24) 32),(R u32 (R u24 Z1184 24) 32)⟩,⟨(R u49 Z2510 49),Z7014,(R u49 Z2510 49),(R u49 Z2510 49)⟩,Z3417⟩,⟨⟨(R u108 Z607 108),(R Z5069 u112 112),(R u108 Z607 108),(R u108 Z607 108)⟩,⟨(R u90 Z1424 90),(R Z6224 u116 116),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R u38 Z2761 38),Z7282,(R u38 Z2761 38),(R u38 Z2761 38)⟩,Z3651⟩,⟨⟨(R u32 (R u15 Z764 15) 32),(R Z5308 u112 112),(R u32 (R u15 Z764 15) 32),(R u32 (R u15 Z764 15) 32)⟩,⟨(R u38 Z1934 38),(R Z6540 u98 98),(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨(R u90 Z3010 90),(R Z7816 u116 116),(R u90 Z3010 90),(R u90 Z3010 90)⟩,Z3880⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4350,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1045,(R Z5839 u112 112),Z1045,Z1045⟩,⟨Z2340,(R (R (R Z6839 u68 68) u98 98) u99 99),Z2340,Z2340⟩,(R u63 Z3241 63)⟩,⟨⟨(R u65 Z452 65),Z4920,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u90 Z1268 90),(R Z6090 u116 116),(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨(R u113 Z2537 113),Z7112,(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3467⟩,⟨⟨(R u79 Z657 79),(R Z5174 u112 112),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u94 (R u90 Z1531 90) 94),(R Z6282 u116 116),(R u94 (R u90 Z1531 90) 94),(R u94 (R u90 Z1531 90) 94)⟩,⟨(R u127 Z2847 127),(R Z7575 u116 116),(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3722⟩,⟨⟨(R Z885 u26 26),Z5345,(R Z885 u26 26),(R Z885 u26 26)⟩,⟨Z2095,(R (R Z6590 u99 99) u116 116),Z2095,Z2095⟩,(R u127 Z3056 127),Z4060⟩⟩,⟨⟨⟨(R u1 Z212 1),(R Z4460 u120 120),(R u1 Z212 1),(R u1 Z212 1)⟩,⟨(R u24 Z1079 24),(R Z5871 u112 112),(R u24 Z1079 24),(R u24 Z1079 24)⟩,⟨(R u38 Z2359 38),Z6884,(R u38 Z2359 38),(R u38 Z2359 38)⟩,Z3264⟩,⟨⟨(R u90 Z497 90),Z4947,(R u90 Z497 90),(R u90 Z497 90)⟩,⟨(R u90 Z1330 90),(R Z6132 u98 98),(R u90 Z1330 90),(R u90 Z1330 90)⟩,⟨(R (R Z2593 u98 98) u116 116),(R Z7160 u116 116),(R (R Z2593 u98 98) u116 116),(R (R Z2593 u98 98) u116 116)⟩,Z3545⟩,⟨⟨(R u94 Z713 94),Z5203,(R u94 Z713 94),(R u94 Z713 94)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6346,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2940 113),(R Z7682 u116 116),(R u113 Z2940 113),(R u113 Z2940 113)⟩,Z3767⟩,⟨⟨Z939,(R Z5405 u120 120),Z939,Z939⟩,⟨Z2136,(R Z6662 u116 116),Z2136,Z2136⟩,(R u108 Z3100 108),Z4132⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4232,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z974,(R (R Z5503 u112 112) u120 120),Z974,Z974⟩,⟨(R u108 Z2178 108),(R Z6719 u68 68),(R u108 Z2178 108),(R u108 Z2178 108)⟩,(R u127 Z3162 127)⟩,⟨⟨(R u72 Z287 72),(R Z4657 u112 112),(R u72 Z287 72),(R u72 Z287 72)⟩,⟨(R u24 Z1130 24),(R Z5998 u68 68),(R u24 Z1130 24),(R u24 Z1130 24)⟩,⟨Z2401,(R Z6979 u116 116),Z2401,Z2401⟩,Z3327⟩,⟨⟨(R u79 Z557 79),Z5040,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1393,Z6188,Z1393,Z1393⟩,⟨(R u113 Z2727 113),(R Z7251 u98 98),(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3617⟩,⟨⟨(R u79 Z749 79),(R Z5255 u120 120),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1886,Z6470,Z1886,Z1886⟩,⟨(R Z2990 u26 26),(R (R Z7766 u98 98) u116 116),(R Z2990 u26 26),(R Z2990 u26 26)⟩,Z3860⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4301 u120 120),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z990,(R Z5689 u112 112),Z990,Z990⟩,⟨(R u108 (R u100 Z2288 100) 108),(R Z6760 u68 68),(R u108 (R u100 Z2288 100) 108),(R u108 (R u100 Z2288 100) 108)⟩,Z3217⟩,⟨⟨(R u1 Z414 1),(R (R Z4712 u112 112) u120 120),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u32 (R u24 Z1197 24) 32),Z6038,(R u32 (R u24 Z1197 24) 32),(R u32 (R u24 Z1197 24) 32)⟩,⟨(R u49 Z2524 49),Z7032,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3434⟩,⟨⟨(R u15 Z619 15),Z5073,(R u15 Z619 15),(R u15 Z619 15)⟩,⟨(R u90 Z1435 90),Z6232,(R u90 Z1435 90),(R u90 Z1435 90)⟩,⟨Z2775,(R Z7290 u116 116),Z2775,Z2775⟩,Z3682⟩,⟨⟨(R u79 (R u72 Z786 72) 79),Z5312,(R u79 (R u72 Z786 72) 79),(R u79 (R u72 Z786 72) 79)⟩,⟨(R u38 Z1944 38),(R (R Z6558 u98 98) u116 116),(R u38 Z1944 38),(R u38 Z1944 38)⟩,⟨(R u63 Z3019 63),(R Z7841 u116 116),(R u63 Z3019 63),(R u63 Z3019 63)⟩,Z3885⟩⟩,⟨⟨⟨Z149,(R Z4358 u120 120),Z149,Z149⟩,⟨Z1052,(R Z5849 u112 112),Z1052,Z1052⟩,⟨Z2345,(R (R (R Z6845 u68 68) u98 98) u116 116),Z2345,Z2345⟩,(R u127 Z3250 127)⟩,⟨⟨Z463,Z4925,Z463,Z463⟩,⟨(R u90 Z1318 90),Z6098,(R u90 Z1318 90),(R u90 Z1318 90)⟩,⟨(R u49 Z2543 49),Z7117,(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3493⟩,⟨⟨Z671,Z5186,Z671,Z671⟩,⟨(R u94 Z1535 94),Z6298,(R u94 Z1535 94),(R u94 Z1535 94)⟩,⟨(R u24 Z2872 24),(R Z7644 u98 98),(R u24 Z2872 24),(R u24 Z2872 24)⟩,Z3738⟩,⟨⟨(R Z889 u26 26),(R Z5349 u120 120),(R Z889 u26 26),(R Z889 u26 26)⟩,⟨Z2108,(R Z6598 u99 99),Z2108,Z2108⟩,(R u127 Z3063 127),Z4076⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4492,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1086,(R Z5954 u68 68),Z1086,Z1086⟩,⟨(R u38 Z2363 38),Z6899,(R u38 Z2363 38),(R u38 Z2363 38)⟩,(R u63 (R u32 Z3268 32) 63)⟩,⟨⟨(R u90 Z504 90),Z4951,(R u90 Z504 90),(R u90 Z504 90)⟩,⟨(R u90 Z1334 90),Z6140,(R u90 Z1334 90),(R u90 Z1334 90)⟩,⟨(R u49 Z2597 49),Z7169,(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3555⟩,⟨⟨(R u94 Z717 94),Z5207,(R u94 Z717 94),(R u94 Z717 94)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6414 u99 99),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2952 113),(R Z7686 u116 116),(R u113 Z2952 113),(R u113 Z2952 113)⟩,Z3793⟩,⟨⟨Z949,(R (R Z5412 u112 112) u120 120),Z949,Z949⟩,⟨Z2144,Z6670,Z2144,Z2144⟩,Z3110,Z4164⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4244 u120 120),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z978,(R Z5507 u120 120),Z978,Z978⟩,⟨(R Z2211 u44 44),(R Z6729 u68 68),(R Z2211 u44 44),(R Z2211 u44 44)⟩,(R u127 Z3166 127)⟩,⟨⟨(R u15 Z318 15),Z4672,(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1167,(R Z6014 u68 68),Z1167,Z1167⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6997 u98 98),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,Z3351⟩,⟨⟨Z573,(R Z5052 u112 112),Z573,Z573⟩,⟨(R u32 Z1401 32),(R Z6200 u99 99),(R u32 Z1401 32),(R u32 Z1401 32)⟩,⟨(R u113 Z2738 113),(R Z7256 u98 98),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3632⟩,⟨⟨(R u79 Z753 79),Z5296,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R (R Z1919 u102 102) u103 103),(R Z6482 u116 116),(R (R Z1919 u102 102) u103 103),(R (R Z1919 u102 102) u103 103)⟩,⟨Z2997,(R Z7785 u99 99),Z2997,Z2997⟩,Z3866⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u98 98),Z4306,(R (R Z87 u68 68) u98 98),(R (R Z87 u68 68) u98 98)⟩,⟨(R (R (R Z1019 u68 68) u88 88) u116 116),(R Z5705 u120 120),(R (R (R Z1019 u68 68) u88 88) u116 116),(R (R (R Z1019 u68 68) u88 88) u116 116)⟩,⟨Z2313,(R Z6767 u68 68),Z2313,Z2313⟩,(R u94 Z3221 94)⟩,⟨⟨(R u65 Z434 65),(R Z4728 u120 120),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1247,Z6056,Z1247,Z1247⟩,⟨(R u113 Z2528 113),(R Z7043 u98 98),(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3454⟩,⟨⟨(R u15 Z630 15),Z5086,(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1465,(R Z6254 u98 98),Z1465,Z1465⟩,⟨(R (R Z2803 u102 102) u120 120),Z7339,(R (R Z2803 u102 102) u120 120),(R (R Z2803 u102 102) u120 120)⟩,Z3688⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z5320,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R (R u38 Z1950 38) u40 40),(R Z6566 u98 98),(R (R u38 Z1950 38) u40 40),(R (R u38 Z1950 38) u40 40)⟩,⟨(R u63 Z3030 63),(R Z7852 u116 116),(R u63 Z3030 63),(R u63 Z3030 63)⟩,Z3922⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u36 36),Z4366,(R (R Z166 u8 8) u36 36),(R (R Z166 u8 8) u36 36)⟩,⟨Z1065,(R (R Z5857 u112 112) u120 120),Z1065,Z1065⟩,⟨(R u38 Z2350 38),(R Z6861 u68 68),(R u38 Z2350 38),(R u38 Z2350 38)⟩,(R u127 Z3254 127)⟩,⟨⟨(R Z480 u26 26),(R Z4934 u120 120),(R Z480 u26 26),(R Z480 u26 26)⟩,⟨(R u90 Z1322 90),Z6106,(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨(R u49 Z2547 49),(R (R Z7134 u98 98) u116 116),(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3500⟩,⟨⟨Z693,(R Z5190 u120 120),Z693,Z693⟩,⟨(R u94 (R u90 Z1545 90) 94),(R Z6314 u99 99),(R u94 (R u90 Z1545 90) 94),(R u94 (R u90 Z1545 90) 94)⟩,⟨Z2912,(R Z7650 u98 98),Z2912,Z2912⟩,Z3758⟩,⟨⟨(R u90 Z910 90),(R Z5360 u120 120),(R u90 Z910 90),(R u90 Z910 90)⟩,⟨Z2119,Z6616,Z2119,Z2119⟩,Z3075,Z4104⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4508,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1095,(R Z5962 u68 68),Z1095,Z1095⟩,⟨Z2367,Z6909,Z2367,Z2367⟩,(R u63 Z3272 63)⟩,⟨⟨(R u15 Z518 15),(R Z4962 u112 112),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R Z1364 u31 31),Z6156,(R Z1364 u31 31),(R Z1364 u31 31)⟩,⟨(R u113 Z2633 113),(R Z7185 u116 116),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3575⟩,⟨⟨(R u15 Z728 15),(R Z5219 u120 120),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R Z1736 u36 36),Z6434,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u113 Z2958 113),(R (R (R Z7738 u98 98) u99 99) u116 116),(R u113 Z2958 113),(R u113 Z2958 113)⟩,Z3800⟩,⟨⟨Z953,(R Z5416 u120 120),Z953,Z953⟩,⟨Z2154,Z6694,Z2154,Z2154⟩,Z3124,(R Z4180 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4192,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z966,Z5447,Z966,Z966⟩,⟨(R u108 Z2165 108),(R Z6704 u116 116),(R u108 Z2165 108),(R u108 Z2165 108)⟩,(R u63 Z3136 63)⟩,⟨⟨(R u38 Z265 38),(R Z4632 u103 103),(R u38 Z265 38),(R u38 Z265 38)⟩,⟨Z1112,(R Z5980 u68 68),Z1112,Z1112⟩,⟨Z2393,Z6920,Z2393,Z2393⟩,Z3317⟩,⟨⟨(R u79 Z543 79),Z4989,(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z1376,Z6166,Z1376,Z1376⟩,⟨(R Z2670 u36 36),(R Z7229 u99 99),(R Z2670 u36 36),(R Z2670 u36 36)⟩,Z3593⟩,⟨⟨(R u79 Z742 79),Z5240,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R Z1788 u36 36),Z6444,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2971,(R Z7747 u98 98),Z2971,Z2971⟩,Z3842⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4264,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u24 Z983 24),(R Z5635 u120 120),(R u24 Z983 24),(R u24 Z983 24)⟩,⟨(R Z2241 u99 99),(R Z6744 u68 68),(R Z2241 u99 99),(R Z2241 u99 99)⟩,Z3198⟩,⟨⟨(R u79 Z340 79),(R Z4696 u112 112),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R Z1177 u88 88),(R Z6024 u68 68),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R Z2478 u40 40),(R Z7007 u99 99),(R Z2478 u40 40),(R Z2478 u40 40)⟩,Z3372⟩,⟨⟨(R Z590 u44 44),Z5058,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R Z1418 u26 26),Z6218,(R Z1418 u26 26),(R Z1418 u26 26)⟩,⟨Z2753,(R Z7269 u116 116),Z2753,Z2753⟩,Z3642⟩,⟨⟨(R u15 Z759 15),(R Z5304 u120 120),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u38 Z1931 38),(R (R Z6534 u98 98) u99 99),(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R u90 Z3006 90),Z7813,(R u90 Z3006 90),(R u90 Z3006 90)⟩,Z3876⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4342,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1025,(R (R Z5828 u103 103) u112 112),Z1025,Z1025⟩,⟨Z2326,(R Z6825 u68 68),Z2326,Z2326⟩,(R u63 Z3234 63)⟩,⟨⟨(R u65 Z447 65),(R Z4917 u112 112),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u90 Z1262 90),Z6072,(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨(R u113 Z2534 113),(R Z7108 u98 98),(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3463⟩,⟨⟨(R u79 Z645 79),(R Z5124 u120 120),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u94 Z1481 94),Z6270,(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨(R u63 Z2820 63),(R Z7451 u98 98),(R u63 Z2820 63),(R u63 Z2820 63)⟩,Z3716⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z5325,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z2083,(R Z6580 u99 99),Z2083,Z2083⟩,(R u127 Z3049 127),Z4052⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4448,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1075,(R Z5866 u120 120),Z1075,Z1075⟩,⟨(R u38 Z2356 38),(R Z6880 u68 68),(R u38 Z2356 38),(R u38 Z2356 38)⟩,(R u127 Z3260 127)⟩,⟨⟨(R u90 Z488 90),Z4940,(R u90 Z488 90),(R u90 Z488 90)⟩,⟨(R u94 (R u90 Z1327 90) 94),Z6122,(R u94 (R u90 Z1327 90) 94),(R u94 (R u90 Z1327 90) 94)⟩,⟨(R u113 Z2572 113),(R Z7149 u116 116),(R u113 Z2572 113),(R u113 Z2572 113)⟩,Z3525⟩,⟨⟨(R u94 Z705 94),(R Z5200 u103 103),(R u94 Z705 94),(R u94 Z705 94)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z6340 u116 116),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2929 49),Z7665,(R u49 Z2929 49),(R u49 Z2929 49)⟩,Z3763⟩,⟨⟨Z926,Z5401,Z926,Z926⟩,⟨Z2133,Z6626,Z2133,Z2133⟩,(R Z3095 u44 44),Z4124⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4208,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u24 Z971 24),Z5492,(R u24 Z971 24),(R u24 Z971 24)⟩,⟨Z2172,Z6712,Z2172,Z2172⟩,(R u127 Z3152 127)⟩,⟨⟨(R u72 Z276 72),(R Z4648 u103 103),(R u72 Z276 72),(R u72 Z276 72)⟩,⟨(R u94 Z1122 94),(R (R Z5992 u68 68) u98 98),(R u94 Z1122 94),(R u94 Z1122 94)⟩,⟨(R (R Z2398 u102 102) u112 112),Z6944,(R (R Z2398 u102 102) u112 112),(R (R Z2398 u102 102) u112 112)⟩,Z3324⟩,⟨⟨(R u79 Z551 79),Z5000,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1389,Z6182,Z1389,Z1389⟩,⟨(R u49 Z2706 49),Z7237,(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3614⟩,⟨⟨(R u79 Z746 79),Z5246,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u38 Z1874 38),(R Z6456 u98 98),(R u38 Z1874 38),(R u38 Z1874 38)⟩,⟨Z2986,(R (R Z7763 u98 98) u116 116),Z2986,Z2986⟩,Z3849⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4296,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u24 Z987 24),(R (R Z5647 u112 112) u120 120),(R u24 Z987 24),(R u24 Z987 24)⟩,⟨(R u108 (R u100 Z2277 100) 108),(R Z6752 u68 68),(R u108 (R u100 Z2277 100) 108),(R u108 (R u100 Z2277 100) 108)⟩,(R Z3203 u30 30)⟩,⟨⟨(R (R u72 (R Z400 u68 68) 72) u88 88),(R (R Z4709 u112 112) u120 120),(R (R u72 (R Z400 u68 68) 72) u88 88),(R (R u72 (R Z400 u68 68) 72) u88 88)⟩,⟨(R u32 (R u24 Z1187 24) 32),Z6032,(R u32 (R u24 Z1187 24) 32),(R u32 (R u24 Z1187 24) 32)⟩,⟨(R u49 Z2511 49),Z7015,(R u49 Z2511 49),(R u49 Z2511 49)⟩,Z3418⟩,⟨⟨(R u108 Z610 108),(R Z5070 u120 120),(R u108 Z610 108),(R u108 Z610 108)⟩,⟨Z1428,Z6226,Z1428,Z1428⟩,⟨(R u38 Z2767 38),(R Z7287 u116 116),(R u38 Z2767 38),(R u38 Z2767 38)⟩,Z3672⟩,⟨⟨(R u15 Z765 15),(R Z5309 u112 112),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u38 Z1941 38),(R Z6548 u98 98),(R u38 Z1941 38),(R u38 Z1941 38)⟩,⟨(R u90 Z3011 90),Z7817,(R u90 Z3011 90),(R u90 Z3011 90)⟩,Z3881⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4352,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1046,Z5842,Z1046,Z1046⟩,⟨Z2342,(R (R Z6840 u68 68) u98 98),Z2342,Z2342⟩,(R u63 (R Z3247 u31 31) 63)⟩,⟨⟨Z455,Z4921,Z455,Z455⟩,⟨Z1287,(R Z6092 u116 116),Z1287,Z1287⟩,⟨(R u113 Z2540 113),Z7114,(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3488⟩,⟨⟨(R u79 Z659 79),(R Z5175 u120 120),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u94 (R u90 Z1532 90) 94),Z6286,(R u94 (R u90 Z1532 90) 94),(R u94 (R u90 Z1532 90) 94)⟩,⟨(R u127 Z2850 127),(R (R Z7588 u98 98) u99 99),(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3733⟩,⟨⟨(R Z886 u26 26),Z5346,(R Z886 u26 26),(R Z886 u26 26)⟩,⟨Z2096,(R (R Z6592 u99 99) u116 116),Z2096,Z2096⟩,(R u127 Z3057 127),Z4062⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4464,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u24 Z1080 24),(R Z5872 u120 120),(R u24 Z1080 24),(R u24 Z1080 24)⟩,⟨Z2360,Z6889,Z2360,Z2360⟩,(R u63 Z3265 63)⟩,⟨⟨(R u90 Z499 90),(R Z4948 u112 112),(R u90 Z499 90),(R u90 Z499 90)⟩,⟨(R u94 (R u90 Z1331 90) 94),(R Z6134 u99 99),(R u94 (R u90 Z1331 90) 94),(R u94 (R u90 Z1331 90) 94)⟩,⟨Z2594,Z7162,Z2594,Z2594⟩,Z3547⟩,⟨⟨(R u94 Z714 94),(R Z5204 u112 112),(R u94 Z714 94),(R u94 Z714 94)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6402,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2943 113),Z7683,(R u113 Z2943 113),(R u113 Z2943 113)⟩,Z3771⟩,⟨⟨Z940,Z5406,Z940,Z940⟩,⟨Z2141,(R Z6664 u116 116),Z2141,Z2141⟩,Z3101,Z4140⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4236,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u24 Z975 24),(R Z5504 u112 112),(R u24 Z975 24),(R u24 Z975 24)⟩,⟨Z2181,(R (R Z6721 u68 68) u98 98),Z2181,Z2181⟩,(R u127 Z3163 127)⟩,⟨⟨(R Z298 u102 102),(R Z4660 u112 112),(R Z298 u102 102),(R Z298 u102 102)⟩,⟨Z1141,(R Z6000 u68 68),Z1141,Z1141⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6980,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,Z3328⟩,⟨⟨Z562,(R Z5047 u112 112),Z562,Z562⟩,⟨Z1394,(R Z6194 u98 98),Z1394,Z1394⟩,⟨(R u113 Z2731 113),(R Z7253 u98 98),(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3618⟩,⟨⟨(R u79 Z750 79),Z5256,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1887,Z6472,Z1887,Z1887⟩,⟨(R Z2991 u26 26),(R (R Z7767 u98 98) u116 116),(R Z2991 u26 26),(R Z2991 u26 26)⟩,Z3861⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4302 u120 120),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z998,(R Z5690 u120 120),Z998,Z998⟩,⟨(R (R u108 Z2291 108) u112 112),(R (R Z6761 u68 68) u116 116),(R (R u108 Z2291 108) u112 112),(R (R u108 Z2291 108) u112 112)⟩,(R u94 Z3218 94)⟩,⟨⟨(R u1 Z415 1),(R Z4716 u112 112),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u32 (R u24 Z1200 24) 32),Z6042,(R u32 (R u24 Z1200 24) 32),(R u32 (R u24 Z1200 24) 32)⟩,⟨(R u113 Z2525 113),Z7033,(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3437⟩,⟨⟨(R u15 Z620 15),Z5075,(R u15 Z620 15),(R u15 Z620 15)⟩,⟨(R Z1445 u96 96),Z6234,(R Z1445 u96 96),(R Z1445 u96 96)⟩,⟨(R (R Z2800 u102 102) u120 120),(R Z7291 u116 116),(R (R Z2800 u102 102) u120 120),(R (R Z2800 u102 102) u120 120)⟩,Z3683⟩,⟨⟨(R u79 (R u72 Z789 72) 79),Z5314,(R u79 (R u72 Z789 72) 79),(R u79 (R u72 Z789 72) 79)⟩,⟨(R (R u38 Z1945 38) u40 40),(R (R Z6560 u98 98) u116 116),(R (R u38 Z1945 38) u40 40),(R (R u38 Z1945 38) u40 40)⟩,⟨(R u63 Z3023 63),(R Z7849 u116 116),(R u63 Z3023 63),(R u63 Z3023 63)⟩,Z3898⟩⟩,⟨⟨⟨(R Z162 u8 8),(R Z4360 u120 120),(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z1053,(R Z5850 u120 120),Z1053,Z1053⟩,⟨Z2347,(R (R Z6846 u68 68) u98 98),Z2347,Z2347⟩,(R u127 Z3251 127)⟩,⟨⟨Z470,(R Z4929 u103 103),Z470,Z470⟩,⟨(R u94 (R u90 Z1319 90) 94),Z6100,(R u94 (R u90 Z1319 90) 94),(R u94 (R u90 Z1319 90) 94)⟩,⟨(R u49 Z2544 49),(R Z7129 u98 98),(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3495⟩,⟨⟨Z678,(R (R Z5187 u112 112) u120 120),Z678,Z678⟩,⟨(R u94 Z1536 94),Z6302,(R u94 Z1536 94),(R u94 Z1536 94)⟩,⟨(R u24 Z2874 24),(R Z7646 u98 98),(R u24 Z2874 24),(R u24 Z2874 24)⟩,Z3739⟩,⟨⟨(R u90 Z901 90),Z5350,(R u90 Z901 90),(R u90 Z901 90)⟩,⟨Z2110,(R Z6600 u99 99),Z2110,Z2110⟩,Z3068,(R Z4092 u103 103)⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4496,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u24 Z1088 24),(R Z5956 u68 68),(R u24 Z1088 24),(R u24 Z1088 24)⟩,⟨Z2364,Z6901,Z2364,Z2364⟩,(R u63 Z3269 63)⟩,⟨⟨Z507,Z4953,Z507,Z507⟩,⟨(R u90 Z1338 90),Z6146,(R u90 Z1338 90),(R u90 Z1338 90)⟩,⟨(R u49 Z2598 49),(R Z7170 u116 116),(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3560⟩,⟨⟨Z719,Z5209,Z719,Z719⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6416 u99 99),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2953 113),(R (R Z7733 u98 98) u99 99),(R u113 Z2953 113),(R u113 Z2953 113)⟩,Z3794⟩,⟨⟨Z950,(R Z5413 u112 112),Z950,Z950⟩,⟨Z2145,Z6672,Z2145,Z2145⟩,(R u108 Z3113 108),Z4168⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z4248,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z979,Z5591,Z979,Z979⟩,⟨(R Z2212 u44 44),(R Z6731 u68 68),(R Z2212 u44 44),(R Z2212 u44 44)⟩,Z3175⟩,⟨⟨(R u15 Z320 15),Z4676,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1168,(R Z6016 u68 68),Z1168,Z1168⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R Z6998 u98 98) u116 116),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,Z3352⟩,⟨⟨Z576,(R Z5053 u112 112),Z576,Z576⟩,⟨Z1404,Z6202,Z1404,Z1404⟩,⟨(R u113 Z2739 113),(R Z7257 u99 99),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3633⟩,⟨⟨(R u79 Z754 79),Z5297,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R (R Z1920 u102 102) u103 103),(R Z6484 u116 116),(R (R Z1920 u102 102) u103 103),(R (R Z1920 u102 102) u103 103)⟩,⟨(R u90 Z2998 90),(R Z7792 u99 99),(R u90 Z2998 90),(R u90 Z2998 90)⟩,Z3868⟩⟩,⟨⟨⟨Z88,Z4308,Z88,Z88⟩,⟨(R (R Z1020 u68 68) u116 116),(R Z5817 u103 103),(R (R Z1020 u68 68) u116 116),(R (R Z1020 u68 68) u116 116)⟩,⟨Z2316,(R (R Z6776 u68 68) u116 116),Z2316,Z2316⟩,(R u94 Z3222 94)⟩,⟨⟨(R u65 Z437 65),Z4732,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1248,(R Z6062 u98 98),Z1248,Z1248⟩,⟨(R u113 Z2529 113),Z7047,(R u113 Z2529 113),(R u113 Z2529 113)⟩,Z3456⟩,⟨⟨(R u15 Z631 15),Z5095,(R u15 Z631 15),(R u15 Z631 15)⟩,⟨(R (R Z1468 u30 30) u31 31),(R Z6256 u98 98),(R (R Z1468 u30 30) u31 31),(R (R Z1468 u30 30) u31 31)⟩,⟨(R Z2804 u102 102),(R Z7340 u116 116),(R Z2804 u102 102),(R Z2804 u102 102)⟩,Z3697⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z5321,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1990,(R Z6568 u98 98),Z1990,Z1990⟩,(R u63 Z3035 63),Z3950⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),Z4368,(R (R Z167 u8 8) u36 36),(R (R Z167 u8 8) u36 36)⟩,⟨Z1070,(R Z5859 u112 112),Z1070,Z1070⟩,⟨Z2351,(R Z6870 u68 68),Z2351,Z2351⟩,(R u127 Z3256 127)⟩,⟨⟨Z481,Z4935,Z481,Z481⟩,⟨(R u90 Z1323 90),Z6110,(R u90 Z1323 90),(R u90 Z1323 90)⟩,⟨(R u49 Z2548 49),(R Z7135 u98 98),(R u49 Z2548 49),(R u49 Z2548 49)⟩,Z3505⟩,⟨⟨(R Z694 u30 30),Z5192,(R Z694 u30 30),(R Z694 u30 30)⟩,⟨(R u94 Z1546 94),Z6320,(R u94 Z1546 94),(R u94 Z1546 94)⟩,⟨(R u49 Z2920 49),(R Z7651 u98 98),(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3759⟩,⟨⟨Z913,(R (R Z5393 u103 103) u112 112),Z913,Z913⟩,⟨Z2125,(R Z6618 u116 116),Z2125,Z2125⟩,Z3082,(R Z4108 u112 112)⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4512,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1108,(R Z5964 u68 68),Z1108,Z1108⟩,⟨(R u38 Z2368 38),Z6913,(R u38 Z2368 38),(R u38 Z2368 38)⟩,(R u63 (R u32 Z3273 32) 63)⟩,⟨⟨(R u15 Z519 15),(R Z4963 u120 120),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R Z1366 u31 31),(R Z6158 u116 116),(R Z1366 u31 31),(R Z1366 u31 31)⟩,⟨(R u113 Z2635 113),Z7186,(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3578⟩,⟨⟨(R u15 Z731 15),Z5220,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1782,Z6436,Z1782,Z1782⟩,⟨Z2961,(R (R Z7739 u98 98) u99 99),Z2961,Z2961⟩,Z3813⟩,⟨⟨Z960,Z5417,Z960,Z960⟩,⟨Z2155,Z6696,Z2155,Z2155⟩,(R u63 Z3125 63),Z4184⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24782 ok24782)
