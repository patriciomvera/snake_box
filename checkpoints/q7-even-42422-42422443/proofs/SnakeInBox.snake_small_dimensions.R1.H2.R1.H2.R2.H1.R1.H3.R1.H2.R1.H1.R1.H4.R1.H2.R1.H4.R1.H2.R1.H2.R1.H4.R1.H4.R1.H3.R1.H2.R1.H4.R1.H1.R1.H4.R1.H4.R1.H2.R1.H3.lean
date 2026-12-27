import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1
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
private def s37419 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3195139) (lf 7453151215494289850380) (lf 57349)) (node (lf 121506840682637) (lf 878307492130979886) (lf 121506840682637) (lf 121506840682637)) (node (lf 8389107757) (lf 8264961085922410414108) (lf 8389107757) (lf 8389107757)) (node (lf 106994141370981130044981282) (lf 891817738975625228) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 1188963496369373188) (lf 3408183) (lf 6936777493816350752788) (lf 1188963496369373188)) (node (lf 6778363941) (lf 136352865214584) (lf 6778363941) (lf 6778363941)) (node (lf 127008023109831) (lf 138551887888428) (lf 127008023109831) (lf 127008023109831)) (node (lf 2056427) (lf 122608834625572) (lf 2056427) (lf 2056427))) (node (node (lf 13892706443) (lf 3309923) (lf 1098986069003108388) (lf 13892706443)) (node (lf 12953444497) (lf 864770297587662864) (lf 12953444497) (lf 12953444497)) (node (lf 12470512453668770955282) (lf 927851487286640704) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 16712114419) (lf 1044957721042681906) (lf 16712114419) (lf 16712114419))) (node (node (lf 7896026202252887867526) (lf 107212584615960) (lf 9002893914660080746552) (lf 7896026202252887867526)) (node (lf 9076653868811560468630) (lf 864774695634173976) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 67626072694811) (lf 8855446081551400173658) (lf 67626072694811) (lf 67626072694811)) (node (lf 68727732084829) (lf 1044957722653294666) (lf 68727732084829) (lf 68727732084829)))) (node (node (node (lf 1597575) (lf 3244301) (lf 9002758782482003574796) (lf 1597575)) (node (lf 188431) (lf 981884785264377910) (lf 188431) (lf 188431)) (node (lf 516143) (lf 9298023790048298139676) (lf 516143) (lf 516143)) (node (lf 1876069) (lf 1099000914021089292) (lf 1876069) (lf 1876069))) (node (node (lf 5033271307) (lf 3522881) (lf 8117414150532183326740) (lf 5033271307)) (node (lf 8486322024707295297670) (lf 1135024764781297750) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1044945627757707400) (lf 927851486078681134) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 1957999) (lf 860288695038050342) (lf 1957999) (lf 1957999))) (node (node (lf 9731940489) (lf 3408249) (lf 7231970444888118886438) (lf 9731940489)) (node (lf 1089973376620322978) (lf 9297978747454954586128) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 16443400341) (lf 8855419045659984740416) (lf 16443400341) (lf 16443400341)) (node (lf 16577880279) (lf 1044957721445335096) (lf 16577880279) (lf 16577880279))) (node (node (lf 10268893321) (lf 1134990677302861848) (lf 9003056050843736145988) (lf 10268893321)) (node (lf 16711622839) (lf 8264979098121896673304) (lf 16711622839) (lf 16711622839)) (node (lf 1567320846489067610) (lf 860264503768612872) (lf 1567320846489067610) (lf 1567320846489067610)) (node (lf 16980549853) (lf 630578717038575624) (lf 16980549853) (lf 16980549853)))) (node (node (node (lf 4630683653) (lf 3375389) (lf 9002839847275296391180) (lf 4630683653)) (node (lf 1826959) (lf 1135009371618508858) (lf 1826959) (lf 1826959)) (node (lf 17248559289) (lf 9150566931048665137180) (lf 17248559289) (lf 17248559289)) (node (lf 7047274535) (lf 882786897200971796) (lf 7047274535) (lf 7047274535))) (node (node (lf 24740152582155) (lf 3244363) (lf 1098969576328445988) (lf 24740152582155)) (node (lf 90068884478223274941366282) (lf 1117024659922944112) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1810635) (lf 927851486615552054) (lf 1810635) (lf 1810635)) (node (lf 7584211049) (lf 828755794152849450) (lf 7584211049) (lf 7584211049))) (node (node (lf 12013756563) (lf 3441023) (lf 8117414162626811232298) (lf 12013756563)) (node (lf 7852236857) (lf 1008916277358231568) (lf 7852236857) (lf 7852236857)) (node (lf 14430134471) (lf 1008923977697722454) (lf 14430134471) (lf 14430134471)) (node (lf 16712130805) (lf 1044957721713770556) (lf 16712130805) (lf 16712130805))) (node (node (lf 6107127819) (lf 927848736091652124) (lf 6107127819) (lf 6107127819)) (node (lf 103916399648923) (lf 7896134288639582126104) (lf 103916399648923) (lf 103916399648923)) (node (lf 16980386013) (lf 882780300131205128) (lf 16980386013) (lf 16980386013)) (node (lf 2056431) (lf 801715503818375176) (lf 2056431) (lf 2056431)))) (node (node (node (lf 4765048839) (lf 3162407) (lf 909808493555646484) (lf 4765048839)) (node (lf 15100813469) (lf 113263120769102) (lf 15100813469) (lf 15100813469)) (node (lf 1646789) (lf 1008908577555300396) (lf 1646789) (lf 1646789)) (node (lf 1621357445551800420) (lf 122606686879780) (lf 1621357445551800420) (lf 1621357445551800420))) (node (node (lf 702640716170477700) (lf 3539287) (lf 882806686598234148) (lf 702640716170477700)) (node (lf 1433647) (lf 9297843639466133225488) (lf 1433647) (lf 1433647)) (node (lf 1071978770998050958) (lf 8043645209526441345082) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 16443662515) (lf 1044940128319766570) (lf 16443662515) (lf 16443662515))) (node (node (lf 702645114753925252) (lf 837759150552727568) (lf 9002857882564526833714) (lf 702645114753925252)) (node (lf 65424633258023) (lf 8855446040869469945872) (lf 65424633258023) (lf 65424633258023)) (node (lf 2040033) (lf 8855401038958056620110) (lf 2040033) (lf 2040033)) (node (lf 8389615707) (lf 1098986069003329604) (lf 8389615707) (lf 8389615707))) (node (node (lf 33537050976269) (lf 105564055535660) (lf 33537050976269) (lf 33537050976269)) (node (lf 35738222026797) (lf 9150666008041444212760) (lf 35738222026797) (lf 35738222026797)) (node (lf 1827031) (lf 105012755988492) (lf 1827031) (lf 1827031)) (node (lf 8658034753) (lf 9002812823478508863496) (lf 8658034753) (lf 8658034753))))) (node (node (node (node (lf 90119) (lf 3285391) (lf 9002677717688710758412) (lf 90119)) (node (lf 121508719730829) (lf 963865988708352046) (lf 121508719730829) (lf 121508719730829)) (node (lf 139101174472891) (lf 900822190524940316) (lf 139101174472891) (lf 139101174472891)) (node (lf 1876163) (lf 909804096918732812) (lf 1876163) (lf 1876163))) (node (node (lf 13490004103) (lf 3359035) (lf 6936804515414115024916) (lf 13490004103)) (node (lf 56628540203047) (lf 138551888470140) (lf 56628540203047) (lf 56628540203047)) (node (lf 7896134315035445444742) (lf 1117005965339246636) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 16040943787) (lf 115455096930340) (lf 16040943787) (lf 16040943787))) (node (node (lf 7600842263877932630150) (lf 3309929) (lf 1098993765584617508) (lf 7600842263877932630150)) (node (lf 1974417) (lf 1008885487811002384) (lf 1974417) (lf 1974417)) (node (lf 16309248211) (lf 1080973874617516096) (lf 16309248211) (lf 16309248211)) (node (lf 16712114405) (lf 860290895269298232) (lf 16712114405) (lf 16712114405))) (node (node (lf 18143619751945) (lf 837759151089598488) (lf 9003002001051137835064) (lf 18143619751945)) (node (lf 8120639543) (lf 1008889885857513496) (lf 8120639543) (lf 8120639543)) (node (lf 138003407855819) (lf 9298239996915272777818) (lf 138003407855819) (lf 138003407855819)) (node (lf 114852675792889672658288700) (lf 1004423677276291154) (lf 114852675792889672658288700) (lf 114852675792889672658288700)))) (node (node (node (lf 1335443) (lf 3457297) (lf 8117333081340843999244) (lf 1335443)) (node (lf 1319063) (lf 1135007172595253302) (lf 1319063) (lf 1319063)) (node (lf 1564847) (lf 1008916278163537948) (lf 1564847) (lf 1564847)) (node (lf 7852564549) (lf 1004393986301149204) (lf 7852564549) (lf 7852564549))) (node (node (lf 5033517067) (lf 3227973) (lf 8117450179329202356244) (lf 5033517067)) (node (lf 12416508041) (lf 1080983768276009050) (lf 12416508041) (lf 12416508041)) (node (lf 12175256455500754599946) (lf 1135017068938100782) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 7449731119) (lf 891803992060379174) (lf 7449731119) (lf 7449731119))) (node (node (lf 1204243) (lf 3539321) (lf 6936777505910978658346) (lf 1204243)) (node (lf 4094107699) (lf 8855274904083629555728) (lf 4094107699) (lf 4094107699)) (node (lf 2007237) (lf 9150593972437638709312) (lf 2007237) (lf 2007237)) (node (lf 16577650871) (lf 1099000916973879352) (lf 16577650871) (lf 16577650871))) (node (node (lf 10805780629) (lf 89620667007004) (lf 10805780629) (lf 10805780629)) (node (lf 136902151184537) (lf 8043645190834743672856) (lf 136902151184537) (lf 136902151184537)) (node (lf 1567320846489067548) (lf 105012487553032) (lf 1567320846489067548) (lf 1567320846489067548)) (node (lf 1056891) (lf 7231754255613330292744) (lf 1056891) (lf 1056891)))) (node (node (node (lf 13221568645) (lf 3490077) (lf 8117414146134136815628) (lf 13221568645)) (node (lf 2214830097) (lf 927848738507571264) (lf 2214830097) (lf 2214830097)) (node (lf 614467) (lf 9150666010240467468316) (lf 614467) (lf 614467)) (node (lf 16577798375) (lf 1004413777510744084) (lf 16577798375) (lf 16577798375))) (node (node (lf 9887580933094851559428) (lf 3244369) (lf 882798990016725028) (lf 9887580933094851559428)) (node (lf 1053944579064422562) (lf 1135043458626453624) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 1613965) (lf 1080973873946427446) (lf 1613965) (lf 1613965)) (node (lf 1974511) (lf 1004406082405629994) (lf 1974511) (lf 1974511))) (node (node (lf 1220629) (lf 10939293740) (lf 7453376411968333201450) (lf 1220629)) (node (lf 4093943829) (lf 7896134284241535614992) (lf 4093943829) (lf 4093943829)) (node (lf 16577650839) (lf 1008926176720978010) (lf 16577650839) (lf 16577650839)) (node (lf 141303956283625) (lf 891820484734795844) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 10537361547) (lf 1008913529384468508) (lf 10537361547) (lf 10537361547)) (node (lf 138001394393243) (lf 9298086838244058185752) (lf 138001394393243) (lf 138001394393243)) (node (lf 139103322218653) (lf 990896930509520904) (lf 139103322218653) (lf 139103322218653)) (node (lf 2023647) (lf 1044909887320260616) (lf 2023647) (lf 2023647)))) (node (node (node (lf 11208351879) (lf 3162411) (lf 1098959680723779604) (lf 11208351879)) (node (lf 12953329809) (lf 119860190535770) (lf 12953329809) (lf 12953329809)) (node (lf 1630279) (lf 927847081589604396) (lf 1630279) (lf 1630279)) (node (lf 16712016103) (lf 105015306240036) (lf 16712016103) (lf 16712016103))) (node (node (lf 3154255887) (lf 3178845) (lf 990893079265738788) (lf 3154255887)) (node (lf 11142328850567594819598) (lf 6862891436130552741904) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 6510206993) (lf 9298023806540972556346) (lf 6510206993) (lf 6510206993)) (node (lf 16846315699) (lf 1098971775352168490) (lf 16846315699) (lf 16846315699))) (node (node (lf 3691192343) (lf 109964250185744) (lf 9003001997752602951730) (lf 3691192343)) (node (lf 101717107957927) (lf 9298239956233342550032) (lf 101717107957927) (lf 101717107957927)) (node (lf 2039961) (lf 9150593980134220103758) (lf 2039961) (lf 2039961)) (node (lf 8255135803) (lf 990900776048754758) (lf 8255135803) (lf 8255135803))) (node (node (lf 85835946946058649289785356) (lf 119857706909740) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 4094124061) (lf 109961632120860) (lf 4094124061) (lf 4094124061)) (node (lf 12987084341976450695200) (lf 860280996711710732) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 17249050873) (lf 7231970428395444469768) (lf 17249050873) (lf 17249050873))))) (node (node (node (node (lf 1106053) (lf 3350935) (lf 846753699786424332) (lf 1106053)) (node (lf 8117414157133615939724) (lf 1080971124630487086) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 138551351550138) (lf 9150422815860589019164) (lf 138551351550138) (lf 138551351550138)) (node (lf 1892547) (lf 990868890009985036) (lf 1892547) (lf 1892547))) (node (node (lf 10268844169) (lf 3506491) (lf 7748461254658811691028) (lf 10268844169)) (node (lf 10847144912192639614982) (lf 1080977171206242382) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 13490512069) (lf 1080983764853276716) (lf 13490512069) (lf 13490512069)) (node (lf 16980517099) (lf 127550328922148) (lf 16980517099) (lf 16980517099))) (node (node (lf 1140973577) (lf 3441009) (lf 6936741474914936373286) (lf 1140973577)) (node (lf 3959873587) (lf 900815592649768976) (lf 3959873587) (lf 3959873587)) (node (lf 8929206034056095482002) (lf 8265069192104676802624) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 8121147495) (lf 1004410481391730744) (lf 8121147495) (lf 8121147495))) (node (node (lf 10330320810210796666888) (lf 109964250251288) (lf 9002893916859104002108) (lf 10330320810210796666888)) (node (lf 4362543129) (lf 8264925054926368129048) (lf 4362543129) (lf 4362543129)) (node (lf 9224371956933029675162) (lf 9298276029010826690656) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 16980599029) (lf 1099000918718709842) (lf 16980599029) (lf 16980599029)))) (node (node (node (lf 872488965) (lf 3277077) (lf 7231925394598193938444) (lf 872488965)) (node (lf 1269911) (lf 109963646361658) (lf 1269911) (lf 1269911)) (node (lf 96718788228421268288241696) (lf 8043708243428550230044) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 16443580645) (lf 1004400583371014164) (lf 16443580645) (lf 16443580645))) (node (node (lf 13624254603) (lf 3162439) (lf 9002956945263654748180) (lf 13624254603)) (node (lf 1908873) (lf 1135026963804553306) (lf 1908873) (lf 1908873)) (node (lf 14698537163) (lf 9150593962542034059310) (lf 14698537163) (lf 14698537163)) (node (lf 16175194287) (lf 1004418176765280294) (lf 16175194287) (lf 16175194287))) (node (node (lf 5570256915) (lf 3391869) (lf 7231952432688632627242) (lf 5570256915)) (node (lf 4094058533) (lf 8043645186436697161744) (lf 4094058533) (lf 4094058533)) (node (lf 16443482261) (lf 9298276011418640646208) (lf 16443482261) (lf 16443482261)) (node (lf 70926621122665) (lf 891817742196850748) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 10805780617) (lf 837759151358033948) (lf 10805780617) (lf 10805780617)) (node (lf 32439015923739) (lf 9298023787849274884120) (lf 32439015923739) (lf 32439015923739)) (node (lf 123709890977949) (lf 1004396184519131144) (lf 123709890977949) (lf 123709890977949)) (node (lf 974943) (lf 6567707497755597504520) (lf 974943) (lf 974943)))) (node (node (node (lf 882786900221427845) (lf 3440927) (lf 8560280119092047478796) (lf 882786900221427845)) (node (lf 4362346521) (lf 1008911880586788928) (lf 4362346521) (lf 4362346521)) (node (lf 1663171) (lf 109962840096812) (lf 1663171) (lf 1663171)) (node (lf 16040911015) (lf 1004423673115541524) (lf 16040911015) (lf 16040911015))) (node (node (lf 9887652997286160605188) (lf 3195219) (lf 1098971775351734308) (lf 9887652997286160605188)) (node (lf 33538124898341) (lf 7084234350616960499728) (lf 33538124898341) (lf 33538124898341)) (node (lf 5302214727) (lf 9150512902146787754038) (lf 5302214727) (lf 5302214727)) (node (lf 7852679251) (lf 891817740988891178) (lf 7852679251) (lf 7852679251))) (node (node (lf 10182728842672787832836) (lf 123156241842243) (lf 7231952437086679138354) (lf 10182728842672787832836)) (node (lf 11363464596172407341076) (lf 9298086833846011674640) (lf 11363464596172407341076) (lf 11363464596172407341076)) (node (lf 1761481) (lf 1080987069293920352) (lf 1761481) (lf 1761481)) (node (lf 16712114361) (lf 945863680263340100) (lf 16712114361) (lf 16712114361))) (node (node (lf 14698111123) (lf 1134996726765027356) (lf 14698111123) (lf 14698111123)) (node (lf 138001260044443) (lf 9298122867041077215256) (lf 138001260044443) (lf 138001260044443)) (node (lf 16980353181) (lf 1044909887320743944) (lf 16980353181) (lf 16980353181)) (node (lf 9445859000902036996286) (lf 9002758780282980319240) (lf 9445859000902036996286) (lf 9445859000902036996286)))) (node (node (node (lf 13356032135) (lf 3506477) (lf 9002758786880050085908) (lf 13356032135)) (node (lf 1335331) (lf 123158725419104) (lf 1335331) (lf 1335331)) (node (lf 12027736546106338197510) (lf 1116998268757737516) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16175145161) (lf 122607894986788) (lf 16175145161) (lf 16175145161))) (node (node (lf 3154239495) (lf 3375457) (lf 891816085010481188) (lf 3154239495)) (node (lf 11745419407) (lf 7895909104260166680592) (lf 11745419407) (lf 11745419407)) (node (lf 184724396556304) (lf 1080973874214862906) (lf 184724396556304) (lf 184724396556304)) (node (lf 68727597867123) (lf 860290894866645042) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 10268893331) (lf 1008895936393117712) (lf 7453331383668640809016) (lf 10268893331)) (node (lf 135802102669463) (lf 7084252369413516525592) (lf 135802102669463) (lf 135802102669463)) (node (lf 1117015867253129368) (lf 8265123247394833252438) (lf 1117015867253129368) (lf 1117015867253129368)) (node (lf 16980598971) (lf 1098987173548294214) (lf 16980598971) (lf 16980598971))) (node (node (lf 85837127663780156267462668) (lf 131954482479148) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 68723570860061) (lf 1008892084880769052) (lf 68723570860061) (lf 68723570860061)) (node (lf 942181) (lf 1004400582834143244) (lf 942181) (lf 942181)) (node (lf 17249018097) (lf 9002893888271801679880) (lf 17249018097) (lf 17249018097))))) (node (node (node (node (lf 1597573) (lf 3293449) (lf 1098955282677268492) (lf 1597573)) (node (lf 270359) (lf 864791194952532022) (lf 270359) (lf 270359)) (node (lf 138551351550108) (lf 7896071240443822080028) (lf 138551351550108) (lf 138551351550108)) (node (lf 1925283) (lf 1044912086343999500) (lf 1925283) (lf 1925283))) (node (node (lf 7379382255801213173892) (lf 3408193) (lf 7231970434992514236436) (lf 7379382255801213173892)) (node (lf 15503581351) (lf 1008923975214694486) (lf 15503581351) (lf 15503581351)) (node (lf 13490512009) (lf 1135030259721961516) (lf 13490512009) (lf 13490512009)) (node (lf 1974501) (lf 134155384815652) (lf 1974501) (lf 1974501))) (node (node (lf 10035172900632860393480) (lf 3277173) (lf 9002812839971183280166) (lf 10035172900632860393480)) (node (lf 102816619585683) (lf 900819990696345616) (lf 102816619585683) (lf 102816619585683)) (node (lf 1728661) (lf 8043744292016778559552) (lf 1728661) (lf 1728661)) (node (lf 16712130803) (lf 945857083193573432) (lf 16712130803) (lf 16712130803))) (node (node (lf 10330428900450345582600) (lf 1008913529116033048) (lf 8560235109484052758588) (lf 10330428900450345582600)) (node (lf 12953526455) (lf 8043600154838469885976) (lf 12953526455) (lf 12953526455)) (node (lf 68725987057755) (lf 122606687084582) (lf 68725987057755) (lf 68725987057755)) (node (lf 17249050869) (lf 1099005865245966440) (lf 17249050869) (lf 17249050869)))) (node (node (node (lf 1409392645) (lf 3424537) (lf 7305739392490930634764) (lf 1409392645)) (node (lf 1237135) (lf 981886984287633466) (lf 1237135) (lf 1237135)) (node (lf 141300197728441) (lf 8855401011470265925660) (lf 141300197728441) (lf 141300197728441)) (node (lf 1892455) (lf 846758098034458644) (lf 1892455) (lf 1892455))) (node (node (lf 13624369291) (lf 3293511) (lf 828753594659684388) (lf 13624369291)) (node (lf 25841543503883) (lf 1117015863829921888) (lf 25841543503883) (lf 25841543503883)) (node (lf 14698504331) (lf 8043645207327418089526) (lf 14698504331) (lf 14698504331)) (node (lf 16040911023) (lf 1098969576328912934) (lf 16040911023) (lf 16040911023))) (node (node (lf 12013707411) (lf 3539325) (lf 9002839863767970807850) (lf 12013707411)) (node (lf 7852154917) (lf 9298023783451228373008) (lf 7852154917) (lf 7852154917)) (node (lf 65426781003847) (lf 1080977173689270350) (lf 65426781003847) (lf 65426781003847)) (node (lf 13872496543863466164280) (lf 945859282216828988) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 1269787) (lf 109962102800412) (lf 1269787) (lf 1269787)) (node (lf 94905178124558541550665770) (lf 1008916277895102488) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 16980353243) (lf 1004403881100640264) (lf 16980353243) (lf 16980353243)) (node (lf 2105583) (lf 8117233999950018412552) (lf 2105583) (lf 2105583)))) (node (node (node (lf 2617319431) (lf 3195173) (lf 828743699055018004) (lf 2617319431)) (node (lf 6510092321) (lf 1116998271643877440) (lf 6510092321) (lf 6510092321)) (node (lf 178125514752004) (lf 1116992771199516716) (lf 178125514752004) (lf 178125514752004)) (node (lf 9076870068535266164902) (lf 1098983322371915796) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 86321394720901) (lf 3342675) (lf 990889780730806308) (lf 86321394720901)) (node (lf 1351112876580225060) (lf 8043465042451602014224) (lf 1351112876580225060) (lf 1351112876580225060)) (node (lf 131405532717199) (lf 9150666024534118629430) (lf 131405532717199) (lf 131405532717199)) (node (lf 7718199347) (lf 945849386612178986) (lf 7718199347) (lf 7718199347))) (node (node (lf 86321931657349) (lf 878287698908119056) (lf 9002839868166017318962) (lf 86321931657349)) (node (lf 1499191) (lf 8265123208911926280208) (lf 1499191) (lf 1499191)) (node (lf 16711950551) (lf 1135039060915486832) (lf 16711950551) (lf 16711950551)) (node (lf 9445854497302812360888) (lf 1044942878508122180) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 8043618171440365453450) (lf 100060054863916) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 9224227824150619963546) (lf 9298140881439586730008) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 778327) (lf 1099000913752653832) (lf 778327) (lf 778327)) (node (lf 8658067553) (lf 6789203534629336137736) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 13745036271621) (lf 3506479) (lf 7453250299084138692628) (lf 13745036271621)) (node (lf 1368227) (lf 131954818441328) (lf 1368227) (lf 1368227)) (node (lf 113812943986823) (lf 119860189937708) (lf 113812943986823) (lf 113812943986823)) (node (lf 7449960523) (lf 107758515421220) (lf 7449960523) (lf 7449960523))) (node (node (lf 9731956871) (lf 3514795) (lf 1098981670956531748) (lf 9731956871)) (node (lf 8781505959233624260750) (lf 9150287701274697891856) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 50033618214931) (lf 8265105217603160948794) (lf 50033618214931) (lf 50033618214931)) (node (lf 8121131109) (lf 1004410480989077554) (lf 8121131109) (lf 8121131109))) (node (node (lf 14429642899) (lf 1116999919636250640) (lf 9002857885863061717048) (lf 14429642899)) (node (lf 7010591510958326464662) (lf 8855139800492854706200) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 51133398278171) (lf 9150593984532266614870) (lf 51133398278171) (lf 51133398278171)) (node (lf 16846250171) (lf 990902975072010314) (lf 16846250171) (lf 16846250171))) (node (node (lf 103914386186381) (lf 138551552344108) (lf 103914386186381) (lf 103914386186381)) (node (lf 35738221912093) (lf 900815593455075356) (lf 35738221912093) (lf 35738221912093)) (node (lf 843811) (lf 1004406080392364044) (lf 843811) (lf 843811)) (node (lf 17248821441) (lf 6567707499954620760076) (lf 17248821441) (lf 17248821441)))))) (node (node (node (node (node (lf 90117) (lf 3219847) (lf 7748299120674179547148) (lf 90117)) (node (lf 103914386137229) (lf 109962841055278) (lf 103914386137229) (lf 103914386137229)) (node (lf 8389107741) (lf 8855256896282189807644) (lf 8389107741) (lf 8389107741)) (node (lf 1892581) (lf 891789698409218060) (lf 1892581) (lf 1892581))) (node (node (lf 1188963496839159812) (lf 3424567) (lf 7231925398996240449556) (lf 1188963496839159812)) (node (lf 10773348923200854310916) (lf 138551887888419) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 118211393151111) (lf 981897974504865836) (lf 118211393151111) (lf 118211393151111)) (node (lf 1925323) (lf 111063492804644) (lf 1925323) (lf 1925323))) (node (node (lf 11745222791) (lf 3342691) (lf 1044943972181000228) (lf 11745222791)) (node (lf 16174669969) (lf 109960826814480) (lf 16174669969) (lf 16174669969)) (node (lf 14698602707) (lf 963880284305670208) (lf 14698602707) (lf 14698602707)) (node (lf 16980549875) (lf 1098983324385181746) (lf 16980549875) (lf 16980549875))) (node (node (lf 1253401) (lf 783715955561054232) (lf 7453376419664914595896) (lf 1253401)) (node (lf 1515577) (lf 109961363685400) (lf 1515577) (lf 1515577)) (node (lf 104576584825608357357895706) (lf 9150593986731289870426) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 68727329235005) (lf 1098989367538212938) (lf 68727329235005) (lf 68727329235005)))) (node (node (node (lf 1204363) (lf 3260685) (lf 6789167508031340363788) (lf 1204363)) (node (lf 778263) (lf 1008913531129298998) (lf 778263) (lf 778263)) (node (lf 1581247) (lf 927851484870721564) (lf 1581247) (lf 1581247)) (node (lf 7852597349) (lf 105013292859412) (lf 7852597349) (lf 7852597349))) (node (node (lf 2885804043) (lf 3547567) (lf 8560136008302017871892) (lf 2885804043)) (node (lf 1515687) (lf 1135024766928781398) (lf 1515687) (lf 1515687)) (node (lf 1663051) (lf 1008916279371497518) (lf 1663051) (lf 1663051)) (node (lf 7584211023) (lf 1004403883113906214) (lf 7584211023) (lf 7584211023))) (node (node (lf 10805715085) (lf 3424633) (lf 8560136018197622521894) (lf 10805715085)) (node (lf 1089971177395601554) (lf 900822189719633936) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 1810629) (lf 9150566950839874437184) (lf 1810629) (lf 1810629)) (node (lf 16577880247) (lf 1098979471933300792) (lf 16577880247) (lf 16577880247))) (node (node (lf 12416393367) (lf 1134996726496591896) (lf 12416393367) (lf 12416393367)) (node (lf 136901614297241) (lf 900825488791437336) (lf 136901614297241) (lf 136901614297241)) (node (lf 1567305453124927516) (lf 1004379691844468744) (lf 1567305453124927516) (lf 1567305453124927516)) (node (lf 16980549821) (lf 6272523563778688778248) (lf 16980549821) (lf 16980549821)))) (node (node (node (lf 4630814725) (lf 3391773) (lf 7231970430594467725324) (lf 4630814725)) (node (lf 8191210140627507527822) (lf 109964049014848) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 9445602264933595545760) (lf 8855446047466539712540) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 7986798631) (lf 1004410478975811604) (lf 7986798631) (lf 7986798631))) (node (node (lf 24740957888523) (lf 3260747) (lf 801734195516096548) (lf 24740957888523)) (node (lf 90068884532266470469812234) (lf 1117024662070427760) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 14832722061) (lf 963880283634581558) (lf 14832722061) (lf 14832722061)) (node (lf 8657969257) (lf 860288695306485802) (lf 8657969257) (lf 8657969257))) (node (node (lf 14161240211) (lf 3506559) (lf 8560136020396645777450) (lf 14161240211)) (node (lf 3825508373) (lf 1080973871396290576) (lf 3825508373) (lf 3825508373)) (node (lf 14430134423) (lf 1080981571735781462) (lf 14430134423) (lf 14430134423)) (node (lf 136905775554745) (lf 1098983325056270396) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 6107389979) (lf 981874339434151964) (lf 6107389979) (lf 6107389979)) (node (lf 138001394393267) (lf 8265069170114444247064) (lf 138001394393267) (lf 138001394393267)) (node (lf 15101304989) (lf 1004411577682149384) (lf 15101304989) (lf 15101304989)) (node (lf 2056415) (lf 828737101985251336) (lf 2056415) (lf 2056415)))) (node (node (node (lf 9597689991) (lf 3211559) (lf 945837291111481364) (lf 9597689991)) (node (lf 10805780625) (lf 113263121031246) (lf 10805780625) (lf 10805780625)) (node (lf 13490495621) (lf 1116994970222805036) (lf 13490495621) (lf 13490495621)) (node (lf 1621361843598311524) (lf 105014769303588) (lf 1621361843598311524) (lf 1621361843598311524))) (node (node (lf 1171471) (lf 3359067) (lf 891813885987192868) (lf 1171471)) (node (lf 25841409253391) (lf 702640709660016656) (lf 25841409253391) (lf 25841409253391)) (node (lf 1071978770998018190) (lf 8265006138411358617658) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 16577880275) (lf 1044928579018416170) (lf 16577880275) (lf 16577880275))) (node (node (lf 1237015) (lf 864780748316999696) (lf 9002893911361545863218) (lf 1237015)) (node (lf 65424633159703) (lf 9150593946049359642640) (lf 65424633159703) (lf 65424633159703)) (node (lf 1843353) (lf 9298122896727891165262) (lf 1843353) (lf 1843353)) (node (lf 8389615675) (lf 1099000917779185732) (lf 8389615675) (lf 8389615675))) (node (node (lf 51129237020685) (lf 13423108140) (lf 51129237020685) (lf 51129237020685)) (node (lf 35738222026781) (lf 9298239960631389061144) (lf 35738222026781) (lf 35738222026781)) (node (lf 1827023) (lf 122604942032908) (lf 1827023) (lf 1827023)) (node (lf 8657969249) (lf 6936804508817045258248) (lf 8657969249) (lf 8657969249))))) (node (node (node (node (lf 155655) (lf 3293443) (lf 747674506507878412) (lf 155655)) (node (lf 6936696433977169445004) (lf 981880387217866798) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 139100906021021) (lf 7600896313666168111132) (lf 139100906021021) (lf 139100906021021)) (node (lf 1876131) (lf 1004413776973873164) (lf 1876131) (lf 1876131))) (node (node (lf 9731907717) (lf 3391803) (lf 7231952420594004721684) (lf 9731907717)) (node (lf 10846928735012479320070) (lf 963883583041880142) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 8486430125394151096454) (lf 1008923970718318636) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16846250187) (lf 122609640030244) (lf 16846250187) (lf 16846250187))) (node (node (lf 1187857) (lf 3342697) (lf 1098999263142838308) (lf 1187857)) (node (lf 16174817425) (lf 1080943082922672144) (lf 16174817425) (lf 16174817425)) (node (lf 14698569875) (lf 1117002671636545600) (lf 14698569875) (lf 14698569875)) (node (lf 16980549861) (lf 1004406083345154104) (lf 16980549861) (lf 16980549861))) (node (node (lf 31337759285257) (lf 864780748853870616) (lf 9003056044246666379320) (lf 31337759285257)) (node (lf 35737953558553) (lf 1080947480969183256) (lf 35737953558553) (lf 35737953558553)) (node (lf 120410684874907) (lf 9298276025712291807322) (lf 120410684874907) (lf 120410684874907)) (node (lf 14020102025499227422780) (lf 1044950569250971730) (lf 14020102025499227422780) (lf 14020102025499227422780)))) (node (node (node (lf 1597587) (lf 3490065) (lf 8560054939110678544396) (lf 1597587)) (node (lf 1319055) (lf 1135014320695902262) (lf 1319055) (lf 1319055)) (node (lf 1581121) (lf 1080973872201596956) (lf 1581121) (lf 1581121)) (node (lf 7852564517) (lf 765693306889125908) (lf 7852564517) (lf 7852564517))) (node (node (lf 9597722763) (lf 3260741) (lf 9002893894868871446548) (lf 9597722763)) (node (lf 15637733513) (lf 1080983770423492698) (lf 15637733513) (lf 15637733513)) (node (lf 12175328513094792527882) (lf 9150512897748741242926) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16175194347) (lf 1004411579695415334) (lf 16175194347) (lf 16175194347))) (node (node (lf 3422724115) (lf 3187075) (lf 7453286339975785627690) (lf 3422724115)) (node (lf 3825623077) (lf 9150422809263519252496) (lf 3825623077) (lf 3825623077)) (node (lf 1613973) (lf 9298167925027583557696) (lf 1613973) (lf 1613973)) (node (lf 9150697582724241866934) (lf 882810542942093372) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 101715094446217) (lf 107212853051420) (lf 101715094446217) (lf 101715094446217)) (node (lf 16711622809) (lf 8265006119719660945432) (lf 16711622809) (lf 16711622809)) (node (lf 15101305051) (lf 122604673597448) (lf 15101305051) (lf 15101305051)) (node (lf 1056887) (lf 8117197971152999383048) (lf 1056887) (lf 1056887)))) (node (node (node (lf 10000375941) (lf 3522845) (lf 8560136003903971360780) (lf 10000375941)) (node (lf 4362346525) (lf 963877535526600768) (lf 4362346525) (lf 4362346525)) (node (lf 680003) (lf 9298239962830412316700) (lf 680003) (lf 680003)) (node (lf 15638257863) (lf 945837291984273428) (lf 15638257863) (lf 15638257863))) (node (node (lf 9887652990688889487364) (lf 3260753) (lf 909820588183601188) (lf 9887652990688889487364)) (node (lf 1053937981793255562) (lf 5756068777307456864272) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 1810573) (lf 1117002670965456950) (lf 1810573) (lf 1810573)) (node (lf 1974505) (lf 882810541734133802) (lf 1974505) (lf 1974505))) (node (node (lf 1677893651) (lf 102265520676922) (lf 8560199070791429079082) (lf 1677893651)) (node (lf 7852236837) (lf 8043708236831480463376) (lf 7852236837) (lf 7852236837)) (node (lf 135804116066455) (lf 1080983770759037018) (lf 135804116066455) (lf 135804116066455)) (node (lf 17249018101) (lf 1004411581708681284) (lf 17249018101) (lf 17249018101))) (node (node (lf 12550643867) (lf 1080953531236483100) (lf 12550643867) (lf 12550643867)) (node (lf 102816351084699) (lf 8043744270026546003992) (lf 102816351084699) (lf 102816351084699)) (node (lf 2072797) (lf 990866691188293640) (lf 2072797) (lf 2072797)) (node (lf 2023615) (lf 1098953083654012936) (lf 2023615) (lf 2023615)))) (node (node (node (lf 13355835527) (lf 3375405) (lf 6272640663966070390804) (lf 13355835527)) (node (lf 15100813457) (lf 119860189937731) (lf 15100813457) (lf 15100813457)) (node (lf 47834057990151) (lf 981890277923356716) (lf 47834057990151) (lf 47834057990151)) (node (lf 15638257865) (lf 122607492284452) (lf 15638257865) (lf 15638257865))) (node (node (lf 5301739535) (lf 3244381) (lf 1044936275599491108) (lf 5301739535)) (node (lf 11745452199) (lf 7084252365015470014480) (lf 11745452199) (lf 11745452199)) (node (lf 7583948817) (lf 927851486883987514) (lf 7583948817) (lf 7583948817)) (node (lf 16309182643) (lf 1099000916034355242) (lf 16309182643) (lf 16309182643))) (node (node (lf 5838675991) (lf 927831143100301328) (lf 9003056040948131495986) (lf 5838675991)) (node (lf 101717107957911) (lf 9298275985030361579536) (lf 101717107957911) (lf 101717107957911)) (node (lf 16711950537) (lf 9298167932724164952142) (lf 16711950537) (lf 16711950537)) (node (lf 16980599027) (lf 1004423676470984774) (lf 16980599027) (lf 16980599027))) (node (node (lf 85837127537679366701088780) (lf 123156241842220) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 8389107771) (lf 927827290380140572) (lf 8389107771) (lf 8389107771)) (node (lf 1153045214564941984) (lf 765688908842614796) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 17249050865) (lf 8117414143935113560072) (lf 17249050865) (lf 17249050865))))) (node (node (node (node (lf 1138821) (lf 3178761) (lf 882782497342259212) (lf 1138821)) (node (lf 8117414155484147122316) (lf 1116988376039227438) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1135012671898730652) (lf 9297996768450533867548) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 1892515) (lf 990868890211549196) (lf 1892515) (lf 1892515))) (node (node (lf 110511187435657) (lf 3522875) (lf 8117396136133673811988) (lf 110511187435657)) (node (lf 88859811120685952352403462) (lf 1080977173353726030) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 128106595147973) (lf 1135026961187029036) (lf 128106595147973) (lf 128106595147973)) (node (lf 1974507) (lf 127558314950692) (lf 1974507) (lf 1974507))) (node (node (lf 18143082815497) (lf 3482023) (lf 7453250308979743342630) (lf 18143082815497)) (node (lf 3691405331) (lf 8264925050528321617936) (lf 3691405331) (lf 3691405331)) (node (lf 1810643) (lf 8855365002464456196160) (lf 1810643) (lf 1810643)) (node (lf 8121147479) (lf 891813887665029176) (lf 8121147479) (lf 8121147479))) (node (node (lf 10330428900450345598996) (lf 963859940656201752) (lf 8560181066288524214332) (lf 10330428900450345598996)) (node (lf 8120705081) (lf 7084369463003828371480) (lf 8120705081) (lf 8120705081)) (node (lf 9224371956933029609626) (lf 9298276037806919712880) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 139105067245757) (lf 1044957723861254236) (lf 139105067245757) (lf 139105067245757)))) (node (node (node (lf 1409359877) (lf 3326229) (lf 9002812825677532119052) (lf 1409359877)) (node (lf 1269903) (lf 109964250529850) (lf 1269903) (lf 1269903)) (node (lf 11806492703664705601568) (lf 8265069172313467502620) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 15638241477) (lf 828743699524943892) (lf 15638241477) (lf 15638241477))) (node (node (lf 11476787339) (lf 3211591) (lf 9003001981259928535060) (lf 11476787339)) (node (lf 127555698213000) (lf 1135026965952036954) (lf 127555698213000) (lf 127555698213000)) (node (lf 15772278987) (lf 9150666020136072118318) (lf 15772278987) (lf 15772278987)) (node (lf 16040943823) (lf 1004423674323501094) (lf 16040943823) (lf 16040943823))) (node (node (lf 5570453523) (lf 3416479) (lf 7453313361573549899818) (lf 5570453523)) (node (lf 4094058517) (lf 8265006115321614434320) (lf 4094058517) (lf 4094058517)) (node (lf 16443285653) (lf 963883583377424462) (lf 16443285653) (lf 16443285653)) (node (lf 66528306077753) (lf 891816086688284732) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 12416458905) (lf 864780749122306076) (lf 12416458905) (lf 12416458905)) (node (lf 67623924949035) (lf 927851484602286104) (lf 67623924949035) (lf 67623924949035)) (node (lf 1810651) (lf 860285394489851912) (lf 1810651) (lf 1810651)) (node (lf 115457138689183988937637950) (lf 6789068426640514777096) (lf 115457138689183988937637950) (lf 115457138689183988937637950)))) (node (node (node (lf 1105927) (lf 3490079) (lf 9003001976861882023948) (lf 1105927)) (node (lf 6509830169) (lf 1008913531800387648) (lf 6509830169) (lf 6509830169)) (node (lf 1728707) (lf 837769590141796396) (lf 1728707) (lf 1728707)) (node (lf 16577781959) (lf 1044940126843371540) (lf 16577781959) (lf 16577781959))) (node (node (lf 86321394720907) (lf 3227987) (lf 828760191729549348) (lf 86321394720907)) (node (lf 24741897609229) (lf 900803498021683216) (lf 24741897609229) (lf 24741897609229)) (node (lf 7449731147) (lf 8855401025763917086774) (lf 7449731147) (lf 7449731147)) (node (lf 7852679219) (lf 891806191083634730) (lf 7852679219) (lf 7852679219))) (node (node (lf 86321931657363) (lf 734170311808974864) (lf 7453313365971596410930) (lf 86321931657363)) (node (lf 11363716799950966112276) (lf 8265105194513416765456) (lf 11363716799950966112276) (lf 11363716799950966112276)) (node (lf 2040023) (lf 1117015866312949856) (lf 2040023) (lf 2040023)) (node (lf 17249018089) (lf 1004418178778546244) (lf 17249018089) (lf 17249018089))) (node (node (lf 12550627467) (lf 1135014318951071772) (lf 12550627467) (lf 12550627467)) (node (lf 7010609527555859234970) (lf 8265123213309972791320) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1826911) (lf 1044957718224109576) (lf 1826911) (lf 1826911)) (node (lf 2105473) (lf 6789167505832317108232) (lf 2105473) (lf 2105473)))) (node (node (node (lf 7305658333200028598407) (lf 3359023) (lf 6789167512429386874900) (lf 7305658333200028598407)) (node (lf 303139) (lf 123158724870211) (lf 303139) (lf 303139)) (node (lf 12027736550504384708614) (lf 1135012667535654956) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16712016073) (lf 105015977410596) (lf 16712016073) (lf 16712016073))) (node (node (lf 5301723143) (lf 3408225) (lf 909830483788398628) (lf 5301723143)) (node (lf 16040452263) (lf 8043483056850111528976) (lf 16040452263) (lf 16040452263)) (node (lf 184725470298128) (lf 1117002671233892410) (lf 184725470298128) (lf 184725470298128)) (node (lf 8121131123) (lf 846774592856358962) (lf 8121131123) (lf 8121131123))) (node (node (lf 10268893319) (lf 1080953530431176720) (lf 7748479288848530505784) (lf 10268893319)) (node (lf 100617327796375) (lf 900805697581842456) (lf 100617327796375) (lf 100617327796375)) (node (lf 1794139) (lf 8855419057754612645974) (lf 1794139) (lf 1794139)) (node (lf 16846315739) (lf 1098987168514957382) (lf 16846315739) (lf 16846315739))) (node (node (lf 85837127663781805736230924) (lf 136350381572140) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 4362575917) (lf 1080949679992438812) (lf 4362575917) (lf 4362575917)) (node (lf 876647) (lf 860288693293219852) (lf 876647) (lf 876647)) (node (lf 17249018081) (lf 9003056017858387312648) (lf 17249018081) (lf 17249018081))))) (node (node (node (node (lf 1138823) (lf 3326217) (lf 6272640659568023879692) (lf 1138823)) (node (lf 270351) (lf 878307492667850806) (lf 270351) (lf 270351)) (node (lf 532543) (lf 8265006121918684200988) (lf 532543) (lf 532543)) (node (lf 1990851) (lf 1044957718492545036) (lf 1990851) (lf 1990851))) (node (node (lf 1138699) (lf 3440961) (lf 7305757411287486660628) (lf 1138699)) (node (lf 12282290311) (lf 1008923977362178134) (lf 12282290311) (lf 12282290311)) (node (lf 15638012101) (lf 1117024657037197356) (lf 15638012101) (lf 15638012101)) (node (lf 2072817) (lf 1004396186532397094) (lf 2072817) (lf 2072817))) (node (node (lf 9731956877) (lf 3309941) (lf 6936804525309719674918) (lf 9731956877)) (node (lf 133603213631667) (lf 8043600150440423374864) (lf 133603213631667) (lf 133603213631667)) (node (lf 14832787605) (lf 8265105220901695832128) (lf 14832787605) (lf 14832787605)) (node (lf 16712130791) (lf 1004418177973239864) (lf 16712130791) (lf 16712130791))) (node (node (lf 84122774184073) (lf 1080971123154092056) (lf 8560280145480326545468) (lf 84122774184073)) (node (lf 106115288719513) (lf 8264961083723387158552) (lf 106115288719513) (lf 106115288719513)) (node (lf 53332555816989) (lf 122608834625599) (lf 53332555816989) (lf 53332555816989)) (node (lf 141304224719037) (lf 1099005860212703327) (lf 141304224719037) (lf 141304224719037)))) (node (node (node (lf 2483134469) (lf 3490073) (lf 7453313345080875483148) (lf 2483134469)) (node (lf 1564823) (lf 1008908582051905594) (lf 1564823) (lf 1564823)) (node (lf 12953559201) (lf 9298122869240100470812) (lf 12953559201) (lf 12953559201)) (node (lf 7449944167) (lf 860290892853379092) (lf 7449944167) (lf 7449944167))) (node (node (lf 13624500363) (lf 3342663) (lf 846767993437601828) (lf 13624500363)) (node (lf 58827026571307) (lf 1117015865977405536) (lf 58827026571307) (lf 58827026571307)) (node (lf 8634058124478159274122) (lf 8265006136212335362102) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16040714415) (lf 1099000915765919782) (lf 16040714415) (lf 16040714415))) (node (node (lf 14161191059) (lf 3359103) (lf 7231970447087142141994) (lf 14161191059)) (node (lf 7852154901) (lf 927851484065415184) (lf 7852154901) (lf 7852154901)) (node (lf 12617996332616565440534) (lf 1117005970708299854) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 13872528070710259417144) (lf 1004418178241675324) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 3959660571) (lf 109961632309276) (lf 3959660571) (lf 3959660571)) (node (lf 94905178124558541550665754) (lf 1080973871933161496) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 14832853149) (lf 860290892048072712) (lf 14832853149) (lf 14832853149)) (node (lf 2105567) (lf 9002677715489687502856) (lf 2105567) (lf 2105567)))) (node (node (node (lf 4764803079) (lf 3260709) (lf 846758097832935444) (lf 4764803079)) (node (lf 10805813401) (lf 1116999922857476160) (lf 10805813401) (lf 10805813401)) (node (lf 1459221259480481796) (lf 864793387331960876) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 1908841) (lf 1098959680724262932) (lf 1908841) (lf 1908841))) (node (node (lf 9731940485) (lf 3359063) (lf 1044932977064558628) (lf 9731940485)) (node (lf 1351104630041640972) (lf 8264825971336519286800) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 131405532684431) (lf 900825491073138746) (lf 131405532684431) (lf 131405532684431)) (node (lf 16577896691) (lf 990896932791222314) (lf 16577896691) (lf 16577896691))) (node (node (lf 10537345173) (lf 89619861700624) (lf 7231970451485188653106) (lf 10537345173)) (node (lf 31339772796967) (lf 8855419019271705673744) (lf 31339772796967) (lf 31339772796967)) (node (lf 15101255833) (lf 1135043458961997944) (lf 15101255833) (lf 15101255833)) (node (lf 2056315) (lf 1044942872669577284) (lf 2056315) (lf 2056315))) (node (node (lf 1286173) (lf 102265520603180) (lf 1286173) (lf 1286173)) (node (lf 9224227823600260169882) (lf 8855446045267516456984) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 778319) (lf 860268902083624972) (lf 778319) (lf 778319)) (node (lf 8658067521) (lf 6936777487219280986120) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 9739988966106397196292) (lf 3391797) (lf 8560054943508725055508) (lf 9739988966106397196292)) (node (lf 1400995) (lf 131954818023491) (lf 1400995) (lf 1400995)) (node (lf 127008023060679) (lf 123158724870188) (lf 127008023060679) (lf 127008023060679)) (node (lf 8255266891) (lf 122608700391460) (lf 8255266891) (lf 8255266891))) (node (node (lf 11745239183) (lf 3539297) (lf 891820483057057828) (lf 11745239183)) (node (lf 1581231) (lf 9297861653864642740240) (lf 1581231) (lf 1581231)) (node (lf 12470512453668972421186) (lf 8855446063959214129210) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 8389566565) (lf 1004411580500721714) (lf 8389566565) (lf 8389566565))) (node (node (lf 12282159239) (lf 1134996725959720976) (lf 7748515317645549535288) (lf 12282159239)) (node (lf 9076653869361651925158) (lf 9150287705672744402968) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 67626206978123) (lf 9298167937122211463254) (lf 67626206978123) (lf 67626206978123)) (node (lf 16846119099) (lf 1004423676739420234) (lf 16846119099) (lf 16846119099))) (node (node (lf 88521223348365) (lf 819750800632234030) (lf 88521223348365) (lf 88521223348365)) (node (lf 68723839311917) (lf 8264925057125391384604) (lf 68723839311917) (lf 68723839311917)) (node (lf 942187) (lf 882810539720867852) (lf 942187) (lf 942187)) (node (lf 9482761497348356702400) (lf 6789068428839538032652) (lf 9482761497348356702400) (lf 9482761497348356702400)))))) (node (node (node (node (node (lf 155653) (lf 3227907) (lf 8117234002149041668108) (lf 155653)) (node (lf 121506572181645) (lf 109964250431534) (lf 121506572181645) (lf 121506572181645)) (node (lf 68723570745373) (lf 9150404801462079504412) (lf 68723570745373) (lf 68723570745373)) (node (lf 1925349) (lf 1004411577950584844) (lf 1925349) (lf 1925349))) (node (node (lf 9731907719) (lf 3506487) (lf 8560090972305744085012) (lf 9731907719)) (node (lf 1368103) (lf 138551888207996) (lf 1368103) (lf 1368103)) (node (lf 127007486173319) (lf 1008919572671741996) (lf 127007486173319) (lf 127007486173319)) (node (lf 1925291) (lf 111057050353700) (lf 1925291) (lf 1925291))) (node (node (lf 13892706439) (lf 3178857) (lf 1098987168514752548) (lf 13892706439)) (node (lf 1581201) (lf 927820693310373904) (lf 1581201) (lf 1581201)) (node (lf 16309215443) (lf 981894682815184960) (lf 16309215443) (lf 16309215443)) (node (lf 139104933028069) (lf 1098976173398679602) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 13745439023113) (lf 819744752580083736) (lf 9002920936257845018680) (lf 13745439023113)) (node (lf 4362543159) (lf 963853888912719896) (lf 4362543159) (lf 4362543159)) (node (lf 121510733439179) (lf 9298167939321234718810) (lf 121510733439179) (lf 121510733439179)) (node (lf 14020102025499227619420) (lf 1099000918181838922) (lf 14020102025499227619420) (lf 14020102025499227619420)))) (node (node (node (lf 1335435) (lf 3293453) (lf 6936741460621285212172) (lf 1335435)) (node (lf 86441664369572614215221262) (lf 1080963977066709046) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1564859) (lf 963880281889751068) (lf 1564859) (lf 1564859)) (node (lf 7047258181) (lf 122605478903828) (lf 7047258181) (lf 7047258181))) (node (node (lf 2885902347) (lf 3178821) (lf 9002857866071852417044) (lf 2885902347)) (node (lf 1368201) (lf 1008926174237950042) (lf 1368201) (lf 1368201)) (node (lf 50033081278475) (lf 1080973873409556526) (lf 50033081278475) (lf 50033081278475)) (node (lf 7584210991) (lf 1004406082137194534) (lf 7584210991) (lf 7584210991))) (node (node (lf 10805715081) (lf 3449251) (lf 9002857875967457067046) (lf 10805715081)) (node (lf 1089973376418857106) (lf 8043618164838932889616) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 2007261) (lf 9298140903429819285568) (lf 2007261) (lf 2007261)) (node (lf 16577781975) (lf 1098983324787834936) (lf 16577781975) (lf 16577781975))) (node (node (lf 88520954912905) (lf 1134990677303123992) (lf 88520954912905) (lf 88520954912905)) (node (lf 12953526425) (lf 7600923333064909127704) (lf 12953526425) (lf 12953526425)) (node (lf 12839492374438441861148) (lf 860268901815189512) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 16980353213) (lf 6789032397843495747592) (lf 16980353213) (lf 16980353213)))) (node (node (node (lf 9463472261) (lf 3440925) (lf 7305757406889440149516) (lf 9463472261)) (node (lf 1318945) (lf 109964250579008) (lf 1318945) (lf 1318945)) (node (lf 565315) (lf 9150593952646429409308) (lf 565315) (lf 565315)) (node (lf 6912794663) (lf 1004411578487455764) (lf 6912794663) (lf 6912794663))) (node (node (lf 24740957921293) (lf 3178833) (lf 828755793682972708) (lf 24740957921293)) (node (lf 102816082649227) (lf 1135039060579942512) (lf 102816082649227) (lf 102816082649227)) (node (lf 1663117) (lf 981894682144096310) (lf 1663117) (lf 1663117)) (node (lf 1657395039200723048) (lf 1004403883382341674) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 14161436819) (lf 3539327) (lf 9002857878166480322602) (lf 14161436819)) (node (lf 7852204069) (lf 1117002668415320080) (lf 7852204069) (lf 7852204069)) (node (lf 16577650887) (lf 1117010368754810966) (lf 16577650887) (lf 16577650887)) (node (lf 16712130793) (lf 1098981670956818492) (lf 16712130793) (lf 16712130793))) (node (node (lf 85232590957988797898440714) (lf 981891931620196380) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 103916399583387) (lf 8855364980474223640600) (lf 103916399583387) (lf 103916399583387)) (node (lf 16980386013) (lf 1004413776705437704) (lf 16980386013) (lf 16980386013)) (node (lf 2056383) (lf 846751500763168776) (lf 2056383) (lf 2056383)))) (node (node (node (lf 10134560903) (lf 3309863) (lf 990873288056274964) (lf 10134560903)) (node (lf 12953329817) (lf 117661167542358) (lf 12953329817) (lf 12953329817)) (node (lf 1876165) (lf 1135009369000722476) (lf 1876165) (lf 1876165)) (node (lf 1621361844068098150) (lf 93464864047140) (lf 1621361844068098150) (lf 1621361844068098150))) (node (node (lf 1140973579) (lf 3391835) (lf 909828284765110308) (lf 1140973579)) (node (lf 61026049810471) (lf 6420169578360718196752) (lf 61026049810471) (lf 61026049810471)) (node (lf 8781650092016033906830) (lf 8855301948771138011194) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16577880243) (lf 1044957720505810986) (lf 16577880243) (lf 16577880243))) (node (node (lf 1677910035) (lf 878307490117713936) (lf 9002902918560800620594) (lf 1677910035)) (node (lf 93696104730989123407855638) (lf 9298167898639304491024) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 2040009) (lf 8265123242996786741326) (lf 2040009) (lf 2040009)) (node (lf 8255332411) (lf 1004413780866187334) (lf 8255332411) (lf 8255332411))) (node (node (lf 51131384569877) (lf 13423370284) (lf 51131384569877) (lf 51131384569877)) (node (lf 68723839311931) (lf 837755296490553372) (lf 68723839311931) (lf 68723839311931)) (node (lf 1843297) (lf 747674510333100044) (lf 1843297) (lf 1843297)) (node (lf 8657969217) (lf 7231952413996934955016) (lf 8657969217) (lf 8657969217))))) (node (node (node (node (lf 155659) (lf 3318163) (lf 801717702841630732) (lf 155659)) (node (lf 8117288054694580748428) (lf 1008901984982138926) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 139101174472861) (lf 8264979100320919928860) (lf 139101174472861) (lf 139101174472861)) (node (lf 1925351) (lf 945832893937762316) (lf 1925351) (lf 1925351))) (node (node (lf 10268778629) (lf 3440955) (lf 7305739396888977145876) (lf 10268778629)) (node (lf 10847144912193109418018) (lf 981897979403911246) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 8486466154191170060422) (lf 1080981565829988396) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16846250155) (lf 122610311200804) (lf 16846250155) (lf 16846250155))) (node (node (lf 9346855575561) (lf 3285391) (lf 1099005860212703268) (lf 9346855575561)) (node (lf 131954281660560) (lf 1116971880478507024) (lf 131954281660560) (lf 131954281660560)) (node (lf 16309182611) (lf 1135017070146060352) (lf 16309182611) (lf 16309182611)) (node (lf 1135043461982863588) (lf 882810542673657912) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 31338296188937) (lf 878307490654584856) (lf 8117450201319434911804) (lf 31338296188937)) (node (lf 66524816023607) (lf 1116976278525018136) (lf 66524816023607) (lf 66524816023607)) (node (lf 9224371956933029675210) (lf 9150666047623862812768) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 14020088513050675216444) (lf 1044957723190165586) (lf 14020088513050675216444) (lf 14020088513050675216444)))) (node (node (node (lf 7158066364012550996100) (lf 3178773) (lf 6789203536828359393292) (lf 7158066364012550996100)) (node (lf 1564833) (lf 864793393975787578) (lf 1564833) (lf 1564833)) (node (lf 11806208975238779568160) (lf 1117002669220626460) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 6778560549) (lf 1004396185324437524) (lf 6778560549) (lf 6778560549))) (node (node (lf 10403029131) (lf 3293509) (lf 9002902902068126203924) (lf 10403029131)) (node (lf 1515657) (lf 1117012565295038554) (lf 1515657) (lf 1515657)) (node (lf 12175328519691862294538) (lf 8265105211006091182126) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 16175194343) (lf 1004413778718703654) (lf 16175194343) (lf 16175194343))) (node (node (lf 5570207763) (lf 3219847) (lf 9002812842170206535722) (lf 5570207763)) (node (lf 3825623061) (lf 900825488254566416) (lf 3825623061) (lf 3825623061)) (node (lf 2007189) (lf 9150666030031676768320) (lf 2007189) (lf 2007189)) (node (lf 2039929) (lf 882808887433527356) (lf 2039929) (lf 2039929))) (node (node (lf 10268876937) (lf 783715955829489692) (lf 10268876937) (lf 10268876937)) (node (lf 1116998273120780440) (lf 8855301930079440338968) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 15101305051) (lf 1004393985495842824) (lf 15101305051) (lf 15101305051)) (node (lf 1007735) (lf 9002641686692668473352) (lf 1007735) (lf 1007735)))) (node (node (node (lf 13221601413) (lf 3359007) (lf 9002857861673805905932) (lf 13221601413)) (node (lf 6509830173) (lf 981890282822516800) (lf 6509830173) (lf 6509830173)) (node (lf 1614019) (lf 9298275991627431346204) (lf 1614019) (lf 1614019)) (node (lf 15638257831) (lf 1004418175557320724) (lf 15638257831) (lf 15638257831))) (node (node (lf 9887652997286160605194) (lf 3342673) (lf 990885382684229668) (lf 9887652997286160605194)) (node (lf 1053944578863022218) (lf 684626311150501904) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 120959836651660) (lf 1135017069474971702) (lf 120959836651660) (lf 120959836651660)) (node (lf 2105585) (lf 882798991828877354) (lf 2105585) (lf 2105585))) (node (node (lf 1946361877) (lf 113260637044803) (lf 9002920928561263624234) (lf 1946361877)) (node (lf 7852236821) (lf 8265069165716397735952) (lf 7852236821) (lf 7852236821)) (node (lf 9076798001593970114710) (lf 1117012567778066522) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 141303956283577) (lf 909834889686761540) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 14698127515) (lf 1080971123422527516) (lf 14698127515) (lf 14698127515)) (node (lf 138001260109995) (lf 8265105198911463276568) (lf 138001260109995) (lf 138001260109995)) (node (lf 1810589) (lf 1004423672310235144) (lf 1810589) (lf 1810589)) (node (lf 1958111) (lf 6567788562548890320904) (lf 1958111) (lf 1958111)))) (node (node (node (lf 11208417415) (lf 3391789) (lf 6789149498030877360148) (lf 11208417415)) (node (lf 15101075617) (lf 119860190797914) (lf 15101075617) (lf 15101075617)) (node (lf 12027736550504854511682) (lf 1008911876090232876) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 16712016101) (lf 101159298072612) (lf 16712016101) (lf 16712016101))) (node (node (lf 3154239499) (lf 3277149) (lf 1098979471933243428) (lf 3154239499)) (node (lf 11745452175) (lf 900805697044971536) (lf 11745452175) (lf 11745452175)) (node (lf 7584096273) (lf 981894682412531770) (lf 7584096273) (lf 7584096273)) (node (lf 9224480056519836713138) (lf 860288695843356722) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 3691175955) (lf 963877532305375248) (lf 7231970454783723536440) (lf 3691175955)) (node (lf 135802102669491) (lf 702645107706527768) (lf 135802102669491) (lf 135802102669491)) (node (lf 15101141145) (lf 9150666037728258162766) (lf 15101141145) (lf 15101141145)) (node (lf 16980599019) (lf 1044943978019749958) (lf 16980599019) (lf 16980599019))) (node (node (lf 85837127663781805736280084) (lf 123158389325868) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 33539064438813) (lf 963856087935975452) (lf 33539064438813) (lf 33539064438813)) (node (lf 843877) (lf 1004396184787566604) (lf 843877) (lf 843877)) (node (lf 17249050849) (lf 8560136001704948105224) (lf 17249050849) (lf 17249050849))))) (node (node (node (node (lf 1204357) (lf 3211529) (lf 990868890009763852) (lf 1204357)) (node (lf 8117414157133615890572) (lf 1135002774548742190) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 1135012671898730652) (lf 900825489059872796) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 1990891) (lf 1004423672578670604) (lf 1990891) (lf 1990891))) (node (node (lf 13490069641) (lf 3350935) (lf 8560117993903508357140) (lf 13490069641)) (node (lf 12282355879) (lf 1117005970372755534) (lf 12282355879) (lf 12282355879)) (node (lf 110514274869385) (lf 1080987063388209196) (lf 110514274869385) (lf 110514274869385)) (node (lf 2072811) (lf 134153237332004) (lf 2072811) (lf 2072811))) (node (node (lf 1140957193) (lf 3506545) (lf 6789203551122010554406) (lf 1140957193)) (node (lf 3959840787) (lf 9150368766067990708240) (lf 3959840787) (lf 3959840787)) (node (lf 1728709) (lf 9150512907644345892928) (lf 1728709) (lf 1728709)) (node (lf 8121147447) (lf 1004411580903374904) (lf 8121147447) (lf 8121147447))) (node (node (lf 10330428896601853558792) (lf 963877532842246168) (lf 8117477222917199183932) (lf 10330428896601853558792)) (node (lf 8120639513) (lf 900819991233216536) (lf 8120639513) (lf 8120639513)) (node (lf 9224371956382669815962) (lf 122605479125012) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 16980599005) (lf 1098999263142862940) (lf 16980599005) (lf 16980599005)))) (node (node (node (lf 2483101701) (lf 3375385) (lf 6936804511016068513804) (lf 2483101701)) (node (lf 1564827) (lf 927843788759089210) (lf 1564827) (lf 1564827)) (node (lf 11806492703664705568800) (lf 8855364982673246896156) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 2007269) (lf 860288693830090772) (lf 2007269) (lf 2007269))) (node (node (lf 13624270987) (lf 3227975) (lf 9003056024455457079316) (lf 13624270987)) (node (lf 1400875) (lf 1080987066810892384) (lf 1400875) (lf 1400875)) (node (lf 13893197963) (lf 900825490804703286) (lf 13893197963) (lf 13893197963)) (node (lf 16040943791) (lf 1044957720237375526) (lf 16040943791) (lf 16040943791))) (node (node (lf 10134659219) (lf 3441021) (lf 8117396148228301717546) (lf 10134659219)) (node (lf 7852236851) (lf 8855301925681393827856) (lf 7852236851) (lf 7852236851)) (node (lf 1098999269451923604) (lf 981897981886939214) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 113643749955258445950943288) (lf 1004411581171810364) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 12416393353) (lf 878307490923020316) (lf 12416393353) (lf 12416393353)) (node (lf 67623924883483) (lf 963880281621315608) (lf 67623924883483) (lf 67623924883483)) (node (lf 16980353243) (lf 1004400582565707784) (lf 16980353243) (lf 16980353243)) (node (lf 2105595) (lf 6936642379230459625480) (lf 2105595) (lf 2105595)))) (node (node (node (lf 1006706695) (lf 3522847) (lf 765693303332306964) (lf 1006706695)) (node (lf 4362346513) (lf 1080969474624847936) (lf 4362346513) (lf 4362346513)) (node (lf 1613893) (lf 109963377033260) (lf 1613893) (lf 1613893)) (node (lf 16577781927) (lf 1044916484390510612) (lf 16577781927) (lf 16577781927))) (node (node (lf 9731940491) (lf 3277139) (lf 846774590507466788) (lf 9731940491)) (node (lf 33538124898317) (lf 7600743184681767469072) (lf 33538124898317) (lf 33538124898317)) (node (lf 131405532717255) (lf 9150566945342316298294) (lf 131405532717255) (lf 131405532717255)) (node (lf 7986896979) (lf 1004411579963850794) (lf 7986896979) (lf 7986896979))) (node (node (lf 10268876947) (lf 878285499884830736) (lf 8117396152626348228658) (lf 10268876947)) (node (lf 11363716797751540088852) (lf 8855401004873196158992) (lf 11363716797751540088852) (lf 11363716797751540088852)) (node (lf 1761433) (lf 1135030264822464608) (lf 1761433) (lf 1761433)) (node (lf 17249018041) (lf 990899676537126980) (lf 17249018041) (lf 17249018041))) (node (node (lf 14698111115) (lf 95668450738220) (lf 14698111115) (lf 14698111115)) (node (lf 9224227824150620029098) (lf 8855419023669752184856) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 794719) (lf 1098983321566609416) (lf 794719) (lf 794719)) (node (lf 8658067577) (lf 6936741458422261956616) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 1122313) (lf 3408175) (lf 6936741465019331723284) (lf 1122313)) (node (lf 319523) (lf 123158725681248) (lf 319523) (lf 319523)) (node (lf 118211393167559) (lf 113263120072748) (lf 118211393167559) (lf 118211393167559)) (node (lf 9150666052579048063176) (lf 122608163455012) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 5301985295) (lf 3440993) (lf 990895278289027108) (lf 5301985295)) (node (lf 131403384971431) (lf 8264843985735028801552) (lf 131403384971431) (lf 131403384971431)) (node (lf 184725470445584) (lf 1135017069743407162) (lf 184725470445584) (lf 184725470445584)) (node (lf 68727597867109) (lf 1004406082942500914) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 12282175639) (lf 1080971122617221136) (lf 8117414170323392626744) (lf 12282175639)) (node (lf 135801968418983) (lf 8043483061248158040088) (lf 135801968418983) (lf 135801968418983)) (node (lf 51133398278219) (lf 9298140915524447191126) (lf 51133398278219) (lf 51133398278219)) (node (lf 16846315707) (lf 1099000917913403462) (lf 16846315707) (lf 16846315707))) (node (node (lf 86322065875085) (lf 136352529055788) (lf 86322065875085) (lf 86322065875085)) (node (lf 4362575901) (lf 1116978477548273692) (lf 4362575901) (lf 4362575901)) (node (lf 942183) (lf 1004403881369075724) (lf 942183) (lf 942183)) (node (lf 17249018049) (lf 666609713080860684) (lf 17249018049) (lf 17249018049))))) (node (node (node (node (lf 1204359) (lf 3178765) (lf 6789149493632830849036) (lf 1204359)) (node (lf 221207) (lf 109963377926198) (lf 221207) (lf 221207)) (node (lf 516155) (lf 8855301932278463594524) (lf 516155) (lf 516155)) (node (lf 1990819) (lf 1098983321835044876) (lf 1990819) (lf 1990819))) (node (node (lf 1812045835) (lf 3473729) (lf 7453331363877431509012) (lf 1812045835)) (node (lf 15503646887) (lf 1080981571400237142) (lf 15503646887) (lf 15503646887)) (node (lf 13490495625) (lf 1135039055815114796) (lf 13490495625) (lf 13490495625)) (node (lf 2072805) (lf 860285396503117862) (lf 2072805) (lf 2072805))) (node (node (lf 9731956873) (lf 3252619) (lf 7231952430489609371686) (lf 9731956873)) (node (lf 133602945163411) (lf 8264961079325340647440) (lf 133602945163411) (lf 133602945163411)) (node (lf 16443400389) (lf 8855401031261475225664) (lf 16443400389) (lf 16443400389)) (node (lf 16712130775) (lf 1004423675531460664) (lf 16712130775) (lf 16712130775))) (node (node (lf 101715094462613) (lf 1116982327987077144) (lf 9003002003250161090620) (lf 101715094462613)) (node (lf 136902151184567) (lf 8855256894083166552088) (lf 136902151184567) (lf 136902151184567)) (node (lf 68725718605853) (lf 120959097626716) (lf 68725718605853) (lf 68725718605853)) (node (lf 17249050845) (lf 1099005867393450088) (lf 17249050845) (lf 17249050845)))) (node (node (node (lf 4630618117) (lf 3522841) (lf 8117396131735627300876) (lf 4630618117)) (node (lf 1826967) (lf 1080966176089964602) (lf 1826967) (lf 1826967)) (node (lf 17248559293) (lf 8265123215508996046876) (lf 17248559293) (lf 17248559293)) (node (lf 7986815079) (lf 1004406080929234964) (lf 7986815079) (lf 7986815079))) (node (node (lf 7453250302387237781643) (lf 3162443) (lf 882796790993436708) (lf 7453250302387237781643)) (node (lf 58827831894059) (lf 1135030262339436640) (lf 58827831894059) (lf 58827831894059)) (node (lf 14832722117) (lf 8855301946572114755638) (lf 14832722117) (lf 14832722117)) (node (lf 8855513644349823500462) (lf 860285396771553322) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 12013723795) (lf 3383707) (lf 7453331375972059414570) (lf 12013723795)) (node (lf 4094107685) (lf 963880281084444688) (lf 4094107685) (lf 4094107685)) (node (lf 12618104422856248672278) (lf 1135020369217814606) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 13872528070710125199416) (lf 1004423675799896124) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 6107144219) (lf 109964250284060) (lf 6107144219) (lf 6107144219)) (node (lf 94905178124558541550600218) (lf 1117002668952191000) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 139103053766813) (lf 1004406080123928584) (lf 139103053766813) (lf 139103053766813)) (node (lf 2105535) (lf 747672307484622856) (lf 2105535) (lf 2105535)))) (node (node (node (lf 2617368583) (lf 3309861) (lf 882786895388770324) (lf 2617368583)) (node (lf 10805813393) (lf 1135012670153392192) (lf 10805813393) (lf 10805813393)) (node (lf 1459221259480481796) (lf 109963645501484) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 66528037642343) (lf 1099000914557960212) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 10537279629) (lf 3424599) (lf 1098976173398310948) (lf 10537279629)) (node (lf 1351112876580225036) (lf 8855121781696298680336) (lf 1351112876580225036) (lf 1351112876580225036)) (node (lf 1071978770998051014) (lf 7600923351756606799930) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 16846332147) (lf 990885382885965866) (lf 16846332147) (lf 16846332147))) (node (node (lf 10268876933) (lf 783715955024183312) (lf 8117414167024857743410) (lf 10268876933)) (node (lf 31339772698647) (lf 9150566924451595370512) (lf 31339772698647) (lf 31339772698647)) (node (lf 16711868569) (lf 8043744299713359953998) (lf 16711868569) (lf 16711868569)) (node (lf 8389615731) (lf 1044957722250641476) (lf 8389615731) (lf 8389615731))) (node (node (lf 51129237069837) (lf 102259078152236) (lf 51129237069837) (lf 51129237069837)) (node (lf 1548349) (lf 9150593950447406153752) (lf 1548349) (lf 1548349)) (node (lf 1843423) (lf 666609717040283660) (lf 1843423) (lf 1843423)) (node (lf 8658034801) (lf 7231925392399170682888) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 9739988966106397196292) (lf 3424565) (lf 9002776801278559600660) (lf 9739988966106397196292)) (node (lf 1466531) (lf 131954818703472) (lf 1466531) (lf 1466531)) (node (lf 118210990497927) (lf 131954818023468) (lf 118210990497927) (lf 118210990497927)) (node (lf 7181262891) (lf 108864469516324) (lf 7181262891) (lf 7181262891))) (node (node (lf 13892722831) (lf 3162467) (lf 909834881834975268) (lf 13892722831)) (node (lf 1433745) (lf 819734300642869264) (lf 1433745) (lf 1433745)) (node (lf 12470404365078690807826) (lf 9150593969139103825978) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 13724936103172250681444) (lf 1004423675128807474) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 14429642887) (lf 878287699444989976) (lf 8117450199120411656248) (lf 14429642887)) (node (lf 9076653869361651925142) (lf 9297861658262689251352) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 51133398212635) (lf 9150666042126304673878) (lf 51133398212635) (lf 51133398212635)) (node (lf 9298289549712696230074) (lf 1044946177043005514) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 103914654638229) (lf 837765199141748782) (lf 103914654638229) (lf 103914654638229)) (node (lf 68723839311901) (lf 7084369465202851627036) (lf 68723839311901) (lf 68723839311901)) (node (lf 876579) (lf 882782499154460684) (lf 876579) (lf 876579)) (node (lf 3162371) (lf 6936642381429482881036) (lf 3162371) (lf 3162371)))))) (node (node (node (node (node (lf 286725) (lf 3260675) (lf 8559955859918876213260) (lf 286725)) (node (lf 121508719730837) (lf 927837191689322542) (lf 121508719730837) (lf 121508719730837)) (node (lf 106115557187741) (lf 7084387479601361141788) (lf 106115557187741) (lf 106115557187741)) (node (lf 1990885) (lf 909832137485139980) (lf 1990885) (lf 1990885))) (node (node (lf 10268778631) (lf 3522871) (lf 9002812830075578630164) (lf 10268778631)) (node (lf 30239724199943) (lf 138551887888451) (lf 30239724199943) (lf 30239724199943)) (node (lf 8486466157489772093634) (lf 1080977167783411756) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 16040943819) (lf 122609103093796) (lf 16040943819) (lf 16040943819))) (node (node (lf 13892968591) (lf 3211625) (lf 1098989367538040868) (lf 13892968591)) (node (lf 1974465) (lf 981863889644126224) (lf 1974465) (lf 1974465)) (node (lf 14430134419) (lf 1008916280579457088) (lf 14430134419) (lf 14430134419)) (node (lf 16980582645) (lf 1099000916571226162) (lf 16980582645) (lf 16980582645))) (node (node (lf 31337759301641) (lf 878301993096364056) (lf 9002956965054864048184) (lf 31337759301641)) (node (lf 3825655833) (lf 981868287690637336) (lf 3825655833) (lf 3825655833)) (node (lf 138003542139083) (lf 9150666044325327929434) (lf 138003542139083) (lf 138003542139083)) (node (lf 14020102025499227619388) (lf 990907373118521426) (lf 14020102025499227619388) (lf 14020102025499227619388)))) (node (node (node (lf 1597579) (lf 3326221) (lf 7453250294686092181516) (lf 1597579)) (node (lf 1319067) (lf 1116992774085738550) (lf 1319067) (lf 1319067)) (node (lf 1564855) (lf 981894680399265820) (lf 1564855) (lf 1564855)) (node (lf 7047258149) (lf 860278798225293332) (lf 7047258149) (lf 7047258149))) (node (node (lf 5033385995) (lf 3195205) (lf 7453367392674450538516) (lf 5033385995)) (node (lf 1908903) (lf 1008926176385433690) (lf 1908903) (lf 1908903)) (node (lf 12175328519692063694914) (lf 1117002670428586030) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 7449960527) (lf 1004410480183771174) (lf 7449960527) (lf 7449960527))) (node (node (lf 720655664502898824) (lf 3506553) (lf 6789203553321033809962) (lf 720655664502898824)) (node (lf 8929061901273685835922) (lf 8264979093723850162192) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1810581) (lf 8855446067257749012544) (lf 1810581) (lf 1810581)) (node (lf 16577781943) (lf 1098979471933562936) (lf 16577781943) (lf 16577781943))) (node (node (lf 101715631349909) (lf 1135014318682636312) (lf 101715631349909) (lf 101715631349909)) (node (lf 16711688377) (lf 7896071238244798824472) (lf 16711688377) (lf 16711688377)) (node (lf 1567320846287716380) (lf 1004384089891045384) (lf 1567320846287716380) (lf 1567320846287716380)) (node (lf 9445872513900345000124) (lf 6936606350433440595976) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 10000343173) (lf 3473693) (lf 7453331359479384997900) (lf 10000343173)) (node (lf 2214830105) (lf 927847087293972544) (lf 2214830105) (lf 2214830105)) (node (lf 581699) (lf 9298167905236374257692) (lf 581699) (lf 581699)) (node (lf 16040927463) (lf 909808494965243924) (lf 16040927463) (lf 16040927463))) (node (node (lf 24740957888517) (lf 3211601) (lf 846770192460890148) (lf 24740957888517)) (node (lf 837765199679471754) (lf 1135043456478969976) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 1810629) (lf 1008916279908368438) (lf 1810629) (lf 1810629)) (node (lf 16175194345) (lf 860290894329774122) (lf 16175194345) (lf 16175194345))) (node (node (lf 7748434236364146507923) (lf 89620667195420) (lf 7453367404769078444074) (lf 7748434236364146507923)) (node (lf 7852204053) (lf 1135017066924834832) (lf 7852204053) (lf 7852204053)) (node (lf 14430036119) (lf 1135024767264325718) (lf 14430036119) (lf 14430036119)) (node (lf 16712130745) (lf 1099000917242314812) (lf 16712130745) (lf 16712130745))) (node (node (lf 10537361555) (lf 1008895937198424092) (lf 10537361555) (lf 10537361555)) (node (lf 138001394393259) (lf 9150512885654113337368) (lf 138001394393259) (lf 138001394393259)) (node (lf 15101304989) (lf 1004418174752014344) (lf 15101304989) (lf 15101304989)) (node (lf 2023663) (lf 882780298319003656) (lf 2023663) (lf 2023663)))) (node (node (node (lf 13355786375) (lf 3326247) (lf 1044916484390027284) (lf 13355786375)) (node (lf 15100813465) (lf 119860189937699) (lf 15100813465) (lf 15100813465)) (node (lf 1613957) (lf 109964048203820) (lf 1613957) (lf 1613957)) (node (lf 1621361844068098148) (lf 122606955348004) (lf 1621361844068098148) (lf 1621361844068098148))) (node (node (lf 1140973575) (lf 3490139) (lf 945857082320945188) (lf 1140973575)) (node (lf 11142328850567594852366) (lf 6715317483540607893520) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 7584096335) (lf 9150449853951027707962) (lf 7584096335) (lf 7584096335)) (node (lf 16846315731) (lf 1098983323848310826) (lf 16846315731) (lf 16846315731))) (node (node (lf 1677910023) (lf 109962102702096) (lf 9002920932959310135346) (lf 1677910023)) (node (lf 93696104730989123407757334) (lf 9150666003643397701648) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1646745) (lf 9150566958536455831630) (lf 1646745) (lf 1646745)) (node (lf 8255266875) (lf 1004418178912763974) (lf 8255266875) (lf 8255266875))) (node (node (lf 51131384569869) (lf 117658683621420) (lf 51131384569869) (lf 51131384569869)) (node (lf 4094124077) (lf 864776894657429532) (lf 4094124077) (lf 4094124077)) (node (lf 8657838173) (lf 1004393985764278284) (lf 8657838173) (lf 8657838173)) (node (lf 8657838145) (lf 9002839845076273135624) (lf 8657838145) (lf 8657838145))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3326211) (lf 828739301008506892) (lf 77978150488493595035746308)) (node (lf 8117414157133615939732) (lf 1080959579020197934) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 105565801365660) (lf 8855274910680699322396) (lf 105565801365660) (lf 105565801365660)) (node (lf 1990887) (lf 1004418175020449804) (lf 1990887) (lf 1990887))) (node (node (lf 13490004101) (lf 3473723) (lf 7453313349478921994260) (lf 13490004101)) (node (lf 10847144907794593103878) (lf 1008919577168183374) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 8486466157489704943750) (lf 1008926169741606956) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 15772246187) (lf 127556167467044) (lf 15772246187) (lf 15772246187))) (node (node (lf 1140973581) (lf 3375473) (lf 6789167522324991524902) (lf 1140973581)) (node (lf 1466419) (lf 1134986279256424464) (lf 1466419) (lf 1466419)) (node (lf 133605092909203) (lf 8043708263219759530048) (lf 133605092909203) (lf 133605092909203)) (node (lf 2023543) (lf 882806688410271800) (lf 2023543) (lf 2023543))) (node (node (lf 84626873552489231146975240) (lf 109962102767640) (lf 8560172059089269456956) (lf 84626873552489231146975240)) (node (lf 66524279136281) (lf 1134990677302935576) (lf 66524279136281) (lf 66524279136281)) (node (lf 8191345281055680184474) (lf 9298240000213807661152) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 14020102025498824769596) (lf 1098993765584724050) (lf 14020102025498824769596) (lf 14020102025498824769596)))) (node (node (node (lf 1089541) (lf 3195157) (lf 6936777489418304241676) (lf 1089541)) (node (lf 1826977) (lf 878307492936286266) (lf 1826977) (lf 1826977)) (node (lf 11806492703664705601592) (lf 1135017067730141212) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 1908965) (lf 860285395295158292) (lf 1908965) (lf 1908965))) (node (node (lf 11476770955) (lf 3342661) (lf 9002920916466635718676) (lf 11476770955)) (node (lf 1908921) (lf 1117012567442522202) (lf 1908921) (lf 1908921)) (node (lf 99740291233317385788735498) (lf 8855446057362144362542) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16175194319) (lf 945847187588923430) (lf 16175194319) (lf 16175194319))) (node (node (lf 5570224147) (lf 3375485) (lf 6936804527508742930474) (lf 5570224147)) (node (lf 7852204083) (lf 7600923328666862616592) (lf 7852204083) (lf 7852204083)) (node (lf 14832672917) (lf 9298239982621621616704) (lf 14832672917) (lf 14832672917)) (node (lf 66528440393833) (lf 1004410481660166204) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 12416393365) (lf 819744752848519196) (lf 12416393365) (lf 12416393365)) (node (lf 33539064487979) (lf 9150449835259330035736) (lf 33539064487979) (lf 33539064487979)) (node (lf 139103322218715) (lf 860280996443275272) (lf 139103322218715) (lf 139103322218715)) (node (lf 1007727) (lf 666607514057605128) (lf 1007727) (lf 1007727)))) (node (node (node (lf 13221666949) (lf 3408159) (lf 8117450174931155845132) (lf 13221666949)) (node (lf 2214797329) (lf 981891934036115520) (lf 2214797329) (lf 2214797329)) (node (lf 1630403) (lf 837765192095219756) (lf 1630403) (lf 1630403)) (node (lf 16040911047) (lf 990873288056496148) (lf 16040911047) (lf 16040911047))) (node (node (lf 9887652997285959254020) (lf 3162451) (lf 1044928579017981988) (lf 9887652997285959254020)) (node (lf 8633913991695749628042) (lf 6715299469142098378768) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1695823) (lf 8265069186607118663734) (lf 1695823) (lf 1695823)) (node (lf 1990771) (lf 1004410480452206634) (lf 1990771) (lf 1990771))) (node (node (lf 1677893637) (lf 119857706909763) (lf 6936804531906789441586) (lf 1677893637)) (node (lf 7852040213) (lf 9150512881256066826256) (lf 7852040213) (lf 7852040213)) (node (lf 1843415) (lf 1135026966287581274) (lf 1843415) (lf 1843415)) (node (lf 16712114409) (lf 909834883244310596) (lf 16712114409) (lf 16712114409))) (node (node (lf 12550627475) (lf 1116999920441557020) (lf 12550627475) (lf 12550627475)) (node (lf 138001260109979) (lf 8855401009271242670104) (lf 138001260109979) (lf 138001260109979)) (node (lf 16980353181) (lf 1044940126038065160) (lf 16980353181) (lf 16980353181)) (node (lf 1958079) (lf 6936723444023752441864) (lf 1958079) (lf 1958079)))) (node (node (node (lf 13355901063) (lf 3457325) (lf 6936723450620822208532) (lf 13355901063)) (node (lf 8265006124671490523280) (lf 123158724870179) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 12027664488512300269574) (lf 1080969471201902636) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 16712081641) (lf 105015708942372) (lf 16712081641) (lf 16712081641))) (node (node (lf 5301723147) (lf 3318163) (lf 882808885621522468) (lf 5301723147)) (node (lf 16040452267) (lf 7600761199080276983824) (lf 16040452267) (lf 16040452267)) (node (lf 184725470445646) (lf 1008916280176803898) (lf 184725470445646) (lf 184725470445646)) (node (lf 2007157) (lf 1004403883919212594) (lf 2007157) (lf 2007157))) (node (node (lf 5838921751) (lf 981874338628845584) (lf 7305757431078695960632) (lf 5838921751)) (node (lf 101717107859607) (lf 6715317487938654404632) (lf 101717107859607) (lf 101717107859607)) (node (lf 16711950489) (lf 9298239990318203011150) (lf 16711950489) (lf 16711950489)) (node (lf 16980599003) (lf 1044957722384859206) (lf 16980599003) (lf 16980599003))) (node (node (lf 85837127663781805736280076) (lf 131952334995500) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 68723570860077) (lf 981870486713892892) (lf 68723570860077) (lf 68723570860077)) (node (lf 876645) (lf 860285394758287372) (lf 876645) (lf 876645)) (node (lf 17249050817) (lf 9002857859474782650376) (lf 17249050817) (lf 17249050817))))) (node (node (node (node (lf 1335429) (lf 3227913) (lf 1044912086343516172) (lf 1335429)) (node (lf 270363) (lf 837769597188259894) (lf 270363) (lf 270363)) (node (lf 138551150198940) (lf 7600923335263932383260) (lf 138551150198940) (lf 138551150198940)) (node (lf 1925315) (lf 1044940126306500620) (lf 1925315) (lf 1925315))) (node (node (lf 13490135177) (lf 3375425) (lf 9002839851673342902292) (lf 13490135177)) (node (lf 11745419399) (lf 1135020366734786638) (lf 11745419399) (lf 11745419399)) (node (lf 15638012103) (lf 1117015860944044076) (lf 15638012103) (lf 15638012103)) (node (lf 16980517093) (lf 134148203995172) (lf 16980517093) (lf 16980517093))) (node (node (lf 2214731789) (lf 3539313) (lf 6936777503711955402790) (lf 2214731789)) (node (lf 32439284424723) (lf 7084369458605781860368) (lf 32439284424723) (lf 32439284424723)) (node (lf 2007251) (lf 9298086860234290741312) (lf 2007251) (lf 2007251)) (node (lf 7986667575) (lf 1004413779926663224) (lf 7986667575) (lf 7986667575))) (node (node (lf 10330428900450345598984) (lf 981891931351760920) (lf 8560199080687033729084) (lf 10330428900450345598984)) (node (lf 66524816023577) (lf 7600878297068635340824) (lf 66524816023577) (lf 66524816023577)) (node (lf 1810525) (lf 14965792804) (lf 1810525) (lf 1810525)) (node (lf 16980598973) (lf 1099000919389798492) (lf 16980598973) (lf 16980598973)))) (node (node (node (lf 4630585349) (lf 3408153) (lf 7231952416195958210572) (lf 4630585349)) (node (lf 1826971) (lf 963872585778118714) (lf 1826971) (lf 1826971)) (node (lf 12953559225) (lf 8265105201110486532124) (lf 12953559225) (lf 12953559225)) (node (lf 1876165) (lf 1004403881905946644) (lf 1876165) (lf 1876165))) (node (node (lf 11476885643) (lf 3260743) (lf 765703198936973348) (lf 11476885643)) (node (lf 32438747504683) (lf 1080987068958376032) (lf 32438747504683) (lf 32438747504683)) (node (lf 15772377291) (lf 7600923349557583544374) (lf 15772377291) (lf 15772377291)) (node (lf 16040911055) (lf 1098983323579875366) (lf 16040911055) (lf 16040911055))) (node (node (lf 10403094675) (lf 3506557) (lf 8560118005998136262698) (lf 10403094675)) (node (lf 3422855189) (lf 9150449830861283524624) (lf 3422855189) (lf 3422855189)) (node (lf 1761367) (lf 1008919579651211342) (lf 1761367) (lf 1761367)) (node (lf 13872528070710259515448) (lf 1004413780195098684) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 6789122479188201341064) (lf 109961632047132) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 94902964506261946789871642) (lf 981894680130830360) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 14832853149) (lf 860288693024784392) (lf 14832853149) (lf 14832853149)) (node (lf 2105591) (lf 7231790284410349322248) (lf 2105591) (lf 2105591)))) (node (node (node (lf 1543577607) (lf 3178789) (lf 801722100888141844) (lf 1543577607)) (node (lf 6509830161) (lf 1080971125838446656) (lf 6509830161) (lf 6509830161)) (node (lf 178127595151426) (lf 1008906378532012076) (lf 178127595151426) (lf 178127595151426)) (node (lf 15503777959) (lf 1044957719029415956) (lf 15503777959) (lf 15503777959))) (node (node (lf 10537246859) (lf 3293523) (lf 882803388063301668) (lf 10537246859)) (node (lf 33538124849165) (lf 7895891089861657165840) (lf 33538124849165) (lf 33538124849165)) (node (lf 113813078204559) (lf 9150593966940080570422) (lf 113813078204559) (lf 113813078204559)) (node (lf 8255332435) (lf 909832139498405930) (lf 8255332435) (lf 8255332435))) (node (node (lf 10537312403) (lf 734172510832263184) (lf 8560118010396182773810) (lf 10537312403)) (node (lf 11363716799950965997588) (lf 9298122862643030704144) (lf 11363716799950965997588) (lf 11363716799950965997588)) (node (lf 15101255881) (lf 1117024662405972080) (lf 15101255881) (lf 15101255881)) (node (lf 16712016057) (lf 1004423676336767044) (lf 16712016057) (lf 16712016057))) (node (node (lf 14698373275) (lf 100066497314860) (lf 14698373275) (lf 14698373275)) (node (lf 9224227824150620029082) (lf 9150566928849641881624) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 778331) (lf 1098953083654496264) (lf 778331) (lf 778331)) (node (lf 8658067569) (lf 7453250292487068925960) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 13745036271623) (lf 3457327) (lf 7231889370199221420052) (lf 13745036271623)) (node (lf 352291) (lf 131954818023459) (lf 352291) (lf 352291)) (node (lf 127007486189767) (lf 117661166649388) (lf 127007486189767) (lf 127007486189767)) (node (lf 1925227) (lf 107764957872164) (lf 1925227) (lf 1925227))) (node (node (lf 9731956875) (lf 3490145) (lf 1044938474622779428) (lf 9731956875)) (node (lf 131403384971407) (lf 8855139796094808195088) (lf 131403384971407) (lf 131403384971407)) (node (lf 1728595) (lf 9150512904345811009594) (lf 1728595) (lf 1728595)) (node (lf 8389599349) (lf 882810542271004722) (lf 8389599349) (lf 8389599349))) (node (node (lf 12282159251) (lf 1116982327450206224) (lf 8560136028093227171896) (lf 12282159251)) (node (lf 135801968418967) (lf 8264843990133075312664) (lf 135801968418967) (lf 135801968418967)) (node (lf 67626206978131) (lf 8855446079352376918102) (lf 67626206978131) (lf 67626206978131)) (node (lf 16846250203) (lf 945866978798223434) (lf 16846250203) (lf 16846250203))) (node (node (lf 103914386186389) (lf 138549404860460) (lf 103914386186389) (lf 103914386186389)) (node (lf 8389140541) (lf 1134992876326191132) (lf 8389140541) (lf 8389140541)) (node (lf 843843) (lf 860290892316508172) (lf 843843) (lf 843843)) (node (lf 17248952545) (lf 6124985642184786214924) (lf 17248952545) (lf 17248952545))))) (node (node (node (node (lf 1335431) (lf 3195149) (lf 6936723446222775697420) (lf 1335431)) (node (lf 221199) (lf 109964250497078) (lf 221199) (lf 221199)) (node (lf 516151) (lf 9150449837458353291292) (lf 516151) (lf 516151)) (node (lf 8929278100447367282850) (lf 1098955282677751820) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 2885787659) (lf 3506497) (lf 7748479269057321205780) (lf 2885787659)) (node (lf 15503515783) (lf 1117010368419266646) (lf 15503515783) (lf 15503515783)) (node (lf 15638012041) (lf 900825490267832366) (lf 15638012041) (lf 15638012041)) (node (lf 138554573144292) (lf 1004400584578973734) (lf 138554573144292) (lf 138554573144292))) (node (node (lf 88520417976457) (lf 3375481) (lf 7305739406784581795878) (lf 88520417976457)) (node (lf 837769598262853778) (lf 9150404794865009737744) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 14161584277) (lf 9298122889031309770816) (lf 14161584277) (lf 14161584277)) (node (lf 16712130743) (lf 1044940129259290680) (lf 16712130743) (lf 16712130743))) (node (node (lf 10268893333) (lf 1116999920173121560) (lf 9003056046445689634876) (lf 10268893333)) (node (lf 12416639129) (lf 9150404799263056248856) (lf 12416639129) (lf 12416639129)) (node (lf 68725987057693) (lf 127558314950719) (lf 68725987057693) (lf 68725987057693)) (node (lf 17249050813) (lf 5460866824533992112136) (lf 17249050813) (lf 17249050813)))) (node (node (node (lf 2483200005) (lf 3244315) (lf 8560117989505461846028) (lf 2483200005)) (node (lf 1564815) (lf 1116994973108994106) (lf 1564815) (lf 1564815)) (node (lf 12953526433) (lf 8855419025868775440412) (lf 12953526433) (lf 12953526433)) (node (lf 7047274567) (lf 882810540257738772) (lf 7047274567) (lf 7047274567))) (node (node (lf 1155085) (lf 3195211) (lf 909818389160312868) (lf 1155085)) (node (lf 58827026554891) (lf 1135030264486920288) (lf 58827026554891) (lf 58827026554891)) (node (lf 1663173) (lf 9150449851752004452406) (lf 1663173) (lf 1663173)) (node (lf 1974385) (lf 1004400584847409194) (lf 1974385) (lf 1974385))) (node (node (lf 14161207443) (lf 3408255) (lf 7748479281151949111338) (lf 14161207443)) (node (lf 4094107669) (lf 981894679593959440) (lf 4094107669) (lf 4094107669)) (node (lf 12618104422856248573974) (lf 981902379933450326) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 136905775554793) (lf 1044940129527726140) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 3959644179) (lf 927831143905607708) (lf 3959644179) (lf 3959644179)) (node (lf 103916399648939) (lf 1135017067461705752) (lf 103916399648939) (lf 103916399648939)) (node (lf 1843421) (lf 882810539452432392) (lf 1843421) (lf 1843421)) (node (lf 2056439) (lf 765686706262540296) (lf 2056439) (lf 2056439)))) (node (node (node (lf 4764852231) (lf 3326245) (lf 891794094777729044) (lf 4764852231)) (node (lf 12953329821) (lf 1135014321366990912) (lf 12953329821) (lf 12953329821)) (node (lf 1459221259480481796) (lf 927843783054671916) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 13282196226605860044900) (lf 105014500835364) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 10537246853) (lf 3490135) (lf 846777889042399268) (lf 10537246853)) (node (lf 1351112876580175884) (lf 9150269686876188377104) (lf 1351112876580175884) (lf 1351112876580175884)) (node (lf 999912930287337614) (lf 7896071256936496496698) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 16443662547) (lf 1004423674591936554) (lf 16443662547) (lf 16443662547))) (node (node (lf 10537312389) (lf 819744752043212816) (lf 8560136024794692288562) (lf 10537312389)) (node (lf 30239992635415) (lf 9298140877041540218896) (lf 30239992635415) (lf 30239992635415)) (node (lf 1843401) (lf 8265105228598277226574) (lf 1843401) (lf 1843401)) (node (lf 8389615723) (lf 1098986074036666436) (lf 8389615723) (lf 8389615723))) (node (node (lf 51129505521677) (lf 107214866432044) (lf 51129505521677) (lf 51129505521677)) (node (lf 4362575931) (lf 9298167903037351002136) (lf 4362575931) (lf 4362575931)) (node (lf 1827035) (lf 1004384090159480844) (lf 1827035) (lf 1827035)) (node (lf 8658034785) (lf 8560090965708674318344) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 1188959098322862084) (lf 3359031) (lf 6789203541226405904404) (lf 1188959098322862084)) (node (lf 3020201989) (lf 136352864952440) (lf 3020201989) (lf 3020201989)) (node (lf 127007083520135) (lf 136352864600108) (lf 127007083520135) (lf 127007083520135)) (node (lf 1958123) (lf 108858027065380) (lf 1958123) (lf 1958123))) (node (node (lf 11745222795) (lf 3195235) (lf 1044942872669356068) (lf 11745222795)) (node (lf 1974447) (lf 837748699420786704) (lf 1974447) (lf 1974447)) (node (lf 12470512451469747699730) (lf 9150666026733141884986) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 139104933028083) (lf 1044940128856637490) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 14429905047) (lf 89620398571544) (lf 8560172056890246201400) (lf 14429905047)) (node (lf 9076653869361651826838) (lf 819738698689380376) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 50033349713947) (lf 9298239994716249522262) (lf 50033349713947) (lf 50033349713947)) (node (lf 2072701) (lf 1044946171204460618) (lf 2072701) (lf 2072701))) (node (node (lf 103914654638221) (lf 864786796906020910) (lf 103914654638221) (lf 103914654638221)) (node (lf 4094009373) (lf 900819991501651996) (lf 4094009373) (lf 4094009373)) (node (lf 942147) (lf 1004410478438940684) (lf 942147) (lf 942147)) (node (lf 3187075) (lf 7231790286609372577804) (lf 3187075) (lf 3187075)))))))
set_option maxRecDepth 524288 in
private def p37419 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2082463c92d118d215649588548ffb24ac3fe48cf9256233a3d9c9450f65240e49f87b29203250c3d948ff92821eca47ec93b0f65180647f860090ab23f4300485392061802428c9010c0108964298224909b2154112483f90a20892407c84d0449071641f81c4801f203c007480b9016003a403c807001d2016402800e9003200400747fd8ffa003a1dbc41d076d0eee20e83ba877b10741de453d8bb214f229dc5d90a7514fe2ec853e8953112425444ad889212b2253c449094d140622585008bd317542f4527f84f649fa93dc25924f549ce2129272a3d3177c8f4525d88464972673c27b19cd497e212925ea4af037492b52178fce485a922c67d248948a63759228a3f711148fd51f984fa47e290ac41d2429483e223920ea437177c90d51e3884a478a8e4c5bd23910be621482f889cb178c27242c784f60b1a165c27b05950b2613d82c88b1b177c2c644bb88a212ea8e0c27d2381137e2f184de89bb178c26e44e38bc6138a1bdc42706f50dfe213837e8703109c1c043db884a0f6a1eac42507a90f4e21283d2854309e415042cd84f60b3218fc27d063d0c8e13e83228a23114c288448d889e12322a6c5e10a990de6213837886fb109c1be432784fa0c9a190c27d06410c9613e8324859f09ec167448f889e123a245c44f0915121e22784868913113c24444438846110a944c6af238d16562ef85948b23177c2c8458f8bbe163a2c9c5df0b2517ae2ee85eaa4fb113c93e525184f6494210ac27d042922f621388bca50f18c4386528591ea20e64928838909f213c11252838082117a46fc8f911bd220e4928882a50322b448d527f85da02cc16546558caa19343ac527d80e2195c24740ff820603fc016527b8baa1f9c2f44c899936139c64452798ede16f43d35277837607b2425c8a3109549b612c926ca4eb098c0db52738ee20f52355c6ad0d56187a938c42702ea0de2937c8f5124724944914f9fa4de49c40f281e71f3d49c67dc81e11f5549be7da8fa703c63faa631c2eb059130466318c1f18220f845fa526d8baa1f9c2f492192385339e228868f0c3d318e6738c7107c6318a935c04b23cd0f5e21283d6a4d3089c11881b6a4cf08bc11e81b6a4cb498412d8231041d498e32a86510fa1498612d81b699cf0fb41fc8ce6a4bf1dc41eb525d8fde110a92dc909103323bc40c525981d20ba292bc25d0816174492943d9884a0f6292ac4250ee20f62929c1cb0421494634780bb0599493e3ea86f70f1149363128662a4971ae435a861ea4932d8c0628c4488bb189422e5247884a1b7437083daa48b09dc05482c2915b23bc45652438c6a1e8c3865241915e20ce44a8832a47f1834307877ca47b1814303877ca477108c3fc826d088548e63fc85eaa46f1a9421080e905cd10ce3ec841b04b20fec21952358fb610c2919c76d0fd21f42918c44f0bc61784247522f81520b02916c263245703f40935229828a14421b2c41f06c9489e40a88a6a42f106c90b445b806e116a912c44f00d6041c247431d805a473418e837ca447225c439c93d10e54886116823f024d487e47988439266210a3b6c76d0ed6187a90ec6870d7913862f1810709c1486e3b985090b21486644f88f791f223da90bc259086948563b481c307751de621287790d561f42909c5df084a1dec3e852118e0e1e9a10ac6eb028a0c8a109c213044e0852907c64500c211ca906d1b1241701fc904c859102b24b440a5207914a1172902c10b00fd480e08a80caa403001c4524457888a115a22fc44508bd47fe07081f503f6090a08fc1ff023e0382406c8ad101a47f642e91b0917b1ca40bf837c850722f449588a4834b00f413b82d30c5a0a0a0cdc1a50336090a8fdc6290082117a8fcc6e90ef60c928fbc24d044a17a4426893d11e147d622586d1025a1402418c90d106147ce45e892b103947c639f87490fa147be0b58713032e1cec8f6c83b11f2249a8f5c87f127a247a8f4c76f0b21479e05780e0a3cb1d143a987d0a3c71de41ea51e1815e0bac16551df82c2008c09a812301c104d609b8135048547663318861a3b22182270c6bb09c147762f186bb09c946fe037802c917309f48df48678bc61382408c81110cd22c647788b88fff24ac45e40078ffe22c2000c0070002190414751db91624766495890490d324ac43448d5916622fa404c80911a9241e31f84709007200c48348b3900622ca431c92d10c5475e0d78160a3ab14ac80951d3925621828e8c6410cc520a64898828a39f05e40be802ca39b05ec0bb802ca39705cc0b8802ca3931dbc0e68590a38f177c25884e0a38b222449e892ea387106c21951c182720c8a65fc085011600b25cfc0c502312e4e5cf8cbf072a0e245c94cbf973e32fc1c38bae973f0e4c1c28391173d46fe09c86e1064546f61148231042146ee1158233042146e68c4834b21d146de1b483aca36309cc14151ad84f2183c18d82a0a35746b48d891aaa36b40bc8088339209946c68d890f9065645828d6d1ad06820ca419e90dca3671ef43da81cb07ad46c6197834521a946ae8d691aaa35f04e4016861b064946b68d683350696434a8d6d0ed066245628d5d0df229e0ce48bc51a987220e4c4cf51a780d201b41214459888a11628d2d1a5234e00c401a8ff4a34f46947d7803b1f3d46960198039007e3e828d1c2590861) (ReplayFast.packedGroup 6 0x4a8e9ad91aa994f1a7427084510eda1aec3cc92a2962b2cac34d85c9271a329c18685d10d2a097c3f7840d24ba46ec164821104260e6415182af038e0c7c9c78b15097e219c3e085330f4d4e3e64d8cb319fe336415b83e725df0c448944ca7a71a1a6c2e4825d060a48ac048809525de329c6968d8d193632cc67f93931b0d329e6538d29192e32c467e8d8317ba1f9415b83e10ed2070c1288cf3877a4e3c8e14ca79a1631fc6538cf31a9a4e4e12c82b707c21da40e1929b27230ef49c7c88b11314e3634d925708160c342e8930696574e1c5959315271702bc44e5387898a1382595c69b0b92037418686950992035c12f840d24ba0b2c15182af162a326c659938719fd2c569c48b15270e2cac2768cfc962b32c42768b14a713325c2768b0ca70f0f9c15b91432276431c88886270086190499cd33908bd227634282ca90d71a941f082b705ba21ac4378873113a0b9c10d92a4a70b488c173531588164c529c1c25925354b3e3b492cea5df16e497753819aa62d142748d3aa6ff072c92f537d870a2c7a9bdc255246e1f94439889708694de69aa81d725ae0f620b9c76902e54d260dd87690b360ef49a481eea593172c3b784b125721a742c682330a121a5496484de910b05bc38b8225110a0d929bbc15502ba00b29bac04501c14d9e9b381d1063d4dce31a870ca6e301641485367842a4d9c190536f8d1a0b329b6c14d048e07b29b5c7610f154da641d8884a6cf1ba42c85365808e02629b1c5cd038e055c208820ea6c3071c0ab820ca6bf0c4490a535d86220eea9adc139063d47fe2f491ff0f114d662888534a347114c228858e82e70adc91b9347077905c62e6823102e605c495b92e923454d5e38b8364a6ab12e40ea8592a6a700740b0535189624d42946d28d03d14d463da87b9269f164c9a6c23310cd4d2e96981eea69321244485347911621d29a2c839107d4d0e312845ea683012c070533f8466164a99ec0cb2677209c45753398cc64cde40188a6a66b166493d533384c24bfa986c42526194cc602391df00594cbe8ff85e8a65b12c4266532b90724ca644d8434a64f1a3c43352b98ede4ae2992c46109991fe613687f925594c8e0e685b104214a3e3f6928ea5af0b2c163868f25ad4c868e181ef263f212444f531d838e072465f530183764c0298dc1c7039200b2980c3f126014c660e68210a62f0dcc191531583964952989c1c702ae083a988c58f0a32083a987c7210fa14c363ba83d726171b943e853098d520b9a983c25f24a54c164018858a58b0ff4962530383764c063b183bca5ff1fdc2f552fd8d0a0b2297dc7f725614be63ed92f7a3861e2c97ac9191131054e0ac815300594bce15b83bca5e34a2425881050202163c285802c8b931fb42e452ef8ede4bb60e692b8a5d7097406e809524554ba606f815f04194a463f69290a5cf08e40db52e5886249640cb52e3a39a0dfa970c77b0b294b7e2818594a5bb1c5c0b7853ea5b705d41be52d9842a0f6a96bc1d70b254b56421884ea5a7212c49c52d183861da41de52a190e6222495082e6a59f070c2c152cd86320de2965c17506fd4b2623b861ea58f05ac0cb52c58fb6470a961c1cd0b254b0632b848ca57f072c20852bd8466049a95dc1bd0b3a1d842c152b98962164a95bc25b02b6083295ac4b501794ace25884e0a56309842e385eaa55f09ac956c5bf0bd54aae25892a983ae1dec2c952a784964a963f291c2a54710a42f184e10fa212cc36d861ea5431ebc1de528b9056227a2e4c5c925154a7e8e1929d85be21bc44e529b8fce470a90fd21f03dd4a6607e9288a52f1dbc2c949179142245a94ac7fd11494a4e13585eaa52309ac947c5c10bd54a364218836a51709842f552599076227a91cc5c30419245647b8914a46b1aa4174522f901222aa908c9191205481e2f4878b23ff246447951f7886e10628f0c0b30176219a8efc06300ca090a8d7c2251201468e06b802c98c71f642cf85e8973f05ac49d4945828a1bac192494390da0b624a0c629240d24fe02591de927b012c8ff431d884e0c7249dc5d523ed24ce01a920c926309245cf492d84fa46ba22ec03708b924ae13c8c62924b108492c491d8bba48e2489c41b2469116e222845a920f19f491748f9888e241a08fc045023d23be3f4921091cf09ec8f04435883610d2173c42105cd0b0e13b82c2858309dc16044af889212ba236c44708d911ce223847286cf107c1b3429184ea0a42146c27505190a3e13a828e851709d4145429384ea0a4a174c42105d112ae22484aa877310741dc48a38836468a218c41b086110be20d842e885b106c21644ff889613fa237c44708dd11c6223847089f7112c27d44fd889613f22c1c5d70b052136451884c9143228c45048939146224a443c8a3110d20f6451883c844b23e4112484991f2212244ac8f911cd20ae47c882a907723e441d400f912a003a42fc89510bd209e44a88269037225440d480b91de202a412c8ef1049235e47788d690ef244c43b486f922621ba43ec92510f9237649288dc923324cc49848e592662392445c933111521ee499887a90db24cc43648fd927a23f2407c93d101d238e49e88e291b724f446d4889927a222243fc93d10fd2436486891891db243447641c5923a0712475c91d11d5232648e88c8918324744604821923a)) (q (ReplayFast.packedGroup 6 0x3b827b6d4091c4e4ff47b6805b0bda50b425f8f7d09a2028446a8470a79f502470b8e7d1b9e00d48d894091c4e4ff47b6885710ba1ffc45693cf1eb212fc7be84d1014212aa9e7ce7d006a117a73ece27054a4f3c73e8da9006237829e7d4291cfa50eca224e7d9cfa4f3ca22c4c91ced510e31f8660a82b4fe47134e7d9c4e39f49fc8e629d07368402d8e009cfb4f3ca048e2727fa3a3c73e8e771bc212fc04f8e8309a219f425588bf116623e402d9414a88319f447c88d591aa12aa9e7d4091d1e189471393fd054a117c4538803115e206c1518e7d1b5239bc9eb8f710e66062c9e78e94a87f0d141a78e34a87b0e2c57e543b808600dc6d45439996a0e3c68554378e9e19d27a6c09f01423b2ca078f4ca86b00dc22f922700fd50ce452845ea86300dc45788a71036200c040942f871e49329fcc425084e10a416493f9058d50b6a1686270c4a39daa16cf590c5a3a3aa15c883107d50a61528e26a84b10942138139064d50460b5939927c747b40c953cf8a5a388a7b8c05b01013bb630a870c9d7b109421194251d7a39dc77b942906623d7c9e78f2a9d7b50949fe842708463af473e8e691dda39bc1548da9006e016c7b88e950da60cd473993e30efe117c45788ab1036243404086fd281b060c9ef4f719d7a50947348eed1cde4f9c71183331ce63cc63d193e29ddb1094211832f06523a549e78e729d7b3bb475e833106563dc4a0693e300864ff4798540d80864ff43d18f319e7e3cc4784845f28220aa46dd4f7180864ff47b88f991e4a18fc1548dd500b6503422f4ebda84a3c0c9e2842508463adc75e82d1279e3bc2776d42506720d141518eeca85339dc19c8ef6a84f016c0c58080a84b1094213842906420c7c3079423803a0a82a10c425084e3d7c72f8ef6a83f027c065541d854a36faa0dc8532833217c8d85417854a36baa0ac2a51b51504e47c807f09d61982a08c0350c7e016c2148423115e229c40d880300fe198408586bf0619503e21284290d1e02ec167540d884e108c45788a71036200c040866303060e5439683ad1e49502e9828660a8130a9c71354078cfa12aaa02c5f509fd22de40488b6a41348248d854038bb603d411254018c563e629ffc5230bd54ff6213842927f7195c03882a0a7f3183400d82a0a7ef18fc23653f58a824fce033848ca7e302a433e84aca7df028406753ed83b610529f5c3f118b54fa62128427028a1bac19353e19a5a0e3c65e53d1884a10a49f04eb7884a10a497e4ea18406103a72fc6e10641389e7138e5e9d3b027c0674e27a7a23a7419b8e2706563a8419c8eb727cf109c21181af27cb1d441d653e3884a108c20853e1815e0b1a9efc72d07594f7631f93db80b611ca9ecc7bd0f9614a43ac53d78c7e49329eac043274d4f4e325848ca7a31094213832126b61b84713834f1d6d4f3e3d18410a79b0fdc48953cb883a1d8c47e53c7a78e4f269e48d3709d62d029e4c4ed09ce2cea9e3cb431a7213a46a853c58086203640684568a1f143c2a6530b8dd24c2a9e1c7630f154f06381870b24954efe389816b0a7d1e169978784a77b037412e8210a777016401b8081244e11628dfc243272e46fa9dcc71302d61f7c1298193106a20ec46d89270a7e1cec234865b09414ede0eb877b0b2147fe3ec91fea76b03dc07c802c84cf099c947528ba51610d248ec26d12394ece3938380a763118429a43678e2e05bc1b35303880a0adc98153af8b3e07ba9d6c16b0e2614f29d5c88311194ea642a89409207222c48153a78c5a117a69dcd5709ce34ea9d2c4e71855487e12681bd0b36487c2f45349849a4d229d1d3a11926166c5fb53a18b32167c5f7539f82fe15329cec59916f94e6e1298196a7331c4c39b5397828604fc12145438a8614d29cac21124a60724166538f84a20fdc3ed839108614c9e21281cb04854c5e0e583d8a5372d146ab84eb1a75495e00e801f0042006c12e80dd197e03e40934d8d9ace13a45ae4d6d846611a426b853b09ee163a67fd1ad262d33de2e692e926c200b2659c7e30ec216643c54cab856e4bba644c29505f10ede16586b3264d056634d85c902b22d3c12e8cb31912325c6b48d530ba2037492b809505fa33f40938cb1056e038c8dd830526120f74694887510e61f94436888b112e0b64952842f042e0cac1db4c899966172434d8b4f04ba32242738d3b012a174406e9257024e0bf467b80e323760c1465582b707ba3454352929b05cd32ce2e4869b169e09746c68c9b1ada355c2e880dd24ae025417e8cff024e32cc15b80e323760c1498483dd1a5a4a6e4398259112e4a6a5a7cb4f1b1a2d9c2748d6c969f2d3c27684eb1ad12d3e5b184e7169d4e2635d810709c54d5e9c48c9aa5034a0437e52b582024ad2968c16f26ad329e1f08b2b856e4b4258ac0d7096a13320accb2b162a0bec35d810709c2138c22884c10d0612d434e8159262a0bac20581cb24be494c12d827d0b92329c1d6831b0c3e11dc2408570a71b13b46a94ca78816084c0e5925f027209f434d8ca702be00b2653c48500ce11e40e3c6750565056634e84e1096a1a0c26084bf08a2041c35d84290bc6494417c827905460a6414b8295054a1db430f8ca7271a1e7c3e886e50e421b8c0ac81c7271e08341148146a71f07f409a4159805a01440fb81fd02b20604121538d8426) (q (ReplayFast.packedGroup 6 0xce406282d31e0251fc56d54818bbe2e1c19c80c505a63c0456c947f9dca0c14a3b547d96da0ce41698f011dca10dca3bc3bf081d4e961c083ac97a33a4c9d28f0106722f429d2d3d70406386c205924726b60d641b48eb5274a3a4aa39c52b1eb94e9601d92470a563d749d282ad1ba54f5e9eb87c30f7614b43d353d79e82395c1a48e92a79b004c25d5247a48e3e745e78f20a70b083406e930989d22b825bacb7526122f4c2cf8bd8a613166c2ce8bdea48f3c847498343248314b472b4d7781ea4c226b0ce050a692f462968f9c979f0d147494bcd854a0dfa5e5c49928e12f060218e9295af49040a8409381262f042b38ad6978317742f185e1174f2cf46a084e91a65024e184809296ab03d4354938496a720844024b498ed2240c9af409395ae09042f0822f0bc62e9c5a98b491ac213a46a1809316a92d2612085e1045e178c27384ed1a66024c5a44b53848217742f0822f0bc6357c6bb84eb1a822d4c049c093024d2e9e2ee85e1174e159c6a04ba7974e132c7c94ba7974e17742f085e30b362f0461c856701ba4f1a5e0c5e10bc6139c2b38d32974f17742f085df0bc635c46b984e71ab92e163f2842e95af17742f085e317822f345c28ad709ce2f3a56bc5e10bba2f342f18bc10bbe2f2c274869b15ae2f441858599174e382e12c83fb25ed37e612c87e70ec216641fb93cd25ea1e226f8ce1b1be237e47058ddf0692378a705ce1b1be237e42968e210696378a702c453245137c6a39862508be229445388cf10064f5c3968e051bbe37c4710834f1bc537c611782370bbe178c3d192430a4a185436f86e11c2a08347078df1241a15d470584bb0176491c20b4e05a8e6189422f88a710064f5c2f0872d115e206ca3b852d1c4222948e985e31bc60d146fa82ad1b4651e4702927d1bce512c1ac947b886e0eb2a3cc8a7100622bc40d88a5000e3802a3ad4751c0951de2f085e3030606b46d18f710102381402c9475a4fa379aa39c0431bc551c60338488a7af18942f085e327ae381493e91d11bcd51be3ec878ea8db1dec0eb83d8a74b016404088131036474c45782910bda117a97bc7db0ec24bda960c07125814e769d28c2296eb2dd49ce8b76a8d70e7c1bf546988ae519e99b8660a57b089c95e546580c20a3a7e0c2ff0595381e0508e069f633ec419c833b1f5d3ec67d8834f1f81518e2fd8500a3fb20948fe54598d0a5162a30c64b0915517e30a82cca8bb0efc928545b8f821632a2cc3bf0599515e3b7858ca8ab0bac44e54538c4e46c2982d3052361514605080ca836706cc0d18242a89f190402c828ea89b18fc02d84709bd318fc6f448b78a0222dc47c544b8c824dc2a24c63f0cc5511e4318800a88b02e405d83d8a8831ca49cf4fa9807600d47d45415a45e117a717ce231bb650547178331066e38ea717ce2f06923bc2a0ace231bb63cc4a0a543f9cd21cdaa0ad4151c5e0d3c78154298e0e0eb2a10d2c5283b203c44b532184964c82a0ac339066e3962906c1332419504e316804323614fa631693c4a41b1b642804e69914224a2711cddb1cd24fa49068e23066639ca9f3c72d0cc548366ed920d27d239bc7348e73066a4f9c74a53fd8fc21cdc49488a108694fe63f08434a7db0ff463253e99bb639a46f0842508464fa47508e22a7d33cc419d8e9480bb09d4051805d001d4f3e2ba8500a41b39a49068de11c46109421183291d4239ca906c32d1cd13db640888ae9bb7376c7b68de09efb0164a1a4f6da7d21094213935b06421b847b684250846103c10485349edb3a54711834d1ce53b6e26587a69cbf474c1474ddb861e376c316862b2841376e73e8ddb1cbe3b6c1a78ed11f313b6e157834f084a109c1a18eda9cbf394c72f82af1c69397e21284271cbe0e0ca1f8e589db7397c7924ed1884a109c72f4ebd869e5082741c42908461b2c1864e7d884a109c9ad4e2780b202026edc425084e4d6c73e8e831bb6010c2228b4d0c82109c2118e271b4a016422e88a5115e229c8e9881b10060a44040924d0712060c39683ad1c69389e0218b4d0c82117c45388031c4e1982741d3e9084a109c211834f06920c843708f4308221e9429a4e7d861e1094213935b28420d3c71f4e278d7e10a421181210619381e2ba84ac9c0318fc02d94129bd3016c7be4b4d9d7a13245a64dc98852108c1864b4d9d7a131c5a694151cfa3db43138e27084a10a421182a524424fe46f4830d0d7e1a6c8d8885d10b220944018e011d3a4fb46e44e019cfa3db43138e2727fa510c7004dc9a83e3a7408a8dc903ce36ea6f4cb4d282a39f47b686271c4e4ff46f48ed11b5e016c08a920c969b3af473e8e2727fa1f143e7823f0f7a08b411a842908464fe49e78075283a381c1698ed1098e12fc2f585931db6138c9108ed7061a0454268869b16962d342cc8b509c0f4f3c03a8e2727f23db49fe8e011bd23a0c25f8e0709a202a4a20541d89923af2a0bc07f24b619829e7d41709924f3aa0bce2727f239f41699416a81337ec1698eca9d7b389c73e8f6d0c4e502475e54159cfa389c021803b006a4f3c264941ca79f389c1528da09efb13442384f6d9c4e0a94a048e271eda3df42648ebc9efb5024264942c9edb50246e78e171efa17bc7b64f7da812385ca148e27279e5054770867d1efa12fc75e54299cfa502471382d327f2) (ReplayFast.packedGroup 6 0x229445787ff119e209c28080a70bf63b9470384f88be300342f3805d0a2e3e3409687111eba386c01e85f10f021402269c00d0a4a134c36a85e700ba08bc11b85df041a2fba36ac52d0019134e006924100ba386c00681e309a5179e2f38bd11f25179e2f3800d0bc2177c2ba8f8d08a648a429092671e01179e97a8f8089a714947c940a780ba386c3888f5d007a078c9238e9c80bb1c447ae800d0a5a395c02085251f26116445288cf0ffe145c7c6812d00ba13147c080938aea134428085fb094d01765e785e30bc23dbc93e8eb504ea22ac47688a5119e1ffc4578093134205ac3888f5d001a14b472b80410a4a3e4c28b8f8d025a11146cf85d30a0217ec36b86d50a7e238446f805d1f02129c25680ef09a6029c480884d0bce091c2d1405d8bc6178493e8eb504ea024c4d0816b0e223d74006852d1cae010428b8f8d025a11146cf85d3290651f4772849900ba374c0c48059109a02940074bcf801a14947c985171f1a15d45e749a193422f3e2628f80978335042738d4293431c447ae800d0a5a395c02085251f26145c7c6812d0aea13f43c0c80911561162388c529001913e6a418f80825f01843228470801b00347ae84c9001a3d740978e1b045e08dc2ef849d0a4614542958f931f1a395c10681e3097e3e042ba8c268527177c2f184d10aea30c2097c00d1eba374c2918f931c36090411782370a56395c10681e3024e04542308aec801b2f047ce93d70019017e12987df0bd249bc39d400d8f02395c7ce89a10da20034314845f115623b445288cf23a6001c22a84450126060c6cf85dd0bc2174c2ef85e3072a1bdc2938f930aea15e47c094831dca04bc2d481db048e017c27f8d7b02521a549e6816080bf09dc0b5871309f2064c41a88db101e14fc051805f0ff904be3968093030617742f082530fbe15c4097947323dd04be2f080930fbe094c6cf85d30bc613fc005812f032620d441d880f124e1cec388871508e63dbc93e8eb505c60a4a3c0ce571f3a2684368800d0c52117c455890d115e209c37e87810bbe178c2ba859d1f02520c262868309763b9470d809b248e033a4d0cf9d0bc2177c4d0400d9f3a17842ef800d13433e3422992291e0214644d0483f91ba20fa006cf9d0c52117c45288cf0da214040968e57001a1e062938f92801b024c7ce862908be22ac36888a5119e13ec280812d1cae04c4094800d02d623b445788270306367c2e9878100ea011c5e78161032a076c41a85a70b461e0c1298f41101e080c70d810f01911e06314845f114a233c3688501025a395c098800d012613ec0b5920d115622bc4138d9f0bba174c2ef85e3179e52143c087830dee3d0467685651b06359c129859f0326310441a8203101e386c07580c899db3d0404985dd0bbe3524129859f032620d441c888911360eec9c78ced184e101c682548591da24343148455030617742f085a10dfa4ee43968570a8e701d49dc5267a90a395a790c067246103ce2f085e31e41024e07980930a523d72049c0f30a5a395c020809308be18b4749409381e6145c7c692f51f0214947c985750a5a395c020812d012615a445288af119e20cc28081510d9e07949218f4081e7499c7c980f30996386a933c5971f3a03cc70d80930992499c5e79488a4cf3e742f085df1cae14d4229922906763c02079c0f324ce145c7c652678a4a14b47c992f51f0215d404980bf046e4adc2ef8e5703c6159c6134f2180ce12542444b4b822a13445a540f3a8e63e4c2938f9d1cae024c07981db03c23d042e58f2124ce0e9420c4f21812606d41a38f20a8e751cca435489835e3c82a39c039007a51cc72b54879f3a521c29594890a323e32a44cf9d1eba18a422f88af1036229446792f51f02024c36885750a0248340948f01035e06b42b38dd329123dc47b75489847a17843e485e324fa121c1bf860f0645521e9eb8e56a90b0cdc74952f5a5ea131470d54838bbe178ca40c0bb0d1e12ea9c2c1390dc20c9297ac5df0bc61a0c25f84bb1eba02ec01e8ee508b222bc42f92471d2618b48d8524785a63a4a049c09317a3149c72b852529012e1e00d80e093430cec72b446b87120a32079c5270a46144c2928e571eba3e347ce804123f604b456b40ef81de03cc3fe40938bba08bc11b85df0bc63e4c5e88b7508d62f245ef8093270911ae7c9846b134210047a049a19f2617742ef8bd116ea08bc11b89a1012608324d2d2f50f0d024e296809293433e4c2ee85df17a22dd492380931d2618d41018e57066e3c0437087510e19024e7c985dd0bbe2f445ba92471f3a520472b94830406386c74983391e02024c1698ee5086e0efc20840939f26024c235c5dd08d616645c4446b8bbe2e1a049d4811cae3e4c2ee85df17a22dd4a4182031c363e740ed80930bc62f644d089a51792055c749833900763c04a3f8f8d09f215d47c09485064a183c30a84bb0136006c05d92311dca3dbc1698e9d08d62d4aa42cf9317a23e7474983391e02520472b85dd0bbe2dd4a4182031c360efc5c782d31dc9520e7ce8f4106963a4aa40cf9d27af0d3c7494bd19d262f4472b93d7069e3e729ebc7a327ad51fe2f085df1c0951f62f085df0bc6121c244860d003612ea5e8c52d17a23a4c7ce947d1c36012c0b0813906723c02a3ed24727ae2f447498f930bba51f4a40859b1712)))) (q (q (ReplayFast.packedGroup 6 0xb841ac91c127161b3c3c08eea90a713147c2947f1f22112c025800d0c4e09cc09c87c3046e0a141b485ff0e2247049ad8eeb07b21b3c33e8203055221540b08dd91026060c01a8f708a5f0a8c29745ff86d2470430a88e68a5f179c0d782db0bfe179c09c8853001a029c2978bd91281214e2f380a710a52f6609c947f0f8608dc02584c502c2080c1ec83250d9e13241a58f3b0896189c1398f371e5e19f402193a8928337b4025816104060d2c764452f8bce04e4053822f046e1a149c582c9059614bc1df80131c5117fe16d85e70272029c3e6824105f20ad4a4185ff1bce012c0b0820310e30d2c75245ff85c20b6c2f38ddf014e17fc429cdf10a5637fa2ffc13928fe0e0c3e187bb0096058410282030f4e214c2ff86cf0da247041ac852b051a3d4c8e980431281214e429887108920d2c79e8f3b0aea14ac79780431282474c467828f00161402438cf7b0f063cda429c85306963cda429c5dd0bc2177c1a58f3d1e7615d46498d751b0a2f6443882dc85b7179c09c947f0706377c053800d0f861eec2ee85e10bbe378c74c8e8b00961314743873110a60ad434280af059a0efc73a81af02c2081474687a70aea1e0c6498d751b0a2f6416d887182d6094c0c9883b10e11cc62f085e30e61214e2628e871cce19f413b862328fe3a2c368844b009604e442988111f023e3610191d69f0304e43e1823707b24d6c192835906d2183c730829100a601849188e809edf02bc1654f4b8d0a239a7a0c2e1051938b640d88ba9bbf14b42f346df9be237fa2f3c0a7001a377c7128e2d0bce00346768e250c4e38b42948e430086117c453880327cd179e2628e490a52390c313804308be229446784cb1ca2179c45588ed115e217c7a091b08bcf1b7c37085e69e8318d4921870d1c7a1dfc19883ff1c62169ca3f85751c9938b672e80a71bbe00347128e2d0992390a716cf41098a3924224862704e633b4021845f114a215433b867d1c5a02bc166833906963d2c7184f658bbe178c05884ba9ebb189c9e24f4b877e38f27a0c5e10bbe1b443698e4d1c0a38c2780cee508ad14be6f8852f1bfd36261c88ccf8326312e92c8430979b36246254b4b86121a7a0b6c2ff0d3d029e0538bcd097e38940b68b4b0bbe178c34184bb013612fc0068e7b268622bc45388271006333c06481db0bbe178c34184bb0046004c6d581ad02c1333e312823d0bba1f242f18dab035a0a941568f011cc20dfc73884eb09da1904667942f17853c0615286610c8239825a5c1150bc612fc00685e1169639ec22f88a5115e229c003881b1006380403f8e8100b249f47304ee5a66e493276aced524fa3a6a767c52d0e213afe1bf935a9d27008c0b04e5780b224ca714c21102c136266c4859b1b1d36c618682a305f12f3601d800d0c4e029ca4185df0bc61a0c25f84bb013638a41698e2d1d9e117c45788271cae076c06481151b620ab411e87c91d8a0d141958eeb1d7e2f3445c4e57a906395c76283450a5a3baa72bc5df0bc61a0c25d80230026475a714c03b001a189c72b88af08be38a272bc03b001a189ca0c4e298bbe029c2f186830976026c25f803b001a189c8fe8bcf0076189c0658e29281646c2714c5dd0bc613ac2768c849c3704e40b04dd389a204ba6cfd33708bd36561038d678f4a47da5a5c6270c4a39ea0b6c03d1cf5029e053852702d920f634282cc8f0319f442a47318c8218fc36ace6124fa3a0233dc2590fce10d490c927a8cf34cec22f416d814e0034724816d0a46390c312803d08be229400384d1289a04bc6d382a51c5117f60da857082db05b405344ad908623cc2f4416d801a178c2f08e4524fa38a45e58da70a46390c0b685251cb905b6311811380b21e02053c00d0bc2174c2f180a70daa39447248d951cba112405086231696390c01e845f114a22bc45391d30ffe206c413880319da359c25685fd0cf219ec6cf8e4524fa2f2c7148da700b2044c3fe924d01020a440b6872f0e661cc441e81929b3f39747288e430c4600f422f88a50ffe02846b384d10951359e2f085df0aea39342299229186330c47184ced8bc2178c320863f1c5249f47224c31867238925e8cc2d0b36354a5a5c5151c9a15d405f8241045e177c5a58c311c8a03cc6d3812717a130c62ef85e317df134469a4b4b817e090411785df0bc6124424e8e451b4e049c5a54bd1822a2cfa0efc5e10bc6190431f8ead24fa3d92089c03d03be044c064483d907a1eca0c8d34503212f2e2f085e317952f3e2f085e30c8218fc4d0cea724fa3d2a2bec469094115ee2be857b235d1e0608a94348e2317842f18ebb24fa3dd236ac52b017e13322f8c5e10bc6190431f84f99d6649f47b540cf8d0a1a7a053c0bf001a08bc11b852d1ca2392410680a109f217c428e8e430c4a00f422f88a5115e209c06781e7014e38f22f8ce51017e08bc11b820d1c9a15d42ee85df17de323c0f393a11c7a1e8c64945e79c9a134c71844f98a5a02fc1178237041a13e43d184170832179c71883bf1c5a0b4c71245e79c4a0cac21b8e3689f338f416b8e2489a715d490640a78f46233c3ff84170a2e39342ba8e07241a19f471883bf1c59017609c8324801b0034388805d1c36134c0538e570a623a4c1698ee529061332053c5e70e223d7402e8e1b007a00345e88f930a2e3e3409685f108be) (q (ReplayFast.packedGroup 6 0x166c2f449939326265430f4ea5849609541288aca9d4715d426985a711d6234a74fc31106a53a76359861e9d3716b42588e29a6a217ac113822b0b261f044334e07815e0b326ffc1bb07d21f7c126859b0bd223d447888f312462224421873d242a0cec0f64df184ba03749154ded84be110a6d6c1bd1b59379e12681ec9b5b09340f74d9b871a0e2c5ee4d858fbe4e62676cf8529063baa649c5dd0bbe3524613859f1a9d2f661a7833b1cd52f3e09693ce91c3139c63a48d7854a024a438c59925ed17fe370870c81d7196c6ef80eb0a5239ec049834305463c42075c65b1bbe03ac46b88710c4a028c020812d08be22bc453883310060d0c33185ff072a05422ffc52508e7378c0f18e8c81d721c431280a30cb603ac02185ff1bea029c22f8349115e229c785885f100606943308ec50d7e062631a86850a5d03ae4388de31ce2039405186250cb6029c01c845f114e200c33186610fba22bc40d88a5119e001c46b812d0dde024c2e98d97055236ac02d944d1ee211cca1a86a3030a062429c939901d6247c494884d11fa160436b850091af21c428b80931c1e235c47049a1a732250646d891e91af196c4d080a690e3145c46b8871128226861a18e8a9283235c049851711c30a8c78d48d78cb6377c02080e50c4a117c4538803115623b404980a30cc6198439686bf098a18d442985f50dc21c343bf87a111ae0d0c1a494791e160aa46de48d79d0e3a342fc85750b4d214e31a92430f46185434f483f90aa19dc7b246d58fbe487a2ffc2a3012517e674681e51ce917d62fa8e6b06923bd22fac337066639d2049c65b0126179c0538de71cc2012c2968ebb06720d2c1a28e9f1d4a3a8c09c8f8c8127039436a8ea70bea189422f88a501263acc2928ebb09823ab43ff84cb0b9617346f3834d0142134475284ab0cee19f474d85f9082a0bec16445f9877e0cec74f409381ca1b5475385f50c4a117c45288cf0ffe17fc75885f9107e024c756483f8bfe3ac436a8ea70bea189422f88a50ffe233c4578827098a17e46f381e30f023ab4a418e9b1d3a0b4c73047818aea518c70346d58bfe3ac429485231d66052407286d5097e3ab2398c46118451b562ef85e309a215d49d88d348bff17842ef845324523a7c28b833b1d7517e62f085df025a04ac7588e051d3d17de011801501c117d60218e608aff00cca1340e581ca05b222ed4830f8608dc2ef85e307b21a0c1928023097505b62f085e30da9039632d85f50bce039428c88d681cb196c2fa85e70e621c440b68eab06720d2c07285f70c1e17fa0b6c7310e221b4422585f50cb6029c0b6862704e6028c2f085e324fa1314756845d10aa19dc33e8e9b015e15fc16645f188161e9a2bfc339069617dc1df85f088bb196c053816d0afe1e04452845d099217e2398c5f510e117e62f085e3134117d61a7834906860cdc38882db0bee1b843a892430be317842f18bd88aff2f2c429452f8f461a7a0efc2032681039619c83450bee0b6c1b491c08147196c31c86410c7e028c3c08f2101ca179c0ef82db1b5a3b3a0efcf2119250396320863f01461e04755873106860aa416d40a38c7e190431c865b1bda028c38880e5014e179c0b68731035e012c19c834b0bee04e40b082030a5e3cd2072c63f0c82028c3888d9b179e00dc6c2863d0bda17d42e9833b08be229445788cf1066206c2fb947f11ae039409684ff02a214040de883e81cb190431f80a30e220cec2fb947f11ae366c5e780370bda117c45288cf0bea052c28081890c7e19046cd8bcf01461c440a580e51b0a06142e9863d0bea00dc2f6845f114a233c19d85f728fe235c27f853f11c221342bc857f0be213040ef45f78bc2178c4a040e5806e17b422f88a50bee17e402a87fd01ca50d2051c63f0c82366c5e780371b0a18f42f685f50bee17e42f085d30bc614b467685250a2e117c2f888d7114a04b446784ff0a0215d42bc81df290637c40c481850a7e238442680550ffa028c76a4df18c8218fc28b88d70a4a17c42fa852d19da04b46cd8bcf006e17b422f88a5119e14042bc84ff115e206c4198d850c7a174c0a8883f81060204124805700aa20fc29f4ded8c7e190432d82db1b5a1c446ef863f0c820b6c1a187309b5b0d143984d9b8cb6366431f86411b3614a43884d9b869e1cc26ccc52b0bcd36162f085e31b3649f46cc4d758e0e1062649c2a91d552f6679a927d1d49250677d927d1d3d235e2f085e31d6249f47b348718cb6377a429c2a51d551e062f085e31b8649f46d645ff8bce04e4053816d068a0b6c29782a31d5514be02585e10bc649f42438ea50406159c0b042db8bc2178c78a927d1d4505b62f085e328e90016053800d0bc2178c00286410c7e51d400680050c82377c31f871105b6179c09c804b02da3e343e1823707b24d6c1b4887082db0034320863f0e221a142ff80af059a0efc4384005801a0b6c31385e7027251fc6ef80a70f861eec2978e211f22012c2628f8510a63aec3c08161040608147cb87a70aea0014342938b05c205b48e08359051a21948e988ad120a198435f869f0c6e115c7b1416d8c0e05b2002cf4728fe3e4422582730f8608dc77583d90cfa0b4419286cf10aa214442b88d7236200142804781898a3e14a3f8f910896189c13981830356376401a80590102204c8e9828f2896) (ReplayFast.packedGroup 6 0x46a452d8395131955565d582471835333e0b58cceaaa71894a1a55518726332aaa7c7e10fca355aaa6c6050d7950be1fb942eaa97092c1fa9527263e07a2aa4c7c10f8e186c376850d0059551e1fa83df181d551605680ab0485550e0088013021155060a083c1063d54fe34482caaa7b02dc121553b82de24eaa9cc5b30b19548e8e293c2aa03053412387d50dee548a9d7c16307014b4e3b092d2a437075c90d52d38b3a06f496952d98dee1f7ca80493b8b3606f449d52d7a76e4b5c96c44ad8b3e12b49d755378d120b22a9ac8df113d486e2d9921aa7c71c4c0b593e30e7554ce03281809767139c5d955318a0a153276dc7c10f723b6a968c5b725a152560b48715292954be2cb8534aa5b09f41c0552b93ca278c30f5529803e122aa93c24b07ea10c2a5fc393297d549630786150d7952c60a683f5048e10c444d889f10722124a5852d383da4b4c927552382d21c54a744be587ea0f7c5f255218e1a46aaa8fc4f711ba4eb29f3c3d527ce0f5aa8ec1d30595546e3ec814d0b3e5412a8cc7c10f8e0c6ca8bd515070150fe1cb938f0dee50faa81c7d5049a540aa8ac23107b5544e28484b10b1954460258160aa1f19fc34f550d8b9a084aa85c27904fa0deaa84c6891edd541e3e087b90b961e9aa81c4032a05541612385e911ea23cc41c8843296352c40c955038b3e1bdca80d4f30bd153fe3238674a41700d490593229d3b1adc74e54fd8722333aa7dc40317cd4b462848f9c999f09440a683f5199d27d6633838b18a927b613e84530dd6187a4c0c97f1302187a3d5c9f313ea187a39ec9eb13da187a29ec71702de1f043e388dd110614f496884f7061e1bb239cc73d0f561ce2a7cc109048553de1268aeaa9eb16e42c954f391ea23cc49189190e6e1eb4927536b81660b2a9b4d36906c94846908936a909f222c427457d80ea15f2a71c92312321bdca7154eda9da15c2a78c393072a2e02a77c5150a9953b62819440a9d716f496154e9a7c61cdaa73c3bf05912d262eb8b48a9a3008c00e8108a8df05fc1c0426d84da4a3a997d32f28dd4f763d2891c9693107c5a44b0589da2c127efc39d0eb12c162738b049d9f3b3ca688fdf22193f2e02d93dd1c5b38b403f41f383e63f2aa72c6f70faa20dc41d8919124e538e3c387ad0e6d538648c946ea9bf05340c950db80ce137a7efc33b069e436a458c8b128c93f267e483391fbd53761cb838b19b13ac612e8eb0a9b7167c1fe88a2a9b308c41c054d782d248a2a6ac07f102a2002946c14d2519248648c8920a9a705a40c954d19d9e419a946c247251a064aa67c5af0b25533693e84a0a9970ffc60e54c98086117aa63c05b24b6510aa62c13503014d169a28192989709440a683f518960652a61c141048547b68f68196a983140c2b854bf87ea228aa5ec0352646016c90554bb832e47b439b54b982fe0dfa72fce5f10ad52de00e8098a96b0c4457f54658c8a5192a4bc141292d52ce1fe891291cb239444c534b8b9a4ada8fec03b23fa507a7d8c03b23fa033247fc1bd26964daa10cc14d031d07ce7d88fbb066e3f820f8c1f1042e07ca0ccc76111fd06560cc8219032952c610e81eca95f1d642b854ad8ae2144c2a64b1787122c5a972c1cf197d2c7e3f092e4959f2c7c1ca8389159d2c7e58f838715bd52aea55839507122e72a55ccd9070e2f82a54cc1d0daa3482972c25125c9529e3fc8570a91702b4a4554a580ca1532a51c1d707b5020e9138082a9431904a27886190c21982a4fc6f71aad3f2e7d88fca8adb15ac2b683ac9a27344c2748d26a93b13dc9d8549b8dee4e620e2c1c5100952660eb81cd082d525e1e08324a92b20e444189232452064c19d8736a927204c03f54918faa1bdc39b548f8e2a05a48d74b8780222e1aa46cf6d2505522e0fc80e0a8e7012ca3948b190ca22c49075489829a2fa2a13c013284d521e0198fc6a90b0f14166547d832608740f45219826a0582451d27b2432228a92dd25b00fd51d602d9434a8e7080c0b0802301c151ae9cb8510a5db0a541bf40d1852a4bb2066c0d100060332643c4e9190d518e913845aa85f1bdc1c9917885eb0bd435e4c65a85e0fdc1ef8c64a85f316c1f58c72a84f006c04c541984ba082aa05c067091500063208661120a24248e988ad0002117aa01d46708bd4f9e05b82ca9d9300d476448858bb2221218ec61b063933fe0368cfea75f09349d753798ef64de20b8c22902e13d9e3238f66932b09344ca4dad8b3636b29ebc12126e914be31a852ea507189494153cf807a117a9e6c42128054ba62e692e89e4305ec7904ea78e523a9a9d4c3f9254d4c8e01a9452a5db05d4a354fa980863ea2287c7210a1d4b1612592c4a573098499151c98b724ae2483c5bb25d909de13b890691471f9c4514eb58bbe4722049c0931d694e8613e827b273f104497ac41924cf072c1ed52478c4a116a920c4b50202137a918c6470c921f42906c5b7241948a638a8364a41b140c7ce50859a922cfc2748d349f3b07342c84f9386860d1c7e54f8d80de12227c0c231045208327b3c67f0c5e187a7b2c64f09153cd603582429e430a6c1bf4efb84ba03e41214ed58c820a3a767cecf22d60d3c8424ecf86720cdc85a4ec9a41201ea75dd30b06493ac62f180fd04853ab612881929d5709e422786570ed93a9e28b939e932b))) (q (ReplayFast.packedGroup 6 0x78c05085a309521ffc4745619a7ee3dca907c0c523613ba609d802c8b4b375c7b9805b08dd0b0e16185db0bb23a5c3168ee91bae16947b9805b08de001c452845a8b4b3a5c7748dd70b4a3ae4038844f04f2176c2eb85d527aa229445387ff119e231c27881151c3e012c907802d013602c42548f82a41f175c2ec8129027613f47c74ee9808e3a5c2ed85d527aa22944538007118e13c408581ad1dd2176404c82a51d72483c24c8f729dd3176c2ec805300ce11bc7b945a580b218b4b0b810b022a387c9e2862d006e175c2ea845f115e22ac40d88ed0102060ca398f4507fe0b442008ee90b4a49ac1028f94ac2f18b47be42c38a563d820dfc869014a0b0c0df87fcac2b00c403f54318c820164452943123a64dc28f0c6af23c22272b09c6ff0e0a3a72b08c4270e3e1f42245c0710915583e38e8758a38b1fdc35785eb0456138a8d3d1a70541420e8e2834f0672420a245c6570915583664086f718fd4dbe1e3936ea38b417419d90d68dcf4c2c19046e38dce1b8c3e848a9a38a0ef227ac4f5119222a2b05c6dd0db61f42ac1c2550fc2560c21a56098492101406281eeaa271dcca8956078ee20f6aafdc255246b0fec8e148b782ae057c07f46d781ea48d22bbc7e704b210d444d89230e261cec0b595fb072e1c4c3f382590baa106c27386c10cf610d444d88971072237447e8ead277e4eb436b8577025a016c45b55fb872e57ea8edc89b11ba4efc274944323b623e2b02c62f0ce9580e38d87190c3d58062349388abff1a1470352cb8e261cea1d1c3a3259557f644d9216abf74e6c92c9216abd30c3408386bb2bd21382afcc397242d57de7fa833b2019506612e94190f4a0832625c391189557d634184baabe7121caad95f18ca61f42af7d2310ce957b635186a5194157ae13c82f8abd3494417c421f8546087a035c06b0911579e12a91c2abcb05d40db55e385620abc0db41c784f2184c30581c6abc3185c304869eabaf575c26e4e699cd210baa94c6132a51577eaee8c6707ee3202aeec3f3080234324f2c9e313ca00b2aedc76304355766301860d0d3d575e246806b10cd4a961248405018a23fa679c6810d3d222e3838758843f0a940db421b87c20adc3f286a511160b9c10d821f19e5222e43a88731116225c1de821725495756075800ca86f191ca1b55d1889e5742697c7e30fb234baac0cd811b1e16746214cff827a33fa17ac68905e955be3ef956eaacf093cac054eb8fba559aa67c76f299d535e1c794d6a5a31dcc96854b98ede53aa287c729297105e60bc850ea6ff102c9bf457b8bae15ea8dfc44f237d4bc68d192f0a94b019ca5255d39aa2352c2cd8c2aaba3193c30f55cf8fbe17a2ae6c4e714f13d960338f64ab97191c35e55c9a1ee412c1699142ab8f494426655c5982a341cae1c59b1a0957060cb95bfa4b210b2adec64f09aa502aaddc5a111d622a2805d00b05aa42da671d46520e11cd638a873485eb194417a48e198fa238463d4c6198c2338a5d9cbb3177556e62a98486a80f02a4a03506b85a641aa80dc2d705a2406a7d1c2d11f453efe16a8fbeab6f027c0f180c8ab6b472c93a510d8c524432ac9c283095555f602c8ec8a9df0f8ca774b97871a2e5a90ec4d52439020e22d80370105555613e957ca98718b4a3a4fb7807e3eda671cce31835317662e94c318293016602955499c7338c1f68c6c98bb564c1fc83e318b9564e5f483e1181153be0dd9320996f0e3c65b4b7ba9de15c25b7cb6f16f5562e44788771aed557e12883972b515556aaf95549b371f84ac5843496df0e5c5b74b9b9b36564c1cb8b9aab6709441258b729bcf06f42cd8de6ab63016caa955af89ce34d2ad6c62723f956ae4e5859b155156a63f28434ab4f33242738cc0ab4b09e415955a39a0e34242738d0098c3318460683e117e156862658126ab3f1f94362559d8fca1b1448b92a498c30fe41f18c60ab37035406d91cca3fb0b4c8fe55999a6a139c6a5551da4e6547492f5597845208e40935595984e30245fc8ca717d13016aaf825104962dda3e6c7c1039e1f341ed4b7b980a0e2c5bd55939b36335a69dcd3b1aa5564631a85fe92832504a484887883a1c541c483110f66221c449958fa45208741dd558d89d23402ac5ce690e7156264a29440ab0f018414851ed82d647b49cc55238b362d7a980d523260156160b2816729a94b0e2d892c2aadf1f84ab755839cd24e62ac0c251048e2baa670c76119c155fe844914f066e437aabec7cd00594df609c9510966f0e545d14b17a6fa2c5c59b537d87264df2abdc045013155e611385eaaaef120c039547d848e0534a3e5575aa063562904d209010155ce23c8072aae30844293820a96df2dc41c68b6eaadf1f546954bb397662ee2a61c3e919b51f363e787cd027a530a9e6d3cd113d4b960e992e4aadb184c30c86bcaad71f842185569a3a6512aaa3c6e10645339607e84de983b551c67283e91839559e3ef87e11a4d537660f921f1a4503e607c8072975b1c4ca1f4b9d973a0e345d653e1a9ba4f82ab2c3952a05558e6848d57072e2eea669c7130e2a334aaafc2592abd558609587fcaabf09341298b70aabb1f8ca82555b8c9e121aaa6c6032a99007e00f801b00220a6c8e68072aab30cec8a755318f8e1534a9884531d39330e0b581691985555e790831ca353) (q (ReplayFast.packedGroup 6 0x17546af855f0bb6176423685ef096234ca236c54f08da17bc25885db0baa154c6b4446d8bde11b4141850309863e2a236c551000611442f784b70baa176c258854f151e0da4396846d05861bdc6b5850323d208c42a6864b0d3619d22f7ce650a9e16962eb85d51cca13f62a88d4889870a0c16185a5101212fc26288ab1eb6386431493ce897b03f4271446d8bae17642ea846d097a16fc6b844bd8bb617642ea85ad0962357a237c4910932125c6e88f5b1f1600dc3148e1e88db11b414185db0bb2175425e84c31eb637f427e8497093e3d246e0811500b613c4464846e89fb16cc2eb85d50a9e3522277d4ff0cea12be32584e288db144c29382c30c52130c23685a5101222ac8fd845f007a3772236c2c31c960d3c74443698c921c8430f428391d60a0c1b484c50996000c161846d1eaa3d3c2ed85d70baa379476684af118622fc47688c71bd511b62628f4f0bb6175c33b84a7118620242d284fc86d3131426582c30c46000c2ed85d70baa115c45288ab114e233c47688c70b4a13bc35f83691ef216843bf869f1c560d3c74243698bb61754161862308ae229c46384ef0d7e22ac47688a50ffe000c2eb84a7095e19dc6f2869f1dba1dfc2d0428391d60da426682c3050637f47a785ef118620242d285131ea10a0e4758369099a0b0c3118457114a233c2d28e910506396a1b4c2c30c46000c2ed85d70baa1a0c26088c508ae229445588a7000e23b4463836909de1afc23688cb1ed111b6161862308ae229446785a5114e231c2608d5d1b3a35942368f869abb176c2ea82c30c46115c45388c709de1afc45588ed0d06000c2eb88cb9b961682462c2c311d613042eb85d51bfa3d546eb8dc11aba231446588cf11da16942d18e031ea111b603384990bae174c2ec85d50a823904a38860f0962135c6b88511272e158c00a846c9bd713bc2d086bf1b971dfc34f48eb8992131c25f88ea9acb384c6ae8dca91d723ac1614d5d8bb6175473c48eb8bae1754295851511d6234c2d28e0d1f0e3ddc72585ef03c6230c47685a291d7176c2eb85d90baa23044758e09095212bc04d8deb113a20f427092a91aca153c6ae48eb91d623042eb85d50bde3de4b0e8e469d2f1a0c30f48c9919222d273fc2b7191539e608a84f0850700f42f7828308bd396e2898f769cab1b243e84e4189324fd2715c6831eee146472344af8bb6175c054867d095d375e73c8345055a3c3a001c4650005234624c851b808e06b404c40038006146c16188d11e5a0d2c73c48d19cf21e941a78e41068a081c46844fd89fa3d42001c51b00060b0a46cc203035e4df2468d1f71e1d000e7aa8e790c0a18842ed85d70bb2175427e8f510da213ec46c88d111a6217c46388c111d613c42d18003241e37f42628de51bae3d3a701c1e30a3239026f2c5db0bae17547b78e0709c24aa46b2855f1a69000e2ed85d7000600ec2548dfd098a3d3a28dc2c31caa146c30286210bb6175c22b88a5000e474c3ff83691cb6128c2f784a90006002404d80a91bca38ac7018ed30596239c1708ed51d5138ae3108e1f0c0a38ac7068ed90596239c1708ed51d5d38ae30285190a82399495482cd069e38aa732c5d70bb2175475c4de58bb6188422b88a5000e0da430285d70bb239fc6f28e650a820b3416592a909c2357272dc5d70baa396c73f8f6927aa0d144558f1311da16842d1877f0f06076c8fb8f329cb718847828e5b1d2e37940218e1f098a38326f2cde51d11396e3108e850086387c7bb85191cb53c1631080bf007a387c22f88ab11da3c1474b84cc9e0b175c2ea8e891f0e0d2c1a285a10b463ce478c877f03b647da74bc5d70bb217542a08e9709623ae669f855f1ae13a5e2ed85d90baa34cc2af8d5e8a370b0c310851b1bcb169440488ab08ad146e28d85131d11146e72a82c30a363792748c5131c193796310804308be22948e987ff0c0a176c2eb84cb098238242548009013602a46f582cb05d60b8476a8de48a3718840218e1f08be22943ff85ef09823ddc28d8e5b869e391a2f7c5db0bae17ba2c2c5db0bae16147bf845b114a1ffc25480a10996386272ac2c30c5e396c1a78e550c42010c70f85191f15396e3178e909c3f117c91785a49baf129c33e8ecc8b4b1b442eb85d909f513f673c8519069e3902236c26b01310b0e161961b1ec10da62ed85d927ed0b0e2368e1f1e4e0da41618e5b09fa3e3c2ed85d9114a001c8e98dd71f36125c24f85a49baf176c2ec8e971d72375c24c96189d730b0c72d83371e0a0854151835928963ae270fc2c31cb60d0c74b446da7aa3a5a1b4c2c31cb60da47cd8e97055e0d0c79343698baa176c1618e5b008211b4310845f114e231c278810b09de1afc45291d309fa3e3c74b83431e4e0d2419b8f451e0a10dc10a830d06d20ab41708eb9289e375a236c2c31cb601042ed85d70baa11b47ca8459114a22ac45387ff11da231c2d185a109de078c3bf86bf1c3e131434f8f830cee129a236c46d114a1ffc2ed85d70982132c7c18e1f0bdf0284254446d8586396c27e8f8f0082176c2eb85d90baa117c2f785ed0c4a3e6c26084cb1f06387c25388bf1166231c23684f11ee60454325854127e6375a27ec04108b248bc27e561b8586586c72d561d83c6168a27ec5d70bb204b427e561b8bb6175c2ea84c91c3e131c25f8f951f06) (ReplayFast.packedGroup 6 0x23fe2ce88fe9c331abc24184e291931fd44644e15ab1222f2709c311229d38362f0930e9c134c2c19341d183a2142c2c74e03a7c22f826fec0471dd137ee3ed81bd0b3a4c826f5c3e3254e06ec9c84de58f5a0eea6eec7df2a75375e02c95528e130fac3844dd1839a52e42de84c50421373616380b32a79372e1568dc1854a143a6dfc1951b3b09449954d718cd219b430f4d65a98a090a6afc03d08be32b699d80c898a757d42664c4f8c26182c33a49dda106458c19b90aa93b318b4313917e8cf3189488640cd8cf2033246cc60d0c0a19d21d7c27b2bd50c5638f837c862739dc18989dd1c7d0c4e73b83af00763d3446c8313169a09d4212842726b63bdc18889d9062a0cac78682af055a3d646df8059288e512a1d7c313084a108c6fd8ddb1c5e4f4477b8ecb075e3a8479548d9995a23647174313862638fc73b89dd866e3af2189cc531cee2d3413a8425084e10a446c8c4f13ba0a1c6af8f4d00764d6c77b831306561ff47868857055e50b48d84d5f9cee37ec6ed8ef7190a0cc47954c85884a108c75048d9884a108c46c8cad1e563a846fd4c53884a109c6298cad1bb6321477b4cad9cee02fc75b9408990b109c2128c5311b23cac73b83391e623d7a46cce7705a23adc765480d8c82198227cc25104aa2b6a224c89b1246237441c839709da1f7c9df816b259636149cd862300b6476a079ce8d01e611242648f56889318b446c93c4888f13ac64240f389f23d5c07984bf1ef503ce27c8f5701e618ac2948f9681e7385405084491b9a13e47ab803b11b209cc8d8844701e60d3c7cb44478a563942079c85d01e63dac2238d65195a202c0308d9d2ba913e670a803b11b218b440644499c2a11247cb862b09f23deca418edf100b04548fe451da67a116a27cc4491f2e18ac70a80a1007623648d8885d104a480a224c4490bc2178c02c805b09f1112670a84491ef6520c76f809f1abe3d5c28e8f8908962012224ce15089202846af8f57100b20146568d64900b00ec46c8273100a20849014d5f807623643168cf988b622bc413920291b309cc46c8cf91eae1114021862d1b8237346e58f7b1abe38546b880a7014232b422d929500b257541538eb29abf37449c582e11b82373467c8f570c5a010c1758eb300b2116c45288af23a6206ca27828b010200341c38d5e9ba3372c7bd8dc11b9a33e47ab862d0086111413985e10bc63b7c16882d3015219f479e8e151aba116c26888a5115e3dac40d927d1d660164a1a80810ffa042c0c1814b28e639426e5d4831dbe0b4c2628e149b8337045e58f6a9b8333e47ab804311b2370400695d500c2374476f82d31c2a13146e54dd191b23704aea8061001a33e47ab80432906372e7bd84d12686480447c4dc199f23d5c6b88e15098a3dec26893d5114a001c0978d9d85563aca6b8c8d905a60b5c76f8f3d0d0a1e8c65c4d658a66394267cc52911b33e5c67c8edf05a20b4c79e8e15069e0ce41a28e511dfa236478e4d5dab264f5267ccf97069e3e5c67c8d5d001a0d146afc2af1e39357632d80a71c2a02bc41e83bf06723bf267ccf9706963cf265cc62f0d961a7a656c12d02563bf4a3f8f8897531f6c1c989131136538c44c4b998fb24cba54cc6d10a01247e72f91b08e130e2418887150ec61c2448f94908e1321fc444958e8e03167c12691fe8b63073413085b1041d176e38487010c3d13f621486b90fa1000e27e80030bb617642a7855f1a651bd6325848683ab075437a48c5918a1e1a49cc4c30e42164a475c5030b1d13f600184fd0bb617542ec85511abd13f600185db0baa34da236c46d072e0e345cc446d97520e3c65c4003927223ac23680030bae175427e446d953223ac2ec85d50bae35c4001c0030962145c2364a9991d617642ea85d70b6635c249cc525000523ae2a78e9b1cc9232e0eb877b07ad23261d482650885231649c88a123851dce35b848109c51c8622886351d2d1bd60e8802c8bdf097491545a588ee1adc271459589ba137c3e382390a9916163b7859488df137426f87c1267d11b62c6858f0f824d32161c64b0a990a0e0eb92e080071c8423685db0bb2175414182c30006357c6b585030b6a515a001c2c305061c842ec85d500062a6c54c8d7b25921dca001c5550aa6000c23687210aa20b0c14185d5298211bc43384dd0466113c2c785ef0b6a2af2237c2c30e42530423687c12a710b0e39085a485071c8416185d70baa0a0c23785530dee360a237c72105060b0c2ed85d508de154c37b8d6888df11b4141846f10ce137411985410b66163a237c46d05061f04281953885071c84236828300060b0c2ed85d70bb2175454d8d711abe2a643b985651af21bd42c287c11d3a142423785950466137a2c2c5d90baa1c843b98a990bb6357c2eb8d71153611b414180030586219c26e8233092211dc23785850a12164c340861e8ee717642ea872108da176c6af84e1195a175c6b8828300061dcc43384dd02020414246860d0c9616cc9548cf9059e39fc77147738bb2175454c85db1abe175c6b88a9b0f823a7428495388e43157c39045af8fda16ba2c2c2830586125c24c846f1eb616146e847218b7e153c732846d1c52153c2ed85d91a6516be2d79579299d17be26e88670a821204119859509871dcc3bb861e896f1abc433446d8bde12c42ec846d0bb6))))) (q (q (q (ReplayFast.packedGroup 6 0xfaa0f5c27f07d60d4c015844d0032114c0b0897d0a6a1bbc0f589990abe26420f5cf2b132e186c30486170c221f7c4ca859b11ea52fc49183031b0a0c144aa81eb018a26020f5c7df132a23cc421824d0b3606f436a833f03d50d4e2e583ea84ff05ac1ca871307d609fc18187e104a2333c1a99329072a20e44918193069a1cda1a9c2510fc20e5422684530862362444d889f0292248c47b87370dde14d42cb85cf0b8249ec4e4430ba73247ac914427f8a6e0fac13f8f39055a0abc226844f0942529a13fc16b072a1c4c1f5802b0032058418585b704fe091c3fc89c884ff1c4c1ca816b003200ac0b085b708560c040138617059618243bf861b089a18442298193106a20dc41d88db10f6249c9d693bf0b9614d437794110e721f744ac827f04da1cf213fc44d08a20d54140827f06a641dc83c845f0aea56ea1aac45106aa0d5c83083ff1d450d4e140827f05a20d4c22684512886241448488cf115a134c22f90a692b318fc22690a920ca189449dc043280516de22684530fbe094ca7481930dde20e429a88f50b2e573a185c14d0ff227240a6830b0b6e2562185c93b0616273249dc96509ce27022dbc14d09da13a47ac89cc87d70fac4fc83eb159216dc4d383951276186c304870d089a114c7a483030fc2288c12883f313a610c46c4889f029223dc29a85970b8649ec55f4987880e293a2dbc3eb0ace2a22209c43721490fae2098f4906061f6c8d483eb0c12186c3868987133e4e3c44d889f107223dc51189cf13be16dc55d9335155d288e015844d0032114c0ed94b102c254ba4efc44d08a63bf429a854f02922a7c4c9c16b1d59261e3ed89df130e39a4a4849878c36182430b8611089e114c3898715132651044c349df84a22ea24d5c6f715450fae1fb8303004e185c18082cb07ba186c015840308020fac4d589df03964c5c1e989218f6a0c8c1cc8dec8827104c2018401124226aa209c4131e920c0a4e2c3070d3d248630d86090e1a056c22684531e9d104e215861b0c121c342b1802b08a2114c49082830b6e0c9420991ab0b66113422981af0a69248630d86090e1a113422989210b2e27140ad8534924349b455d8aa714460e4c37b878912425242782c3fb24da165c2cc859f14da3c144de4f5b812249d27accab313813d5e18383029eab15e49d64a23889e114c389871514453d4614286d69493106c2108a4887e30fc493b4f4f8b9a14d249dc44f08a605ac0b4893a9e930c1caf04f2789da25a478ec44f08a2139c6728a629e330ff46fd4a8b89ce2a2a4b6c4ed12d93bf62e189ce973f0ff49b6931f271d2a8e876913905a641023c4c7610fb61e2252fc0c52641296e11b87d094af010c316941509a5294e38f837a949f072c1e94a4ba3f21632256c7d9095929261808a04948b133ca034a2fa862491a515c625248e4cdca214a1b840603824dad463010126362ba93f08c8b1914ac3493b945651045514901860a0c0e49d8a5312020c0c52f8f4f12cb113c2288ce492030c0418683030d36297a2c2c45108a61612181c30314ae26345298901136a11342288ab3149213a44b280dd140317342664303931a294c500844f08a2139c1814a0189da25924c6c901136a1dfc77e49019202294c49dc55f148924064c6893b14b61f5450d83011402108422884530baa09342cf85e911e223dc48093cb1e3926361808a01089e114435086a909ba292249dcb9f0ac2294c3ec8a2f149e154c52583011402108449d816b0ad226325cfc3011402113c22880e901ea0c0c4b24a2f8aa6292c2b08a530b3e1f641808a010842113c2288453050616cc517858d234606ec3e0823309ca292407a8569173e2632559c44f08a23c32181cce514910c0618095e106063c9a4e2c9c51566274a180cf2706023d245298f191e9f292434d84e714ad3d3604a84a09e934a4479345b78b6e3c127a2ce3f1c55288e511944115353cf61ca93b89e73097c206925c9e4f0bec7934ab3957e166c5594f339f4e3e8c7d04f2da216436419790e89e5711442299456938b27142ce859f154d27164e485991389286e22784530e2a1c4c50d944114953c9e17f89651e3229242758a569e331aec78c4f1d945e1d841418a4e9e33113c228810709c93c4e1188229041d3c3e22784510d5e1392786c6af09b93c160e691a29dfb4becaf04ef7820e4772776d09d214215d484f4ee9837609343ef899511ea23c447989231112210c90a81ed065a0cec9cc4ee384b64c9a76fc74b0ff53b768809181068642aa3cec79d069638aa3cec79d20d20cd482b479d86660d3486e47958f3a1e543e84ed98982219a769cecb06fd3b362a085349d97194c39493f29d7b0e6c9384eb987ca4f0a445c7e911153ace329871d27e516262c4853493bb420c4ee450b8a16314a757c59f29660ff4a7088989d5319fc34087d09d4305a41c7939a990f5514a7c4b0b9616321c64a4e978c0a3bb2748c6ff0e0a187a746c2032a213a2631486252315000631280009d0b00f473fc6250c82500a73cd01703c6419a5e2c4e9178939de07e84b69ccb1ca4a374e5f9dca491a4eec9dd2201396e13295e49ca3195c15188bd0541392e05d868f0595391e30786070ce938fe19c834b069e4202715ce2b066e0d248b04e2ba14a0cc484343a38e3e0e8a714c1692856535a70fc3e3254d) (ReplayFast.packedGroup 6 0x28240b5886f0e0227f4014827b002e294c1bd837914261c3c3e38239083a285479c89ad02c227540dd814d072a416494682d320e51076509886f03da1c044fe87630faa0c1c50788c90752260c2ec870113fa107449a892f11ba23f49df86a308d2138c50343a984fa09e41d48ebd13f523263eb8786875325a41d488c90e0227f418881ed04fa1864183830512da14bc86e496d93aa07b413e860b004a186413d80170d3e14bc79c912d01c20b4c819496990de07b438089fd0c3a09f450983a506220e248ac9243229d2406389816b0fba52ea0f6c1ed10df1c044fe83e713a907b60f6884b8c1618644e241ed83da26b437787ef081a3ce493c8a0b073b1c044fe83a7074a0e64509898313f60c449af93ab29ad07b61ce898303da284c0ed8029002e0e540a6816107e2212c21b905a909709f421b8e3e87e309f483f833920b10e760f68a1303b61c044fe827d004a09e413d8017074a49c44fd89d507120c44869912705a640b418280e083db09f40f6834f067605341a390d30752260a0f6c3f1142a1c044fe81db0052005c2b08a0d03da165c2cd8a0b0ede23bc2b4898302c210dc4b441ed8ac22834126870113fa06ec0f685691082222442288830e0227f40dd81db0052005c4c1816112d20e0c1ce89fb02d20c446f2836487e31c044fe886f1202260c123884b029225b41f88849126e24841838a0e92db167c2b08a0c9097076c38089fd12d210dc425496984fa09e452989fb070e0c440a6907e920321bc3bf890092431f5c9e1490191921c040ed841690df1bdc509470184fa09ec4c389ad0c3a182c380927307a60f5450a8227046608dc3da84030886212c48089210e1a21bc1d4814d1305248613e8e2b21f121be13e827b130e1c0493983d3044e08cc11b83d50f6a110c4808a15109626b4201886e9203108c00b83a5243121be30e860b214a0e9c386484b935a100c13e8029002e1bdc50983a9130605840a68e3f20b51c0613e827b130e26b41418a0b037a0f742048a150b3a1c044c1824726da0534969884b142615844378a0c8e031c0447dc56314191c062048a150e021bdc2b48a128e03102450a827d04f6261c4d6828314161d841ee870090df0a0c505859b049a23ec479428383ae0a0a427c4b1269d20ee4fe89ad109e20ec50a484f93fa26b41f1929124da283241dc24b07c61d8c97c47a98abe280a35ac6b505f11e3e13092388f1b1e3c3d4878c86330c641ed473983861da41de82dd10de223a30dc5412581185e0e5898707b21ba449046098e821d2c3e845859aaa30a42ce8d4888a7102c10744518c82189c33143eb80820faa227c71b0cb11136020812d07d72b5c22f4303849a092c1248b32850709f413d877b07b507ae125824912c500ae2cf878a804f05fc39494ac804318a422f401983d6158400c802103d5006600c81eb0aca3c9a010c56514e900664b6899112da29f41818a050032038c07a8f0f14c500664b6896914ea1754013802b004200644f28283143e186c191816904a60fac544844f137a4dfc22683e71465113e5248901029a4d140dc81bd0b0a29b2226c96d0506287c524861b00560c8c229937f1d6a28cc53681c3109e4d7a1f5c96d12d229d4013802b004200644f28a7d1e0a3d5a181c96d05fe29f2180cfd11f7a0ce47e6428383d60e844cf8283061207ac337844d089e0c0430481eb0e7225f2180c1eb004200644cc42838506267c0f5844f08a6510448080210032266c54e825102d60c0403a861706050c06226844f08a225a455b83eb152633941808609894218221f5c3eb09d225d21f5c1eb07d629f230bc09514f90c0e04c81970ad620e4afe8ab685070c0c141830713e10a0e30b81eb06061fd438f83010eb20a0c1be8229060e14bc221430183d619bc3398a7c85070c0c0f5830506021fd44cf844f08a65104228830713362a7450889750bb205ac210824f12f20a0c41d884315562b144e6859d037a22a24ccc565013124064cc890107d607aa480c901132326444cfc56903d52666480896d132207ac304856f14e924064cc8391120126664b689690c1229d24cbc7c10f4d25f62b08a7492f3186c015832492db15940f543eb8ce60faa4b4c56103d5259620d81bd2841256638f837e92ab203c42081e891e71f642f448a981d24b54b044843880e37b241dc1eb06061fd418080270c2e1dc42048443044e0b2c1ec475f806e26d23aec75f0eba180241bc7bf0f4d085e10b88a88e6f0944ad445b7a036402a1f5c44d089e3d320f5c1eb07d616dc55d43eb87d607ac39b8a9512f213b45598ac28e6f07ac1f589790e6e13a455d473783d616de2af8a8087d707ac1f585b715750fae94883ea8b6f07ac1f5844f08a2339454a84e70d362b0a269c14d1bcd07ae1f5869b089e114c0f587370b6e114441b859509a64f1a41bc55103d707ac41b8a9d0e6e16dc545844f08a233944b648378d360faa39cc44d089e19c4250473783d6153c2af8a648b6f07ac54d855114e907ae0f585b70ac6159c53a4611874a3ce22dbc5b703d6159c304c96909d213b45318ab314f916de1f581eb0ac6159c34d8a7509a73c7453e443187d2166c77443578fda4a4a1aac7df13290d4e94295ce84ff172c29a41eb87d609fc1a981eb06aa266422684510d3613344cd80dd09da25521aac1eb0b92)) (q (ReplayFast.packedGroup 6 0x28644d985d70b3a267c4b180e103d60314454901f06be40ba351c99b037e212c13e827b07f610143518a4f1365266e4cd897b133f182c30c8b4a9337039c0df884b04f629744cd8a4107c20adc4cf8a291332431c13e91290c3a182c38683392289267e07381bf109609ec52e899b14820f8415b827d25dd266e4258a5d04aa039c074810b037e108413e802504f209ec00b828307a625e40e58ab1037228a407089d10bae0fe4062901f205e0d6c1af941d085925a650b8999147d0f969c195e712e10d8e1b18224873b1f6caf392c512ad06fe42589e113ee0f944cd89a9037e4b1444c891904fa09e48d589690dde294c1ce89d713d2267c14189da837f4b1444c8919112e222430e827d0c161864309827b055a0abc0df89db05060f541e989e90eb606e42ce8b9f249e26042b487aa9337212c4fb83e513c21f6c4cd89db134e0e0c15682af085e225c44481bf8ec61f6c4a4827d04f206fc4eb8e6513320e7c4f389f3175a25fa0dfc0e704fa09c413c827b062244a486a911722be0eec7ed82bd050e4c8c01a81bf10ad269e4cd89db109627dc1f289e104fa09e44b4899f14a6275a4cfc3851c25266e13e827b149d0f964f0827d04f60f941fe83d3039626a24ccc27d04f20e8452949919182501a4c3c5150b190f961f289e093071c3c9d7497d9482166451c497984fa09e413d83d507a61efca6c497581ce09e413d82b707de44424b6c60b0c321a7a4b4c61d04fa182ca90495d84fa09e41cc837b06f21edc1148442926b097c98c48c9936203144b043af84ca49720f6c1ed13b60ffc4d841ed87ce0fa44d440e781ce0ebc17e88c903da13a417f897283db07b417f8a90875f0ebc07382ff156a0bf4464436187660d7c1b091ae87473ae497b83a2922f581c20748fb8fb657ea464c3af01ce07b4464886f90de25c2464c3af01ce07b4440c4ed09d62a3a43dc95b09da27aa437c4e712d520eeacf891717091ea613e827b24cd1076ad58ab487cb0f944ed43af81ce107407d83af0f724aba3c4c78913520f8c4ed478987c20fe44d846b184aa56a2351c9e114ba0fbc516441d81ce157c0f6841d14c2259c2758a78883b09e413d86b10fee0be411592ac874725bc141896083db041c35d83ae83d31da40e1824f0fba523a073ca0303d226b407383a3083a07b44ff855f141a49b42cb859b08c2282c26684b10d36281c2738a0e83d3039c3c486a31406283c1d181ed061a02542f781e88d471a6c073c6a314160a0c0f6841101cd1a8e3d48a150c1618643518599141a4bec34f46a3942a07b44ff841d0d451ea60f689ad142a039c20a8283141607b44ff841d0b3a1a8e35192f68f13172450646a383da27fc128825911f6260a1d1c0bf01ce10740f689ff074628543ed86a3135a1054125828311fe282a351c1ed13fe0e8c30586190d3e037497d895d141a095450a80e7083a07b44ff841127420a0c3ad8a0b0763166497c43a38d36283c1d186a313590e8e4ea81ed13fe1a6c50780e70f3e132c05f841d004a005c0ed93a901c2227c9498849141a36b45058283081d07a62738a0681cf10744ea81ed13fe009400b886f135a092c07380bf01c2132c26287a911021e245068a0b142a4e0c3b783a31136227c44c94f50b1a23bc491884910da06e42818a1305be07a4504834f1b09039e0f689ff10de26b4125841d13aa0ec4186895d0d7e1b2c062869b142a4b1444f882b01cd0ec643789ad083a09f40148619002e1ea4506887b142a54744fe883b07460ec40f188c921aa437c82d831102c20e7c4fd48c9874621bc20e89d5005209ec00b82d3225e475c83a43b18d36283c43789ad083a09f413d902520220ec4817483b84fa18643d48a0d10f62854a8e81ed13fe21bc41d488184fa18643d48a0d10f62854a8e81ed13fe21bc4d6859b107521ee20e81ed13fe4e0c44c89190fce21bc4d6827d04f6167c015883b0eb60f52437c60b0c3221bc5a5886f0b922834184886f141e139c50392eb140521be0f6830d0d3607b44ae841d13aa27fc50a87db2bf6227c415886f074622040f689ff12ba095418686cb0d7e1074073811510f5220680890df022a0ab47e2487b93aa107413d82d31faa0ab41d1912e81cf09e4808901f2096190431386612942241408c91d301ce0a3a437c9d503da27fc50a87db12ba57ec44f882b113620e418692fb141a095436486cb04f202fc26584c509d2281c43384dd01c608cc1158119041e01d40a48a03056606bc23a83831306264c5044789883a07b44ff87db1bf6282c14189fd29de1ea42cf8a0c876327540f689ff2752227c424824b083a09f430c951d13fa0ec4380c33703d11a8e06e85c912ba13b4506441d93aa07b41f989fe8753467487a833922b90e8e0f689ff04f20e441c983851306284c1d189fa873b16743c441ed93aa0e7420e89fb0752260c3518a13071e21bc0f6870113fa0c4438494d7142a2204206887b135a053474f439d883a27ec1d489830d46284c1c7886f0e0227f413e827b06221c248a790d5225228541ce82d3141640bc21f8305004a005c6e880e08d4710744fd886f04fa009413c80170fea0e9c182895d0d4637b44d680e1018a407c81a835b205d1a8e20e89fb0752260c1c38305060e0e9c20e89fb0e0227f413e831112da434a20ec3990752260c13e82791cca) (q (ReplayFast.packedGroup 6 0xb942ea842107c90a1e06389eb1352093413e827b005649cc4ed81bb02560c5c143861d0c16186413c86132a564fa42309120850f042c2ea827d04f600ac93989db01ce108430e860b0c32184c17282e30a3e275c143830513c21f9c9c18361113e08940b4835d1302453c04882af1fb6457c3138ec88a3f039c1718305086709f413c8e6513ce175407384210c3a182c30c861313c24e0c44f822502c605ac1bc839f13010c5e063839d062d0f961b087e702670c1c4f040c7825609f413d802b24e6039c15b8a3b0266031c16983e512c20e742768a3c87cb0c2413e827b005649cc4d8827d04f600ac9398a3d060a28b49c1889f09ce212451a8dad14721dbc2dc880a818f04cc13e827b005649cc07382b70572009400b80c7017e038494e9383060a28b2063c27d21aa09e485d827b005649cc4d8894b04e2404446480c5018e1a6c51e8305145a4e0c44f84e7109228d45188095257a3f148e480592c2a28e440995611bcd04ce13e827b005649cc07382b713620fe4516830512c213b434d8a3c825704cc0958305060e0c5e4ad89eb09da27ba099c12b13d604cc095827d04f600ac93980e707ca0c244f08949135227bc3c48deb0d4a387c8948317218d0f9613e827b005649cc07389e11352256c3c481bb01d24e0c95088968437039c10bc2e1061904ce095827d04f600ac93989da825709f413d802b24e6039c138821b129628ec1f28a2d0f12085c9c19129218e042c44b8873061228f435282e701e203b451880951faa00d403f881310361ff4457812b02664f5483a913f0a3e44ea1f2c27d04f600ac939830512c213b41838a3c84370f94182827b0c020fb4863827d22520f9407383090e0229444a88ab527521a9410d8317912e1d9c3b2887305ce03c4076831708651c061f683090376039c3d780bf26921c04554886b14991c0613d824d218e09f489488512706227c424870090a300ac2dc876f14aa139c523880b89624d442c685170f4d1ebe13d83ed061200ac3d78a5510a229343b7880b09ce291a428c27b04fa44a40dd802b0ed2166c1de914111221e8442491450676379a3d7c27b07da40940618309049a06ec01580e704f24e0c9c9889710e622241de875b0f5e1d9c3b282e701e221444058aa9129e567418b865b109629a2405d0250b72202c8a081e320e921460739383112e21cc17380f11aee0c2413c8a91129a567418b865b14c2212e04a82b2901716e49a884b10d471e9c29984cc8c030f9413e827b005649cc4e381ed0c0209ec0738309139609e488886a5128e0c1415689b31faa4e0c10d8059112e1d9c3b2831710e603b4173460184f6431c13e912908670cac897431784f6431c13e912904f2444413882af055a450c7ea86410c4e00d442886011016218c18b937087cb009400b80e1042e0aec4e3895709da272c1cec69b00550aee13e827b07da44a481280c512c62574188895e842f00ac07382e1085606fe34d830c8057039c13e827b109606fc4cd86a30056085c15d899f12420f9421987db073a0adc3b18899225222548634921909606fc4cf8017004a0aec07086a31336039c13d8921056e409449789b3018a258a497c0e7056e0e7444b8873111235dc653930313863a6c4df49218056157c51844339362167c51d43e59366167c52842bb8c16186434f83090c16186434f92fb042e165c4cd884b12420aec52885990866293215dc27b0d46039c0df82bb056e431c30c860b0d3e4bec13e912913361d8c1f24921909606fc07382bb056e09ec351860b0c321a7c97d90c704fa44a44cd87630f1a0f963ed83e51132225648c83390f0d1e36528896309d2291a219c1cd251212c41159310857706fc425802b145a266c10b85970c16186434f92fb147610cc4be889b039a23749de8961057646ec94484e914690aee2cb827d04f21314274858f0b2628d428187bf0f824a2426e8a37047235b41c0816f142d085e07381bf12420ae415d884b00561e3451682170d46266c3058619112a43d4169869f20924bec26484c501ba28ec8c6919512c213a46ae48958b8e2252490c84b00561e3451682170d46266c305861904f6450434f92fb112b16ec51d8a3904b24bda3c6c6a3133606fc073860b0c3209ec15b8975218e450434f84c70d7e44ec65c862d2286190449d4583866e41d210bc02b0d46266c0df884b01ce160c4d989b1056e1d8c3ed8eb9042e4be22c1c58300561a8c4cd81bf1096039c3c68a2d056e06ec9818891111e22244248877125e5824490896314aa4a644d3478d837e039c4cd92c5112e22644449303123200ac351827d004a005c3c686ef133e038446491b48b07212c0df899b0d4600ac4bc80e71366270c4d88761056e329c0e1821b1122223c44489cb112a21dc44b85831aee0e742518e77137d25e601586a3133606fc42580e712f2293451c87db056e4c024bcc02b0d46266c0df884b01ce1d840de8979145a0adc9818891111e2224424889510ee24bcb0485831242258c2518a551cee269e6bb8a4692f31a8c4cd878b84964bda1afc59d25ed00ae4cf835f13361f6c13e827b07a6089c1ea87b50eb6072c14186a3073a226448c878b0b2e17ac01589c30b32271a015c78b00561674552435f84fa09ec1e981b9039625e414186a3133606fc42580e70842009413c8017149a) (ReplayFast.packedGroup 6 0x21be015861d2485190e3218a788e6b290c01583dd0fce4e0c44d892314fe28741c987348f1b25c455c8a5104aa0e4c6cd464392ce13b453841eb83d6190c437896b13fa0c1c3c649fd8abe1fe4521496b9522295427487f91569190e0f5886f0c862a4453c84e90abe2ad2321c96b03d61a6c97d80e704aa10ac074800300560f74210861d04fa182c01286190c26104438082830eb612ec2e689fd09d21aa439e8abd14e21f6c47d867108c2227c44b8899099a20ac43988fd123202fc10186d70c861e1c08c86ef0dee420c72f8ece93fb095401583dd151e2a5c4388a8c92d710ac01583a38d3610620f5c1eb10de0c1c4b941eb83d6258c4ff897b12d621bc4b983a304b209444b8856312a50e8e4ad89630fb627f44b0828312de0d7c2cb8599266625c21afc9630fb600ac1ee91c3113224641d141eb92c627fc4bd802b07ba255c0f5841505060d7c4b749ff90de1a6c4b949fd80560f7407382b716aa470a437c86f13fa157c4b349fd89d6157c53049fb8cc650340404881856e562c981486f910221ba4fcc62f0d3d27de2dd80d7097213324f9c06f1e6927c62ce92a493d3257410649e784ba03742e689e5938e0832229c1cb08a5278687c833b21a9277e12f840d1ba12756082802c8a0304b428048f180e600b2333c7610b3223f447888f28ccb1f1c3dc87588bdb199c2f6866493a7193caf849d1854e0be24e7c401249d27362e681cd07be12c406f84cc8033006474849cb803237f24e4c0191ae1176e00c85da9273006449c44c38032130a1b4c01906d1075600c81d4916f006445b49c780324c6a4e2c0192c05270e00c92e293830064b0949bf803256d24dec0192aa926c600c959a935b006497249a780324c7200fc019003d267e00c8e9c933700647b3498780324f024c1c0192769054e00c8152930300649bb497d803233da4bcc019249505c600c817092eb0064964495d80324cc2355c0190d55254600c92328edb00643b6494f803247324a6c0192395252e00c91ce928f006465f402d803200b230fc0190c3d24eeafb901883db09f413c81ed143124be25881e892432984ae68a70912b261c266488784a25702442c59118a5218e01e845890a3039c5218a71272629a2405c23514b512b612684ac8f5f03f476c479d87ba1e723c4c0711ca11d9e3189436873b1f841ce43618c3a0d82380d3a1005506fe30e81be8633073c18c46a3820a386233cc76f29e9180631686788bab0e6c72d44f984b213e22dec7e71a5d160e2d9951281ff006417080e701fd147e3ea94f288671874aa443e5871252521efc5b325e10ece2158b6e873b0e5c66743618e46555a1aec3892a010d6e3ed943e863b100ca8d42e5872e2c7a171c41f110906fe391831c82570414ab940c78f7e0e02015c39d06ba04ac06381bf06c200ac172835b13c2275c17189eb2706225c44493bd039a4d7c4f4435b81ce0d7415b81bf018e037406382e5237609ec095827d225209e4888802b037e09740938095055a44bc1ad8a1c805706fc06380dd018e06fc12e802b076616f498c43b3876606fc063802b04fa009430c8279097617446f891bd055a0de21d9c27d04f2031c01585d1237a084c1c087b70f7e1a8a1b0c305037f0d7409580c70056039c13e827b0436097c79c8dd106c225740df8cab14490d861b080c70056086c12f8dd11e720d7409580e704fa09ec4ae81bf056e44a40b98311144105ce0e1817286c300ac063821b1e72039c4b986a5074e0d843ee897686c30d74063802b04be37444b787690bae3ce409583a712ba25dc443895e86bb09f413d802b24e60e7451e835d12c228c4276855f14750d76063802b0ba24ef406e92bd04fa09ec9398095146104ae063812b01ba04ac1ae83b3060a0d821d9c02b04fa09ec9398a3086c30d741b083e114850d8609580c706c203741ae43618c3a182c30c86132a550d7609580c70056174418bd3bd012a4af2174c30913dd0b9601585cf018d07a607e8866825704ac1ef81e902560f9c4f042e380561724063412b84fa09ec015927303d204ac51641e9860e031c13e827b005649cc10d87ef03d2258451e92b1050f13b451d41e9818e00ac10d825f1e7237441f381bf81ce108430e860b0c32184c1d383a50732256c4f789e90f5626044eb80e90d4a175c0f4412b87e6276a063c12b04fa09ec0159273037e26c406380e7042e0a1c13e827b2252160c8634287856e26a210bc029002e158c0b041bf8056039c1708217037e031c948802a842f10ac182821704fa09ec015927301ce009400b895b12c203841434217818e039c210861d04fa182c01286190c26005c08580e9049204ac10b842b24760b8c0dd80e105ca25741d383a513ae1eac4c083111de638a2172c28701cd0b8e0638217247604ac085827d04f600ac9398029004a005c07089db018a40bc80883a502c20cdc7fe4217873a039c0858216857729644cc8a18850f0adc15d41eda4e2262a099d38324460ba2063c0c7025709f413d802b24e607b2063c0c713d617544d4824d04fa09ec015927313b606ec09580e7084209e414390bb21aa0b94171813313de1f8c1b089d712ba10ca099c27d04f600ac93989db21aa0ecc073827921760b8c172831713ae04cc2ea80e7084209f413c87e72706227c44b8225130623f218bc0e705c6)))) (q (q (ReplayFast.packedGroup 6 0x3764417883100b2205442d880700f603048d846df869e36622c4c8510b2e17842ef86df1c42029c0a48d610b111b7e1a780a70dbd21462cb8e991bc6029c0a4833b0a6a20aea3f8e6a8f632bec579859915e91eae6de93bb1e5d1ea66da92471df11e360068a2f2ba911ce2398e248f0f381478d47658d0a32e239ec25112051aa607a86a902651cd690a93470dad1c0674385751d15190e26485348c33186471240e580b2039230cc1af1ce1182e7c8834f1d1516de2c48c311cb916265ec8f07066e3a622c3c05900b603921f8c6230c4e3a621ddc5870b110ec62db9111203e0b4c85d435f839a0f7c23389cc857b1b3472a42bb8d261a6430f42898d2a1a744e2428388c23552138c101020a2602111c1391d19086e352959c842f140c24641ed90a228c20f5c27d04f20e7c9384025804a09f413c81eb07060c1c10b821b044607b41c9899d24e2289a111c359071221ea10dc217133215a44a94217872a0e1c1c882ba83d7009418381eb04461ea43df802b0816009497d835f057a07ac015840b042e1ea43ad828304360f7412b8289050607ac015840b0f521d6c12b83b101ce03a41ee8279085a227c44c882b1232046403a82b304e2095c012827d04f2159c43889a3075a2b1c2248e65154109c63f3802500560f7497c87870b3209c21d8c02b07ba290c53483b115090d7e012827d04f2196c33782af0ce20dec1af8abd0f1a1bdc55c435f8e6a29fc37b8a84844700ac208869b0049086e0128307043607ac012802b0d361c0420892fb0f7e1d6c1e4828304460af655e873d0dee2ae42b28a70844700ac1ee825704460a265268a5d050f1f642cc9206844707ac2e6825700560f74216889912321f9c012822315621e1c138c6f710e22ab2111c25700560f7405f811524da00ac1ee842d113620e43f381eb004a09f413c8599256e21c44d18ac727360f940b183811451086e0f58025060e1a6c10bc02512c600ac4bd841125f60a0c4b8896f04b216641af41eb8056009418383a28053403c82083392059009614386430056039c012821b086e07ac4f7896d056e102451e40258056086c012840d12d90096015843701ce1a943d582870052190c012801701c2085c4b684090c16088c4ed88c907e2403a111c1eb01ce09f41388279056e0af41dd89d7129226a412b83110376434c8169115044600ec31582890eca506a305c27d04f6456455189d70622276a10bc02b086e1eac14386430c1618643f183bb0d3e009400b80e10c8600ac13e827b0812276c51d88c915460fc410b893a877707ac073827d056e275c4f58311042e45648698363869e41fa111c0e701d200ac1ee842107762234448888f1126220c43b892506c6088c3d8836486c70d8c3d947ab86b20a1c437864301ce0b84015861d04fa182c30c82790c2609ec1868999086e1eac0f5837b06f20adc3df823107b625a2143c86f0c3a09f4305861904f2184c13d8383050e0d64529837b06f22b043df823107b625a443a87aa850f21bc015860b0c320a1c1c383911432250c47d896892870a1c1c389d710ea2892143c86f0c860a1c4af856901ce09f413d897f128626124afc0e70c3a09f430586190c2609ec51387ab12870c4415b8961068a430a43ac0290c8600ac1ee80e7056e48dc4b08875068a250a4a9c98b070a261243dca27070a2962143c0e705c20c3443780290056182c30c869f081228fc51e89890ade0a1a437c0290056039c13e827b10f60e0c1c98389072a07b421e895f12d61bdc1a2832f068e430c82b82b712a6259c437900d018a26ba4b5c87b07060e241ca839303da257c015864301ce182c30c8961056e259c47d8a1692cf09f413c827b06f649c41bc87bf2a2a26224b0c27d04f644b419590d092bf09f413c89d724e225fa4add323006a215c42e885923a620644abc80328960d644fd490382d6362243dc903043627bc3fc887a92a700ac01280171435240e32180e705c200ac13e802504f6005c1868437120645648768aa3066e038410190969207039c321802b05c20c3421b81eb056e10f430580250c32005c37b83f110de038480788c911f7102434f486f8056210c2068a4087e3190c0f5802b04fa009400b82d306720d3c8168a1b07e107ae13e827b224e431419c9138805300ac1ee80e7084209f413c827b12e61a9443788fb12ee1f74014896f0bae07ac4af837b06f21c3c3df823107b625843b481c312b6240c97941eb805225bc4b988fb12ee1f7443780e70d4a190c01583dd05c2009413d801707121c545a48961061a256c203840901c226ac4bd402991f625dc437864301ce09f413c827b05062584014818324e2257c1c4831122b2449c88a90d30df20d3c15b957d07e206b47ec402990de23ec4bb828312c207ac13e827912a6255c1ca895f00520dec3df890692af0c44073827d04f6254c1c39127056e256a47dc56512cd00a64ab86430052005c4a98161029a0fc484b47f38fe64ac2437c02b01ce0b8421b830c8c8721bc47d85610aca190a47dc86f0dde07ac01587a30ac21cf447d897b060e266420c841112c6257c2e692ab070a37e44b748fb8dde00ac3d185610e7a095c438c30703d600ac1ee841908221734955856514d22a144388a428e7b00ac1ee861d0c16186430989710e7a0c1c55e8a510e021f6c47d875b1349) (q (ReplayFast.packedGroup 6 0x1cc61a1857e8e23118429494ae8c1737d410681e30bba178c614860b0d364e722fcc0050bc2177c0f1803902a21c0409687871ddd15fe2bf81a5000a39c473d85291d3213246f18347014d15fe2bf8041034a003431285f908ad1c06002832d06763ca22bfc0e51b5615fc0028e7101ca36ac0d2800d0c4a117c4538803114a474c051866317963a0436fc3890c8917e60028e71114e200c0d2800d0c4a028c2f386630e661c022bfc1a511ae003216dc3451ec503960d280e50bce0034002852b0bf23c449238037277622bc2bf82da8bf3069407285e70a56003405185f90e660d1472f8e7a8bf3069407285e70a5614b40068f63248e00dc9dd88af0e2215fe40d8f7081cb069400287bb0f9205242fc873101ca1b7c28b875881cb05242fc873128fe00140728eef066e39c2072c461029217e4398947f00ea069400680e5103622bc19687a881cb00cc040857f01c91b7e0a486de8e6308bc11e8075000a06dc0d282931e361e342948f528bf30524117823d00ea00140db84f70bf20a4a36fc22f047a01d400281b70bba17842b845f9800a0694aea8459850a0aca149c1a5000a165c3dd85dd0bc21f243ac8241a76215c20d2c0050b2e090411e85dd045e08dc2ef85e3034a118429582b1036e1324106812708b20a4c36f8b7508e71a6c9e3429388b2165c11b81a50a5608bc264820d097e17e415881ab1b8637141498da288b3069429584bf0bf206ac7228e4908b211ca36fc597046e0694295822f0992083425f85f9035600140c58f151e2e37d4149c1e3052517e60d2852b0a2a39340028f1b0562371c0c5822f047a06dc2cb8241046e13241068e0f024e078c08a8aca88e7165c11b81a50a5608bc264820d08e60a4a22cc1a50a5614a400284591c6e11761a28e5c88b3165c11b81a50a5608bc264820d097e14a40d5845903c60d3c7ba82931f0911661a78e2085571ffc4678780834b069422c852d1ec6001478883451cf5069622e82ab0bf211640d2845d0e0201ec31485dd035a178424f85710e5a001411e87c906fe1cc437e832f0efe39ac09c86df06451cc6314891b115a115a22ec5f90e6236ac0d2832f068218a42fc845908ba016c01b845b286a22bc40d8f71030639ac73a8223022a378a398c5f908b21c062968e988bf3069422c852d08ba00143168043299222bc40d885f28260d14195833d1e0e3d1c2fc8dd900b63dc403f81830446045471045f9847a1f240d682231c420b4c77583bf054a3afa0d2c4590a3214b400285dd0bc23c6c79486d10c5217e46dc849f035a15c4738872d067253241a58eef115e22ac785885f121a088c37e8df50efe06943b28ec48bf3001473884590a5a0014794862908b622bc40d803706720d2c7778f0b08ba1164002805b1ee201fc0c18223022a37d222cc0050b2e116429a947f0bf238dc72e832f1c611b7e30a8cb88bf351fc00285f91e520cec77745f9a8fe0d1c1968f0688b317e43a7851703561b7c38082a708b11c0611e85dd0bc208bcaf185708dbf1d3c31880050dbe0d0c19b85fd1ddd1b7e3a78631000a38dc1958e310bfb1e8c2ff45f9800a17d62fa85f91c6e0cf471e45f986860d2478545f59ce2389419f8e7488bb06ac74081ab000a3c541a18e45068a14b47ba40eb808e0582002c2a30bba1784002845d01d61d442fe40eb81d636ac730845d000a17742f085290ea215c473d8183277503ae07582af001903ae00285290bea0014075845d0bba17843a88571030606d419b85f927760d246da87ab0bf71b8492145f9800a1d442fa87310dc20d249218f2e8beb196c6ef80048b432f446a6445d800a1d4422e44a78c4a3c0222ec2af0f86179c36f800d08c200142cb85e10bbe18d42538e7b0bf2189422b88ab11da17d470286e10bfe1dfc22e87010b4d129e00282af0dbe1f0c31a85e7001a201c31380a30bc2177c22b88a51156229c2fa83490ffe233c47688031c0a1b842ff8f3b0cc21dfc22e8f37179e15d42fd85a109ce129a403c46106923cba3e1c52d00091cc673d83371df11b7e002823d0f92490c37083810ace51ea369c2ad0941116623085df0bc639847128e7b1d163a0413a8041088a04b40308459114a001c3fe8dd3013657d474346198cd6187a305c5dd0bbe1614649859b0b3230ba171c49f036a0b8a2c4c5df0bc216dc702860b1c990b8e2ee85e10eae15c20d5c5e10bc6125c37a407b8da21b4c4158e8a800b0abc0028149012601ec2cb84c905c50016049858900f6179c30c80051e8e080c26487311ec6060c0d593bb1bb10016049807b0b12186419c85e7000a3bd410181af0e6118661a58331000a3c1a2c4c09300f63a6426485890bce18641018e75000a0cd47354619812601ec26485890bce0e0c36f8e750c321cc621b840f00961f0c11b94731c360f6c17e938a8dbf0f740258e99035e1b7c70d8e6a8dbf0cd473a45898b2e0524171c53501df51fc2db407b801a0fc42cb822f046e162403d8de3014e078c0a4820d08c209042ee822f0bbe178c6138c29055a1664617869b024e4f1a03dc46104ea00342cb85dd0bc208bc11b86df1c42029c0f1803b0292083428a8f91089604b41a48f47066e10dc03d8571180a1cb4225846101460e0c2f085df0bc6198c3988c27184a24141d080ef0af20b8c5ff407b807609d40c181b502a2) (ReplayFast.packedGroup 6 0x8cc11c814692070e2465d48fb96022bf41c68b0c911b223458148d789861632464c13d0301224e9f08b9d1c05223e68a838b19a122364468c748b271f142c9488d89d231ea43dc575190521de34294e690eb00eca2848719a0213ac684486f87d60c8a42dcb2319d613a46774851963213a4660483fab1a2cb2141cb471a7a13a41414833928a4aa470244b9930600b428880d503aa12e405e4831a01e43a40f19058905f167c2cc8c2683a7074c415c1cf0059201e4c181268fa308ac97347c9884e05d407247c3a5ea0f523ddc1151fdd1eae7a289e120b5064620f8169032103fe07f82f88f530bac725406d80da01a4072479589ce2b6a3c6c03719f11e1e31191d08f0304940724779879603923b2d3b302ee1442398c1f501c91c467a183391de117e602385f88e031dc420487a68dfb1abc43384e126d51b9e05b80e48dc71c7c7ef421984960e4410c46d981ca271c2fc4005800a27ca33bc00513a5182e00289e8857b001415e4609800a18222fdc0050dcd17e600292188beb001464345e7800a3aa22f1c0051dc5178600287948bbf00146b245dd800a47920d9c0050365174e0028dcc8b6f001470444fd800a13f22c4c0051d7515fe00295ee8aef0014aa24539800a1b8a280c0052c1513fe00295f2895700148d344a5800a58420cdc0050335112e0028efa87e3001491843eb800a4c2a171c005237d0b6e0029326857f00149cb4275800a2572139c0052619090e00291de846f001449e4223800a498a104c00512a106ae00291f082db00143bc4135800a04d2079c005127d03be00287d081cb001412140c1800a1b8ca3540a78f461062051c00503ea486204dc4e1076d024e00282790f221e6434a92630c3d01f601d803920b100ce01981152b6d01ee34282c91c964aa2007c5f3095500361cb8576800b0014079852701ca03bc1ee80a70b1205b40078e991c4a01f43968757001a0fc4051812d1b2e01ec15f8e7b2506229445588a7119e2434401850109fe1bf432f85390fae1d8400285d30d82484203ec0e50b12003c712812d1d3201ec0b6844b0bbe178c049807d093e12742bf800d1cf6398405183f100824a0c13a8061114a1ff442a8007013619dc6e984bb1d0d01f60078dab1c4a03942c48e9900f605b407780a7000a03cc21b82a31cc2030403e8183075a148c15783591cf60034a468644818309d4019805b025a112c00280f31026001c46787fd025e140425284c11d0d01f60b6800f1c4a36ac019805b00fa04541118de2812703942c4800f1c4a04b474c80ef014e001407985dd0bc215c429181831cf618a41f581db1acd003e00780a7069e08da007c00501e6148c0728e5d007e1624096827302da112c2db80ef014e001407985e70c5a024c17185f500b6117c45287fd27d250d400780c11dd638841df82090b96105a049c0e50bce00340b68e5d25062294457881b114e200c0d58dd923a6001c01f8589025a09cc22593e90afe024c6e9806128ca33b415c87fc8357001c0b6862d01ca397401f8e0082db03bc05385e10bc605b42fc927d03562f2c049800d0bea028c15f85e7248e0b6c45288a70306474c401944b249a10dc2c3c35927bd0afe002852301e505b60728589089600140798e9900f63a040b68e2503562f2c096800d1b560fc42c38033057e229492385231cf50afe13a87fd0136028c13a91d310aa1ff476a82bf05c2227473345f981ca39141a78f748beb03946ec834f1b4d179e0728f63069e390a16dc03505b64e9a2bfc2a9014d0b6e913845c852710dc2e6841881df03941498e991e8e0d240778e5c85270a4c16d445d806a389a16dce75069e03bc71e429386960d340778e24814f029c0728f291ce20d3c0778e36847b008c1664237855e179a117c01126a5088e00284cb01e5029e00280f301ca149c05341a5808e025c70d40ef800a149c07940e5800a149407940a7814e3a641a38e24814f0d0c22e400f800a03cc16984cb1c410016072852d034a03940a480a7001e060c00280ef1ce237d47948339069617e477740ef801e039429581a5001a0fc405183950cc62424456845705b639ea072c00f03060394077829281cb14a407281a5001a179c00780a306860e5473d8ee525050396002800f030603941498f2928fe3bbc19c8e7081cb06942f3800d000a03947889283114e200c1118e710bea0cdc2fd8eee84471cb400280e51e22069400680a3249903960078183034a00143dd85dd0bc21f24388400f844614a4002822f0afe069400682232baa08dc19b8eef0292189c2ef85e11c0a3c6c09685f50f9208f4142837f0dc20c841df8ec5089600fc0728db904e63c44a648bcb114a22bc78a91d310be0184a3291b10572003a11bc22f000a1f2411e81a504465754142837f001a15fc31382730146179c05385330a4222e46fa8f111e363bbc22294c914ae1b64452883f1e2d08be0d282230e62377a111c57f045e0d0c117857f01ca06942f380a7068a0cf41958dd91c423c1c7a381ad044508be0d2857f01ca00146dc8f29046e37d411785e70c160ce4777460b800a3ca40d6834b0bf3088c785422f800a08bc2cb81490e0214d4a3f8eee846f0694006857f0c4e00141178f11299222bc41985f9014d08be0d280050b2e08bc11b84610a56179c3b284c90c151d960d2852b0bce))) (q (ReplayFast.packedGroup 6 0x235a701c6271f6137f69ce8c289bf7181c34f4df98e42133261acc3515ee13a46214df5a76e314a6f6c99f09c537ae3df87c10cb1379e29284cc97ef285c4e14a378bca28da049c69d0125175e12585d687bf378c1ef4be587e62f9255fcabf17ed258e363896293a31aec4e84d978dd2365a54fc7dd153d318e1268c629bcb05dc96647018fde1c0215dc2bb1bc70c240124965811e022404a80250059088e142822291530924454451d806e14722ebc5d712c936261288d888a3f1bdc28f4617880e185a52fc3f914bd377e1268eae819b18940664ddd883e37726ecc6ab0cb137461a4834b212d373687e90bd21f623548644dc786960cd486c4aad955a09e41bc47fd8ffa50ca695cba3029a3052536ca6d1a5537161bc837f04fa285a4e1d50b13852e6e1c88bbc93f727ec1c2955093e72e6c4f94dc3870a0e445ca4dbd828203926dcc7f10eb1302637083d6934b3024616453d972a14f45da49138fb626944894a2d945a35526dad3fb0a9936ae29c88d69b4f022c4a3894b057e1532604cc09185e1c245ff42cf816e0b3a6d1c94b0a8201ca638d4f1171a0e446384d9f86c2187a51aca3501dd366e6cd8b8897ef2fdca7d8c729b372e045c794db16d936661288ba987ee2ea26cbc3c30641036606980d9005936162b8851928812a2e0e68a8a9aef0f8c9f64d718ede03ba545c2351016072c5454d6d84ba03740934bf787ee0fd45fb40cd807a033248bc9170831359e22584189583271c5604223969a088a6b2c1f91279358634c8a069a5f32046338be91e3231e2562c25d257a2b1268ac62312cd16162c2882f185e166c6a74cf984d6049a67bc02b0422084c02389c699db07542c74593846a164a675c2d31fa9339e80a82d52199334616b82d12051333e82190ef05a644ea665c231017a253a656c03d195a218a618ceb71861261601180b9130933067848ec305a239ba65fd03521be0b4c8974cbb8d2e1a4436686cb138a27ac3c882bc99570f640e7886f07a9329e8a0904905a643d2649c52d1c5d321e213894f005a03940a08380990712642274c319ce637dc1698ec69827565c93a4a978fb2481a225c0dd04ba4884acb92bd024e112c54b4bd9a57a297232fc6251b3e197a5e8c169110d29f695e9221245629f24c2c24313092f3e4d895969797478444e801b091d2eb62cf8b98973f25bc4b58043201d2e760208ff496df4abc2b847258e4a19625b5d131206e0b4c8704b55884a0392430c64110c2512a5a5c62712cd13d627a93ce963f010c73f4ac98c4e2b2256bc52909412b2601a94c69583074c20a44bb8172075425d48d58cfa02a426888d51ba52aee55d8ac1180e0fbc6104ac78aaa4fca562c523041925c6002897101c913fe4d1960f09fd0f461e8880a958719243954ac187c20fec6094abb87f210141f68ce8871b2aec5de8b95071a2e8a55fc3f307fe10046104abd8d221a5c3b68a48957750e41c5839719950ee615b83b895732efc5d18b731e322eda55bc49b09992ace1278af4956315dc0ef4aaf8d06219a556ca1706f92aae50b92da95531a043be4aa7816e5212514ca2916812a9650b8380944714045114aa18c5e2a3a54fc7df0faa363a4dfc0db01aa26fa54eca3907b52a6e31796052bb21e7c3cb857e952f03dc4be4a37979a167c2cc8c3e940f1094077816d82da28da2e9ca070ba52a564af942695272deca5684cc95231e8c31a8a8f8bce1a7a546c77b29452a2e2f3877c9513190431f911e894b291c2524a858c6a3a5c34f4a818d3a1a5450b4a7f8a024dca509c01b142529f6002848e94eb12d44334a6d8dee34a2534c25325b1299668686f71a1528b66778a2d198d1b8e3fa86e294c711842504a61800a123252ec25d0419296e11184aa94ab508c1914a4f8aca159c1d64a49942e03ba523c7bf07860df2520d0ed21a60cec82c4a3f8fd2129251ed4a91a5928ee87184d121c928e63408a378eea187a51ace0d0e4a187a519cecf13ba367c2f64903920634a2518c5991c1527ce65d89f31a5128b63848d5294532bb45a38ad32aca2d12513c25315a1289637682bf0a0a0602511c5390a69288600c8664943f10a433b9224943721242694a19a712520250bc7270e46187a3a6c22b26c11a2e34580ee8e871d0c3a680ee942b1a1430f4a1380460602508c7a50831283e07783db07d61caa506cb6b16c60c7457c4a0b87d64702504c3c5016e20f2503c3c501c9281617080e708521e7c34a869d0a72187a501c7970f3e03ba0d9c1b3075a27fe3a3875501dd27f6374877c93f732d41c48d0a93e70e3c5d549ef8a1e15c2100c20104c23b342b849eb938a1d624f4c0c5182927860cf81a901c9276e485866093af02b4070495192a2412a4e9d47522dd27361428b4d07d60dd42f3861e935f0a145a680e5129e12aa4d5c553258126a6119822b041d268e3df87b50eb1267661583f91a111d9e3e087670f4d262e13780e4931318c43708ce6930b0604072497fa2f20d3c844497b8c7e25ba4bbc9c50411178e022957b26ea25342f149738f3214024b8c547091125be312940292d71894a3393ce92d30d3c826496780b21904a0b4963aa4a266a4afc1a1036203924aed04709a241124a9c34721f12546399904c9293088c1504943938e039249fc139005924f6091811b01c9246e03190da921b) (q (ReplayFast.packedGroup 6 0x1fea5f1cf670dee4a6a5f0c4971cd12dde7f883391fb92c862a79358963b07ec77e4a9f953e2c7257dca391e8a0c6c1ed4af7965e2cca2bfc7910f3215fa579ca170636536492f4ae189da364c18e8be095bf13b4a818be3029a2b6a54fd50316ae3bc4570494190562bcc54f8c01186e25046234a9f953e13b456f8c3509623e22579cae715f62bc44a0c71512824b7256dc4ed277235fa333ca0d153e2b6c12695030bd22c847cd8ae08333000c4158a9f0cce2b7c5bb8c01188e310c5fd8c3d049e107c38a83e50d4a066256fc4ed04ae17a45bc8f9b1805199e54f8adb15ce2bec5658af715e62b94129841f0e2a1a943334a0d941a2b7a56dcb1d15b53e8e7798d909f370f9447a4b1d96ca2bd41ae8b1c9f2f251429a4ddd81d23772721ce4309411d963078e050ec93e5601b80411f5d3e46342827b0cae4fec51c8a489f1f0a545274f8d8a8249f27c5cf6d28953d1611883c1070135f61b5836d079f0f3c40580e487fb34246ac83fd1855334e6698d7d21ee42ec8778fc528963db47a24d7d9f523da46be4b2f89ce13b459746d799461b5c69b4dc79ab235542738d3c97b7371c29a4bc389d634423cac795178613ac5ed4f8989da28da7c3cb510dee2d3a7c1c4ed2a4530ee61d8b7c9a3313542504785969e53ac5a88ba90dee3e0c5b494110f0a166468c4f8599960e027c1cbab14da34a468d94eb28213dee7bd80ee9877313461d93b9188d275608089d49eff01a42714f638a0a1bb26bed1b127d2215c8c791212ad23fa24cbc7b9132d334e80893e9208520de3db883695df139c577471799a6336438b8d7c9ec312043924e739ec23f12388c7111ce5008601086292501100e2018f629ef7088c35e4f79822a36a248fc641123d3dde3b687a69eeb43bc8ad833923213dce3749316879f03941e78e749ee3253c1c04f6f86421e727b5c7b52af13da6300862b0c4e46827b3cb471ab213ac69e4f63a1f24fa48c84f61822a40427afd535277d3d6687a93e923193d5e8fc8f9c9ea707342c74f4d8ee217ea7a4c13d10dd3d1e109925300b9316626684d518a50ea662c83a89e8b18049e74f3ba18204bc8824dc7842a1e7262ccdc722160cc48b44c33986a2bd42758c328f971efc3e387cb14692d565aa832296ff19dc30f468d82b649822dbcb7f070e0e5462c423d8d1a0f3411e85b69e6f30a42748c22967349b454b8b389e6b3fb47e78e851fd13cbe05589e09e57010401b8fb499af001407280b30059240e48183850726335a794c2710fa11b9e05986e68ba74dac2e94f27833e3c762bb93409e3704e42c44739856e1ce278cc6cb05653c5e08a90089e2b0074084813c997732ec3838e3c9b87370c5d1838719693c4610a853493d327a45964f0f90ce399c082848c9e0b3c1456648c58fb62312785ce4b09992f269848bc89e0f34f45a384e91aa9345e2748d168f0b1f643c24ed9879a3b62782d43d160127d64fa8b829e032efc1fd8ba2983f42840c58fea97fb2fc457184e917d52e6e0be8bfc91e7095c4794b8d8aa6288c9ac4b37966e0e4c5cd4b7f96fe0e245c64bfd820a55da1d9c3b317fa2dc41c78c1e966f2cdc685433b8676454241fc83f1a0d332e11c8cca9d133a24a1a48c98cb2281a3bcc8c90ef13bf60ab81f5000a00b277dc33722a13be61248ada9deb095c1268aca9de716746c14ef1829a4ee246ad0e3218a42e446a90e49ddf1c0c385861e9dd73f9c1a78fb29dd34544870833923013b9603889c29dc745b49f490de9d3f007474f4ed98d1a1df275cc48b1d713b3609e83229d93192c5304ec794064972762c6a502653afe07783f10d79287e93e8a1f0d693af61f8861e9d77285c1bf4eb98a1e121c7c6865306fd3abe35d810705f13aa64eb83d89d4703bc33b872a9d3f006c0ec806c9d3b285c1bd4e99806e01047d94327827a0c9a74bc7d713e13a462d9884e81e7046c0794e8d85de54fa745c99f03d13a1e2ce8b589d030fcc9364e7b818a36b273bc14107b125fe4bf90de9ceb04f41924e71a76e08544654e6b9066392ca364e67933e1372415cc4515f213b462443d787aa0f5c162882a9317399c686840318290dc61b8898a9cd34e246294dfb8c2a37ea733c3f707ea30ba72dce5b091939866868d070b32341269fcd411a8e166469f4e5d976605346fe4e45ab460fd46fe4b699c8a2eaa5a8cb6916a22d942758d6a96a3139c2768b50831f56fc0c747ab86d60f040724335866a0d2c1989162866b440419a90d68f3b1e743d54e5ba47e19da72ac7990f222922728c7d511fd393623b84b30c3d39262748c689c8b2b442748ba49c87138493e4bc58f2a13b45e24e3f83fe07e40724d8f819e280c92f4d6f864a54942c44b6996d2363c2748d6e9b7b00b409ec13d1b791ab615d86ad0cb138f63e587bd0eb138de84a90eb066e455a718c6350bce1e4434f4e2ba5522512714d5470dc22d560a0813d16aa0c82713c7e90eb135c6ad1839117651a2e3f78d708d0f1a1c3454e25829a065209dc13b0dd9176e2ed86649c43114431393049c3f51c49f986b703d12b561048a03005504ee09d80ea8e0b1c14104479595ba1e5456a4e0f8086383a70cc7e913d5384e3f487a69493109c5244b9d807a2e72707c03b007e3ffa167c1cb059d38363e38e0b8f821bb44cf4e0995fa13b462b45098a12) (ReplayFast.packedGroup 6 0x31a081c9c70421031e2308199004a031c34e81030a4e3a4c4cb8837268208dc21187ef0e021a2c3d38f1b0eda46ac3358c5308ee12841548658846f06640818e932682146406385270d3a1a540128237075a185c186883d1f1e4edc579902518a5185e11b83ad0206066474993410a32031c2938997061a3e3c6448eaf0466100e8f48c5287af0ffc5f283e7180d08de081826f03323a4c9a085510a32031c2938837132e08bc34e8695004a08dc75b883d113a1dc49db8be108060f5c37680470c3e0a64159440396fa08bc1768778846f3a4c9a08527061a08dc5c9900b080632fc1ff8aea8807430c7f88ee303ce0d2c8074237a5da08e46444103818e066401284030096035c08184231e720abc1568b1d14c5040e0cc840301ae2b7c0638403098a06640fa867901ae012c2e88837132e1a740a4802502063adc9c595ff1b1e13843b881390f4e14642a88b1d18ae22dc4b287d300a63c8411b8b9302c6402c0ac86170da645e48b6917321be3f8c8b791710df2010c4da84d10aea362468746d387e62da43698d271a2213ac59946d3965e4ee468e46179fe23b8c1a58a3b21ca21ec8734103a62a46ac18692a3125a040c6444403804a066406385d1080614640af8157079d100e0128199018e1a742e884032376265c2a8830d05f20a5c14c82a5054e315c58a90a6880720dc4cb87ef04be3ce43d381c9055e0a8c3b6865908fe315a1e7cadb0999031e0cc80c71d264d040cc80c71d26185c28c85271bf6100c75b8685019e20f444e89f90c424edc17d82e11d2615442938383029209bc1d68abf1f1e0d6462981070d7617e41e78cd3075246d47ba93cf114a474c369882b18762f340628f8316c920ae37b882b141a2b8477946d39b16467a1e7c3ad06da0dac1e744038c2e06640638551045e149c6fd95d902921b4c1cc91c11bca0ea41cc8383099a1a0c25889f9055a2dd453184691282335c20183ff236a031454f46d38332031c30b8551045e149caec84cd0d0627e47d1848f0da53e8e1518eaf06193a4e0098e929f3b0eb44a788b701c9031e0cc80c701ae185c56f842301ae012c0128157163a259486b4adf875a07ec21381f50096009456f41c9839255c273bce8d01dd031e73b86170332009429384cd0176031a73bc6170332009473b80c78a32149c0ab8c57237a13344b2868313f2298c03884792bea24d47ab8f9d018e0eb273bc6172bb2066400d81c90aa2149c95a8de5899a123c34189f9055a298a6c5d125289e3fba674c3f307ce10046744c5782be055c0164b8f8bee54425bec295056637940754adba4a202ec72593b72bea00b423c93888c2f37ec0cc8149235604e48e0805d0a4e185c70d81a52a2214642a88013276e315c17d889d1f462df473b840388062e3c5878c99072a2b6a5becfa316fa1bdc86184011546362c6534fa390564d5c66b83ff1ba245d273bc3ff194e32fc6c5c39516e9100e37b840296fb2df41ca8c3a99af3e8c2cf859b1b15315e82384cd0ccf1a0c4fc4617833246ac6fd852700ba04e433382fb0c2e4e2c98346678332057c6fd91ab00ba072ca1291c1004a199c06b81fb15bf253c0728785916e0c32333c1991bf646ac8e08527027214647ab855100ba05247a38245099a1a0c4fc904709322594920944516a22d3c3ad942f0f0a0e545b4419988c206621aec3231cee0c820ccc19912fe335c1cc8bda8333132c2cb8cd712fe15442d985cb0b9a0e641c182fb055a0664333835d07fe03143dd8ffd069e40421aed35715be326462b835d1711436e342927e99af436c9d8855112fe162e1d68427004a0abc156879d06d620cc7028145128a13142c5946d14c6084c028826f19ad436e4bf85cd0b962afcaec85510996130418682af055a1384531848f1f0e014c8c88fef0f76554c8cf50d9a11245d40f1903495d7306c86183f321b213b45754c1b98360ffc1fa8c6c98372fc41f98c1a9a4f32541f98d26a1b3532c6374f73827247047b9831ea1af0abc25050d189c20c32866c9d510cd43267ee8e430565430e5f88bf3218313b457150bd8d0a547497e454b8a960392854c23d01dd429e2508fd10619420e1d283ae9deb094c77a507786460c840a09254a08f0acc14a830c85ef0bdc9b54cd199a2329a817c2950a1d40b615282a729991e1e39987869fe343b49f491809ba343d41a2919c92ff25fc4a9cff11ba2254c82d4dd186820cfc834497f92fe0d366e890ed069a41623e5c7b70f9540a6044829b02f604aa812ca170c3e267c335829d08ee196280dc25729ed402e8dc91749fff28e41ec4ff186860cf41a290a49fd70a741bf4fdf82d653f27eec4a127f60aca7e8d22524fa0be27e6c23f0f9e219a779cef31055225644a81d123f13ef685090f5069e46727d8c4770d6e13726d5c60f0b2636aa7cdc42706da179a3ddc7bb20993e2643384df0d6e1232375c6eb028a3d127b4c30325ed246e48d80989e8b275477ec99f10cd26865768c2b09d6308a29fc71302d6268429f427184e2219a778c27109c539a60fe81f70485364e00a94b68c033da430091010c4643fa25dc23309c612ea6bfc36d078603ba61ec9d509c530de84c834f23210f3e1d687fb084e0f3c1c04c018e2a05a4a5d4b35884a0c7a53ac02d13aa29d257bcaf716692fee32793f2889f113c56a44398872)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x6da2ebd2c1056503d607a85d68ecb02443b280dd0eca056c56249338c5624ca3b2c1af0ec91ddead1954b1bf90b369db9251059a1ddc2c649f79f923fca3b2c5670a2a06d42b485630aaa148c1c183a5073e0bf4264852904c60c249158a050f3a391469d8dfd2b4653aca93889f11ee1d944fb4a05a57a10648f483dd061234ec6fe95a329d6549c44f88f713ef19c41aa95988ce3331c6a08d5102de19c23b2d37926cd16769d1859c8ce31d946948d83188a32c46b48b85037a19c23b2d4eb1a9230a46518d071a6e06f4a93867184964f322bec83911ba4b1c2be93be89f313e459a429389f20a4c1278b32828f08e40a389d48c43091c77c458b940e3c6a28fc8a30bd25374451851f18421b5469244399c0a39ac4a243bb818253442884371a97e540c5d8429389f22cd45d5417b855a15942b38025077605ec54282930f221e641d684270e06435c50f830c85271e443cc84230e061a5477786190cee12820bdc55f0ace0eec33883ad1b920abc250829314761e7c3cb8677061a0a8c0128551244a0dc42478011003600740bd822f174a07f47ce417b8f4a05ec29a4371861a37241b895e882f70eec6e482af09421e7c3cb86770546123c0bd84390f8e19fc1c0869d13d910e615784a1077637243cf87970cee281418642938776576401285510ace031c21c8293086e293c20884190b160d640ed86210c5e1284151830d0eca13847579029162a13141df8c57234a27740f98ecf08be22948e9944b0efa0454656800928691df649d8ff7069e40823b2c1cb084e123c0028245169e11fc5d48b508dd3189422b4671874a310219ac3351ee90dc635d8eaf0816280c50483708b170eec54280cf0d3e33cc1dd80c7075a3e6c9cf447f95ee344c2768bc287771a6c2b2855f07750f3e2088f6e87771a643498671094211a436686c905460c1c1c180250ace15445278427149229fc3ad83cf09f21ba423f858b077605243b28c9917be36446bd83f32ade1cf23b2c7db086a226c41c8bdd032605ac5d48d7888ff0e0c33883070d921b3425084690ace154401286930d32293c524875b079e13e4374842714fe285c151867b242e226c41c858b0776052428c815f02ae1a2c3b2847f13ee3d5c7b847659792264c5ab84e91ac511fe2cc8ba91b190eee3498699142e109c36686c914460aec545847f0775162e1c18671079e0c1c36486cd094211a42b38551004a1a4c34c8a4f14921d6c27c86e9084e29fc300835905fe0a8c35f8419157e313420c842714fe162a374c5970b9a19ec55f842d25f2226c46e8b38879f1b3436483070ce2293c21380250d261a645248a170aa2159c250846905fe0a8c1c18a6d0dd2323c1e7860f07d6288c1c0815f02ae05ec345848e879f323c1c1830705460bfc33886930d32293c01286cd0d9229242138a7f094211a42b3855114da1ba450b82bb204a11fc54583bb029214640af815718ae035c4fb83cf0eca31b42cc8b3109d2343a3b2c75b0eca16541ee8a2704ae31923b2c77d16010eee3498699142e0eec29a83810eca08a411c89f725d2321a647c383060e0a8c17f86710d261a6452780250d9a1b24524842714fe128423485670aa229b4374860106b21afc20c8abf0b163136749889d26823134669458b8b1614d2374c75b004a285c2b38597099613042d985cd0a4e01443748c05157e1dd48128c6498db34c468f93b9176131965138a971a2d2f765d48bdc989b0ec4ae486410cc224148e993711e6a3cca1ddc535084e0db44198e0507760af259ccd911af64efc5ef4a6d94da2eac6948d1b2ade14fa513ca2716712cd612b8a26960b00940168b0501c121be59a886e96ff179c5bf4ba583ee058250fcba50c6a25e4390861f142a03bc2708729143d310621b80c68efb392463646e98efa4bf43748f849877101454b4c358a723a8a619c6951ddd2e9639384fc96e33a945b84b97972e2e9260cc5e71ef504ee04b81a50275303611182a0980f124426f4be1a2ee45b481a8e852235046612a928b02312f460778659098524364e28db881ff0be448680fe979b402c6e88341067a442a5becaef0df246ac21283ea96d3428c82d90751f6a3ff4313880496172c2c8504b2f98320fa466f4b0ba1ea0cdc8ae495b8c4e256a582c9c7028d2bce4bf805d23552af62488ada911f109c55e46d38da6223a051c235014529a61ca8a6895df4a8c4bf435f9bc60d7a575cce918c92ba6203930695c31adc7b049d18fb648d2344c10713a10bde34482f6927f09f449f4a1584f6285255ac02506122ad253cc025061229e2174c2e90049289611c8a24941f1094507420184b6080256fc0111b45178e01285e2915310844544adb8c9656e227fce3d09fd2af63f58abc8ecf1ee43b349af84f226ba4e6c27d1399028e11380a2927318d449c4a9f87162f4251dc567018d283643d904c8b3b3264647859d17e1250674690a8925b4bf438080ce8c3318bc30c468b8d1629d245bd2a90ede4d5441e487ba28a0b4c87c482b99ae3114626859918811de64bf8e1b23551be64bf91c123551bae6658eba8da70e5c65b468b88f230f2223cb0b160a111c584461795d2303c2768c0c8b2b33446738ca685531bac2ca4237932e543a0f3cc35186613b411b41e5a1b2079c0f28ffa846f30d45778c3283333efc7e240c78abe) (ReplayFast.packedGroup 6 0x20e44248a7314de2ee46a8814d1c4a51f43f28d89018656120c0d5c32ab9057647091c9158904ae3d2879f0d2a1a7423093b10942133433b8e4b13da245a066c30901220c1415182fd0256082c55f81810eee57640268c05257a46941c1810b06d618040ae845f115e229c40d88c7078203342508abf02ba1e741c1804d0612042c2b28551149e0d64219800900a6123c26784f10b7a1f342cb85b31d02147c656814d06e22eba3e6c4390a690336026810b1b362f7c9f4814d019a40423bbc12b0122060418282a304162afc95e91a507060134184810b06d618040ae845f115e229c40d88c7078234ac1e784cf09e219ec2cb932d0b090f3e02683091cb90f067fe906f1f6a0164b0a436b9bf61e74263863717d61a7c11b8cf3079e3e6c4ff87fa8303157c0958091060a0bf467c80f704162afc95e8383009a22745b48d2b2b6610b444b8889009a34ac3ce8abf255e16fc2a787b51f7a10e41ec85912b2a05340f18ab8828352245c1412b81220c145e4841881230374095809102820e843f4811b02463b6c7a4879c82830244015812b009a0c14151811b02460eb40a0813d06d624f42bb80db005a13240c081d706360f02219c60102ba3cac22f9435114a3fb44c08fce87830f0456f827e8783144413f4241a2222bdc8a1418183b225142da853482bb30dc8774141809a0eb401589b10702172c41b409182560c240a0830507421fa420782fd0236048c0ae83c1027a024443780d501b626f40028b8482bb048c08d840f0ee227fca8487cd2c0e2a3405680db09921e942a98601021614d4288843300a62ec20a0c12b009a0c1415182fd0236048c20783ad0ee21eac73287a50f3e4e2c1ab9517151a1f1c06083ad1cca0902095c305100e0c2409583a10236048c6fd8b548257036c06a8807017e0e0c0268309075a46dc1b5836d127a0bf408d8123037205040ae81810ff61ddc0958d6f063635f4aa6950e8eef01341848b6f173639743bb418181b6035418484c9030205044a281d90b5a14d20c0c4c509960602403c8070f392faeaec80cf0a15082e12e92bd04152f7e8918fed1cae43da5e6c79f0f2e1a5451a4ac5979a31ec5628be885c707641714bddabb218dc4b680cf15392f3663d88a318cd2f262e68bd89787193c90e41818a6a4aa415f8dfb12da144456f802c80df01bc0c04bb183e650d44ee4b358fca3622585c36b036e039251ece650ae10f2e27383cb147a302c1f08c16947b0fb41fc8cdc945b14d42a08832943f2f941eb8b34937f0fac76c80ee934b4fac639498399862ed40b78b949303474c320829092a3496c331487b8cee1232435ce652766123a338c0591fc516862628edb10cd153613c80710059142e0158ffe87c71af456a426384c625421e9c91707a50f561428b4d2bca49a42554271850a2d342f38270879731a45f583e318bd09c63cf879714060bcc7bd4263997e5724399887a83d700ac3b68e12836f02dc1e5945f1ce906d63e5854c83471b8483b4091827a287a026c091009a037402692bd269501360db812100990576a968c86809b0134213826303d605d41cf8f5b02ba05544c181b70aee260400f8f210f8e159c75c84c504e101360db81210099067e0d18be907ea319a026c1b5005601340ae81551306098c29681af0ad2159c0db8309060a0f542b3856913f6067c0d7855505660a149608b4d01ca06e42968527035e05242b485630ace00ac05f8aef179a075c3bb85851db63bc21eace470df101360db81b5005601344df41a387e60ffc60a404d84c601340db81b50aaa159c2b1856903460e9405f8e2f0612046c17e893d07aa2afc2858dfb1d99142e0dc850b03ae28b44d284ad1a1a32046ac8ca910d633d2285c585161614943ce43d587060f54285821504fd0f561ea8c5d017e38bc015879d0a4a145c385870316161e643c88695098a3bbc2c686770b42574c6f694eb0ce237f490f95ae87ab1dc49c583d4836b06dc09083050ace06d21c2c385072633620e3d26d147906d60db811b038e103c2128563029206d42b489e10372103c212830915360bf405f830905664fec4fd8777170b131467241c7836e04840da85690ace06dc18481c7137d06d60d78437036a01340db80bf170a38bc0db81a312792eae44e8916970b0c242b48235009a159c54d818302161064aa087a30c022e123bbc77729d634ea5c2c9dd010607ca5abc7031bd92ce685e80ce943f3b34a92886e836f02440db4807860a106207acd071a6e328c6148d4901ea35520dbc3051672098c0db815d02aa287c40341b7836e304a59cc091257906de04881af036d2cd662d83e917cd2cce7998dd720852bde7ea8dd722752b162cd8c7895834b0417c8eaf2ab529b66ab8c2b2aea3542513c2fd1c9506de0db8a27086e00aa513c1b7005609f413d92bd122d28160398ac08a1708d4119850a836f06dc28b8525245a01341318309024e08cc11f80f7110a1d963df87b51c61142e09e9546836f0e7c1d285690ac6159c2aa8383245a0134028826306120bf409380f7130606dc2cb85cb0b662afc69d8dfd2b4652fc33841b78a1614d2026c04d01ba098c3b2804d0122056c0db85231f010136048804c929b1554a38404d940a01341318765036e08c41828a1f01aa253250fc27b04fa245c0154a0584c61d94acb81b78a56)) (q (ReplayFast.packedGroup 6 0x46ac8438a0924fe011c0cd8099060a370a190c6071372429415283bf0a1e0c824dcc1390c0e370419149b7a25a41f4152850f238126c602480670aa615a470f8098930302e454a48bb808a522c0ef80ab0336509a408c6411176001c408890505220e242284969946a21ea499d08f22a60cdc87248e195823bda17cc29905f1236614b830c803f007c1d642f1861a0bc415948a38ed6272243ec561153521c663a8b0310d713ac63e4845861a20561d38f38901f15d48bd4807874a0c32400d03d20a60d1480a47eba4fa0aca3e6c2d3226d075e0eb8a8d19fe03923acc7bd0f8a1e9a38dc6f7122501e615780788e331fac31887910d221b1c4b98ebc8e0b08549db93668bb30a145a682790e0916064388b2c801b00345b6856717d101e61538f18801b01e45f8800d00f21f321dac22b251d07161288713072e4ff2098c759014b1c6438d82ba80f3157c5f44077872e1f7438986a501d2093c210816b0bb2557c9bd889b113e225c41c88dd044a23f40cb93ad014a160409883b500ee01e40e2400d97e643041848bf317d20c145f3880117ea00342a88bec900315945f447cd97d21f342b38b6c8f9b2fa41848bfd17e2200423a87cd17d92006357830717ce1a6c26e84b127462afc93647cd86120c1c5f38bf115c615945fa8449889257e23bbc04d0612568c5d98d3b1bfa53ac6254725a44201ea37ec52b09990d4e129835303251a1e18f83210046517a2f0c6871d7d16f69b78e768a7b02e4629451f8bc21332269ce0f173910ce315862d230110c6026897f2356386c2e693bc882701341848bb32b460e2cad3804d06122ecc1c58cc687971f1c4de8e0a843700ac1ee821b01cd0b0e62788d90c5e58141b482c28783104c84b4381880e39c21b8c62f12ee58121b5c03b23610d4601a920885cf0b9c3d187a50a6a0dac1738a090f4a4a5c3cf87970d0a3adc13d8bcd140629241a88289186a008c77b889c86d70b9c3d286bb2a1213321a8c539146a1442173c6850dfa033a15cc54700dd09062e587008417131c11b41f7a7f63dfc150419998fa2c0c2768c7a8303018c08441658a821c920aec41f083632d2095c7ed0b8a1a747bb40f79e66066416b8cea81e3151c2b8407b855e01ec015844b070600cc00b83a100f60bf401583050e5a01341848e93113a15942b080f70d3a1fa414485cb0a5608dc0f580ef01e218e43b7877101e60cd462e8ac5094e572207bc04d1d26227411783050612042caec8dfb157e0a848e080f30a56180412091b5066a47f47e28f7d217501ee019801707420c1409587970f4a01ec06e8df103ee35b407b852b02c901ee0198017060a0e8409582fd0f3e4a441ee8149070601341848c05081e15942a980f3257a02748e0813910de486c0c0815d1a0e305403d8ba282bb013418488a302ba35420c0c04d180a0c24ae995c502bb260c2168b350a7a226a095c3091bf6106420891c101ba37c410381f705fa35b45ee84cd01ee57d47258a8c813b3a4c5d54017855e005c015844b002e0c1402683ad06b200cc17e82a30256042c749889d2b2e4af40c0855f08c215440ae8527157e495404e8c6107ae30445f28c6b17ce316c2188b2e83034af402683ad06b2042c295815d157e495462e415d8c02090466983b102ba57220b2c5191109057659982d31f8a3df48774017860a01341d68033054604ac18480171be2565c225925704fa25b4435929114c6361200bc305009a0eb401982fd054604ac7498419081e284444e92910d2a1e5c34e879f0632058400b804f149254644cf95d118a60334a764133978234ca095c0dd006603ce02680f281db30741e58c60819b14ac25040c39ffa25a4808409180b224ca019c2af012200cc18280cd05fa0a8c07692bd2b2e172c2308a4f106e030c1c040ed819a024401982fd05460c148d280ed0f3903c63f489971e9a384a076d29104164af4acb804d0612042c2e5869d046e02740618515097e07a46fe83cf1c8a3e7c85290a320de3bb407695af1a29030e2e584cd0a6a392c06140ed8a2a12fc0f483cf1dda3522061d2551289027641b876f0b22140c7098439274900ce0668091006617445ec407b87065574a828d2129d6134c6968845074220e4a698cbc8067024418282fd019a00cc2078771257a04aa019c091060a0334948807b182a0c240488383060a0bf415180cd252201ec1ee8c2917d237f434e86950f3e103c3b8804d180a565c8d2810b085a228c3f38897113221b45b98c2b17f226dc4dd89b90d4a0274019873d1b1230940b487cb0aa62ffc0618a3c80671f9c0a5803302b902764dc8b7307ba0e0c216889b10721a743cf8771153e4b1c5ff8c251502030c0f9403390e6106c001818501da203c09982e7013a016401940ed81e203b4a6a415d85ba4a7c15c834f20423eb402c94d481870c6c6bf8b7f2a6100ce5a9803280f70e0c18282fd07ba0a8c95e804d06120dac03d95a323922e8c6848d2b030101ee18492bd07ba1e940ae804d180a4694085842d11461f9c44d889f0b3620e443e884900f62ecc8e48bb680f70f740a694fd189651f40b3816502d2030c03f8813102a474c1a8807b14ce29ac400435187ba245c1b8830f289641ac1a8436b860a46941b58d0686e339e483d82d3200d0dae1c1830507ba31ec0268c050612042c216889b113e) (q (ReplayFast.packedGroup 6 0x26ca1bcc27d055e0de245dc6950c5e02545e78ebb012a109c03d48698aa21594561485f812a01ea40fc269088512e615f84b884e700ac0e982728f1300ec169941e8db309f4a0780bb1b791b0e87095ad2261198601d8e208c17074c92a45f9849a2eb2299ca8512a512563e08c82878f284c37343c59a1a34147288c1483ef4b049c481f68617167c61d4205a1960c2c10282a322250c2e899830b068641e21a8c78925810c2e185852b228d0c2e1a8830b1fae409c31682052226042ca1a80830012357c0a69079054644cc1a2852d22990d46091811b040a444c1a8907906860a8c899435186163f5c31682052226042c76b813506a251d48a44351809603542a6430b840a0a94889420586160ab4102430ba2660d148a68205009a3b5c1a1833d065641e4090811d024a17e489e912b008e04d4734827d2a8e332c36c42059fae0c2c8a582af226608148a6804d1dae0d0c19e9079227a1cd481385330be6451a185c03500b2013408586410c4e01fc409881b23a6242ca25866306b21cb41c49133060a0eb2160c54127a508161a2913282df1904313803500b2198c484830d10324812093c63519e6543c3a18a84813b227497e868500660cac19b809d061a02c41e383c0816702cc506904d167217cc31b833481670a1432d8075006602c41958337013a488403d8aa2813b01343428a091d6e4dac093825d04d2027403d909681630c3421b82b2806743740589119078a45ac313803302de3f8401a8059016640cc08a96150be6482c4b3881322c60b4c35f91d3225a513c263863705c224b418640b38616060c160908721ba0f148b580b1223219040b78fe10c4e28f48b082050d7e1984a50890b05c2217c99182d1016508161e2916b02de3f8486e80b12232189c1a894a105c208121a8c3c522d605bc7f0830b03060b0484390dd0162446401a8a3d22c201640198627098a081417084e11daa247c43282d1103244b403f95ff24d613ac276840126fe46cc9588d6a840b0f140b7830b03060b0484390dd016228f48b080331e060c349c582b3225a0e9c16880c714e60664102891c861743741e2916b01624464320816f1fc20164019862708ba0d44409881b23a6242c9b8944f0cc2198c17086bf07124e2c1869159225a10dc1689160858302c488c816f1fc243741e2916b0c4e1904185866105822422185c16f1fc243740589119078a45ac02c834322b205243ce843700661afc18682e11daa2194160c8ad248e26e2103c067092a02620b7c16f206600cc15682c082df0ab48ac816f22ce081c25f9162840f02c488c83c522d6190486e8627279e4fa445288a705a6474c401912d249a392c1c48f4082df0f148b582ad22b243741a190870162446432091ab0c4e3c0c0b79163279e4fa445288a705a6001c401912d1ba649343428aa724fe45941ca83890336207a0b7c2ad22b243741a1852b210d00ce0b783c522d600cc8b280b122320184026810b21ba189c781811d0242049481982ad22b246ac1a18811210e374c02385f9026a2e948b3820723fa44b44b080bb0c1505be1e2916b00664594058911900c2042c32090dd0c4e3f8401a807f12ce3f2c409881b0d86474c4859371289205bc1c4830a806721a4019916290d3042c058911921ba21a4b0b8fe090d343741e2916b01624464320804d0c4e048481993cf114e200c156924d22b20e541c4881f89322e54765837a80670134058852b00661254156830522b22cdc5298dc2806743748438f03068600cc8ac45f3822a585a1e2c0b122320ac47f0805921ba0f1478185f322c618b4a1a875f022a060c8198735055e46aa2f9c52b078b43748438343055e4562160c04521ba3c0c8ac91ab0686522c843947303be02ac0cd40b3a71644b2058c0b1054e45aa058c0b305d644b417090dd0c4e0a947f082a322b20bec17e8295016240cc4dd82d306d6215c42c886910060b042f986630e5a23ea058c0b305464564175912d21ba207c84380b105a20f148b040b1854a3f841519159103e421c14280b12355207e1a190dc878b3c0c51e820304ef06a413b40b3949e299c81989bb21ba00ec153916b0c4e0a9445d82d705a62b148b0912d078a51544db80b31d26076c9bf80c9103e209c40188af15be4f3c35f8bdd22c502ce7818a67206622ec56290dd05ae4584169912d28aa02cc1e289e0878f0f1c1e28407087610f474985d302ea296a45dc2a51fc2299c8198ae321ba0a9c8b5932310ba22b4a5e88ba95c7299c81982a5136d22ee45d916495bf0a9c8b590dd0c4e22eca21916491774374153916b0c4e1e24960849111752b1686e82d325fa44b2546c79d14e703cc5c74a6794ce0a8c8d54a6b8e3e389a533cf0314ce013452782030096077c4eb8f2e949f0a8c8ac8a4f21b9299e151915921ba28f4527c343210d28f67818735840603cca394277809a3c9a058c04b04060f7486e932310ae21a43ff8a3d01c249ac058912d22ce4fc4a0382770e6a491251ec2031e0603ca4ddc0a1013e459c3d4912c937313248b148fb822a23ea4dbc1151fc122ee9e79162814708bc0318011014607ec1214781823a1e02190c34306560cf41c18607117626dc2a8832091770b4c45d89b920120a9431b850f09963c4245dd1ab1e06421c819812128e6025c45d43218706181475b8321117a) (ReplayFast.packedGroup 6 0x4a485593d5114a474c00393e908da42bc262900905a641f405d8e4b28aa0b84671446d9ba60f02094c12908da11c6264900888db42b426390b3097e42bc05084d10a2a42c42ba84a9117e22cc09783c1854a41c2094c4c90092081c033828f025212fc2aa8f89129904a62638049040e009425f90b320d2402401d806700920a3c15890b5215e155428a947117f642c453a84e1020204a444e82ab20fa215c1699452851f0a3c24e90aa85230ab484b428f854a41a422a809502f6425c1489009051e42bc9f482d312fe0cac83e945d00650a4622a84c5215e0a3e8389069056242d404a817b212e1264856806180c220446e940b385c2042c058407f806a41c4320862700b20a44804811512ce56b4905807f0d7e41f416b88130d0a42948e9828f05c2539c0594291a0e20a4426490aa852300d4320862700b211b42f98291051e40241ac82e127d228bc72f89b5212e1cb40c183ad07824e2c168907c88db189c43288ad08b50dbe1b78373212e115e1958032889f13148574335866a126c8558497215a113c45293d520d1113e0038dd3215e131480482b120d217cc7dd4335854e41c2143c1151a2909de3b0828684eb08cc115820c82c322f44e6850e801f1ffc003805b09a2003c238406ba5823abc0358ac0803f08d4025801f0bee09dc0b0401f8a5a149c28c8025046a012c0fa820303f6056c06b8b1d18ae01b400f82751db620dc34a869b0d3a15dc20e857111de228c22742758a5611b411a81fb03ea009406b8c5700da149c101931304ea3c640bd801f00962c740ad8519098a1a4c34c8f53083a15c43ab8334883b252c0da43358a561a642968f1902f6149c28c80250e8e15fc30786c90fe21cb43008f0d0d7e00942c588c9066a115c18388a715d6200c2f6841c8aff1a646ec82ba88db007c11a802501ae012c58e820302b614b42628577278e11b426f45778aca031a00fc23503f607d401280d718ae01b40258b1d0a4e080c98982750ac2157c48e85c926660e2c00f82b28a9728dcac043e787ce05ca00fc15b004a1e1400f450d8b3e3a1a236c025046a08ac11c80ab020a315c78e44338cde1d4c3348f77071510768cd9193232e46642ba8bee86f749f41bd43db914a22bc45391d31036255a11ac5270a5602fc6ed82350a5a14ac05f8ddb0f8a1ef43d3842508462bac3884235a7a208d42118203122d0f5e8ec944a876718d438c857e871718bcaec81370ce90de63e787b90f8e1b1c55042f789ba0bdc26f426385d60aca09bc7530e8a2a8207cc54b01dd024609b8ba480df1fbc40f402f88c21a742e5806f099a172c04881d70056025425f86832522112c95e8551094203e4755837924fa1e9c9d88e4d096a1fbc0a4813905461b3ca2a854d005e49542b281d70efe01341318c11038e31c45068345004243ba131c5cb0aca0254026826318360f5c5f28b2f18e24ee45c04379812a27b432b8a6284c70c14048856503ae013423084cd05fa392c0e3826318e10d86338911a84371ccc50640cd812a075c17e922104360244ad2879f0f2e172c18485510566088c1c583610a560334266921d1502280a1b0c0910436075c04a922105fa0e2c15995970b962f641b0929706f10e2e04a82b327f6298a1bcc461205a14d40f48e050f8e0df21b0c7970f3e0254159822305fa0c1418484bf1c963f74250921d14060dd448b42e39fce0ce47ec421b83ae025439241d788c201be037821b017e025403d8c851c5d01be2a885cb0122086c3cf806f084a212c13c8095009a046c09187351e960bf47ee853503ae030470287c7179e0df2037c21b0f3e1e5c04880950d2a1a7406a80db098a12842a8806f04f2088c7218d9f27f501be04880950942154406e84c501b6035434e86950aca086c3cf855f0f2e0f7405f85cb2b4a2fdc037810b08462d34189859306f23c7c6eb8db680df19dc091811b01ba036c06a861f17ee142403793b10a1a0b8a10dc0f9023611842d08551205903e607c8091109501be08d8123026a0254066804d00de24f42bb81d90a32515a07cc5cb0eb2217a048c62f0b96025404887bd0f3e00ac230869501f2133495e959700f60a9c17e8ebb1c96495457741c7997e3b8a07cc09101b6035404a879f00561a543de861900f60a9c17e8361113a125c07c8231086103e601580f90c162bba048c5cb012a118434a821b089602442628497038e0e2c3b5861887173394317804d06121e9c1f8861f0e6a0bf4ae58a2286f3013418489f311260ecc3f1921f08da3354691838b17ad071e05f8423046a1f1475b8ddb122e1e9a048c565092e025491085cb08c2133495e821b08960a9c0e386950c5e19ac18282fd0c321c943b68e4b0f4e0244372891681230134184810b0bc22e4c267837907b6438488e8fe523022dac04843db90c6229400383db217204bc87143dba7d20b4c2198fd31efa443a1bccfa5203a403cb0b903684370a9c0e384610b960254184827b04fa1874073802b05c21e5c10d92bd099a48841ed88690bc20c142f7840e843700ac3cb82a7038e131406e80e705c200ac30e861304f60c2424b85510aca21a4672956d01de202c5078423081d071e2af865b012a013418488bb00560f741bc82310472565c6b680bf098a19e42b28305180a1b5410d8ab5083a071a36ac02b07ba29645268a510daa)))) (q (q (ReplayFast.packedGroup 6 0x134167860f1c8e0c6c1f188bd1f110b3e317827b1336285451f864d13dd05fe3e589c50ae103ee342825d078203ec9c582cf25fa5064205852724a503ee1e085cf078e03ec02683c11d6e172412e835b0d0a104c3cb8aa701ca05fc066857105de28fa1e3c3c101f6013475b825d0d0a0fb42098aa70816039441e83c70a920bbc501441384ba1a1406e939487db173c1e0c2fd07810f7e342927f2b410f069c580cf0b9a392c31b84cc86df1a1475b85d286b70d6c0c486350d0a09ec93f8eb7019e4a443c8879906be285433b8ded004d0d7e75b89730dc20bbc85e435b831218d4342827b06b632e475b87910f320fc430f86e105fa42f21adc2fd0d0a062431a80cf0e0e1e643c88eb7009a09ec59c82cb0dc2008c77783230cee3a9c56b8b6e866b4f7491d4321829a1cf216ac2b707da4d22148c5231239063e6188e2305aa398a013c2ad004d05f680b90cf05aa5722099c67f0d79009e099855302fa04cc04a804d031e109c0bf87291d72009ca768095009a04843c0853d1525065e3e690ea831f02541848d3b009a2ecc03a83052b4653ac2098251086a226c41c819702d20c820bec125024204cc1848095009a2ecc03a833502c605f418282912b4608641288dfd0b9a33dc7c083dd0292063a19ac04d012a04cc19a804900ea0d6ca948067060a14ac2a989e70eed0d6e2a98b7a866b0c1404a804d06122eccad181330e3a34ec387846506b624846e386950f950c86ad38cc6826704cc04a829085830c240268d70826702540268309060a568c03a8bb304a204cc963883911361cdc90b8d50852301341848bb307220c14ad1421984a20fd4adf821882ab2ee456984ed1775054e0a987df0fc2341a0a9cd530fce342a0a3cd0709da3422094c6b709ba3ec409489b1028e1adc433810109ba194c0f48fcd0c1a180c0a993750a3e1a7a0a9c129028e1adc433810109ba192c0f486130c1a180c156890d26ea379a0a3c6b709ba12147d881e90252051c35b84dd090a219c080822b0466184c4be41478ad255ea094c2ad0d6e13742708fcd03d2219c11586530c1a180c094869f1d8e0c32094c6030c1a183c30986b709ba3f347d881e9090a194c24088670202195c11c8ebb04661b3415e869b025201241ef802d0132396c0aa85290a2a051c1e186f88253180c30786130d6e13747e68fb103d2192c24286530902219c080869b057a1b3435f8639025255ec9ba84cb02a626a41af8e5b07861c34145c6011d9e51a44ee41298d6e13747d8848110ce04a411984cd0ae206b49a5852505150a3e0248563013104a635b8867045604a43fb92ac85170c1c20c897e82531adc0f484e10ff20c32091c5cd1351027631a869e80ff18941b7406180c242ac1488061215641a43168fbb013a425c091807f27aa22944bf832b0ffe00cc0949009022a17cc8fe907120fa0bac43b4129899642cc26290af02520efc83e898d216215444194129abfe251483e898d216101fe834909712fe0a3c78b806121564f54457881b114a1ffc8e980250252396403f90b515360a9c838805908ba0e1c1c587450516280c17084c512c6542485784cf280e41f203fc06121564f544538803115e206c45287ff000e18b4021807f1c023d2c26290ad20fa42bc522848a851f0184855862d2c2e020c8388395070e0e441538b4516321b8c5964123a0d23eec04e909700c242ac316810b02464f54b0b8083286a229483883950016016c46790ad0c360a9c96090b1216a14dca028e5e824741a404e8061066a0c1417e82b30942195c19090090236048c6b680d501b615344d7897f039e103a04ecfbb055e0f0485a406180c2126c25f8061051e02748568abd099e04a41588fbb1cb242bc2649009022a41a4160907d04f618cc3258abd0e8a1d4c29185e70d3e2b5404d81ea8583501c8f987888137136c27088770136383400d82c0813b0184158809d1f750a3e03082b11f7604a431986750c9642b404ec05b099212fc804846d215d0186238809d1f7602fc25f8061215d027604e84bf215d027685a9069013a4c8c42e882500fe13241479008813b42d4834807f0992402403a81291cb20b4c16b907d214a1a1417594e7013911b60508031022a003ca49444f860a031a1e0c2a307810dbea1a80090a3904a60948fbb0d9642d41b783c180fe41a21b7c2ff060e1b2c85a86c90612009415190690c4e0f04856865727f6223c84b90691cb225fc195836f082200cc523837505790f0636590b502523eec1e090090d7e510c4828007289a134422743c1a0d21b2c85a81291f760c8403f412986120f0409490aa87831afc83482b1078242d2148d06927aa22bc413829102160484804878920fa018451390ae852311b40308291215d11b683493d5114a001c22a84cb098a42bc23690ad055a425c1958a2d00650c8615390b506420b4c16b907d214a0a8c175909710ee115a190c62706d6217441288ad279e42ac25f90af051f0a9443a81151f7501868349009051e0ac485a84a3054a41c41568577212e0184856858b025242ac2668b1f27d21afc169897f20fa1e9434295d90d3e0c84246458b855a425c147804d060a387c2878dc28aef019c042857721590a46834812921560a449f443c1963e0f02148d069098a402416982d720fa429492883bf00660cac1484577a0d2) (q (ReplayFast.packedGroup 6 0x10445758f431c760d1c784422d845a013434d8dc8845b063c2958529045a109c2118b93010239bc71a834f1e4908b6040861b27b2063a040c0810a52063a040c22d010208fc1568dd4847f18840c78eb709923b9c4028e1c810308b4310861b01020ab46e7861b031e3adc264823f1dc247f470b423f8c36063c26481151c2d0206156822d0102116411f416f9b3a3ab2040c22d0c4200d45a680590c82109c211834f06720d2c0b7872d075a060c02680811b92206c35f89da82df108c5a680590c82256c01a83830626109421483d70cc605bc48486bf1032259ca508081049e05a40c98835107221fc444889b06ca10b43d683b919b508fe1a78da4845b0ab41b78e951bc236a4018861b1d1e0c4c0c78b4d0f9e08fc9108f79045a12fc14388671676139c5a046218c36189ca00461b86de0ac431044598a56063a1b7c4c9031d0d6e3698b97178d0c4e230818e84e3189c169836a847709c4ab38b70845b063c3de822d27fd08d6043808d0059063e30d835b031e373c74782351ca639f41568eff06563c7a11ac18f0c363a3c1a78f991da20cdc77f418f846a0ab411d835b031e36a46d28f31069e375211dc23506b6063c73e82ad1b5236cc79883391ba908d611a86d5046a39bc0c78313047608b4214836f1d860b4c7ae4235969a19041898459009a1b1c71782351926388c1a28e1c8cdf189499c44598c36109c2118b931c7a063c212870708210d6e1ad8ddb1926388c71782351c3a0ce46f7435b8c362d341898075050a109c21184590cde042c02686790e5a0d6a337c3130c36063c22c866f00ea2d341428429016119be5a680370d7e39fa22ccb4d0be63a3a0c7c61b1d6e11640c78c931c4638bc11a8e1d069637da0c7c313169a17cc0c7811500fe3a3a22cceb708b2186c189866f0d7a39bc660804328a6217445686710dab38bc11a8df28d7b186c75b84590cde0c4c156943b1b7636a46d782d128a6217445686bd046a19c46d046bd9b5236ec1a48da48cdf373c1568f1e88b3186c22c8f3f067a3a3a22cc383062619bc08584590d7a1b540d68e2e8dab2d3432086c78d8e372235ec42708461af42b28dc28d8f1afc4b546bd884e108c5c9466f8c3619bc0c7842708461af43638569162d116630d845916991b1e21384231e091af61c18b4d050a109c211804d056602544fa466f8706109c2118c931c7a2e4c0268b16831f02fc337818e8cf3016401b86250c822542338c625279d19be16b8c308c370ac430d8621a4423a0a30dc0bf046a38ba305c6350d5618222f7d3d508be189487545e188c24f1a222c44500b61ff22e9cffd21460a1c83741f5a4a2392c4658a1881a7034c0fa894f1279173e1d08d9713fd11b602d846c8b7301345b745939cfa282a1afc7a306bd028e11a80a28b17041c470445d8c1e117211ec7b5047913e604a8e1e840f01241034079856201e2269c45509a50a4e14985e509f115de1268620802f0c2400b4549809603840fd82350e61150e11a8a728a7b09642f28c05009a406a28fc5b3112914263038afa89df267c787420183f60802154c27d055112162128caa88e316e445b41038056040a22ec6070a1110c611a8f1c882708d4558423d8f8208f21f6c6351ca90f7e184801723c649cc34f43c78896047401391c70f82241a1e0d00f27d240da1b4c7dd0fae356a1adc3ad05650b3e2fb8c528597153c702426984ce09a2138c2470492092c56842698ac217140f2891d0d3a005c342827b04d2285c18683ad04c509a600b85c5123a1fb40f2855f04d20c3475b82ef01dd09a634e868504f61efc3e087710eda0b24928883d09c2006c2a7848905d619620f2c55f1d6e21f42e287ed1d6e1a1413d876706e20fc432487711c62026c29580fb855e25fa00bc2fd002d026eaff95c6802f005c725938b019e18dc2668685059602dc0098017271603ec1ad81e507be09a4392809a83cb1a1416580b700260c14156809b883210c200bc35b009a1a1413d8eb705964bf472580130036008c05b8771002e025404d8271252205fc2b882cf03ca539c45e8781024a28947a2802683cb0b3c0268017012a026c13892910ae21a14165835b0b964bf438080230036392c9c580fb04f6265c85e80eb05ce143c5c981e903c90b9e8d6861f053a0c8a167c2ad002d09c604d80170b960d6c07d86370d0a0b2c05b80231d6e01340758095009a1e041ab85430ae1026e02680170d0a0b2c15880b706b6008c75b87e9055a29acb0795330f01005e97e87711c961a1475b85cb27160d6c13d8271002e1fa470983c1059e18bc55b85dd0e8a0fc41f1809b05ed0b3e97e835b0ee2384c34282cb00363adc16740178b96005c725938b2649005e94886850596006c9b58e4b2716013413d85712b2e005c31784ef06d2518454940179d6e0d6c2e592fd2716005cacb804d252215c413886850596006c167883705ce42f20f2cdfd03c3079486c903d03c2424a173c2151b6a0aca167c7710f3e252415942718b960d5c1ad82cf0b961a1416580b7009a0f045358271106e1ca4066857084e34bf434282cb016e03ec0268e9307820b3c159829d1c961a743b8835b0d0a09ec30f831b24be1bb43cf82710a2a0b9a1e0c35b1d6e01ea167c35b1d6e01ec9c585cb1c961a1455b929104f618bc50b92fd0ee20b2c00d936b1d6e) (ReplayFast.packedGroup 6 0x158429583ad03c20eb46e1833683c3370c1b2830d09c2268443881e1106251dc40843638fda17142f5822b044e1a6c2e4826d252215ac24d8557093a15b406382690f2e103c18682b305f20bcc507433794820d8c030833700650d8e19c836285eb292439f865105ea25e418d8a9c90232a8c1a786b9a0e60b4c7fd42f98d720be20c3c18703162552405c6af109d034e09493f31e19020604080d28b9f02042e7460b8102182a193c081064d04de04081368ffb020475840f9810203e23f0c081152912e604084b88f9f02044c2438b81020e2a1d9c081076510ce04084328f9b0204734473581021cd23e2c08113011b9e04086e68f7b02044b4478181021e023d6c081151916f604085bc8f5702045e640f3810203ca1b8c08106e11e16040887a8eef0204585476b81021eaa3b3c081183106de04081b68ecb02044df43e381020f8a3afc0811afd1d660408b7e877702041dd475781022f423a4c08112811d0e04090a88e7f02047bd473381023c6a398c081171908f6040823c8e4b02047514719810239d2388c0811d911c360408e9e827b020409e46f981022a3a372c0810ec91b7e0408e3e8dab020454846d38102280a363c0811b4d1af60408a348cf302044b8467781023592331c08114c119160408a228c7b020453f463b81022782310c08112bd186e0408a9a836702040d9460981021d0a2fdc08113fd17d604089728bcf02044bb406d810201b2060c0810181024e0408092800b020400245e3810219da15ec0810579177e04086088bbb02042fd45d3810217d22c4c0810bcd15ee04085de8ae702042ee453981021622299c0810a711406040850089570204255419b8102066a1f8c08107e10fae04083ea857f020415f42438102090a104c081041106ae04081aa826b020409a40ef810203ba072c08101c913ae1a2806088fb02046b780231e2911ee63e80c5185511ae55d800d1aee2692080c10118ad05b63df816c88b3091ca69442798ae084a1ebc3972ad50ee6040825b12850dbe0b587e729f90bde24686130059049e040812685cf393477e4019810218bc3a4873f0cd2179c00c8a8e84e32e245c584ed159906369c48e4b05ed03ee04080fb2146416c31380531ffa00ec0c6827121320ee4173845f27d2422445282d312fe0cac8e990750c6a1d9484080cf0dc21e6450a809307ad09c6230818d80a63ff40c68fb5084e0dbc25f909d2a1a09c422c8f0d02522b1c10344598852426c228c94d040d10a62688b3b18ea0314611427180a606347da836f2a1a12fc84e84271ffa416c07d90a304e241d486d842921360bdc26889a118ea031459d442980ce081c14793c70aaa3e22138c2d304e256b442b87ff10d6501a1b7c2e706dd109e0298ffd20b603ec851810b002e56b483a42e7a13206347da905b00a63ff401d80fb21461afc73f82e686df06347da836f0102426482d80531ffa00ec07d90a30c4e00ac22f93e9114a0b4c4a991d320ea18d43b28685019e0d7c30f80930f320f5e31c906f0cee19bc36f909a86df0ab484440538996014a173c2a520dd014e0c68fb5098a427407d90a320b6189c26490990086117c45291d30ffe0b9c029907527e2501c77684cf09a2426c2a0947080a706347da812101f6428caff80af1e964e2c86d906f05c2178c0298ed485cf03ec26490a3031a3ed482d86272132010c22f88a7100622943ff91d3098a01141dc908912a60cac31a90810dc20b9c7a5938b142a41bc170863908d61142173d09d005641d49f894070ae63bb426889451c0a426c23e847b03a6142a0c6c2e71ffa132403a80fb214642640c682a307ae416a0c6c081213200dc07d90a30c4a0b9c7fe80751c7200ac844845f114a229c82d82b30ffe200c7a5836f12a60cac83a9435010618d4840805700aa016c1ca818d0dc2426c2928e5f0bda195c850863d0c761afc390861f0eca427433f835d27e227343e9857a85cf416c07d80bf00ea2da400b90db084e0184173863700ea12fc84e846d213610a406784c7132e09a443385e08853436c07d8031017e1afc36686c9096e174c93e82eb0cae0a8c0b0c16127f5109e08a80fb21460b9c31b8627006202fc03a8b69084e426c23684bf2139109e04080fb214602dc83789670d7e1d94067835f0f3219dc50a40b78d0a00aca2a8657125602dc30f8a3918110b9e07d90a30c4e02fc03a802b213204542f9943520de2da402982eb28aa1a1497e802305460b9a211c3ed013903ee15880fb21320a9c211906e81f714a407d44238102416c3168fb500b200ac9ea875f114a474c36582af211225fc1c3874f0c8a14cc84d849707650dbe82d836f07af0f5c837436f9f6a0dbc08a8ffc85cf42244bf832b0c6a0b9c840436fa0b64f544538803114a1ffc3168f4b20ea108ca21836f213510962a8927c884741d4262909d09d6501a1ebcfb5248e3cac45287ff23a639fca27961705c213ac08a8ffd098a4e2c84e940720e90ee684c817b021602547da83b92136016ca1a862d20b50ee682d909902f602547da801720ea042cb0b93d520de229445787ff104e1e247fe836f89961314850909d131a501c84f84cf1f1901ee040807a86cb013c70d4329867a0ca419f905686270254acb423f925e12c4a2d422d872a526a0c7c99b0cc902060c7852b0a5202042128423045a))) (q (ReplayFast.packedGroup 6 0x3fec8fe9073077e20f438480230a720c943cf86cd1bf519de4bf83370cee1ba61df95fe8cef132c849837b20e6132484586e92c2e229483687ff24fa26342a09090891f00f401b80431f410dee1bd82c71dd50dee7e18f931f5d091e14885e083bf22f4247865306f5066e3528b4882ef12f401340d98cee05dc06c40ab848e0e54a6f4047808e1cd409081df291602ac0cd45578d3a1a542ab471d9c8214d2308c149042515261639065068e442a290c10b040a032a286c01b1dc913ae450860a89cb007c29a44538f7e1c743c24065a84e01949b280630a911136184802514e907ee5868afd03f62c221f9c0351f6d0c9e1848025082205b49cf42ed855620749f742438f6214345af859b16c9047ea1380452af6522c08f8242858f0d0c27540c18e1214e401180c1027909f6182804d0e0e0eb41b682af055a1b8413e87a10f3218d43c8875925263a9c56b8570850318ec3108050848b15143924159969e0e4c23f40ff9e6e2bb2060c2ed058d014e12d927f0f9238a2000c7a30f42014c3c88799000203bc15e87a30056037426480c102f63ce44c3830c81831e443cc800101de0af431a80dd0f4600ac2e493c70e06267a039c04d0c220c32000c0010f461e84029c52d0425000629687a30f423c4c4d485210d361b6c3e3802b0c6a1e443cc86951502204c04980dd01ae037c3e5861f0182000422983271c0e2c1407f8073061a0ab422140018f321f1c34d85210f421e8c4d4869501ba18d401587cb0db6187c060870715022b0c2628791102613942648093048a096c12f87070b920eb45c98447061a0b842e4800107e611fa000c2b300ea1e8c38386ef03b6014c86f916f22ee45cc88d916d050205642268001120222c2060ce0501824dfc12f8e0703c114863d187a129723ad429084c50425039e17080e712f11c261779536830f499478989a90ad9000e00181868323000c0c846df800622a236ec0032689089600182248d57000c426460b80061eca2f8c00311f9174e3cd879301dd15fe12d820d1f0208cc2b692688a7b1dc42f843db80b219041ed406580ca4d9224aca49138a0eb21f2c6950d36192c1b843d38ee21cca1e4c9a31c250e0614d8f70853f4624874833922a907ee3ef8acd04a605a41c7871503f60a7c47a95cf0b2e0e0458783c9001a05340c994e9106a1bbc43f8701296a535a1e4c5e51e720c1c0cc846102f50e06ae7859706b2318c2cc800d160e0e043848afe853f1f7c12983e483f71f7c12983e51602226cafc40f58612009405286cb01ea1bfc3c8860a81eb07ec0528309004a1d0429284c9098a1b7415d860b05fe0c1c36f8495054a195c14f8fdd1e1a03d41e492fb01ae00b40e886390e5a15a428b852d2bbe370c1e98d9722da129c8bb43d39c6e24cc84284a7101e45f21e4c0f506121fc4052863503f600942928741098a1b7435582bb0c160bfc183938b0dbe125414f85f713ae145c676923f10de0f4a07ac309014a07ec01285250e82132426286dd0576182c17f83070dbe125432b82a51fba3c3400a804b01be550c4c580f507924aa4aa381090ad2370cabf43c98ac202943a086dd057607ec18480250c1648fc29284c505fe0c1c26486df092a0a947ee86571e1a0a7c06f898b01ea012c2c283c90ad209ba1e4c2a5017e087c2e98ab90792307c8ba40f58dde058c118822925fe145c2c780f50b0a14f45cc926d1a1912560fd8309004a02943a0860b05761314159857f092a04a4a3880670aba55ea36fc2bb0612009414e850f056615fc24a80d328e11b7605287410cf31b7415e459387f620fa0fdc751014b132405241098dbe1052052c6c90d961fc41848025021202941f584cb098a1a4c098869905760e842c989c5145a1962084c7f1054604c2052c6cb0d920c1c3f88309014a1efc3d681090d361a640fd801f0f3907ee0088309004a1044a4581ff000a2322084c7ad109e1b2c05289a3061205ec3df82ff060e1b2c3f886c90612009434d869901be035c4e38109005a19e43ce81fb026919e61848025082207fc33c88c88f5b1b2c05289a307560c1c3d6484f8d9602944d183ab0d920c1c42f884f0f5b1a6c20c87ac90bf04142628866909f1b2c05283090d920c1c3968025098a1a6c34c80df14ea219c115884f14724d8a427c3090c72007c76784a713b9029605282bc909718c4280861e903f02ac05687e09033153ca3848138c6a1e6434a85e30c3d168e47485a28f8b02d43e247638ec63382102c09f0142081238cc2db0e311cfe7f293e91f85179e0e58407041d16be9c4830c88db1344236456d809a009404683b9810e0ee22b5c0050911155e51085e688db513402d8e2c88c71e8c01583b286cb0bcc18640bd8a5202f21b1d08d08da423a17cca4910dd02f62b180bc85eb4394873857521d1087680c81e32215078617c830c817b119494880250b92171413687ed0d2a12fc264869b0bd6089c114822b03c22a0410e84630ad6301c248849d018e09a43cb840f017a0c6417a88f0843b4a442e485c50a5612fc2d7869b099209b40cf8561166e153c28a90d1134208ec10e8b83177a2e8c5698bb7176a553c06281bd2b064a7c1a7954a843b053410e8c6713d2341480190050aea400210ec14d2a9e53f439e821d18ee2cf4062954a83c3171434d84c9097e1724136929106c6) (q (ReplayFast.packedGroup 6 0x139c449433b86764602102c10b040a032222cc0df00a1114e3f492c108a61764b0743118f3a051429a42d7829a05a438a831126d211620ddc1bb26b90b46723928682fb57240be82d105ae40aa306c52b0a520ab44bf45ff804e4f1a2fac4b31ccd17ce07d957f06860cb486a458f985210146aa41d183a2292a1f6cf8b248d0ece9c4830d04da0ecc9c4869d0d2a00942c782ad055e1c0c4cf8ad702fe01f21d9c7a30d3a00942d7925d04562d5a14dc3b305360ebc3f7802505f619cc3358963018e0f9634a884a87670a6c92e822b075e1fbc01286730cd6031c1d9867f1ddd0ece433868310950a6e1f6925d045600942e5829b00320eca14dc025132e0f9427141df860a0bec0ef86510265077e17d82a705460a940ef829b0c6e3f742f943eda4764f1a14dc29b054617ca14dc2fb03be4fec1518f39054e0a9413c87ef053610243d287970876088c606870d0d2a187c6d584bf09410a6e15187ef075e159406385010125077e15282a3054e0a7414d8695026609e41f686e303be1e5c1d780c70be5077e13c87ef01de29241ba863703be12842f9c335278d01f63c8807c8bdf18d437c43d18b1249fc373883d05de0f4407245ed9c1a43322f4cb4715da2d045968b450dee377a2c7c04d100d156e21b939e89eb43dc86390f121e619dc7e240a98c5e02a2249c67314d512262508e4327f511c69c68d5688db1f8c2f489150d89115e86893c686830e0c05b8f2c867f0d0419f806087931c1c1e44429978a1e52171c2e31f8501060218f94807f010401f948686d72e4c1d6800e86c7183430280a886a73e04930434b8ae60fc405443258dce1d22176d041069e403a147d2bd0b2109ee2c78f6b0b190796090807a831303bc1e1853881b3188c43040cb88821fea05dc6e50f32140440940b7868a115a059d5d91bf637e201dc03b169502a603c867480e31454706405987861052029c41729321dec9aa92d6806f00e40f182ec801f00dc7fd800f08d900de01b80531f6500de01b9095022a003c84584bf00b2124c1b140598d9612fc84780a120b218cc01882a720da0164b0a881710421e240649073002e033c23884c7017a2cfc849859b168100de08a8075001e422c32d863720b20acc313807115924234402803720e60bfc36486cd1f224bf2038c6bf006f416431380750cb60acc007908b0c6e2014839801704c64bf4067830d097e131c2048701016e0d8a007c0a90d7e014c01b909520b202ec7fd828f27aa22948e980cb20e60b4484480b300e20bcc22a800f0dca02be2ef867c801f132c029800f1f6501c60298e9920b202ec0548037212a18947d98ffb051e4f54a3c908d0d7e22948e980cb20e60b4484480b300e2132c22a93fb015e0c34007843d0cfa1d0436a40af84f202ec7fd8037212a014c18280d908321e8c26280ae816741649ea88a523a642547d9906d2c2e02cca2740cb80a63ecc9c58f4b05c2513c83640bb80a63ecc01b909501521afc19885f327d241cc83682d728aa422405d8189015f0c94847403780a63ecc82c80371ff617cc153906c806f416431780531f6602a435f8455051e00dc015908905a241cc0578e8d0d0a005c06790db03ca13141a940a980a63ecc22a80cb1ff60d2c8398f4b1e3241b400b90db0d0a02bc746827b0152425465c905903ca131401b835390ce25fc9e385f50c310d2e0658ffb08aa4164021828f05a2422402984cb1f6600dc84a85ef114a229c40185ed0e5a19f4007c00f066d0a3e9f490588197032c7d9828f20e64164198c09f0c5a0b4c3c6428f81963ecc08a828f212a115482c961727aa00dc83688af2112193441382d706620d2c43a907f00c2262484740cb81960a3e0298e331f66189408a84f50ce2229c40188af103617b4b0a80830012015402b835304a6357c103c1dd0db902a674c8e7e80a70ac4029407d8f3203ba029d09500a641cc03e908b20b2010c9ea93e9114a0b4c16887ff1ff6422409084c5211e501c26784d1211a081c05482a520d9081e033811f09161224836855b279239fa029c07d2116416413d80170d0a081c84493e912fe0cc416b863520fe3fec02280af1e9657fc8f38bf720da072c02995470152364a103c2b1054a41b482c807d2116436c5048017008642540548e7f0d7e062419b87e128b1032e158909480fb118403e90590562425431384c9097e3fec84782d305ae41cc844801721b62824152906d019642340c68dd30852001c3c78905278e1afc40640cb8c42081a03ed05905624254313849d09923fec1b58859100621744128857000e12fc84780a100fa032c08582a520da374c406908d0d7e019c1478198815341649ea93e9114a001c8e98499211a374ca32908f05c2131472586b8806f422c01b862d08be229431890730bfe4fa419b88110996003e262908f0152003c516908c8c6301e42ff862f019e1e9404d83bf066d17fe318908b054e41b43a785f31ff61e8c26584c50a2e17fc849908f2122295c83f467d90a61e8c315c6c90d9a18f22f3c25f0bcd0c961bd897f066e0c9408a8ffb0c561ba4839462b822a3fec33b862b211919de6f484d1132222d2315c4cb09461324516432586f6128c030862b12fe0cdc19284cf09c221dc83980a90cfa20146ae8ffb08db1324845432586f600d4236908d00c218ac4bf83370cee) (ReplayFast.packedGroup 6 0x287c11f836b2ab245e210dc09503561184250855114fa097418284190356025423084a10aa229f404a830912da37ec12e822b060a06ac23084a10aa215942af82c3002e0acc93e82e70c6a2afc0e3835d099a12c410d435d860a159400b804d0a4e31c41ae80fa8437086c2ce8f58843705f42ca882b0436071a1adc04d06120d6a1aec34714190b0e04a82c300f50c5e1ec8deb0a150b0e16187a300561e443cc81ab012a1a5429484a10bc63bba161c309024d06ae15781ab062e075c16181aa862f0c5c0d5835d05871e643c883f1058600ac619435d92fe0b0e16181ab83560c2404a896d060a359a0d5c379061202543178cf305fa27e40d58dfb002e11a45f583df262e089c11992bd06ba568415380f30a1e10e49d8446986f20c244fc81ab1bf62bca0d5c6810c2a06ac9b9444f80563dda18bc3170612149c3338ab6862f126c24b8095257a01342e582c3062e14b474989970a3212f420142c3812a0b0c95e80cc85871e8c0eb420f8586102c01287e90f2e178c2a9820f091a211400d883d00d50b0e3f487970bc61e941618553089e4b049f982b3091a15cc26a8b870999113e3f4855325821e5c2f1848d003600442738025058618dc2ab869b0c9a1aec0389541031e1c42161c2c30fd22b6c27f42c3889e3d94a0586530da62064161444f8152122c15942c3858611ca1e4c4e5099902a632580a88587172c02682c30ae21bd41e442c389160c242a985470a820b0c2ff82b288271e6438587030f461e440158758881b4aa459043979aae0e5c68442e9809a2cda11fc04d060a2e4a02fc05f193a104c64a84dd0ca22e2c11f85cd2aca003211fc23f00be32742098c9509ba1f7c2a58c8d0e5a19445c582530ae2559437b822d001a5044284853f23da249c0a4859908d201d446f8c9114c64eb49689287293908fe26e8651072a2e2a02fc4dd0ca22e2c1ca84f718de08fc64884dd0ca22e2c2098c950a96323402f865b18fa11843ef872d04a615f447a8995001a1034000844e80bf13dc637823f1922104c64a84dd0fbe152c64687130ca22e2c12982e923de017c03a859b18fa00342308f39089605ea27bc413192a13743ef86511716094c2a58c8d072e57e463e889b08c2248c2be865b259508fe2e58413192a13743ef854b191a19445c5825302d60ba44ef800d029a0e5405593e3106a181c32d88db275a4efc27b846928ae08fc63e84bf004e1282328c5630ca10b9e1738dec8ca301342b381988c0f06644ba84468a97154463e438f871e300226ecc9b0aca31f2209c55f18f904be09786832712118401289f90942490426284b10982022404789650826272c49f856509420c3404b817b018e055c0a484a100ea0a7c1ee891d0a9620ac121865116ea0e5405b8195018a13b4a728c468827118409784c1096205ec303432f828a4ec20c7c43b061904be0c6846102f6133c26e86b3031e0cbc4fc84a10826132c29382a5025e003c46a8811069e3fc2097c2c7025e097a209c4df047208ac23784cd0826181e2a88337a7623814105432f89ba063c26f8239045608cc23085510f4a0cbc20984cc865f1e9494b85351c0a05ec105c33700660d14197418f831e18dc105418f804a05ec11b818f147508de3038dfb0b9608da30ec72b0df1097e7fa83472031083e3658cba839b48ec12f81cd126a07941074611a58a239495d4533933615ca19cc15b0afd079600f852d03c90c2e12a8b40814b02948ea893a814b0d3c19c8ff90a5640c201ac5fb0eb60e841d585650eaa1d44157855313060ab403d85610e8e0e9c39682a3070614cc35f869b014a577c01d830b0c22412c80f90111f4e190401a865f018614ac8214611822a3f147f68fcf0cc203dc19c87431fb50c2e1498b41168e2c0c5698b2d06161f9c54b8aed02de165c308403ba09a1eec8928fef21f200ec8cf4533855a01ec18682a3278e055427095e925663e8c25f84c10ee21d0c5ed83a92bbe134c0a48e611a7e1f6c39e450d842a47047a74509a73249bcae744d3968e35542768d58892709645d443e99fc645c489791770cee45ba097c6011b9a4f3c45288a7000e1ffc4018f3b025e42fca0390b6825f04bc3c3910283770fa40dd444d8742124a1a6c6af089905b63da816c867f0cfc1a6434189a60d021f9c0110a19010e02183f287af09441eb41b7846606da22ec61d08b910ce3178432877714cc1dd42878c1e1422066c7a3019907260e48e92806300c41434675816a1f3a10cc391043119c634e87aa825700ac095430b849a0c2a0dbc227036d194620b93b70b39180e437837503110cbe197834720ad0dde1bb80e4865b1a1493f8aa70c4100ce0308033065a0cda238c4711689163636d8678842f00949e384b108de19443018465099a19c43e089070b1a2e1c10b46718962471caeb823311d519462c1899f1d225764261428f8a060a3a0d3c5010e4102de21b8029805202dc0d3901889d721cc7a843898ec213aa19ec343067a03ea164c68527ce0b221c2c90309da0e1465e83891a59069e197900c833b06740d380e4891f123c7d48fc70062404a326c7e9051203ba2ecc9d5005a17644334633855a0ac43324631820a135c094c129091904c63f881308683383c809803920b90a7e1a0829e8c4f1d043a586f88bb302e407244e78e3e270a1adc9f306b6))))) (q (q (q (ReplayFast.packedGroup 6 0x244c1414031885a226c44180a51d9e0fcc5d3803106cd033623084c90a56148c13a807b2666032c25f84b7060e0c24156828b05264e0441f8ba90505032e34d807a818701ec36486cd060e0c240128495057901ee03d846101d901ee06680c300f6042418680cb01ab4e1c9e340cb80f6032c08481270f42035426640cb81960f74084807b01860e0c9e38199019a0ab415182af061a3e8caf482e109c2041c35d92b3056a28241df84c5091e036c0a4819d0526055409f8147085a226443682dd05b204545bb93d51eda27dc1808641051a161c337413f96860f740128b2d167e2d0439b889b113220e448c899319662cf43388b4681b7123c300838313ba07cc767845b07b61df408a8b2d286a020c59f8b4116861cdc004889f1436357a066c10900f64f1c06184bf21a1032e061807b0212032c25f84568197042403d93c7018601ec0128109055a0a8c1868fa305de436caf49389058a036c1d0839f027e0db41e6877701de10e406585d1019a08045cd8426827f399406640db818601ec7d190db00f6030c18682ef01b606dc11e81b281b701ec061830d05de1e740d780350759030e03d802502120e9c1cc83a5055a15c49e380c30a56149c296851902ca0f246fd8217096a470421b83a90b0a315c1518b9a818710dc03d8109278e0e941d3857107320094061818d01e21514240813f024e1e74220843f0649030e084807b01b606641d283a707324f1c2b882ad004a0e0c15182af15c204fc0938bdb0996173407b8a6d14520454276858f018504fe619816481b701ec08486370992148c294821302ca085c2c280cf0b2a066206ac36108e501ee156807b060a013409387a3005603541f8807d15020eb206ac2ad00f604fc09387a3060a09f4026802b05461f1c06d80d51ee24f9209fc2ad00f618d4acb82a3060a013409f87a30d2a09f40158aa5285104260849291027f0ab4093807a821304fc13681090fda099c3a886950dca009477783ad0e4e13f4186413f824e042608480bd0c6e131c48e950f019e13242308561027e262c7d1887108320c4209fc91d0a5609d46d8412b82fa03dc1d883ed199d04262df80ed004a1fe42b18561025657640e4810928e60eb42088419099a153c28c81cb04c24ac40ab815f276e198c3da87b9187a2214a4080b50ed61f0a084c1c901da15842b1812b1bf61fe42df8535045e131408485eb0f6a0a1c9618b21027e0b2c2df85eb0f6a1fe416d4287850e1052084c2290456098408482878bee1032117c7f90ac603b42b0812b0392106413083e483930a1c00f85bf004a158c0768561025637ec14381c9076a08bc7498c52845f158c0768561025637ec2a78287004a07243fc95d9045e12342d741c98ac2158c3fc85bf04c24ac40af81e5020607241d687b71e8e0e021dac287076a079495c43b581da15842b1812b1d360a1c3fc85bf131621c4749934106221464166431197c62832143c0ed0ac2158c0958dfb0ff20a1c74d85b1131603ec11d8d2b1ece2ea494d42878b7e0c44590412b8d3a059409585c9004a0ab4151830d04d20ed43e380e7075a0a1c20743b5855a09a41da8db0825717040b28837132e04ac15682af05460c3413486590a9e01aa0b2c477074a0e9c1828437055e10fc151869d04da1fbc2e5844f0f4e265c3b7857115c2059429a83c9003e0724afa4477886e14ac3f784c70e020e644cb85dd0f3911a66338c8125ee31e2231cc15185e4bdc6134453942e1d945524439887e09ba209c0670f090b6e2ad84110d0a49fc16d43f390a2331a1f8c6e50c110f7e50f8771157d0a662bb8ef515650a5e40a85c90e0e1fa434d93c70ba214f418695e90d764e2414c8297054e0a8c22943ab872251f2145c307035e0f7c1d5869b04b601e435f85550b9a0f9426484c50c8620cc36686c90c8a0aec31c828a87570f7c1d580010c550f962e6820d257e54321efc69b0d9a0eac1ef86c90c790f7e364807907560e7c0d7830707060a8c55f841901f61afc02683df0bee21bc3ce43df957e1064026803b0ac60d3c73985e886ff33346ad8d4f1aaa2d1c6548d471bba30ba1b5ce470152399a1b0c0250766135405d42d18092246a00cc07906c200643a782d0803301e423187a3005600621b0c0790ce600bc5428799004a19ac1f28079055e19cc0178853150a0a6c1868025130d0d7634b8691138a1b4a05bc0b723690d6e2a180fa865f05a436e43138b3223ca161c2511ebe4fe2122c6050c2a17d211fc0c50e7101960d680648437146c0d6822e83af18846c941ab8d3e00ac2ab417b825a15d415585a281db00bc0bd40eb9b264d943e680ea819b0e7c1d08570805f06ac01784c508c202542a882c3219203b418480cd12da00bc06a80db099606ac04a846109420b0c5e781d70f8e0dfc1be83f30a9a24fc19741d7812a00bc26281ab08c212842a881e924fa06ac04a82c3056503b62b28309150a033601781ab012a118425085650612075c37287990f46104c381802b0f8e2a04122402f860a06ac04a8461094215942af82c3002e0c240858313257a00bc30986532bb211dc32b864f08961b4c209837f24aa0d6c076916d1fc60d84744402f812a4af418983050356118425085510aca0b0c00b804d14fa097410d85cb0d3a1a54066850b00563bbc3b6861f005e20dc3768aad0a32) (ReplayFast.packedGroup 6 0x643f48289139219a4295844f0412119c2b4845d0a2a01c40aa94e700160a9c375820f0196204446a40cb858e15241c3818b20c641842ba8cc48093013c05e84610d2a12fc23980250c6e001429585291c32032c024861f133e194c369897e8093013c05e846108e612fc34a8005004a18dc2948e190196012402780bd08c211cc25f846709c2145431b80250a5205f42f68695000a2754433823729ce131c70c9457019614ac0cc84c905660c349fd8f390baa05540c1839508e1060e002881105ea20c4613417d809e183c05e846108e612fc34a8467000a009431b85291c32032c2708023003a06fc24682a10aaa0b4415940cb8a2a14a431b852b004a001426f80cb00ea002a082c7c10f721f1c00282b305e61d9a027c1050a52013a082c467020a001414885630ac210645428778820b118426484bf004a18dca8795d9098e119c0be85e1048e153c130852b090e08344f28105025301d409441058426009446c810482fb0294433404f897e009431b950f1bf6131c264804f08ce17847a2874d10cd013e31b84bf1bf6054402795d90d3e543c002846108ce1784aeb897f055210642a2843d0b11013e012804f02723d142f0417b9f4a3f4c1698fc281630c340ef80b082cb22f4555857082bf001441f8f07118a092c149825504b215fc57a41578be60ca400783490666434a0a8c529000a14ac1054141800a46aa09fc0050512222a096cfdf1a8104ae5768b2d168e184459f41298a52002a008c0110121049e1d08fea80c3018429a40c98c5e19a43a283e28143143c535857081331c0c6fd40618aa6381201cc6490c8e1b4caec4037a7163c2a005c005024e14ac0058129024e002c1a7852b0a2a0264095800b098e001401b80390aea0b1c8c44039800a0b1c8c340378a56018428a8005006e0d0c8c340378a5601842638005006e0d0c8c440378a560184306849d097e132400281e3006e05ec16380331022179428f8017065a04fa005c0990a56127428a84bf0256028426384c9000a002c88580612212087401c8575025a05ec01982ab0bca147c40e882d019205440858183027f0b44842400b814212fc15885150a56131c09f906520c6419c368857502ae230c45f880911662a6427d800b0a6e050482f84d111f1055e29584c720ca14548318575097e12a49f884d120aa417c00b8048827f131c002813f068e43a20a0c4f9009104fe01c80a10a2a131c25f800503c60d1c87382f502f604b48fa82ab11a6207446080c909d212a2095c4c9000a04ac12f900e82571324002812b058e4102095c005069e04a6163800e813314ac25f8005013204a41a78345001d04a61639184813343948308347220d0126033849d0092026422885550251049e002852b06f5048e9b9858d1509042634786b4820b08c41198a048203270410440ed870a2c5a06ccb4f03ce10a40a68395001d032e11c87d1036a15c201fc03f20b900de0968036818727042e9407b8b2e4aaa01dc83911ba248c018c2c3258e016c01840358812001492e40318fb6106c96593bf038a1c4c31194430c7e1bc44828803000e21543ae88f90d4e182a002c07b006a1b2406185cf000a1cb42928031055a132c2478d9500f21afc01d40c3800a00d4156807b006203b41458307018615c497d8a10818700c403d8005006a0ab43d280ed05160a8c36486cd060e032a002c07b0d36001401a82ad00f600c4076828b05461b243668307018615c4065c3ad08221d7c73240c3806a01ec1839333083100162a9807b006a1b24184802506ba0c1c20c803100f21d4415680f5091e173c39686bf000a055c01dc60114650016156807b006203b414580350d920c24012835d060e106436684110bf61dd43a38a8b0ef61d441d082a300f21cc40fe815f0d5a0ae42b580050bb100d601880ed00f60c1c0658309055a0a2c01d92fb052600d407a81e5098a048c25b8f07107e2ea49c0403580f601e418386c9006203b406582ad05161a4c34c80c3061200ec97d8293006a577c15186bf091e040406c4035abbe1d6c1c18c671902244c01a960c820301ec018803b05fe392c500403b80f61a6c01881010076079429384cc820300ec29382ad00f600c4076828b0612131417f8e4b060e262c247868304760a8c03c86bf0706033406c800d18ce320434c859f018631ec3ad8913131615841d6960d06b204aa01dc2ad00f600c4076828b05fe0a8c18380790d7e00ec72584c5091e036e4c580fb028203660be83b11cfe333a066c5951eb100ee03d830900f20a8c01880ed055a0a2c01d84cd0d321a4c2fb80f50d921b3418380250c7a0eb43ce8a170a7228b4464403b8b7e00ec066807a80770ab403d803100f20c2426580ed05161b2418386bf0a4a00ea018c4610a5214ac06c80db00f61a6c0188309060e0ab414584c90d9201e435f803b85460ab420c80fb007600d41a78e731451036606d807b097e1a6c156828b061200c4264863705461b243668307004a01e435f84190a4614a428a85610bd609ec1d6822906b204043498453141a03dc0be80d907610406b06803a81b701ec34d8031019b0c1c55f40a5820a040413a403180f60ab4230828b09921b24183830900f21afc29585232666084c13a829307ba032c25f84b7019a173c3a881f30bf61d6c3a883a108aa0e0c2a9883f0062)) (q (ReplayFast.packedGroup 6 0x2fc365869b061201e440f937525f60bfc03682850d921b340224079809e131478684cb01ea02fc349869b0612001478c82ff050a239c366806d2562158c4c58b3708320fa2036c88d1e0e032c0a9883f00da0954af38897113221cc43682dd0dae13a413b8d3519424aa415b885a80db2d0459d86a9162101965d48493061501660ad835280931b2c02780d30d261a6c34c8309000a012497d83070d920bfc02c833901ae00dc14982bd0eb60194783883f01962314377813100da0582032c309004a02942714059a5f61a6c02783090b2e13042dd8f0d210a2234783883f019628c43b0830b25f1012606986cb0d361a6402780cd00b21fdc18382ff009247142b1803700ca013c4c58309004a1afc00286c9057a484c3ab84c3082a0a9414e80a700f204545818b3b15da2d1c5888881164501e603c9044814f3f8c07b89f480cb016402480d3099a128c17f80370ac6013c8e2869b0d960c1c4c580cd0612314c09587c500ca04541d180f71f8a4fa47f440658d36262c027869b0d320c2401286bf057a123c03280a712de25ec31c904502da1052053c4192095019682180a700d9012634d86cb00b20c1c4c580cd0612165c26085ad00ca1b2415e875b01be01246a792f91a09012634d830713160c2403280df08c603ec0278f0d05fe1fdc34c802501b606f469e8ca903de012442084eb1191037e12482551829036e3ad869b060e0c244c5806501f634bc0278f0d05fe1a64012846325f20f140de8d01193e342c02486df0ab215bc51c8163024e260a032caed165a2d1c3c58b3e80b30334027869b061201642cb84c11e1a03fc4468f07080a0c1c41f830325f21d6c15e40598d92034c26684a3019a1b2c027869b0612009400283071316016439687f10262177c3778501034e1d6c3568639054a123c03284b10b0a04ac07d90510cde413a032c0ff1e0e20fc18188c480b3034c26684a3019a1a4c34d869906120094002806502ca036c4c583090b0a04ac07d82bd00b24122032c69b099a128c184800501be161409580fb00ca40f207dc98b022e118c062846881bf1a6c18480db896203ea066c0d30d261a6c34c8309004a1efc50b87cb138a0bfc183898b01b6037c01b80cd101603ee07f8f07107e4e041818ba8819b262c2c284190199037e34d804f0612165c26085b31e1a42141bf80ff1ed220fa06dc5bf0d36034c4c58005006e158c1c68419038d034e36486cd01a60fac0a840d78612009497d833902fd034e36483070d9a14ac34d84bf02521b2c02780050576034c95880d70f7e1ab414e81510e8601644c580fb09ea0d0c1f440d78d9a04a4365800504460aca069c6cd060e14ac09486cb0d360c2402784bf1e1a3c1c06584c70992001415982230eb6057c37781310dee4e0203cd46d18ba412c7d38a2b2085019603889fb0ad2370a022c0710d261a640948079009e0c24012804501ae019432281810d5a05fc0d083b88197037c783404f809e0c2435f800501a601e4065848b1d721b24366830709fe0acc03388d1025251c40be85410aaa14d4abd806d1726173406d40cb8932032a06dc3df17c1032e0658f1881a7013c34d800501963c6424c86c90d9a51c42a9863c81971094245404f809e0a9402780790612019c46884990d5e1a6c0128005060e1b3417f91e102fa04a4065848d01a618c430786390f8a131494484c11552050c29a8183046a18f41a087bf0d7e1cb406d8f8104263b4c0c48dc3001e38dc3378efb21c1036e1a08d7501b5060e6c981cf0c41050e288814303ad032e0c1804f00f22b84002850f0d9a0c2401280cb031612dc4ea80450999062e002804f00f21b342878ae101961504357830900ce234401281a70a69032e357804f02fa1efc18383090d36009400285251ac2032a0c1c04f061212642aa8d9282fb126407785450825013e0028079056601c49608699009d058659b81c681bf164c446406d8f6a1a6c03692b10831022608a817a80db1a6c20c8309052602243ad83dd00e21a6c00286cb026201b4009801b069a2cdc9c08f070e3620fa036c0050d960224038806d02c2173409887c118a6037c2b841618d361dec20840df8b9a0c2401286a3014a0d3462b84e30ee61c7422c406d8612009408f80df03fe07e478c806d0059022600280710612364c78c8023002a1f043da87bf0d261a6c34c80250832104497d8a070caa195c2b88507083901c634986990612009436586cd0d9200140388f1902c20fac0448a1709321ab2044c6990d361a4c23086cb0d921b341838309004a159431e816100e205f40028f19011e02242ee886f03a6008c7e08499062d05f61f58309004a106420883c3149214320b0c00508c201c478c808f01121a4c34c8309004a159436686c90d3618f418382ff1d3a058430f8183083205f4193418384e6032a0b0c1610d261a6418480250d9615941838071000a3a7436686c90d3618f417f86590f7e060c16484850195060e36481610d9601c432c87bf08c20c1c17f869b08324e7c0bec5cd006d0586038800509323c62065c41116f901c634c86cb0aca1b34364869b0c7a118418382ff000a0a942508fdd009e195c5e589cd064e46aa027c657000a1b2436682ff02c10126235841512b9002e0128637000a013c05e8461099211cc26384bf0d2a13840cc804906d6) (q (ReplayFast.packedGroup 6 0xc341568079177615c4750902f199101e603a8171067215b405f80e3023101b607d804501f20a5c0368d0880b301145a18d090076354407d805901f20a5c63e830d00f2485c44b888909d234e408386bb011633c420580010b41022e0388d4b07c21da40e183bd056a32249af8cc880b301145a1803b1aa234243f380711a9602f407d8045006200ec53c93c7014a022c12d805902b601cc95b8171043e3e8c10984e102122a9a045ca79006200ec02280fb052e4f1c6848b431aa2355c5dd84491a860004005830d2712120c0458b1518ad03ee01d8d5100e2352c6ac85991a1231f41fd926c81f301145a1803b1aa234243f380711a9602f661595d3037a297c02f40459a1200ec6a88071008a574c63e899d24d901160138a79089500c62e58d59008a01345dd80bd1a12173401840bd860a01160388d4b0b9a30ac0de803b1aa22d0c2e58d5918fa11ec20284ac807715846ab803b18561fe468485631776153c1ce8d42807715846ab87f91a12158c5dd80450b92356453b8a7b01f2094401d93f880e301c407d80bd1ab204341fe80fc817b040c07d80710a9e350c2d5826d0ede02f42b188ef033e045a081c0710a9e350c1ee81031ab209b405e85630ac2045e5dd816b1a12355c022954f038a0f5c0b786ef11360524a8f827e82070f7403880fd8ac603f408680710a9e350c2b08102821b1fe403840fb81fa01c42a78d430b5617242b185611ab203ec1ee891d0207355c3ea8bbb049e29dc53d8d09008a579c01dc89b114200ea07dc5c91ab2158c5dd81cd01f6342207fc2fb194901c653c80fd021601c49e340fd96860c1468480ff1ab24a4407e40ff968601345dd802714f2112c01840fd94f20c1468480fd078e0fd461540fd860a34246a88a79078e30ac0268bbb04a61f9c8e1889f1092226c41c876f0b6a009c1d5836f017e0a3c6a14071821616cc2c184b126a2085c23794570ede178c2818070806309443ed877f08560ff48e1889f11ee30ac07e842b0efe09443ed83fd2386226c49188dd1072228401840fd98c6354207dcc7d04a2274444d892311ba20e4450842b006329dc53d854f1a8615846ab8397006103e62a78d42814f05240c280a681eb009c15940df883e0cba06dc5651355035e85c811321c102563fd87248117150413f40858e423a2a013c2ad01ae021404580db012a009c07e812501be05dc0f484b501ea03e42a982f681f304d409e820a81eb036c01380df03d212cc06b809502ee3acc0908309097e14bc3d7807d005602ca078c55327e5037e06d802701ae0ac418487c70f72199435986b70daa18d40d540db8ac2035e09080db0b7e037c18480db2522576413582fd02660254a058dfb12da005c0268305166e02140458129056201d42f584cd01661f4c3da86830976153c08e82a50f0212e40b185910a6a05240788aa316d6035c5448b9f094e57b439780f517462efc7808bb708360e2421740f582de06546868c9f1a0a20d43b084210be103c65c1816f18cd037e06d8309252203c44b680de81e3025404280fd01b612d42a78f8881bf013404a80fd01b609ac09082fd060a2cdc26785e502520ac40858947076e04d41a08e9b252213c446688c7104e229c06f8c6707823204a0f852118f244dc8628e030946184206fc0d726862daa06dc02701b6037c2e880db060a04940908095009a15c4152850f01be03c409480850116040c2058797241a4d840f68b15128d03c604a8075009a2e0c4f18c6718aa2a7c4d385d107ba084206fc12901b6037c0908095009a15c4152850f060a021404580f101f2025403a80f51a0e331c6148169043103e608e8095009a15c43b98121024a0c244c78ba316e60fe400b85cb0d3a1a5465f84cd0a5e187c33884b50a0a0f2a07ac09502a60134602807501ea30546168bff086a496475040f5812a054c03a80f9086a0fe407a889b113e20e442483aa81f3025403a8d0b196a3a842e58839099a23d425883551a0903d633d81e31b7d03c604a830502a6048406f812900ea01345c18c6718f600346df867b03c60f0206fc305012a0ba206dc02701fa0254026830901b605dc67287c7024a15c44b684b50d8d036e04a8075009a0c2418280db05d2037c0788d57177634246648d5902d20fec17240f18562048406b8305012a05740a9804d0ae20c243fd82fd024a009c07e86c101e22ee46838a711946354c6aa8cc70e6e1c54aed88970be233bc3ad8761135a352407c95bd25bd03c6158812101ae1b04182809502ba054c03a804d01e21e04aee80fb01fe03d454f8d0a81ff02140458095196a2874666867b134e075441740fb810a022c04a804d131e2e8c4d381d50b0a19ea07ac715010a022c04a80751d422a7c41a8a431a1a17c44d681d50ec5037e0a98b8318ce31fc63d8c8118aa094c33d838f0f062a7a06dc095009a372c2b840d7a07e005c0cb4081809a02042a140d3800a056c0c340d195da13b461540cb800a45dc87b80cb06790336024800a819745dc1a2852d233d03061df80c0814f02fc086820d03720892036c42b00d90116022956280f327ec02285e5166e01340688723052a0e0c938817504b61c64083815880db2cdc026806d008a0e4c23840718d3a13ba036c563166d013e14a8eba8047008c167404980e20116183804f0092131478684cb01ea) (ReplayFast.packedGroup 6 0x6ae00b868a834f005c74e40c7801e031a0cec00f1b25062e0078f66830f005c4ea4185801e10a20c1c00f1f0d060600b87ca82ef003c2184171801e3bd20b6c0171c9905a600b8eee82cb003c924415f801e2d420aec0171bd9054e00b8a4882a3003c704414d802e1af20a1c01713c904e600b89ea8263005c46b412b801e111a093c0171271049600b84c28243005c390411d801e57a208dc017133d04660078ace822f003ca13410d802e261a085c00f278d0426007929a8207003c5a74101802e25d207fc0170ed903f6007830c81f7003c13740f9801e2b72016c017005903de0078b0881eb003c59440f3801e2c9a074c0170c3d039e0078ae481c3003c58940dd801e2d8a06dc00f1659030e0078b46817f003c56940bd801e2cfa052c00f1621027e0078b408117003c5b04085801e2c6a040c00f160d01fe0078b4480db003c5654069801e2b9a02dc00f15f1015e0078aec80ab003c5b3404d801e2bc2025c00f16b501160078b58805f003c56c402b801e2c92013c00f16b900960078b30802f0094007c005060a003c00b800f060a009c2b2804c804f26640368027060a00ac007806908320b043d1844c804f009c4cc8bcf060a00ac6f8831513321c7c20c840f0fd2030c18d84a514d61acc4e4402b805e012c0228305001e01a416082e90e3e222c015866d0cd208240809506809b01346e14045808a012e182800f009a00bc6e14045808a0c14015800f004e00bc1748bcf12b2012c184866706f207a2025c08b01b612f2022c305001e01a40228565058101161828017809a00bc59b400f808a012c02a8465004e4af418485150a56148c294800f234a2974176805700b6078c0068017097e2a8c10281e91046543c476877f069e0bd42d3405ba1d20d3c8c44057804e4af452e800f00d20f3a02ac4c90089012e2308045860a012c022805b00aa132c0268735098a28b4105404b80b6015400b802b12fe46ac02580f301023dca022c057004e042c03f916d21be0114a61916e80ff0c24017806900aa01342628ce51766037405e8dfc80b7015c02a84cb017e00bc0348027009a0c2437780192b4a0acc17e800300b601fc26287a319ca037420a95a31b8e30146fe92a90fca23fc6ef8d4880ff006401395a505660bf402d807f13b2042c8b689d3008901fe013810b21c23f0c87595b121c5016e31a802f09160d4432b86e10109015e02a811b005e02940cf405580aa0f7401392bd005e067caef825d0b96084202ac027257a565c0178069061201543fe892100d901560268069180a009c17e8017005e0c24085800300aa0f04633873f18a21a94ace807f0d85015600b81c7061200bc0348003009a301401382fd257a042c5b5817b013e18b4b0b93d5286a020c452805500ae016c20c891714221ffc07087a30f3e0534408813901ce408c80e90390c06122c5e184cf280e40ea073c017004e05ec5b583311d82081c89a409f802e009c0bd8b6b009a01a4602810b1cda403c862809f083228443d190e921da32b40f181dd0c5250d4041805500ae1b72070cc2917f23b1460a40bd829a1cd400740a5804e35b2034c5bf06ae02942b08069060a09e4036804d0612150c20c8dfb26e625fa034c55f0ac202940138cf900d20bf405e87b70f7e16e43948c0c817b02940138cf900d215849489597060a0bf413c8309255e1ed4aec82a106fa01b41848dfb002e009c95e841907b2564457940a58ac24a4407a855f06c632e2045c6b30d6e176a03cc027103e0382038c63526e6267c03e406f8dca0d7c40940598092000a022cfc500b201bc02c8345008901be1578fe280b301640378017019901be02c802b000a01243428fe3068a0cac19e8fef1fb622e431a85310dc2108c073803680b301647f4802b000a01247f193e901ee0d14195833d1fde3f6c02588b9270a1b9404093171d5101667ea80cb019a042c26495ad1f4d011600c8fee8077088408888868063095c1278d070ac62e8a001c00500b2000c022807900de2d0c23d83af177631f4038803b2ba630ac01883ff029a0d6c824407998fa01646158d59080a00ec6a887d900e201146a5921f08f60c145a1400380b201e45a1847b00be00ec6a88079168601c46a5805918560f746d684e91a7221044718889008a000c13295d30116356401a8cf10ed24d2416a81bb242a4b3c15a8ca519920c3c251839b117a162a045c0711a96016461583dd007635446d68849126e000cae98761139e15a46ab4003811601e408f80711a96016461583dd0076354405f8bbb168606f412695d3008a00c4a39814d1c9e3ee421b8003001d022e045807900ea2d0c1ee80591856011401d8d5100e2352c17d8c7d194a39ec0748847105224c2045cbbb00f22d0c1ee80711a96016461581bd0076354412695d3008a00c421b847b207a38447d580038222000a03cc3050089016602280591ab2001479c40598076354453c806d1686095c63e8045006201640ad85e719e20fbc01d8d5100e2352c2cc87610ad2527c8ff406d804e112a02ccbbb007635440388d4b0b320114018840114d2355c3fa805919e22ba42f381e510850166022803b1aa201c46a5840116861d840e1805925e603fa02cc89111ee0c4a022cd09007635440369217113620e407d804501f20a5c6ab805900ea2d0c3f3803114f2)))) (q (q (ReplayFast.packedGroup 6 0x2a14063801f1d26149c28c8df5082d006e0008049019a00142e6855f0aa2159c2b2815f0256060c0c28103150a031c6cc83950366101c04d8aa3098a080c10388330415000600085c9019a172c9478267044e006c00f8e930a32100a00dc001251e08ac00d8005066a1a5434e80cd0092082c4bf80d503c227b413f401b80021fb400280cd0c6a1e8c3d085eb045214b40ab86e10d2a024c0118dc5021a00dc0d1400180361e8c00080050a5a055a00dc001000a082c00f8049021600040a080050d3a082c06980350b961a543cb80470aa20334266808f003602e405a863b0af60a9c0d3408f800a0004024810b0d3a00a42e580cd0282082c01a86950f2e011c24f812b18a6159428c856702060a9c1668185072a3ba4551817b0c52044c06b8805221d011e06980490216033400284a1054a023c04b8047034e024428c84cd110a154433a40358f2e012408580350d2a1a7400284970932178c08280b1056605341758fd0806b01243cc879f019d0006024810b006a00043cc80cf8fd206d2000c0350d2a1a74024810b000a000424b80b3027206d2059c6e10f22079a000c049021600d400285cb019e0064000856715ae15940d280d8806b00142e5869d0d2a02cc3cf879701d60354024810b019a03c409c84a1020601d404b8185072a00d406c93151f2d00d61ee814901a6065401a8839036653ac44d842e81e302cc1ee804902160334002865b0072075c33989ed07d6549408186a105f606cc0ac94eb085e20ec44d89230a6a15442b3873b0292061438b816f02c6013a075c0490216125c2f1849901d204141f540d58d2a1e5c3cf83bf0d0e1c240a94035806a0bec0f240d3835210ec0fe80fa81671e8c05940cf92fe265c1e987a6804702cc34a80010f32149402486e50c6a08440f48705004502ce02486e50c6a543c2ef9590814b001414f40a390560a7a043c39501f101e62ce829e80e71f74362401185420044255406f800a0d441594067809237ec3f783ea80c70124002822b020e497407e405380a6149403780491bf65764029852700f201cc0ce82b1000a018c07e86e3010d018e02984c10165014e03c8073033a01bc15881290092019c3198063023e03acaec805301fa03c4052405385f610ec21e86e30e62014ca4c820c80c7019c002897f00ce018c0ea406780f201bc02481d080c701e4319804900c6019c046c4e3021501e6037804900f22a140464079825201cc03c80cf0ae2045c0ea85190412018c03380a3294a1efc3e3920d09c6314a046c12900e601e406782a5000a15c4287819d0a6a141404640cf800a1494293897e81670294270940a811b0014043407980f201bc0248dfb054a001403985710a1e0674075808680f301bc0248073023e04a429280b280e701bc1528049000a01cc31a80cf2bb237ec2b4855500f217f421e92710c3901e6037807300921494046812901a601e405940cf8092042c03780730c6a012406782a51d5e03f2039c1b1034201bc15280492bb201cc17d80a527e6502c2a2855d1d5e1fec1e840a5809202869c4810a80fb328c27680a480e70a9403780492bb206b4002897f041603f421e8dfb292e18840508129000601cc6aa8c7b0fae01f2050c1b1011a01240028513028a251410a8219030e0f0c2879355026606ea03ec09f0a6a16cc2e68d4913e230a2039c049000601bc6fd81ad000a25fc10594970c420cfc046812909da030c0858187028a15a429a807f0b9a1bdc2fc805680df1a5434e82a5056204a4002806f033a05fc03981c9014215c403e85190a0a021e191820a80fb09fca5281d480e71a7434a806f02fe045c2e581290092000403e93d7099a56f40ff810a80df00142e582a502520124043808d036201cc00087a300f20ebc26680fd00de3abc085406f8f461a54024806f24fe1b640fa4073811a012407b807901aa01ca07bc1ad0b9604a426681cf043203cc0a2827e81e70014105409d825e087404e40e180921a7ca878aae811701246c08c43195e022c11f8cfa808b038402280f3165603da068c46d01a213b42cd80bc8467027c6518d4919de05cc63d4147828e036a118c0490dfe1e440f381fe81830304105422f950a074631a8626808712649c440419c56074201fc041008600fa038cb9117a60f9c5d0400f801e160200bc01700e101be00b806e83f7003c0fd40d1801e0342066c00f0199078600781e08443005c794413f802e04fa058c00f0161002e007800a82ab003c0aa4065801e0192011c00f0045013e00b804e843f003c23840d9801e0362076c00f01d9035600780d4843b005c122421b801e0a6210cc017046902ce00b80b281d7003c0754217801e134a109c0170a65084600b8422841f003c10b4209801e086a0c7c00f031d081e00783c8825f003c0974159801e0562102c0170c99080600782708177005c05d41ff801e0eca0f9c00f053507be0078242823f003c08f41ed801e0d920f4c01705f1079e00b88128333003c0cc41e5801e11f20f1c01705cd077e007823a83af005c30c417f802e05fa00fc00f003d0756007851a83a7005c21941cf801e1f120e6c00f05e1072e00b87bc8393005c70c41c7802e19c20e2c01706e106fe00b8e0c837b003c2bb41bb801e0eea0dcc00f0c2d06de00b8c56836b003c51d41b3801e11fa0d7c0172049) (q (ReplayFast.packedGroup 6 0xb406288010b3635cc6c38f3d17a900b602a80f5010e37fc025402789da1f8c23686c50b3624440178027107202aa015c00500261a5400d87a30d3a012400880150292003c02f800d040206f401584ed08da166c040402b992e322c1ca87dd27c5008600280130d2a006c3d1869d0092004436785cb00021184380809b002a3ce400f81490f2e1e7c1ee84cf0efe003c369815300ce1c3c2b38029053e006402f800d03f616dc0a881bd03ba13b408780df171100660248005003a2a8c5b58863007a22ac453802111da231c01187df003213cc016859b010a00bc16b802a805b01240dc85a700d2066c073401982e213b408780c5180600645bc8c3f0386037a011c5a9018a13c200ed4ab023213b40b2839500e10056009801b0f4600142e5800f066d004e00d87970f4600042e5800f0092004c00a8571040a136400e800b0b960184079401d8e6a1bf200ac0050002004c02982208027003c00285cb00361e8c024800100461aec07e8701005a004c79c801503b2007434e86a107ba1a547c484bf098a0a042b881c90cb6012402c823302e20342016c00100461adc00e848d0036012435d818f0f461a74920802d137a0afc0df401d8092000401186bb000a172c00d87a301fa1c0434e87c7003a3c8418f81bf0a3203ca011c05300361e5c3cf80010d3a00141a585d709c5006e000801b00c61a7434a80050b9608c40e481eb132e12ba00dc0010092001400d80530ae20ebc07e938900d602a40248005075e098c07e401b8002018c34a8049036a16940b4400f801e008c00d80490ace1594063401b8b66003c00d80492bb237ec31a81210a2e04c2011c00f0b66008c23080310932125c01984b12556133420b80492bb237ec0fc8127000d00ce00287ea8063008c024800f013a0002011c00f0037040400040118ce60722007c5b30092003c31780110c3600e409293550e8a1d4c2de801b01fa1a24085401b801e18bc02480110072049430d81370d2a084c17d85830191006602f8c0f018a03d2008c00f003216cc0e9862f0092001405483630d3e07cc05080fc801f003c0088003210604fc2b84011801e0bec02985b3000a00443d186950d3a072400085710962160c020822100de0572008c0490b66083a007c04900a6001415981cd258207b404640078006012400781b500020274248849908ea125c6fd8005056600442708489031e006c26d800706e6525c0724007800e03ca00dc0070006012400781b50022000404e8499000a125c159849108ea1224270801b01fa10f407783750415006e00180010092027424880050f7e1f04340886704720df45238a2d0b6627f2008c0030002012404e8005001e06d40038dfb02da12c4008923d0786082a008c0030002012404e84990922125c68c8007098a01440d5800505661ea4260847908ea37ec0088fdd031e0c640a1841680230bec14a8094801f15940014007800615940008049000602746fd85190922126423c8497150a06d406985270ace007c1038d19096a12c426b81b70832003c09a91c1000e525c1bb400f8006012454281b508320f74000809d0922126400280a300f20bec01b829f16ea07bc05b83950111001e21e81888007006c3fc8049045e014c00d800100920014aec838b00061fd437186652c1e07dc159400380360bec011843b087a0124001800f043e1bdc0cc838b2bb2014c0668001099e00141598601002200fc1ea80331dba0dec06081550ae2117c1ca8537114a462c5519139000e1ffc32e84cb098a4f6ca038a2d23050046142801b08760124001800f043e1bdc0cc84011bf657640008005029200c4203815b00ba15c445e80108063003c20b807d0062015c2fc809e80631a942768925185221e40628e971092352403d81f080470124001800f043e1bdc0cc8401071637ecaec805300360334002814123223fbc06591790c4a28bc1ca912505f605540418a5502ea099434687bb02ee25fa00dc01b0046012476f8003028e003c01880650e82087a018c0490bdd008e2b081230037006c011856303be262c0248003006234345d18d2b0fae153c2b08d03166e342c53294108063012400187e500622ea46178bbf0a9e0e746a34031806215845de40318a9e15846a283211859008e0248003028e085c3f28065043e154c2b481550722008c276812d1851008e02b831d013d006e024801b028e008c061809f07ee17349368599041e02f2011c0490006006c0a387e50836033400284ed04aa29bc6aa8ba90b9a0fdc10f820f2bce15a42a98d491136227c0aa8d410ec24bdc41c88dd072200ec0b5873d118a4b1c1128149029e052c37d81c10af2018429d84450675006e0248003000200143f9856304c20da459b801b1a1a342c06d8a651746153c2e180311e46462468185eb045a05ac8f69351124e24a40888d0511be3d54355401b8ac6006c061807f1b3202fa00dc563166e0da40ed86b11136227c44c8e9b107221b400d8a871506356c5df854f1a8e01dc16196011951006e2e38255083609842b183f717522ef46a6854f0ec23514462873d258e029c1a782df2c19003e6aa84ed01850006024801b0216158c024801b02161fe4024801b0046042400080490316003c6cc8ba904aa02fa011c04900361584085401b8036000402480cd000a157c2b3856501b2) (ReplayFast.packedGroup 4 0x385434a869d03021e5c369811b02f20c7c7b140098002012400184750139001e0248009000600046fd809d001a543c679816d01c2138411580fd001e02bc0048006801f0004024800508861edc3fa8017036900360048635000d002600d8015029200043d1801308c21e5c3cf83dd099e1a7434a80050b961dfc0078049001a03f4008810700861aec9c484e103c6054c1f58497098a18040528049000a00a40768ee905c6218c08a94351156229c041800902ce23b4463851d195a008c279859b166a0092006c01b002a052400087a3002611843cb879f07ba133c34e8695000a172c3bf800f00923ce4380801f0136133417d80210022075c07481e3023605b402e81af1fba18e4111865901c601d404b870f00520a7c006801d0032065a006c05f001a07ec0a881bd03ba13b40c88b8880330124002801d00322a8c5b586f3094d0086000801300361e8c23080050b96005479c801f099a12d438080d30f2e003c01087c70d42136462c813b026a12840ec865b01ca18ec0b1800500261a5400d87a30d3a012400880151e72007c2e58701029211841ee800f0056009c045802d19fa360c658817301b900b604580731222243c41c8889008a01c410d83950325009e0b88027005a13b402d806d1e7a0132016cc4916f23cf461c4027804e))) (q (ReplayFast.packedGroup 3 0x1dc492a925f0f4e02cc0c6400d800200349c492c1001d0046024818e801f012408e400d809203f2005c55f000d00260248269000f001c2a8805300121a5434e80010092001400685410902120c07f800b01fa1aec27081c7040a02ec0e284bf098a12d42aa827f036e098c0cf81608017001c00486950d3a0004006848101d2012404c80070012012400086950aa21a74006848101fe120c3f781cb0a8200142e584d528ae136c79c80e90a8e060412087a70dda10ec09e80e503b202b400584cc801b001c004869d0b960004024938903fe03f43f7800d089e018c3b9400d800a001c004804900024e2407e81ff0482) (q (ReplayFast.packedGroup 1 0x1410286bb0021001620787970d3a1a5400080050452089c008804f27121aec2f1814d02fa0024507400da51e089c2e2826d0fda157c2a78001001a) (ReplayFast.packedGroup 0 0xb000e000c006928f04da1fb42e480010f2e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37419 : (runProg 6 (evenMask 217) (s37419,get4 s37419 0) p37419).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1.H3 := by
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
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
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
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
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
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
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
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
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
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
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
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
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
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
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
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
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
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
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
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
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
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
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
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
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
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2468 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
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
  have Z2753 := (m.sepC 53 (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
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
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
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
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2980 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2983 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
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
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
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
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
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
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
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
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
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
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3903 := (m.poolC true [13] [16, 32] 1 0 (by decide))
  have Z3911 := (m.poolC true [21] [16, 32] 1 0 (by decide))
  have Z3927 := (m.poolC true [28] [16, 32] 1 0 (by decide))
  have Z3943 := (m.poolC true [38] [16, 32] 1 0 (by decide))
  have Z3955 := (m.poolC true [44] [16, 32] 1 0 (by decide))
  have Z3959 := (m.poolC true [47] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4117 := (m.poolC true [11, 61] [16] 0 0 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4149 := (m.poolC true [13, 35] [16] 0 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4263 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4267 := (m.poolC true [21, 28] [32] 0 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4569 := (m.poolC true [35, 44] [16] 0 0 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4571 := (m.poolC true [35, 44] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [35, 47] [16] 0 0 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4577 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4585 := (m.poolC true [35, 61] [16] 0 0 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 26, 44] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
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
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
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
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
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
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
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
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5939 := (m.poolC false [45] [30, 46] 1 0 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6039 := (m.poolC false [5, 18] [46] 0 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6085 := (m.poolC false [5, 45] [30] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6111 := (m.poolC false [9, 20] [46] 0 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6121 := (m.poolC false [9, 27] [30] 0 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6125 := (m.poolC false [9, 29] [30] 0 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6153 := (m.poolC false [9, 45] [30] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6175 := (m.poolC false [17, 20] [46] 0 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6185 := (m.poolC false [17, 27] [30] 0 0 (by decide))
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
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6259 := (m.poolC false [18, 34] [46] 0 0 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6271 := (m.poolC false [18, 40] [46] 0 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6301 := (m.poolC false [20, 27] [30] 0 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6315 := (m.poolC false [20, 34] [46] 0 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6327 := (m.poolC false [20, 40] [46] 0 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6407 := (m.poolC false [24, 29] [46] 0 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6471 := (m.poolC false [27, 40] [46] 0 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6489 := (m.poolC false [27, 57] [30] 0 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6499 := (m.poolC false [29, 34] [46] 0 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6511 := (m.poolC false [29, 40] [46] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [20, 29, 40] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [24, 27, 36] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  intro h26 h36 h40 h82 h84 h86 h88 h102 h104 h106 h108 h118
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u24 := (R u88 Z1182 88)
  have u90 := (R u26 Z1288 26)
  have u38 := (R u102 Z1924 102)
  have u42 := (R u106 Z2136 106)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u54 := (R u118 Z2753 118)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s37419 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3319,Z6893,(R u1 Z3 1)⟩,⟨Z712,Z4328,Z712,Z712⟩,⟨(R u26 Z1518 26),Z5123,(R u26 Z1518 26),(R u26 Z1518 26)⟩,⟨(R u49 Z2524 49),Z6066,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R (R Z165 u20 20) u36 36),Z3574,Z7096,(R (R Z165 u20 20) u36 36)⟩,⟨(R u26 Z882 26),(R Z4584 u36 36),(R u26 Z882 26),(R u26 Z882 26)⟩,⟨Z1808,(R (R Z5381 u36 36) u86 86),Z1808,Z1808⟩,⟨(R u118 (R u113 Z2731 113) 118),(R Z6200 u82 82),(R u118 (R u113 Z2731 113) 118),(R u118 (R u113 Z2731 113) 118)⟩⟩,⟨⟨(R u79 Z341 79),Z3773,(R Z7256 u82 82),(R u79 Z341 79)⟩,⟨(R u88 Z1216 88),(R Z4788 u86 86),(R u88 Z1216 88),(R u88 Z1216 88)⟩,⟨(R Z2108 u42 42),(R Z5709 u36 36),(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R u106 Z2994 106),Z6440,(R u106 Z2994 106),(R u106 Z2994 106)⟩⟩,⟨⟨Z562,(R Z4060 u86 86),Z7651,Z562⟩,⟨Z1393,(R Z4941 u86 86),Z1393,Z1393⟩,⟨Z2314,Z5863,Z2314,Z2314⟩,⟨Z3183,Z6620,Z3183,Z3183⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3375,Z6931,(R u65 Z27 65)⟩,⟨(R u15 Z735 15),Z4450,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5147,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2541,Z6100,Z2541,Z2541⟩⟩,⟨⟨(R u1 Z201 1),Z3619,Z7124,(R u1 Z201 1)⟩,⟨Z969,Z4690,Z969,Z969⟩,⟨(R Z1867 u104 104),(R Z5465 u36 36),(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨Z2806,Z6246,Z2806,Z2806⟩⟩,⟨⟨(R u88 Z391 88),Z3859,Z7343,(R u88 Z391 88)⟩,⟨(R Z1283 u90 90),Z4837,(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨(R u106 Z2172 106),Z5744,(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨(R u127 Z3056 127),Z6484,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u108 Z600 108),Z4117,Z7767,(R u108 Z600 108)⟩,⟨(R u84 Z1429 84),Z4998,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R (R Z2369 u38 38) u42 42),Z5954,(R (R Z2369 u38 38) u42 42),(R (R Z2369 u38 38) u42 42)⟩,⟨(R u118 Z3220 118),(R Z6714 u82 82),(R u118 Z3220 118),(R u118 Z3220 118)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3451,Z6981,(R u1 Z44 1)⟩,⟨(R u79 Z755 79),Z4510,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u88 Z1650 88),Z5185,(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u49 Z2598 49),Z6131,(R u49 Z2598 49),(R u49 Z2598 49)⟩⟩,⟨⟨Z250,Z3665,(R Z7187 u82 82),Z250⟩,⟨Z1046,Z4722,Z1046,Z1046⟩,⟨(R u118 (R u102 Z1958 102) 118),(R Z5609 u36 36),(R u118 (R u102 Z1958 102) 118),(R u118 (R u102 Z1958 102) 118)⟩,⟨(R u40 Z2865 40),Z6301,(R u40 Z2865 40),(R u40 Z2865 40)⟩⟩,⟨⟨(R u65 Z449 65),Z3883,Z7440,(R u65 Z449 65)⟩,⟨(R u26 Z1301 26),(R Z4864 u36 36),(R u26 Z1301 26),(R u26 Z1301 26)⟩,⟨(R u108 Z2217 108),(R Z5775 u36 36),(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R u108 Z3100 108),Z6524,(R u108 Z3100 108),(R u108 Z3100 108)⟩⟩,⟨⟨(R u15 Z633 15),Z4160,(R u15 Z633 15),(R u15 Z633 15)⟩,⟨Z1479,Z5030,Z1479,Z1479⟩,⟨(R u106 Z2386 106),Z5991,(R u106 Z2386 106),(R u106 Z2386 106)⟩,⟨(R u127 Z3254 127),(R Z6751 u82 82),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3498,(R Z7045 u82 82),(R u1 Z104 1)⟩,⟨(R u79 Z788 79),(R Z4558 u36 36),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u106 (R u102 Z1749 102) 106),(R Z5359 u86 86),(R u106 (R u102 Z1749 102) 106),(R u106 (R u102 Z1749 102) 106)⟩,⟨(R (R Z2670 u20 20) u36 36),(R Z6172 u82 82),(R (R Z2670 u20 20) u36 36),(R (R Z2670 u20 20) u36 36)⟩⟩,⟨⟨(R Z294 u86 86),Z3724,(R Z7228 u82 82),(R Z294 u86 86)⟩,⟨Z1129,Z4750,Z1129,Z1129⟩,⟨(R Z2027 u104 104),Z5658,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u113 Z2947 113),Z6338,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R Z506 u90 90),Z4002,Z7587,(R Z506 u90 90)⟩,⟨Z1356,Z4898,Z1356,Z1356⟩,⟨(R u108 (R u106 Z2280 106) 108),Z5825,(R u108 (R u106 Z2280 106) 108),(R u108 (R u106 Z2280 106) 108)⟩,⟨(R u63 Z3127 63),Z6567,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z688,(R Z4270 u86 86),Z688,Z688⟩,⟨Z1502,Z5054,Z1502,Z1502⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6034 u82 82),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 Z3271 63),Z6817,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3324,Z6900,(R u1 Z8 1)⟩,⟨Z717,Z4346,Z717,Z717⟩,⟨Z1530,(R Z5128 u36 36),Z1530,Z1530⟩,⟨(R u113 Z2528 113),Z6071,(R u113 Z2528 113),(R u113 Z2528 113)⟩⟩,⟨⟨(R u84 Z177 84),Z3589,Z7107,(R u84 Z177 84)⟩,⟨Z935,(R Z4588 u36 36),Z935,Z935⟩,⟨Z1813,(R Z5395 u86 86),Z1813,Z1813⟩,⟨(R u113 Z2739 113),(R Z6211 u82 82),(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨Z349,Z3799,(R Z7282 u82 82),Z349⟩,⟨(R u88 (R u84 Z1227 84) 88),(R Z4795 u86 86),(R u88 (R u84 Z1227 84) 88),(R u88 (R u84 Z1227 84) 88)⟩,⟨(R u106 Z2115 106),(R Z5714 u36 36),(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨(R u106 Z3005 106),Z6450,(R u106 Z3005 106),(R u106 Z3005 106)⟩⟩,⟨⟨Z576,Z4074,Z7684,Z576⟩,⟨(R u26 Z1398 26),(R Z4948 u86 86),(R u26 Z1398 26),(R u26 Z1398 26)⟩,⟨Z2338,Z5867,Z2338,Z2338⟩,⟨Z3200,Z6660,Z3200,Z3200⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3395,Z6942,(R u65 Z31 65)⟩,⟨(R u79 Z743 79),Z4466,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5153 u36 36),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2549 49),Z6108,(R u49 Z2549 49),(R u49 Z2549 49)⟩⟩,⟨⟨(R u1 Z213 1),Z3635,Z7133,(R u1 Z213 1)⟩,⟨(R u84 Z1004 84),Z4698,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R Z1893 u38 38),(R Z5472 u36 36),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u63 Z2826 63),Z6259,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨Z406,Z3864,Z7412,Z406⟩,⟨(R u26 Z1289 26),Z4846,(R u26 Z1289 26),(R u26 Z1289 26)⟩,⟨(R u108 (R u106 Z2176 106) 108),Z5748,(R u108 (R u106 Z2176 106) 108),(R u108 (R u106 Z2176 106) 108)⟩,⟨(R u127 Z3063 127),Z6492,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u108 Z604 108),(R Z4126 u86 86),(R u108 Z604 108),(R u108 Z604 108)⟩,⟨Z1439,Z5007,Z1439,Z1439⟩,⟨(R (R Z2374 u38 38) u42 42),(R Z5962 u82 82),(R (R Z2374 u38 38) u42 42),(R (R Z2374 u38 38) u42 42)⟩,⟨(R u63 Z3232 63),Z6721,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3456,Z6988,(R u65 Z65 65)⟩,⟨(R u15 Z760 15),Z4524,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5190,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2622 113),Z6140,(R u113 Z2622 113),(R u113 Z2622 113)⟩⟩,⟨⟨(R Z269 u38 38),Z3691,(R Z7192 u82 82),(R Z269 u38 38)⟩,⟨(R Z1071 u86 86),Z4732,(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R u118 (R u102 Z1969 102) 118),(R Z5614 u36 36),(R u118 (R u102 Z1969 102) 118),(R u118 (R u102 Z1969 102) 118)⟩,⟨(R u118 (R u88 Z2889 88) 118),Z6308,(R u118 (R u88 Z2889 88) 118),(R u118 (R u88 Z2889 88) 118)⟩⟩,⟨⟨Z459,(R Z3911 u86 86),Z7453,Z459⟩,⟨(R u26 Z1305 26),Z4877,(R u26 Z1305 26),(R u26 Z1305 26)⟩,⟨(R u108 Z2225 108),(R Z5779 u36 36),(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨Z3108,Z6535,Z3108,Z3108⟩⟩,⟨⟨(R u79 Z646 79),Z4176,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1483,Z5035,Z1483,Z1483⟩,⟨Z2390,Z6014,Z2390,Z2390⟩,⟨(R u127 Z3258 127),(R Z6761 u82 82),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3517,(R Z7052 u82 82),(R u65 Z126 65)⟩,⟨(R u79 Z792 79),(R Z4570 u36 36),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z1765,(R Z5365 u86 86),Z1765,Z1765⟩,⟨(R u84 Z2682 84),(R Z6182 u82 82),(R u84 Z2682 84),(R u84 Z2682 84)⟩⟩,⟨⟨(R u15 Z308 15),Z3742,(R Z7234 u82 82),(R u15 Z308 15)⟩,⟨(R Z1154 u24 24),Z4756,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u40 Z2039 40),Z5662,(R u40 Z2039 40),(R u40 Z2039 40)⟩,⟨(R u113 Z2956 113),Z6347,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u15 Z518 15),(R Z4012 u36 36),Z7629,(R u15 Z518 15)⟩,⟨Z1369,Z4902,Z1369,Z1369⟩,⟨(R u108 (R u106 Z2284 106) 108),Z5833,(R u108 (R u106 Z2284 106) 108),(R u108 (R u106 Z2284 106) 108)⟩,⟨(R u63 Z3140 63),Z6587,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z692,(R Z4294 u86 86),Z692,Z692⟩,⟨(R u26 Z1506 26),(R (R Z5078 u36 36) u86 86),(R u26 Z1506 26),(R u26 Z1506 26)⟩,⟨(R Z2477 u44 44),Z6042,(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨(R u127 Z3291 127),Z6829,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3328,(R Z6906 u82 82),(R u65 Z19 65)⟩,⟨Z721,Z4360,Z721,Z721⟩,⟨(R (R Z1548 u86 86) u90 90),Z5136,(R (R Z1548 u86 86) u90 90),(R (R Z1548 u86 86) u90 90)⟩,⟨(R u113 Z2532 113),Z6085,(R u113 Z2532 113),(R u113 Z2532 113)⟩⟩,⟨⟨(R u84 Z184 84),Z3595,Z7112,(R u84 Z184 84)⟩,⟨(R Z941 u20 20),Z4638,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u108 Z1846 108),(R Z5409 u86 86),(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R u118 Z2781 118),(R Z6223 u82 82),(R u118 Z2781 118),(R u118 Z2781 118)⟩⟩,⟨⟨(R u40 Z360 40),Z3828,Z7296,(R u40 Z360 40)⟩,⟨(R u26 Z1236 26),(R Z4803 u36 36),(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨Z2135,Z5728,Z2135,Z2135⟩,⟨(R u63 Z3023 63),Z6456,(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R Z587 u44 44),(R Z4084 u36 36),Z7696,(R Z587 u44 44)⟩,⟨(R u26 Z1406 26),Z4962,(R u26 Z1406 26),(R u26 Z1406 26)⟩,⟨Z2344,Z5871,Z2344,Z2344⟩,⟨(R u118 Z3208 118),Z6672,(R u118 Z3208 118),(R u118 Z3208 118)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3417,Z6961,(R u1 Z36 1)⟩,⟨(R u79 Z747 79),(R Z4474 u36 36),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1629,Z5167,Z1629,Z1629⟩,⟨(R u113 Z2569 113),Z6120,(R u113 Z2569 113),(R u113 Z2569 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3642,Z7162,(R u65 Z227 65)⟩,⟨(R u88 (R u84 Z1015 84) 88),Z4706,(R u88 (R u84 Z1015 84) 88),(R u88 (R u84 Z1015 84) 88)⟩,⟨(R u102 Z1899 102),Z5504,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u127 Z2841 127),Z6272,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u1 Z424 1),Z3874,Z7424,(R u1 Z424 1)⟩,⟨(R u26 Z1293 26),Z4854,(R u26 Z1293 26),(R u26 Z1293 26)⟩,⟨(R u106 Z2181 106),Z5752,(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨Z3082,Z6498,Z3082,Z3082⟩⟩,⟨⟨(R u108 Z609 108),Z4142,(R u108 Z609 108),(R u108 Z609 108)⟩,⟨Z1464,Z5011,Z1464,Z1464⟩,⟨Z2378,Z5972,Z2378,Z2378⟩,⟨(R u63 Z3242 63),Z6735,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3463,Z7031,(R Z87 u82 82)⟩,⟨(R u15 Z764 15),Z4538,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5317 u36 36) u86 86),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2633 113),Z6156,(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨(R Z273 u38 38),Z3699,(R Z7201 u82 82),(R Z273 u38 38)⟩,⟨Z1081,Z4740,Z1081,Z1081⟩,⟨(R u40 Z1978 40),Z5630,(R u40 Z1978 40),(R u40 Z1978 40)⟩,⟨(R u49 Z2920 49),Z6314,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R Z481 u42 42),Z3959,Z7568,(R Z481 u42 42)⟩,⟨(R u26 Z1309 26),Z4882,(R u26 Z1309 26),(R u26 Z1309 26)⟩,⟨(R u108 (R u106 Z2270 106) 108),(R Z5783 u36 36),(R u108 (R u106 Z2270 106) 108),(R u108 (R u106 Z2270 106) 108)⟩,⟨(R u108 Z3113 108),Z6547,(R u108 Z3113 108),(R u108 Z3113 108)⟩⟩,⟨⟨(R u79 Z657 79),Z4186,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1493,Z5046,Z1493,Z1493⟩,⟨(R u102 Z2394 102),Z6019,(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨(R u127 Z3263 127),Z6778,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3533,Z7067,(R u65 Z130 65)⟩,⟨Z811,(R Z4574 u36 36),Z811,Z811⟩,⟨(R Z1788 u36 36),(R Z5371 u86 86),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u84 Z2692 84),(R Z6188 u82 82),(R u84 Z2692 84),(R u84 Z2692 84)⟩⟩,⟨⟨(R u15 Z317 15),Z3758,(R Z7239 u82 82),(R u15 Z317 15)⟩,⟨(R u88 Z1161 88),Z4762,(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R u40 (R (R Z2052 u36 36) u38 38) 40),(R Z5669 u36 36),(R u40 (R (R Z2052 u36 36) u38 38) 40),(R u40 (R (R Z2052 u36 36) u38 38) 40)⟩,⟨Z2966,Z6406,Z2966,Z2966⟩⟩,⟨⟨(R u79 Z539 79),Z4034,Z7635,(R u79 Z539 79)⟩,⟨Z1377,Z4910,Z1377,Z1377⟩,⟨(R u108 Z2293 108),Z5853,(R u108 Z2293 108),(R u108 Z2293 108)⟩,⟨(R u127 Z3154 127),Z6598,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z696,(R Z4304 u86 86),Z696,Z696⟩,⟨Z1510,(R Z5084 u86 86),Z1510,Z1510⟩,⟨(R u49 Z2511 49),Z6052,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3295 127),Z6847,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3357,(R Z6916 u82 82),(R u65 Z23 65)⟩,⟨(R u15 Z727 15),Z4426,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R (R Z1552 u86 86) u90 90),Z5142,(R (R Z1552 u86 86) u90 90),(R (R Z1552 u86 86) u90 90)⟩,⟨(R u113 Z2536 113),Z6091,(R u113 Z2536 113),(R u113 Z2536 113)⟩⟩,⟨⟨Z189,Z3615,Z7118,Z189⟩,⟨(R u84 Z950 84),Z4678,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R u108 Z1853 108),(R Z5414 u86 86),(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R u118 (R u102 Z2791 102) 118),(R Z6232 u82 82),(R u118 (R u102 Z2791 102) 118),(R u118 (R u102 Z2791 102) 118)⟩⟩,⟨⟨(R Z374 u24 24),Z3847,Z7331,(R Z374 u24 24)⟩,⟨Z1273,(R Z4828 u36 36),Z1273,Z1273⟩,⟨(R u108 (R u106 Z2166 106) 108),Z5738,(R u108 (R u106 Z2166 106) 108),(R u108 (R u106 Z2166 106) 108)⟩,⟨(R u127 Z3045 127),Z6471,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R Z591 u44 44),Z4108,Z7720,(R Z591 u44 44)⟩,⟨(R u84 Z1425 84),Z4986,(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨Z2351,Z5890,Z2351,Z2351⟩,⟨(R u118 Z3214 118),Z6706,(R u118 Z3214 118),(R u118 Z3214 118)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3434,Z6973,(R u1 Z40 1)⟩,⟨(R u79 Z751 79),Z4494,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1645,Z5180,Z1645,Z1645⟩,⟨Z2594,Z6125,Z2594,Z2594⟩⟩,⟨⟨(R u65 Z238 65),Z3649,(R Z7176 u82 82),(R u65 Z238 65)⟩,⟨Z1026,Z4714,Z1026,Z1026⟩,⟨(R u102 Z1906 102),Z5603,(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u127 Z2850 127),Z6291,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u65 Z440 65),Z3879,Z7433,(R u65 Z440 65)⟩,⟨(R u26 Z1297 26),Z4858,(R u26 Z1297 26),(R u26 Z1297 26)⟩,⟨Z2203,(R Z5765 u36 36),Z2203,Z2203⟩,⟨(R Z3095 u44 44),Z6511,(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨Z618,(R Z4150 u36 36),Z618,Z618⟩,⟨Z1469,(R Z5017 u36 36),Z1469,Z1469⟩,⟨(R u102 Z2382 102),Z5984,(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨(R u127 Z3250 127),Z6744,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3489,(R Z7041 u82 82),(R u1 Z91 1)⟩,⟨(R u15 Z768 15),Z4546,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R (R (R Z1734 u36 36) u38 38) u42 42),(R Z5350 u86 86),(R (R (R Z1734 u36 36) u38 38) u42 42),(R (R (R Z1734 u36 36) u38 38) u42 42)⟩,⟨Z2645,Z6166,Z2645,Z2645⟩⟩,⟨⟨Z284,Z3706,(R Z7223 u82 82),Z284⟩,⟨(R (R Z1098 u24 24) u54 54),Z4746,(R (R Z1098 u24 24) u54 54),(R (R Z1098 u24 24) u54 54)⟩,⟨Z2019,Z5650,Z2019,Z2019⟩,⟨(R u49 Z2932 49),Z6327,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z496,Z3980,Z7577,Z496⟩,⟨Z1341,Z4894,Z1341,Z1341⟩,⟨(R u108 Z2274 108),(R Z5787 u36 36),(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨Z3119,Z6558,Z3119,Z3119⟩⟩,⟨⟨Z669,(R Z4263 u86 86),Z669,Z669⟩,⟨Z1497,Z5050,Z1497,Z1497⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6028,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3267 63),Z6806,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩,⟨⟨⟨Z152,Z3542,Z7074,Z152⟩,⟨(R u113 (R u65 Z853 65) 113),(R Z4578 u36 36),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1798,(R (R Z5377 u36 36) u86 86),Z1798,Z1798⟩,⟨(R u49 Z2712 49),(R Z6195 u82 82),(R u49 Z2712 49),(R u49 Z2712 49)⟩⟩,⟨⟨(R u79 Z331 79),Z3763,(R Z7247 u82 82),(R u79 Z331 79)⟩,⟨Z1181,Z4766,Z1181,Z1181⟩,⟨Z2096,Z5694,Z2096,Z2096⟩,⟨(R u26 Z2980 26),Z6412,(R u26 Z2980 26),(R u26 Z2980 26)⟩⟩,⟨⟨(R u79 Z551 79),Z4044,Z7642,(R u79 Z551 79)⟩,⟨Z1388,Z4918,Z1388,Z1388⟩,⟨Z2302,Z5858,Z2302,Z2302⟩,⟨(R u127 Z3165 127),Z6615,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z705,(R Z4312 u86 86),Z705,Z705⟩,⟨Z1514,(R Z5092 u36 36),Z1514,Z1514⟩,⟨(R u49 Z2517 49),Z6060,(R u49 Z2517 49),(R u49 Z2517 49)⟩,⟨(R u127 Z3300 127),Z6888,(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3320,Z6895,(R u1 Z4 1)⟩,⟨Z714,(R Z4330 u36 36),Z714,Z714⟩,⟨(R u26 Z1519 26),Z5124,(R u26 Z1519 26),(R u26 Z1519 26)⟩,⟨(R u113 Z2525 113),Z6067,(R u113 Z2525 113),(R u113 Z2525 113)⟩⟩,⟨⟨(R (R Z167 u20 20) u36 36),Z3575,Z7097,(R (R Z167 u20 20) u36 36)⟩,⟨(R Z887 u20 20),(R Z4585 u36 36),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1809,(R Z5392 u86 86),Z1809,Z1809⟩,⟨(R u118 (R u113 Z2732 113) 118),(R Z6202 u82 82),(R u118 (R u113 Z2732 113) 118),(R u118 (R u113 Z2732 113) 118)⟩⟩,⟨⟨(R u79 Z343 79),Z3774,(R Z7262 u82 82),(R u79 Z343 79)⟩,⟨(R u88 Z1218 88),(R (R Z4789 u36 36) u86 86),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨(R u106 Z2110 106),(R Z5711 u36 36),(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨(R u106 Z2997 106),Z6446,(R u106 Z2997 106),(R u106 Z2997 106)⟩⟩,⟨⟨Z565,Z4062,Z7652,Z565⟩,⟨Z1394,(R (R Z4942 u36 36) u86 86),Z1394,Z1394⟩,⟨Z2319,Z5864,Z2319,Z2319⟩,⟨Z3196,Z6627,Z3196,Z3196⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3376,Z6934,(R u65 Z28 65)⟩,⟨(R u15 Z737 15),Z4456,(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5149 u36 36),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u49 Z2543 49),(R Z6102 u82 82),(R u49 Z2543 49),(R u49 Z2543 49)⟩⟩,⟨⟨(R u1 Z206 1),Z3620,Z7125,(R u1 Z206 1)⟩,⟨(R u88 (R u84 Z1001 84) 88),Z4692,(R u88 (R u84 Z1001 84) 88),(R u88 (R u84 Z1001 84) 88)⟩,⟨Z1871,(R Z5469 u36 36),Z1871,Z1871⟩,⟨(R u63 Z2814 63),Z6248,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u88 Z393 88),Z3860,Z7350,(R u88 Z393 88)⟩,⟨(R Z1285 u90 90),(R Z4839 u36 36),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨(R u108 (R u106 Z2173 106) 108),Z5745,(R u108 (R u106 Z2173 106) 108),(R u108 (R u106 Z2173 106) 108)⟩,⟨(R u127 Z3057 127),Z6489,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u108 Z601 108),Z4118,(R u108 Z601 108),(R u108 Z601 108)⟩,⟨Z1430,(R Z5002 u36 36),Z1430,Z1430⟩,⟨(R (R Z2370 u38 38) u42 42),Z5956,(R (R Z2370 u38 38) u42 42),(R (R Z2370 u38 38) u42 42)⟩,⟨(R u118 Z3221 118),Z6716,(R u118 Z3221 118),(R u118 Z3221 118)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3452,Z6982,(R u1 Z45 1)⟩,⟨(R u79 Z757 79),(R Z4514 u36 36),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1655,Z5187,Z1655,Z1655⟩,⟨(R u49 Z2609 49),Z6132,(R u49 Z2609 49),(R u49 Z2609 49)⟩⟩,⟨⟨Z255,Z3666,(R Z7189 u82 82),Z255⟩,⟨Z1048,Z4724,Z1048,Z1048⟩,⟨(R u102 Z1959 102),(R Z5611 u36 36),(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R u40 Z2876 40),Z6302,(R u40 Z2876 40),(R u40 Z2876 40)⟩⟩,⟨⟨(R u65 Z450 65),Z3885,Z7441,(R u65 Z450 65)⟩,⟨(R u26 Z1302 26),(R Z4865 u36 36),(R u26 Z1302 26),(R u26 Z1302 26)⟩,⟨(R u108 Z2219 108),(R Z5776 u36 36),(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨Z3101,Z6530,Z3101,Z3101⟩⟩,⟨⟨(R u15 Z634 15),Z4170,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1480,Z5032,Z1480,Z1480⟩,⟨(R u106 Z2387 106),Z5996,(R u106 Z2387 106),(R u106 Z2387 106)⟩,⟨(R u127 Z3255 127),(R Z6752 u82 82),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3500,(R Z7047 u82 82),(R u65 Z115 65)⟩,⟨(R u79 Z789 79),(R Z4560 u36 36),(R u79 Z789 79),(R u79 Z789 79)⟩,⟨(R u102 Z1751 102),(R Z5361 u86 86),(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨(R (R Z2671 u20 20) u36 36),(R Z6174 u82 82),(R (R Z2671 u20 20) u36 36),(R (R Z2671 u20 20) u36 36)⟩⟩,⟨⟨Z300,Z3733,(R Z7229 u82 82),Z300⟩,⟨Z1141,(R Z4752 u86 86),Z1141,Z1141⟩,⟨(R Z2028 u104 104),Z5659,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u113 Z2952 113),Z6339,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z512,Z4006,Z7596,Z512⟩,⟨Z1361,Z4899,Z1361,Z1361⟩,⟨(R u108 (R u106 Z2281 106) 108),Z5827,(R u108 (R u106 Z2281 106) 108),(R u108 (R u106 Z2281 106) 108)⟩,⟨(R u63 Z3128 63),Z6568,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z689,(R (R Z4274 u36 36) u86 86),Z689,Z689⟩,⟨Z1503,Z5055,Z1503,Z1503⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6036 u82 82),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 Z3272 63),Z6818,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3325,(R Z6901 u82 82),(R u1 Z9 1)⟩,⟨Z718,Z4350,Z718,Z718⟩,⟨Z1536,Z5130,Z1536,Z1536⟩,⟨(R u113 Z2529 113),Z6072,(R u113 Z2529 113),(R u113 Z2529 113)⟩⟩,⟨⟨(R u84 Z179 84),Z3591,Z7108,(R u84 Z179 84)⟩,⟨(R Z938 u20 20),Z4628,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1814,(R Z5404 u86 86),Z1814,Z1814⟩,⟨(R u113 Z2743 113),(R Z6212 u82 82),(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨Z353,Z3800,(R Z7289 u82 82),Z353⟩,⟨(R u88 Z1228 88),(R Z4796 u86 86),(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨(R u106 Z2116 106),(R Z5715 u36 36),(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨(R u106 Z3008 106),Z6452,(R u106 Z3008 106),(R u106 Z3008 106)⟩⟩,⟨⟨Z579,Z4078,Z7686,Z579⟩,⟨Z1400,(R Z4949 u86 86),Z1400,Z1400⟩,⟨Z2339,Z5868,Z2339,Z2339⟩,⟨(R Z3201 u54 54),Z6663,(R Z3201 u54 54),(R Z3201 u54 54)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3397,Z6943,(R u65 Z32 65)⟩,⟨(R u79 Z744 79),Z4468,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1606,(R Z5154 u36 36),Z1606,Z1606⟩,⟨(R u49 Z2550 49),Z6111,(R u49 Z2550 49),(R u49 Z2550 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3637,Z7136,(R u65 Z221 65)⟩,⟨(R u84 Z1006 84),Z4700,(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨(R Z1894 u38 38),Z5486,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u127 Z2834 127),Z6260,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u1 Z414 1),Z3866,Z7415,(R u1 Z414 1)⟩,⟨(R u26 Z1290 26),Z4847,(R u26 Z1290 26),(R u26 Z1290 26)⟩,⟨(R u108 (R u106 Z2177 106) 108),Z5749,(R u108 (R u106 Z2177 106) 108),(R u108 (R u106 Z2177 106) 108)⟩,⟨Z3068,Z6494,Z3068,Z3068⟩⟩,⟨⟨Z605,(R Z4128 u86 86),Z605,Z605⟩,⟨(R u84 Z1440 84),Z5008,(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R u106 Z2375 106),(R Z5964 u82 82),(R u106 Z2375 106),(R u106 Z2375 106)⟩,⟨(R u63 Z3233 63),Z6727,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3458,Z6989,(R u65 Z66 65)⟩,⟨(R u15 Z761 15),Z4532,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5191,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2623 113),Z6147,(R u113 Z2623 113),(R u113 Z2623 113)⟩⟩,⟨⟨(R Z270 u38 38),Z3692,(R Z7194 u82 82),(R Z270 u38 38)⟩,⟨(R Z1072 u86 86),Z4733,(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R u118 (R u102 Z1970 102) 118),(R Z5615 u36 36),(R u118 (R u102 Z1970 102) 118),(R u118 (R u102 Z1970 102) 118)⟩,⟨(R u118 (R u88 Z2898 88) 118),Z6310,(R u118 (R u88 Z2898 88) 118),(R u118 (R u88 Z2898 88) 118)⟩⟩,⟨⟨(R u26 Z462 26),Z3927,Z7465,(R u26 Z462 26)⟩,⟨(R u26 Z1306 26),Z4878,(R u26 Z1306 26),(R u26 Z1306 26)⟩,⟨Z2235,(R Z5780 u36 36),Z2235,Z2235⟩,⟨(R u108 Z3109 108),Z6536,(R u108 Z3109 108),(R u108 Z3109 108)⟩⟩,⟨⟨(R u79 Z647 79),Z4178,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1490,Z5042,Z1490,Z1490⟩,⟨(R u106 (R u102 Z2391 102) 106),Z6015,(R u106 (R u102 Z2391 102) 106),(R u106 (R u102 Z2391 102) 106)⟩,⟨(R u127 Z3259 127),(R Z6763 u82 82),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3527,Z7053,(R u65 Z127 65)⟩,⟨(R u79 Z793 79),(R Z4571 u36 36),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1783,(R Z5368 u86 86),Z1783,Z1783⟩,⟨(R u84 Z2683 84),(R Z6184 u82 82),(R u84 Z2683 84),(R u84 Z2683 84)⟩⟩,⟨⟨(R u15 Z309 15),Z3745,(R Z7235 u82 82),(R u15 Z309 15)⟩,⟨(R u88 Z1156 88),Z4757,(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨(R u40 Z2040 40),(R Z5664 u36 36),(R u40 Z2040 40),(R u40 Z2040 40)⟩,⟨(R u113 Z2958 113),Z6348,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u15 Z519 15),Z4018,Z7631,(R u15 Z519 15)⟩,⟨Z1370,Z4903,Z1370,Z1370⟩,⟨(R u108 Z2285 108),Z5834,(R u108 Z2285 108),(R u108 Z2285 108)⟩,⟨(R u127 Z3151 127),Z6588,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z693,(R Z4298 u86 86),Z693,Z693⟩,⟨(R u26 Z1507 26),(R Z5080 u86 86),(R u26 Z1507 26),(R u26 Z1507 26)⟩,⟨(R Z2504 u104 104),Z6043,(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨(R u127 Z3292 127),Z6835,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3351,(R Z6907 u82 82),(R u65 Z20 65)⟩,⟨Z722,Z4362,Z722,Z722⟩,⟨(R Z1549 u90 90),Z5137,(R Z1549 u90 90),(R Z1549 u90 90)⟩,⟨(R u113 Z2533 113),Z6087,(R u113 Z2533 113),(R u113 Z2533 113)⟩⟩,⟨⟨Z185,Z3596,Z7114,Z185⟩,⟨Z943,Z4640,Z943,Z943⟩,⟨Z1847,(R Z5411 u86 86),Z1847,Z1847⟩,⟨(R u118 (R u102 Z2782 102) 118),(R Z6224 u82 82),(R u118 (R u102 Z2782 102) 118),(R u118 (R u102 Z2782 102) 118)⟩⟩,⟨⟨Z364,Z3830,Z7299,Z364⟩,⟨(R u26 Z1238 26),Z4809,(R u26 Z1238 26),(R u26 Z1238 26)⟩,⟨(R u108 (R u106 Z2163 106) 108),Z5729,(R u108 (R u106 Z2163 106) 108),(R u108 (R u106 Z2163 106) 108)⟩,⟨(R u63 Z3024 63),Z6459,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R Z588 u44 44),Z4098,Z7702,(R Z588 u44 44)⟩,⟨(R u26 Z1407 26),Z4980,(R u26 Z1407 26),(R u26 Z1407 26)⟩,⟨Z2345,Z5872,Z2345,Z2345⟩,⟨Z3210,Z6692,Z3210,Z3210⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3420,Z6970,(R u1 Z37 1)⟩,⟨(R u79 Z748 79),(R Z4476 u36 36),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R Z1630 u24 24),Z5168,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u113 Z2570 113),Z6121,(R u113 Z2570 113),(R u113 Z2570 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3644,Z7169,(R u65 Z232 65)⟩,⟨(R u84 (R Z1020 u82 82) 84),Z4708,(R u84 (R Z1020 u82 82) 84),(R u84 (R Z1020 u82 82) 84)⟩,⟨(R u102 Z1900 102),Z5506,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u127 Z2846 127),Z6280,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u1 Z426 1),Z3875,Z7426,(R u1 Z426 1)⟩,⟨(R u26 Z1294 26),Z4855,(R u26 Z1294 26),(R u26 Z1294 26)⟩,⟨(R u106 Z2182 106),(R Z5762 u36 36),(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨Z3086,Z6499,Z3086,Z3086⟩⟩,⟨⟨(R u108 Z610 108),Z4146,(R u108 Z610 108),(R u108 Z610 108)⟩,⟨Z1465,(R Z5013 u36 36),Z1465,Z1465⟩,⟨(R u106 (R u102 Z2379 102) 106),Z5978,(R u106 (R u102 Z2379 102) 106),(R u106 (R u102 Z2379 102) 106)⟩,⟨(R u63 Z3247 63),Z6736,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩⟩,⟨⟨⟨Z88,Z3465,Z7033,Z88⟩,⟨(R u15 Z765 15),Z4540,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5340 u86 86),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2634 113),Z6158,(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨Z275,Z3701,(R Z7215 u82 82),Z275⟩,⟨Z1082,(R Z4741 u36 36),Z1082,Z1082⟩,⟨(R u40 Z1980 40),Z5640,(R u40 Z1980 40),(R u40 Z1980 40)⟩,⟨(R u49 Z2921 49),Z6315,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z486,Z3974,Z7570,Z486⟩,⟨(R u26 Z1311 26),Z4890,(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨(R u108 (R u106 Z2271 106) 108),(R Z5784 u36 36),(R u108 (R u106 Z2271 106) 108),(R u108 (R u106 Z2271 106) 108)⟩,⟨(R u108 Z3114 108),Z6548,(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨(R u79 Z658 79),Z4188,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1494,Z5047,Z1494,Z1494⟩,⟨Z2401,Z6020,Z2401,Z2401⟩,⟨Z3264,Z6781,Z3264,Z3264⟩⟩⟩,⟨⟨⟨Z139,Z3536,Z7070,Z139⟩,⟨(R u49 (R u1 Z821 1) 49),(R Z4575 u36 36),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R Z1789 u36 36),(R Z5372 u86 86),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u84 Z2693 84),(R Z6190 u82 82),(R u84 Z2693 84),(R u84 Z2693 84)⟩⟩,⟨⟨(R u15 Z318 15),Z3759,(R Z7240 u82 82),(R u15 Z318 15)⟩,⟨(R u88 Z1162 88),Z4763,(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R u40 (R (R Z2053 u36 36) u38 38) 40),(R Z5670 u36 36),(R u40 (R (R Z2053 u36 36) u38 38) 40),(R u40 (R (R Z2053 u36 36) u38 38) 40)⟩,⟨(R u26 Z2969 26),Z6407,(R u26 Z2969 26),(R u26 Z2969 26)⟩⟩,⟨⟨(R u79 Z543 79),Z4038,Z7637,(R u79 Z543 79)⟩,⟨Z1381,(R Z4911 u36 36),Z1381,Z1381⟩,⟨Z2295,Z5854,Z2295,Z2295⟩,⟨(R u127 Z3162 127),Z6599,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z697,(R Z4306 u86 86),Z697,Z697⟩,⟨(R u26 Z1511 26),(R Z5085 u86 86),(R u26 Z1511 26),(R u26 Z1511 26)⟩,⟨(R u49 Z2514 49),Z6054,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3296 127),Z6882,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3359,Z6917,(R u65 Z24 65)⟩,⟨(R u15 Z728 15),Z4428,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5144,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2537 113),Z6092,(R u113 Z2537 113),(R u113 Z2537 113)⟩⟩,⟨⟨Z194,Z3616,Z7119,Z194⟩,⟨(R u84 Z951 84),Z4680,(R u84 Z951 84),(R u84 Z951 84)⟩,⟨(R u108 Z1858 108),(R Z5415 u86 86),(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨(R u118 (R u102 Z2793 102) 118),Z6236,(R u118 (R u102 Z2793 102) 118),(R u118 (R u102 Z2793 102) 118)⟩⟩,⟨⟨(R u88 Z382 88),Z3848,Z7332,(R u88 Z382 88)⟩,⟨Z1274,Z4833,Z1274,Z1274⟩,⟨(R u106 Z2169 106),Z5739,(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨(R u127 Z3049 127),Z6472,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z593,Z4112,Z7727,Z593⟩,⟨Z1426,Z4987,Z1426,Z1426⟩,⟨Z2352,Z5918,Z2352,Z2352⟩,⟨Z3216,Z6707,Z3216,Z3216⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3437,Z6974,(R u1 Z41 1)⟩,⟨(R u79 Z752 79),Z4498,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u88 Z1646 88),Z5182,(R u88 Z1646 88),(R u88 Z1646 88)⟩,⟨(R u49 Z2595 49),Z6126,(R u49 Z2595 49),(R u49 Z2595 49)⟩⟩,⟨⟨(R u65 Z239 65),Z3651,(R Z7177 u82 82),(R u65 Z239 65)⟩,⟨Z1027,Z4716,Z1027,Z1027⟩,⟨Z1923,Z5604,Z1923,Z1923⟩,⟨(R u127 Z2852 127),Z6292,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u65 Z441 65),Z3880,Z7434,(R u65 Z441 65)⟩,⟨(R u26 Z1298 26),(R Z4860 u36 36),(R u26 Z1298 26),(R u26 Z1298 26)⟩,⟨(R Z2211 u44 44),(R Z5766 u36 36),(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R Z3096 u44 44),Z6512,(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R u15 Z621 15),(R Z4151 u36 36),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1470,(R Z5018 u36 36),Z1470,Z1470⟩,⟨(R u102 Z2383 102),Z5986,(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨(R u127 Z3251 127),Z6747,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3493,(R Z7042 u82 82),(R u1 Z92 1)⟩,⟨(R u79 Z785 79),Z4548,(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R (R Z1735 u36 36) u38 38),(R Z5352 u86 86),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨Z2647,Z6167,Z2647,Z2647⟩⟩,⟨⟨(R u102 Z286 102),Z3716,(R Z7224 u82 82),(R u102 Z286 102)⟩,⟨(R (R Z1099 u24 24) u54 54),Z4747,(R (R Z1099 u24 24) u54 54),(R (R Z1099 u24 24) u54 54)⟩,⟨Z2022,(R Z5653 u36 36),Z2022,Z2022⟩,⟨(R u113 Z2940 113),Z6334,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u106 Z498 106),(R Z3986 u86 86),Z7578,(R u106 Z498 106)⟩,⟨Z1343,Z4895,Z1343,Z1343⟩,⟨(R u108 Z2275 108),(R Z5788 u36 36),(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨Z3124,Z6559,Z3124,Z3124⟩⟩,⟨⟨Z671,(R Z4266 u86 86),Z671,Z671⟩,⟨Z1499,Z5051,Z1499,Z1499⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6030,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3268 63),Z6807,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3564,Z7079,(R Z162 u20 20)⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z4579 u36 36),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1799,(R (R Z5378 u36 36) u86 86),Z1799,Z1799⟩,⟨(R u49 Z2717 49),(R Z6196 u82 82),(R u49 Z2717 49),(R u49 Z2717 49)⟩⟩,⟨⟨(R u79 Z334 79),Z3764,(R Z7248 u82 82),(R u79 Z334 79)⟩,⟨(R u88 (R u84 Z1213 84) 88),Z4767,(R u88 (R u84 Z1213 84) 88),(R u88 (R u84 Z1213 84) 88)⟩,⟨(R Z2104 u42 42),Z5702,(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R u26 Z2983 26),Z6416,(R u26 Z2983 26),(R u26 Z2983 26)⟩⟩,⟨⟨(R u79 Z555 79),Z4046,Z7646,(R u79 Z555 79)⟩,⟨Z1389,Z4919,Z1389,Z1389⟩,⟨Z2303,Z5859,Z2303,Z2303⟩,⟨(R u127 Z3166 127),Z6616,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z708,Z4318,Z708,Z708⟩,⟨Z1515,Z5098,Z1515,Z1515⟩,⟨(R u49 Z2518 49),Z6062,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3316,Z6889,Z3316,Z3316⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3321,Z6897,(R u1 Z5 1)⟩,⟨Z715,(R Z4332 u36 36),Z715,Z715⟩,⟨Z1520,Z5125,Z1520,Z1520⟩,⟨(R u113 Z2526 113),Z6068,(R u113 Z2526 113),(R u113 Z2526 113)⟩⟩,⟨⟨(R u84 Z173 84),Z3578,Z7104,(R u84 Z173 84)⟩,⟨Z917,(R Z4586 u36 36),Z917,Z917⟩,⟨Z1810,(R Z5393 u86 86),Z1810,Z1810⟩,⟨(R u118 (R u113 Z2733 113) 118),(R Z6203 u82 82),(R u118 (R u113 Z2733 113) 118),(R u118 (R u113 Z2733 113) 118)⟩⟩,⟨⟨(R u79 Z344 79),Z3793,(R Z7264 u82 82),(R u79 Z344 79)⟩,⟨(R u88 (R u84 Z1225 84) 88),(R Z4791 u86 86),(R u88 (R u84 Z1225 84) 88),(R u88 (R u84 Z1225 84) 88)⟩,⟨(R u106 Z2112 106),(R Z5712 u36 36),(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨Z3002,Z6447,Z3002,Z3002⟩⟩,⟨⟨Z567,Z4070,Z7666,Z567⟩,⟨(R u26 Z1395 26),(R Z4946 u86 86),(R u26 Z1395 26),(R u26 Z1395 26)⟩,⟨Z2326,Z5865,Z2326,Z2326⟩,⟨(R Z3198 u54 54),Z6628,(R Z3198 u54 54),(R Z3198 u54 54)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3378,Z6935,(R u65 Z29 65)⟩,⟨(R u15 Z741 15),Z4458,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5151 u36 36),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2544 49),(R Z6104 u82 82),(R u49 Z2544 49),(R u49 Z2544 49)⟩⟩,⟨⟨(R u1 Z211 1),Z3632,Z7127,(R u1 Z211 1)⟩,⟨(R u88 (R u84 Z1002 84) 88),Z4694,(R u88 (R u84 Z1002 84) 88),(R u88 (R u84 Z1002 84) 88)⟩,⟨Z1886,(R Z5470 u36 36),Z1886,Z1886⟩,⟨(R u63 Z2815 63),Z6252,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u88 Z396 88),Z3861,Z7352,(R u88 Z396 88)⟩,⟨(R Z1286 u90 90),Z4844,(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨(R u108 (R u106 Z2174 106) 108),Z5746,(R u108 (R u106 Z2174 106) 108),(R u108 (R u106 Z2174 106) 108)⟩,⟨(R u127 Z3061 127),Z6490,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z602,Z4119,Z602,Z602⟩,⟨(R u84 Z1437 84),Z5004,(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨(R Z2372 u38 38),Z5958,(R Z2372 u38 38),(R Z2372 u38 38)⟩,⟨(R u118 Z3223 118),Z6719,(R u118 Z3223 118),(R u118 Z3223 118)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3454,Z6983,(R u65 Z62 65)⟩,⟨Z758,(R Z4516 u36 36),Z758,Z758⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5188,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2610 49),Z6136,(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨Z261,Z3689,(R Z7190 u82 82),Z261⟩,⟨Z1063,Z4728,Z1063,Z1063⟩,⟨(R u118 (R u102 Z1960 102) 118),(R Z5612 u36 36),(R u118 (R u102 Z1960 102) 118),(R u118 (R u102 Z1960 102) 118)⟩,⟨(R (R Z2881 u24 24) u54 54),Z6304,(R (R Z2881 u24 24) u54 54),(R (R Z2881 u24 24) u54 54)⟩⟩,⟨⟨(R u65 Z452 65),Z3886,Z7443,(R u65 Z452 65)⟩,⟨(R u26 Z1303 26),(R Z4866 u36 36),(R u26 Z1303 26),(R u26 Z1303 26)⟩,⟨(R u108 Z2223 108),(R Z5777 u36 36),(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R u108 Z3105 108),Z6531,(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨Z643,Z4172,Z643,Z643⟩,⟨Z1481,Z5033,Z1481,Z1481⟩,⟨(R u102 Z2388 102),Z6000,(R u102 Z2388 102),(R u102 Z2388 102)⟩,⟨(R u127 Z3256 127),(R Z6753 u82 82),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3505,(R Z7049 u82 82),(R u65 Z116 65)⟩,⟨(R u79 Z790 79),(R Z4568 u36 36),(R u79 Z790 79),(R u79 Z790 79)⟩,⟨(R u106 (R u102 Z1755 102) 106),(R Z5362 u86 86),(R u106 (R u102 Z1755 102) 106),(R u106 (R u102 Z1755 102) 106)⟩,⟨(R (R Z2672 u20 20) u36 36),(R Z6175 u82 82),(R (R Z2672 u20 20) u36 36),(R (R Z2672 u20 20) u36 36)⟩⟩,⟨⟨(R u15 Z302 15),Z3735,(R Z7230 u82 82),(R u15 Z302 15)⟩,⟨Z1142,Z4753,Z1142,Z1142⟩,⟨Z2029,Z5660,Z2029,Z2029⟩,⟨(R u113 Z2953 113),Z6340,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u15 Z513 15),Z4008,Z7604,(R u15 Z513 15)⟩,⟨Z1364,Z4900,Z1364,Z1364⟩,⟨(R u108 (R u106 Z2282 106) 108),Z5828,(R u108 (R u106 Z2282 106) 108),(R u108 (R u106 Z2282 106) 108)⟩,⟨(R u63 Z3137 63),Z6572,(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨Z690,(R (R Z4276 u36 36) u86 86),Z690,Z690⟩,⟨Z1504,(R Z5076 u86 86),Z1504,Z1504⟩,⟨Z2454,Z6039,Z2454,Z2454⟩,⟨(R u63 Z3273 63),Z6819,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3326,(R Z6904 u82 82),(R u1 Z12 1)⟩,⟨Z719,Z4354,Z719,Z719⟩,⟨Z1542,Z5134,Z1542,Z1542⟩,⟨(R u113 Z2530 113),Z6079,(R u113 Z2530 113),(R u113 Z2530 113)⟩⟩,⟨⟨(R u84 Z181 84),Z3593,Z7109,(R u84 Z181 84)⟩,⟨(R Z939 u20 20),Z4630,(R Z939 u20 20),(R Z939 u20 20)⟩,⟨Z1815,(R Z5405 u86 86),Z1815,Z1815⟩,⟨(R u113 Z2744 113),(R Z6220 u82 82),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨Z354,Z3823,(R Z7291 u82 82),Z354⟩,⟨(R u88 (R Z1232 u86 86) 88),(R Z4797 u86 86),(R u88 (R Z1232 u86 86) 88),(R u88 (R Z1232 u86 86) 88)⟩,⟨(R u106 Z2119 106),(R Z5716 u36 36),(R u106 Z2119 106),(R u106 Z2119 106)⟩,⟨(R Z3013 u90 90),Z6454,(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨Z582,Z4080,Z7693,Z582⟩,⟨Z1401,(R Z4950 u86 86),Z1401,Z1401⟩,⟨Z2342,Z5869,Z2342,Z2342⟩,⟨(R Z3202 u54 54),Z6664,(R Z3202 u54 54),(R Z3202 u54 54)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3412,Z6959,(R u65 Z34 65)⟩,⟨(R u79 Z745 79),Z4470,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R Z1627 u24 24),(R Z5155 u36 36),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u49 Z2551 49),Z6112,(R u49 Z2551 49),(R u49 Z2551 49)⟩⟩,⟨⟨(R u65 Z225 65),Z3639,Z7144,(R u65 Z225 65)⟩,⟨(R u88 (R u84 Z1013 84) 88),Z4702,(R u88 (R u84 Z1013 84) 88),(R u88 (R u84 Z1013 84) 88)⟩,⟨(R Z1896 u38 38),Z5495,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u127 Z2837 127),Z6264,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u1 Z415 1),Z3868,Z7422,(R u1 Z415 1)⟩,⟨(R u26 Z1291 26),(R Z4849 u36 36),(R u26 Z1291 26),(R u26 Z1291 26)⟩,⟨(R u108 (R u106 Z2178 106) 108),Z5750,(R u108 (R u106 Z2178 106) 108),(R u108 (R u106 Z2178 106) 108)⟩,⟨Z3071,Z6495,Z3071,Z3071⟩⟩,⟨⟨(R u108 Z606 108),Z4130,(R u108 Z606 108),(R u108 Z606 108)⟩,⟨(R Z1443 u90 90),Z5009,(R Z1443 u90 90),(R Z1443 u90 90)⟩,⟨(R u102 Z2376 102),Z5968,(R u102 Z2376 102),(R u102 Z2376 102)⟩,⟨(R u63 Z3237 63),Z6730,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3460,Z6991,(R u65 Z68 65)⟩,⟨(R u15 Z762 15),Z4534,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5192,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2624 113),Z6148,(R u113 Z2624 113),(R u113 Z2624 113)⟩⟩,⟨⟨(R Z271 u38 38),Z3696,(R Z7198 u82 82),(R Z271 u38 38)⟩,⟨(R Z1074 u86 86),(R Z4735 u86 86),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R (R u102 Z1972 102) u104 104),(R Z5616 u36 36),(R (R u102 Z1972 102) u104 104),(R (R u102 Z1972 102) u104 104)⟩,⟨(R u118 (R u88 Z2900 88) 118),Z6311,(R u118 (R u88 Z2900 88) 118),(R u118 (R u88 Z2900 88) 118)⟩⟩,⟨⟨(R u26 Z471 26),Z3943,Z7467,(R u26 Z471 26)⟩,⟨(R u26 Z1307 26),Z4879,(R u26 Z1307 26),(R u26 Z1307 26)⟩,⟨Z2241,(R Z5781 u36 36),Z2241,Z2241⟩,⟨Z3110,Z6538,Z3110,Z3110⟩⟩,⟨⟨(R u79 Z648 79),Z4180,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1491,Z5043,Z1491,Z1491⟩,⟨(R u106 (R u102 Z2392 102) 106),Z6016,(R u106 (R u102 Z2392 102) 106),(R u106 (R u102 Z2392 102) 106)⟩,⟨(R u127 Z3260 127),Z6766,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3528,Z7056,(R u65 Z128 65)⟩,⟨(R u79 Z794 79),(R Z4572 u36 36),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R Z1786 u36 36),(R Z5369 u86 86),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u84 Z2688 84),(R Z6185 u82 82),(R u84 Z2688 84),(R u84 Z2688 84)⟩⟩,⟨⟨(R u15 Z314 15),Z3746,(R Z7237 u82 82),(R u15 Z314 15)⟩,⟨(R u88 Z1158 88),(R Z4758 u36 36),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R u40 Z2050 40),(R Z5667 u36 36),(R u40 Z2050 40),(R u40 Z2050 40)⟩,⟨Z2961,Z6402,Z2961,Z2961⟩⟩,⟨⟨(R u15 Z524 15),Z4028,Z7633,(R u15 Z524 15)⟩,⟨Z1371,(R Z4905 u86 86),Z1371,Z1371⟩,⟨(R u108 Z2286 108),Z5835,(R u108 Z2286 108),(R u108 Z2286 108)⟩,⟨(R u127 Z3152 127),Z6590,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z694,(R Z4300 u86 86),Z694,Z694⟩,⟨Z1508,(R Z5082 u86 86),Z1508,Z1508⟩,⟨(R u49 Z2509 49),Z6044,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3293 127),Z6836,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3352,(R Z6913 u82 82),(R u65 Z21 65)⟩,⟨Z723,Z4366,Z723,Z723⟩,⟨(R Z1550 u86 86),(R Z5138 u36 36),(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨(R u113 Z2534 113),Z6088,(R u113 Z2534 113),(R u113 Z2534 113)⟩⟩,⟨⟨(R u84 Z186 84),Z3613,Z7115,(R u84 Z186 84)⟩,⟨(R u84 Z948 84),Z4644,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1848,(R Z5412 u86 86),Z1848,Z1848⟩,⟨(R u118 (R u102 Z2787 102) 118),(R Z6230 u82 82),(R u118 (R u102 Z2787 102) 118),(R u118 (R u102 Z2787 102) 118)⟩⟩,⟨⟨(R u40 Z366 40),Z3831,Z7320,(R u40 Z366 40)⟩,⟨(R u26 Z1241 26),Z4811,(R u26 Z1241 26),(R u26 Z1241 26)⟩,⟨(R u108 (R u106 Z2164 106) 108),Z5730,(R u108 (R u106 Z2164 106) 108),(R u108 (R u106 Z2164 106) 108)⟩,⟨(R u63 Z3025 63),Z6460,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R Z589 u44 44),Z4100,Z7708,(R Z589 u44 44)⟩,⟨(R u26 Z1410 26),(R Z4981 u36 36),(R u26 Z1410 26),(R u26 Z1410 26)⟩,⟨Z2347,Z5882,Z2347,Z2347⟩,⟨(R u118 Z3211 118),Z6699,(R u118 Z3211 118),(R u118 Z3211 118)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3432,Z6971,(R u1 Z38 1)⟩,⟨(R u79 Z749 79),Z4482,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R Z1631 u24 24),Z5169,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u118 (R u113 Z2572 113) 118),Z6122,(R u118 (R u113 Z2572 113) 118),(R u118 (R u113 Z2572 113) 118)⟩⟩,⟨⟨(R u65 Z233 65),Z3645,Z7171,(R u65 Z233 65)⟩,⟨Z1023,Z4710,Z1023,Z1023⟩,⟨(R u102 Z1901 102),(R Z5598 u36 36),(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R u127 Z2847 127),Z6284,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u65 Z434 65),Z3876,Z7430,(R u65 Z434 65)⟩,⟨(R u26 Z1295 26),Z4856,(R u26 Z1295 26),(R u26 Z1295 26)⟩,⟨(R u106 Z2187 106),(R Z5763 u36 36),(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨Z3093,Z6500,Z3093,Z3093⟩⟩,⟨⟨(R u108 Z611 108),Z4148,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨Z1467,(R Z5015 u36 36),Z1467,Z1467⟩,⟨(R u106 Z2380 106),Z5980,(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨(R u127 Z3248 127),Z6737,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3467,(R Z7038 u82 82),(R u1 Z89 1)⟩,⟨(R u15 Z766 15),Z4542,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1712,(R (R Z5342 u36 36) u86 86),Z1712,Z1712⟩,⟨(R u113 Z2635 113),Z6159,(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨(R u102 Z277 102),Z3703,(R Z7216 u82 82),(R u102 Z277 102)⟩,⟨Z1084,Z4743,Z1084,Z1084⟩,⟨Z2015,Z5645,Z2015,Z2015⟩,⟨(R u49 Z2926 49),Z6316,(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R u106 Z489 106),Z3976,Z7574,(R u106 Z489 106)⟩,⟨(R u26 Z1312 26),Z4891,(R u26 Z1312 26),(R u26 Z1312 26)⟩,⟨(R u108 (R u106 Z2272 106) 108),(R Z5785 u36 36),(R u108 (R u106 Z2272 106) 108),(R u108 (R u106 Z2272 106) 108)⟩,⟨(R u108 Z3116 108),Z6555,(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨(R u79 Z659 79),(R Z4254 u86 86),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1495,Z5048,Z1495,Z1495⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6026,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3265 63),Z6782,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨Z141,Z3538,Z7071,Z141⟩,⟨(R u49 (R u1 Z827 1) 49),(R Z4576 u36 36),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1796,(R (R Z5374 u36 36) u86 86),Z1796,Z1796⟩,⟨Z2694,(R Z6192 u82 82),Z2694,Z2694⟩⟩,⟨⟨(R u15 Z320 15),Z3760,(R Z7244 u82 82),(R u15 Z320 15)⟩,⟨Z1168,Z4764,Z1168,Z1168⟩,⟨(R u40 (R (R Z2056 u36 36) u38 38) 40),(R Z5671 u36 36),(R u40 (R (R Z2056 u36 36) u38 38) 40),(R u40 (R (R Z2056 u36 36) u38 38) 40)⟩,⟨Z2976,Z6408,Z2976,Z2976⟩⟩,⟨⟨(R u79 Z544 79),Z4040,Z7639,(R u79 Z544 79)⟩,⟨Z1382,Z4916,Z1382,Z1382⟩,⟨Z2300,Z5856,Z2300,Z2300⟩,⟨(R u127 Z3163 127),Z6600,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z702,(R Z4308 u86 86),Z702,Z702⟩,⟨(R u26 Z1512 26),(R Z5086 u86 86),(R u26 Z1512 26),(R u26 Z1512 26)⟩,⟨(R u49 Z2515 49),Z6056,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3297 127),(R Z6884 u82 82),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3372,Z6920,(R u65 Z25 65)⟩,⟨(R u15 Z731 15),(R Z4430 u36 36),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5145,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2538 113),Z6098,(R u113 Z2538 113),(R u113 Z2538 113)⟩⟩,⟨⟨(R u1 Z199 1),Z3617,Z7120,(R u1 Z199 1)⟩,⟨(R u84 Z952 84),Z4684,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u108 Z1859 108),(R Z5416 u86 86),(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R u118 (R u102 Z2796 102) 118),Z6242,(R u118 (R u102 Z2796 102) 118),(R u118 (R u102 Z2796 102) 118)⟩⟩,⟨⟨(R u88 Z385 88),Z3854,Z7333,(R u88 Z385 88)⟩,⟨Z1277,Z4834,Z1277,Z1277⟩,⟨(R u106 Z2170 106),Z5740,(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨(R u127 Z3050 127),Z6480,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z594,Z4114,Z7729,Z594⟩,⟨Z1427,Z4988,Z1427,Z1427⟩,⟨Z2358,Z5939,Z2358,Z2358⟩,⟨(R u118 Z3217 118),Z6708,(R u118 Z3217 118),(R u118 Z3217 118)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3439,Z6978,(R u1 Z42 1)⟩,⟨(R u79 Z753 79),Z4502,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u88 Z1647 88),Z5183,(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨(R u49 Z2596 49),Z6128,(R u49 Z2596 49),(R u49 Z2596 49)⟩⟩,⟨⟨Z244,Z3661,(R Z7178 u82 82),Z244⟩,⟨Z1038,Z4718,Z1038,Z1038⟩,⟨(R u102 Z1955 102),Z5605,(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨Z2855,Z6298,Z2855,Z2855⟩⟩,⟨⟨(R u65 Z446 65),Z3881,Z7436,(R u65 Z446 65)⟩,⟨(R u26 Z1299 26),(R Z4862 u36 36),(R u26 Z1299 26),(R u26 Z1299 26)⟩,⟨(R Z2212 u44 44),(R Z5767 u36 36),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R Z3097 u44 44),Z6520,(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨(R u15 Z622 15),(R Z4152 u36 36),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1471,(R Z5019 u36 36),Z1471,Z1471⟩,⟨Z2384,Z5988,Z2384,Z2384⟩,⟨(R u127 Z3252 127),(R Z6748 u82 82),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3495,(R Z7043 u82 82),(R u1 Z100 1)⟩,⟨(R u79 Z786 79),Z4550,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R (R Z1736 u36 36) u42 42),(R (R Z5353 u36 36) u86 86),(R (R Z1736 u36 36) u42 42),(R (R Z1736 u36 36) u42 42)⟩,⟨Z2652,Z6168,Z2652,Z2652⟩⟩,⟨⟨(R u102 Z288 102),Z3719,(R Z7226 u82 82),(R u102 Z288 102)⟩,⟨(R (R Z1100 u24 24) u54 54),Z4748,(R (R Z1100 u24 24) u54 54),(R (R Z1100 u24 24) u54 54)⟩,⟨(R Z2024 u104 104),Z5655,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u113 Z2943 113),Z6335,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u106 Z500 106),Z3990,Z7584,(R u106 Z500 106)⟩,⟨Z1349,Z4896,Z1349,Z1349⟩,⟨(R u108 Z2278 108),Z5823,(R u108 Z2278 108),(R u108 Z2278 108)⟩,⟨(R u63 Z3125 63),Z6560,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨Z680,(R Z4267 u86 86),Z680,Z680⟩,⟨Z1500,Z5052,Z1500,Z1500⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6031,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u63 Z3269 63),Z6808,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3566,Z7081,(R Z163 u36 36)⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z4580 u36 36),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1800,(R (R Z5379 u36 36) u86 86),Z1800,Z1800⟩,⟨(R u49 Z2719 49),(R Z6198 u82 82),(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u79 Z335 79),Z3765,(R Z7249 u82 82),(R u79 Z335 79)⟩,⟨(R u88 (R u84 Z1214 84) 88),(R Z4786 u86 86),(R u88 (R u84 Z1214 84) 88),(R u88 (R u84 Z1214 84) 88)⟩,⟨(R Z2105 u42 42),Z5703,(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R Z2986 u42 42),Z6436,(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨(R u79 Z556 79),Z4052,Z7648,(R u79 Z556 79)⟩,⟨Z1390,Z4920,Z1390,Z1390⟩,⟨Z2304,Z5860,Z2304,Z2304⟩,⟨Z3175,Z6618,Z3175,Z3175⟩⟩,⟨⟨Z709,Z4322,Z709,Z709⟩,⟨Z1516,Z5116,Z1516,Z1516⟩,⟨(R u49 Z2520 49),Z6063,(R u49 Z2520 49),(R u49 Z2520 49)⟩,⟨Z3317,Z6890,Z3317,Z3317⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3323,Z6898,(R u1 Z6 1)⟩,⟨Z716,Z4338,Z716,Z716⟩,⟨Z1529,Z5127,Z1529,Z1529⟩,⟨(R u113 Z2527 113),Z6070,(R u113 Z2527 113),(R u113 Z2527 113)⟩⟩,⟨⟨(R u84 Z175 84),Z3579,Z7106,(R u84 Z175 84)⟩,⟨Z934,(R Z4587 u36 36),Z934,Z934⟩,⟨Z1812,(R Z5394 u86 86),Z1812,Z1812⟩,⟨(R u113 Z2738 113),(R Z6204 u82 82),(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u79 Z346 79),Z3794,(R Z7271 u82 82),(R u79 Z346 79)⟩,⟨(R u88 (R u84 Z1226 84) 88),(R Z4794 u86 86),(R u88 (R u84 Z1226 84) 88),(R u88 (R u84 Z1226 84) 88)⟩,⟨(R u106 Z2113 106),(R Z5713 u36 36),(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨(R u106 Z3003 106),Z6448,(R u106 Z3003 106),(R u106 Z3003 106)⟩⟩,⟨⟨Z573,Z4072,Z7677,Z573⟩,⟨(R u26 Z1397 26),(R Z4947 u86 86),(R u26 Z1397 26),(R u26 Z1397 26)⟩,⟨Z2329,Z5866,Z2329,Z2329⟩,⟨(R Z3199 u54 54),Z6659,(R Z3199 u54 54),(R Z3199 u54 54)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3380,Z6938,(R u65 Z30 65)⟩,⟨(R u79 Z742 79),Z4462,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5152 u36 36),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2545 49),Z6106,(R u49 Z2545 49),(R u49 Z2545 49)⟩⟩,⟨⟨(R u1 Z212 1),Z3633,Z7129,(R u1 Z212 1)⟩,⟨(R u88 (R u84 Z1003 84) 88),Z4696,(R u88 (R u84 Z1003 84) 88),(R u88 (R u84 Z1003 84) 88)⟩,⟨(R Z1892 u38 38),(R Z5471 u36 36),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u63 Z2820 63),Z6256,(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨(R Z401 u104 104),Z3863,Z7411,(R Z401 u104 104)⟩,⟨Z1287,Z4845,Z1287,Z1287⟩,⟨(R u108 (R u106 Z2175 106) 108),Z5747,(R u108 (R u106 Z2175 106) 108),(R u108 (R u106 Z2175 106) 108)⟩,⟨(R u127 Z3062 127),Z6491,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z603,Z4120,Z603,Z603⟩,⟨(R u84 Z1438 84),Z5006,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R (R Z2373 u38 38) u42 42),Z5960,(R (R Z2373 u38 38) u42 42),(R (R Z2373 u38 38) u42 42)⟩,⟨Z3226,Z6720,Z3226,Z3226⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3455,Z6984,(R u65 Z63 65)⟩,⟨(R u15 Z759 15),Z4522,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5189,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2621 113),Z6139,(R u113 Z2621 113),(R u113 Z2621 113)⟩⟩,⟨⟨Z264,Z3690,(R Z7191 u82 82),Z264⟩,⟨(R Z1070 u86 86),Z4730,(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R u118 (R u102 Z1967 102) 118),(R Z5613 u36 36),(R u118 (R u102 Z1967 102) 118),(R u118 (R u102 Z1967 102) 118)⟩,⟨(R u118 Z2886 118),Z6306,(R u118 Z2886 118),(R u118 Z2886 118)⟩⟩,⟨⟨Z455,Z3903,Z7445,Z455⟩,⟨(R u26 Z1304 26),(R Z4867 u36 36),(R u26 Z1304 26),(R u26 Z1304 26)⟩,⟨(R u108 Z2224 108),(R Z5778 u36 36),(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R u108 Z3107 108),Z6532,(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨(R u79 Z645 79),Z4174,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1482,Z5034,Z1482,Z1482⟩,⟨(R u102 Z2389 102),Z6008,(R u102 Z2389 102),(R u102 Z2389 102)⟩,⟨(R u127 Z3257 127),(R Z6754 u82 82),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3506,(R Z7050 u82 82),(R u65 Z118 65)⟩,⟨(R u79 Z791 79),(R Z4569 u36 36),(R u79 Z791 79),(R u79 Z791 79)⟩,⟨(R u106 (R u102 Z1756 102) 106),(R (R Z5363 u36 36) u86 86),(R u106 (R u102 Z1756 102) 106),(R u106 (R u102 Z1756 102) 106)⟩,⟨(R (R Z2673 u20 20) u36 36),(R Z6176 u82 82),(R (R Z2673 u20 20) u36 36),(R (R Z2673 u20 20) u36 36)⟩⟩,⟨⟨(R u15 Z305 15),Z3739,(R Z7232 u82 82),(R u15 Z305 15)⟩,⟨(R Z1153 u24 24),Z4755,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R u40 Z2038 40),Z5661,(R u40 Z2038 40),(R u40 Z2038 40)⟩,⟨(R u113 Z2955 113),Z6346,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u15 Z517 15),(R Z4010 u36 36),Z7611,(R u15 Z517 15)⟩,⟨Z1366,Z4901,Z1366,Z1366⟩,⟨(R u108 (R u106 Z2283 106) 108),Z5830,(R u108 (R u106 Z2283 106) 108),(R u108 (R u106 Z2283 106) 108)⟩,⟨(R u63 Z3139 63),Z6580,(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨Z691,(R Z4290 u86 86),Z691,Z691⟩,⟨(R u26 Z1505 26),(R Z5077 u86 86),(R u26 Z1505 26),(R u26 Z1505 26)⟩,⟨(R u40 Z2468 40),Z6040,(R u40 Z2468 40),(R u40 Z2468 40)⟩,⟨(R u63 Z3274 63),Z6828,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3327,(R Z6905 u82 82),(R u1 Z18 1)⟩,⟨Z720,Z4358,Z720,Z720⟩,⟨(R (R Z1547 u86 86) u90 90),Z5135,(R (R Z1547 u86 86) u90 90),(R (R Z1547 u86 86) u90 90)⟩,⟨(R u113 Z2531 113),Z6080,(R u113 Z2531 113),(R u113 Z2531 113)⟩⟩,⟨⟨(R u84 Z183 84),Z3594,Z7110,(R u84 Z183 84)⟩,⟨(R Z940 u20 20),Z4634,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1817,(R Z5408 u86 86),Z1817,Z1817⟩,⟨(R u113 Z2745 113),(R Z6222 u82 82),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u40 Z357 40),Z3826,Z7295,(R u40 Z357 40)⟩,⟨Z1235,(R Z4798 u86 86),Z1235,Z1235⟩,⟨Z2125,Z5727,Z2125,Z2125⟩,⟨Z3018,Z6455,Z3018,Z3018⟩⟩,⟨⟨Z586,(R Z4082 u36 36),Z7694,Z586⟩,⟨Z1404,(R Z4951 u86 86),Z1404,Z1404⟩,⟨Z2343,Z5870,Z2343,Z2343⟩,⟨(R Z3203 u54 54),Z6671,(R Z3203 u54 54),(R Z3203 u54 54)⟩⟩⟩,⟨⟨⟨Z35,Z3413,Z6960,Z35⟩,⟨(R u79 Z746 79),Z4472,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R Z1628 u24 24),(R Z5156 u36 36),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u118 (R u113 Z2568 113) 118),Z6118,(R u118 (R u113 Z2568 113) 118),(R u118 (R u113 Z2568 113) 118)⟩⟩,⟨⟨(R u65 Z226 65),Z3641,Z7151,(R u65 Z226 65)⟩,⟨(R u88 (R u84 Z1014 84) 88),Z4704,(R u88 (R u84 Z1014 84) 88),(R u88 (R u84 Z1014 84) 88)⟩,⟨Z1897,Z5503,Z1897,Z1897⟩,⟨(R u127 Z2840 127),Z6271,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u1 Z421 1),Z3873,Z7423,(R u1 Z421 1)⟩,⟨(R u26 Z1292 26),Z4851,(R u26 Z1292 26),(R u26 Z1292 26)⟩,⟨(R u106 Z2180 106),Z5751,(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨Z3073,Z6496,Z3073,Z3073⟩⟩,⟨⟨(R u108 Z607 108),Z4138,(R u108 Z607 108),(R u108 Z607 108)⟩,⟨Z1452,Z5010,Z1452,Z1452⟩,⟨Z2377,Z5970,Z2377,Z2377⟩,⟨(R u63 Z3238 63),(R Z6731 u82 82),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3462,Z6997,(R u65 Z70 65)⟩,⟨(R u15 Z763 15),Z4536,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5315 u86 86),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2632 113),Z6153,(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨(R Z272 u38 38),Z3697,(R Z7199 u82 82),(R Z272 u38 38)⟩,⟨Z1075,Z4738,Z1075,Z1075⟩,⟨Z1977,Z5628,Z1977,Z1977⟩,⟨Z2912,Z6312,Z2912,Z2912⟩⟩,⟨⟨(R u26 Z473 26),Z3955,Z7567,(R u26 Z473 26)⟩,⟨(R u26 Z1308 26),Z4881,(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨(R u108 (R u106 Z2269 106) 108),(R Z5782 u36 36),(R u108 (R u106 Z2269 106) 108),(R u108 (R u106 Z2269 106) 108)⟩,⟨(R u108 Z3111 108),Z6539,(R u108 Z3111 108),(R u108 Z3111 108)⟩⟩,⟨⟨(R u79 Z656 79),Z4184,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1492,Z5044,Z1492,Z1492⟩,⟨(R u106 Z2393 106),Z6018,(R u106 Z2393 106),(R u106 Z2393 106)⟩,⟨(R u127 Z3261 127),Z6768,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3531,Z7057,(R u65 Z129 65)⟩,⟨Z810,(R Z4573 u36 36),Z810,Z810⟩,⟨(R Z1787 u36 36),(R Z5370 u86 86),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u84 Z2691 84),(R Z6186 u82 82),(R u84 Z2691 84),(R u84 Z2691 84)⟩⟩,⟨⟨(R u15 Z315 15),Z3756,(R Z7238 u82 82),(R u15 Z315 15)⟩,⟨(R u88 Z1159 88),Z4760,(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R u40 (R (R Z2051 u36 36) u38 38) 40),(R Z5668 u36 36),(R u40 (R (R Z2051 u36 36) u38 38) 40),(R u40 (R (R Z2051 u36 36) u38 38) 40)⟩,⟨Z2965,Z6404,Z2965,Z2965⟩⟩,⟨⟨(R u15 Z531 15),Z4030,Z7634,(R u15 Z531 15)⟩,⟨Z1375,Z4908,Z1375,Z1375⟩,⟨(R u108 Z2287 108),Z5836,(R u108 Z2287 108),(R u108 Z2287 108)⟩,⟨(R u127 Z3153 127),Z6592,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z695,(R Z4302 u86 86),Z695,Z695⟩,⟨Z1509,(R Z5083 u86 86),Z1509,Z1509⟩,⟨(R u49 Z2510 49),Z6050,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3294 127),Z6838,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3353,(R Z6914 u82 82),(R u65 Z22 65)⟩,⟨(R u15 Z726 15),Z4422,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R (R Z1551 u86 86) u90 90),Z5140,(R (R Z1551 u86 86) u90 90),(R (R Z1551 u86 86) u90 90)⟩,⟨(R u113 Z2535 113),Z6090,(R u113 Z2535 113),(R u113 Z2535 113)⟩⟩,⟨⟨(R u84 Z187 84),Z3614,Z7117,(R u84 Z187 84)⟩,⟨(R u84 Z949 84),Z4646,(R u84 Z949 84),(R u84 Z949 84)⟩,⟨(R u108 Z1852 108),(R Z5413 u86 86),(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨(R u118 Z2790 118),(R Z6231 u82 82),(R u118 Z2790 118),(R u118 Z2790 118)⟩⟩,⟨⟨(R u40 Z368 40),Z3832,Z7321,(R u40 Z368 40)⟩,⟨Z1247,Z4827,Z1247,Z1247⟩,⟨(R u108 (R u106 Z2165 106) 108),Z5731,(R u108 (R u106 Z2165 106) 108),(R u108 (R u106 Z2165 106) 108)⟩,⟨(R u63 Z3037 63),Z6464,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R Z590 u44 44),Z4104,Z7709,(R Z590 u44 44)⟩,⟨Z1413,Z4983,Z1413,Z1413⟩,⟨Z2348,(R Z5886 u82 82),Z2348,Z2348⟩,⟨(R u118 Z3212 118),Z6700,(R u118 Z3212 118),(R u118 Z3212 118)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3433,Z6972,(R u1 Z39 1)⟩,⟨(R u79 Z750 79),Z4490,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u88 Z1643 88),Z5179,(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨(R u118 (R u113 Z2573 113) 118),Z6124,(R u118 (R u113 Z2573 113) 118),(R u118 (R u113 Z2573 113) 118)⟩⟩,⟨⟨(R u65 Z237 65),Z3647,(R Z7173 u82 82),(R u65 Z237 65)⟩,⟨Z1025,Z4712,Z1025,Z1025⟩,⟨(R u102 Z1905 102),Z5600,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u127 Z2849 127),Z6290,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u65 Z437 65),Z3878,Z7431,(R u65 Z437 65)⟩,⟨(R u26 Z1296 26),Z4857,(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨Z2189,(R Z5764 u36 36),Z2189,Z2189⟩,⟨(R Z3094 u44 44),Z6504,(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨Z612,(R Z4149 u36 36),Z612,Z612⟩,⟨Z1468,(R Z5016 u36 36),Z1468,Z1468⟩,⟨(R u106 Z2381 106),Z5982,(R u106 Z2381 106),(R u106 Z2381 106)⟩,⟨(R u127 Z3249 127),Z6738,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3488,(R Z7040 u82 82),(R u1 Z90 1)⟩,⟨(R u15 Z767 15),Z4544,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R (R (R Z1733 u36 36) u38 38) u42 42),(R Z5348 u86 86),(R (R (R Z1733 u36 36) u38 38) u42 42),(R (R (R Z1733 u36 36) u38 38) u42 42)⟩,⟨(R u113 Z2636 113),Z6160,(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨(R u102 Z282 102),Z3704,(R Z7217 u82 82),(R u102 Z282 102)⟩,⟨Z1093,Z4745,Z1093,Z1093⟩,⟨Z2016,Z5648,Z2016,Z2016⟩,⟨(R u49 Z2929 49),Z6318,(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R u106 Z492 106),Z3978,Z7575,(R u106 Z492 106)⟩,⟨(R u26 Z1314 26),Z4893,(R u26 Z1314 26),(R u26 Z1314 26)⟩,⟨(R u108 Z2273 108),(R Z5786 u36 36),(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨(R u108 Z3117 108),Z6556,(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨(R u79 Z660 79),(R Z4262 u86 86),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1496,Z5049,Z1496,Z1496⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6027,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3266 63),Z6785,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨Z146,Z3540,Z7072,Z146⟩,⟨(R u49 (R u1 Z830 1) 49),(R Z4577 u36 36),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1797,(R (R Z5376 u36 36) u86 86),Z1797,Z1797⟩,⟨Z2700,(R Z6194 u82 82),Z2700,Z2700⟩⟩,⟨⟨(R u79 Z328 79),Z3762,(R Z7245 u82 82),(R u79 Z328 79)⟩,⟨Z1171,Z4765,Z1171,Z1171⟩,⟨Z2083,Z5685,Z2083,Z2083⟩,⟨(R u26 Z2978 26),Z6410,(R u26 Z2978 26),(R u26 Z2978 26)⟩⟩,⟨⟨(R u79 Z550 79),Z4042,Z7640,(R u79 Z550 79)⟩,⟨Z1383,Z4917,Z1383,Z1383⟩,⟨Z2301,Z5857,Z2301,Z2301⟩,⟨(R u127 Z3164 127),Z6607,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z703,(R Z4310 u86 86),Z703,Z703⟩,⟨(R u26 Z1513 26),(R Z5087 u86 86),(R u26 Z1513 26),(R u26 Z1513 26)⟩,⟨(R u49 Z2516 49),Z6058,(R u49 Z2516 49),(R u49 Z2516 49)⟩,⟨(R u127 Z3298 127),Z6885,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3373,Z6921,(R u65 Z26 65)⟩,⟨(R u15 Z732 15),(R Z4432 u36 36),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5146,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2540 113),Z6099,(R u113 Z2540 113),(R u113 Z2540 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3618,Z7122,(R u1 Z200 1)⟩,⟨(R u84 Z953 84),Z4688,(R u84 Z953 84),(R u84 Z953 84)⟩,⟨(R u108 Z1864 108),(R Z5454 u36 36),(R u108 Z1864 108),(R u108 Z1864 108)⟩,⟨(R u118 (R Z2801 u86 86) 118),Z6244,(R u118 (R Z2801 u86 86) 118),(R u118 (R Z2801 u86 86) 118)⟩⟩,⟨⟨Z390,Z3858,Z7334,Z390⟩,⟨(R Z1282 u90 90),Z4836,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u106 Z2171 106),Z5742,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u127 Z3051 127),Z6482,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u108 Z595 108),Z4116,Z7731,(R u108 Z595 108)⟩,⟨(R u84 Z1428 84),Z4989,(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨Z2364,Z5942,Z2364,Z2364⟩,⟨(R u118 Z3218 118),Z6713,(R u118 Z3218 118),(R u118 Z3218 118)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3445,Z6979,(R u1 Z43 1)⟩,⟨(R u79 Z754 79),Z4506,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u88 Z1649 88),Z5184,(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R u49 Z2597 49),Z6130,(R u49 Z2597 49),(R u49 Z2597 49)⟩⟩,⟨⟨Z247,Z3663,(R Z7180 u82 82),Z247⟩,⟨Z1039,Z4720,Z1039,Z1039⟩,⟨(R u118 (R u102 Z1956 102) 118),Z5606,(R u118 (R u102 Z1956 102) 118),(R u118 (R u102 Z1956 102) 118)⟩,⟨Z2859,Z6300,Z2859,Z2859⟩⟩,⟨⟨(R u65 Z447 65),Z3882,Z7438,(R u65 Z447 65)⟩,⟨(R u26 Z1300 26),(R Z4863 u36 36),(R u26 Z1300 26),(R u26 Z1300 26)⟩,⟨(R Z2214 u44 44),(R Z5774 u36 36),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3099,Z6522,Z3099,Z3099⟩⟩,⟨⟨(R u15 Z630 15),Z4158,(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1478,(R Z5020 u36 36),Z1478,Z1478⟩,⟨(R u106 (R u102 Z2385 102) 106),Z5990,(R u106 (R u102 Z2385 102) 106),(R u106 (R u102 Z2385 102) 106)⟩,⟨(R u127 Z3253 127),(R Z6749 u82 82),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3496,(R Z7044 u82 82),(R u1 Z101 1)⟩,⟨(R u79 Z787 79),Z4552,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R (R Z1737 u38 38) u42 42),(R Z5355 u86 86),(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,⟨(R Z2668 u36 36),(R Z6170 u82 82),(R Z2668 u36 36),(R Z2668 u36 36)⟩⟩,⟨⟨(R u102 Z291 102),Z3722,(R Z7227 u82 82),(R u102 Z291 102)⟩,⟨(R (R Z1102 u24 24) u54 54),Z4749,(R (R Z1102 u24 24) u54 54),(R (R Z1102 u24 24) u54 54)⟩,⟨(R Z2025 u104 104),Z5657,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u113 Z2946 113),Z6336,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u106 Z503 106),Z3998,Z7585,(R u106 Z503 106)⟩,⟨Z1355,Z4897,Z1355,Z1355⟩,⟨(R u108 (R u106 Z2279 106) 108),Z5824,(R u108 (R u106 Z2279 106) 108),(R u108 (R u106 Z2279 106) 108)⟩,⟨(R u63 Z3126 63),Z6566,(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨Z686,(R Z4268 u86 86),Z686,Z686⟩,⟨(R u26 Z1501 26),Z5053,(R u26 Z1501 26),(R u26 Z1501 26)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6032,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3270 63),Z6815,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z3572,Z7095,(R (R Z164 u20 20) u36 36)⟩,⟨(R u26 Z881 26),(R Z4582 u36 36),(R u26 Z881 26),(R u26 Z881 26)⟩,⟨Z1801,(R (R Z5380 u36 36) u86 86),Z1801,Z1801⟩,⟨(R u118 (R u113 Z2727 113) 118),(R Z6199 u82 82),(R u118 (R u113 Z2727 113) 118),(R u118 (R u113 Z2727 113) 118)⟩⟩,⟨⟨(R u79 Z340 79),Z3767,(R Z7254 u82 82),(R u79 Z340 79)⟩,⟨(R u88 (R u84 Z1215 84) 88),(R Z4787 u86 86),(R u88 (R u84 Z1215 84) 88),(R u88 (R u84 Z1215 84) 88)⟩,⟨(R Z2107 u42 42),Z5705,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨Z2992,Z6438,Z2992,Z2992⟩⟩,⟨⟨(R u79 Z557 79),(R Z4058 u86 86),Z7649,(R u79 Z557 79)⟩,⟨Z1392,(R Z4939 u86 86),Z1392,Z1392⟩,⟨Z2313,Z5861,Z2313,Z2313⟩,⟨Z3177,Z6619,Z3177,Z3177⟩⟩,⟨⟨Z711,Z4326,Z711,Z711⟩,⟨(R u26 Z1517 26),(R Z5117 u36 36),(R u26 Z1517 26),(R u26 Z1517 26)⟩,⟨(R u49 Z2521 49),Z6064,(R u49 Z2521 49),(R u49 Z2521 49)⟩,⟨Z3318,Z6891,Z3318,Z3318⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37419 ok37419)
