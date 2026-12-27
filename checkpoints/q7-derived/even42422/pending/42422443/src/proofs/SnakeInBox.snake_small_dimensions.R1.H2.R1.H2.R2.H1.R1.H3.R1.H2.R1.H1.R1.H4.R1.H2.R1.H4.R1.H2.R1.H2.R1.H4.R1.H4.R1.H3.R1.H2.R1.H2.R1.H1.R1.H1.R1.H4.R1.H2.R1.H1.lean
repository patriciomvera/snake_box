import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1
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
private def s25637 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 9150287701274697891856) (lf 57349) (lf 57349)) (node (lf 1035927981128999046) (lf 1044957718224109576) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 133055538421906) (lf 1099000918718709842) (lf 133055538421906) (lf 133055538421906)) (node (lf 8121147479) (lf 1098986069003436100) (lf 8121147479) (lf 8121147479))) (node (node (lf 11476770955) (lf 9298167905236374257692) (lf 11476770955) (lf 11476770955)) (node (lf 11216124835161132302352) (lf 936830092729516052) (lf 11216124835161132302352) (lf 11216124835161132302352)) (node (lf 120410684874907) (lf 9002893888271801679880) (lf 120410684874907) (lf 120410684874907)) (lf 114852675792889672658288700)) (node (node (lf 14161207443) (lf 9298239972726016966702) (lf 14161207443) (lf 14161207443)) (node (lf 68723570860061) (lf 122606955888682) (lf 68723570860061) (lf 68723570860061)) (node (lf 1990885) (lf 7748479269057321205780) (lf 1990885) (lf 1990885)) (lf 3252619)) (node (node (lf 8117414157133615939732) (lf 136353267253326) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 14832771275) (lf 1044942878508122180) (lf 14832771275) (lf 14832771275)) (node (lf 15772246187) (lf 9002839868166017318962) (lf 15772246187) (lf 15772246187)) (lf 3293511))) (node (node (node (lf 4630585349) (lf 138548129792016) (lf 4630585349) (lf 4630585349)) (node (lf 101716168335497) (lf 1004403881369075724) (lf 101716168335497) (lf 101716168335497)) (node (lf 5973254165) (lf 1098999263142862940) (lf 5973254165) (lf 5973254165)) (lf 66528305946681)) (node (node (lf 10537279629) (lf 7084387486198430908456) (lf 10537279629) (lf 10537279629)) (node (lf 31339772698647) (lf 1099000914557960212) (lf 31339772698647) (lf 31339772698647)) (node (lf 6510321693) (lf 6789149493632830849036) (lf 6510321693) (lf 6510321693)) (lf 1056863)) (node (node (lf 5838921751) (lf 138550948364346) (lf 5838921751) (lf 5838921751)) (node (lf 516143) (lf 882810542673657912) (lf 516143) (lf 516143)) (node (lf 2007269) (lf 9002956945263654748180) (lf 2007269) (lf 2007269)) (lf 3326235)) (node (node (lf 1269903) (lf 8265123242996786741326) (lf 1269903) (lf 1269903)) (node (lf 61028197556295) (lf 1004423676470984774) (lf 61028197556295) (lf 61028197556295)) (node (lf 16040943823) (lf 7674728341350577111096) (lf 16040943823) (lf 16040943823)) (lf 3227987))) (node (node (node (lf 4764803079) (lf 9298140877041540218896) (lf 4764803079) (lf 4764803079)) (node (lf 15772115115) (lf 972854491702034444) (lf 15772115115) (lf 15772115115)) (node (lf 135804116164807) (lf 7231790284410349322248) (lf 135804116164807) (lf 135804116164807)) (lf 136905641238745)) (node (node (lf 13892706439) (lf 9150666016837537234984) (lf 13892706439) (lf 13892706439)) (node (lf 8120639543) (lf 972882534013272102) (lf 8120639543) (lf 8120639543)) (node (lf 794719) (lf 7969903243938975268876) (lf 794719) (lf 794719)) (lf 2023647)) (node (node (lf 1946378251) (lf 138553095848026) (lf 1946378251) (lf 1946378251)) (node (lf 1153027620231119008) (lf 105015709368376) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 15503777959) (lf 8560118003799113007142) (lf 15503777959) (lf 15503777959)) (lf 3178801)) (node (node (lf 794657) (lf 630578720997998600) (lf 794657) (lf 794657)) (node (lf 8781650092016033906830) (lf 1004423676739420234) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1153054011731804368) (lf 7969930289725995352120) (lf 1153054011731804368) (lf 1153054011731804368)) (lf 3342691))) (node (node (node (lf 92918464454791) (lf 117658213859356) (lf 92918464454791) (lf 92918464454791)) (node (lf 1071961176664260750) (lf 765693306889125908) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 8120967257) (lf 9002812823478508863496) (lf 8120967257) (lf 8120967257)) (lf 16980599027)) (node (node (lf 720655664502898824) (lf 8855274920576303972398) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 67623924949019) (lf 882798991828877354) (lf 67623924949019) (lf 67623924949019)) (node (lf 123709890896033) (lf 9002812830075578630164) (lf 123709890896033) (lf 123709890896033)) (lf 8657838145)) (node (node (lf 33537051025421) (lf 131954281152576) (lf 33537051025421) (lf 33537051025421)) (node (lf 126457663250566) (lf 891820491177246788) (lf 126457663250566) (lf 126457663250566)) (node (lf 136905372803241) (lf 7231952432688632627242) (lf 136905372803241) (lf 136905372803241)) (lf 3350935)) (node (node (lf 30239724199943) (lf 1004411577682149384) (lf 30239724199943) (lf 30239724199943)) (node (lf 16174948497) (lf 1044949475577888848) (lf 16174948497) (lf 16174948497)) (node (lf 16846315731) (lf 8117540273311982485564) (lf 16846315731) (lf 16846315731)) (lf 3424633)))) (node (node (node (node (lf 155659) (lf 92368640737296) (lf 155659) (lf 155659)) (node (lf 2751782921) (lf 1098953083654496264) (lf 2751782921) (lf 2751782921)) (node (lf 7852466259) (lf 1044953867785855064) (lf 7852466259) (lf 7852466259)) (node (lf 16712130803) (lf 8560262142076933308496) (lf 16712130803) (lf 16712130803))) (node (node (lf 13624369291) (lf 7084333443002902364200) (lf 13624369291) (lf 13624369291)) (node (lf 1378164162030886930) (lf 972882532805312532) (lf 1378164162030886930) (lf 1378164162030886930)) (node (lf 8191345281055680184474) (lf 9002956938666584981512) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 139105067049149)) (node (node (lf 7748434236364146507923) (lf 113261912113206) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 139101174472891) (lf 882803389875388466) (lf 139101174472891) (lf 139101174472891)) (node (lf 133056612319460) (lf 846758101054357524) (lf 133056612319460) (lf 133056612319460)) (lf 3211529)) (node (node (lf 778273) (lf 136353804124246) (lf 778273) (lf 778273)) (node (lf 14832722061) (lf 107759388057668) (lf 14832722061) (lf 14832722061)) (node (lf 1639371844329750628) (lf 9002902918560800620594) (lf 1639371844329750628) (lf 1639371844329750628)) (lf 3244363))) (node (node (node (lf 9463472261) (lf 105562780467216) (lf 9463472261) (lf 9463472261)) (node (lf 15637881001) (lf 882782499154460684) (lf 15637881001) (lf 15637881001)) (node (lf 7852498965) (lf 127558314983528) (lf 7852498965) (lf 7852498965)) (lf 113643491687329514818043960)) (node (node (lf 1155205) (lf 8855301938875533361192) (lf 1155205) (lf 1155205)) (node (lf 101717107957927) (lf 1004403883113906214) (lf 101717107957927) (lf 101717107957927)) (node (lf 15101305051) (lf 9002812825677532119052) (lf 15101305051) (lf 15101305051)) (lf 974943)) (node (node (lf 14429642887) (lf 136352327729216) (lf 14429642887) (lf 14429642887)) (node (lf 1564847) (lf 891813887665029176) (lf 1564847) (lf 1564847)) (node (lf 7047274567) (lf 9002983966861419020308) (lf 7047274567) (lf 7047274567)) (lf 3359007)) (node (node (lf 1564823) (lf 9150666037728258162766) (lf 1564823) (lf 1564823)) (node (lf 114912858300615) (lf 122608834936902) (lf 114912858300615) (lf 114912858300615)) (node (lf 16040714415) (lf 8560172056890246201400) (lf 16040714415) (lf 16040714415)) (lf 3318163))) (node (node (node (lf 11208302727) (lf 7084306414808068325404) (lf 11208302727) (lf 11208302727)) (node (lf 1400973) (lf 1044940126306500620) (lf 1400973) (lf 1400973)) (node (lf 9076798002144061571222) (lf 9002677715489687502856) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 141303956185273)) (node (node (lf 1140973577) (lf 105564793733166) (lf 1140973577) (lf 1140973577)) (node (lf 106115288719529) (lf 1004423674323501094) (lf 106115288719529) (lf 106115288719529)) (node (lf 1843423) (lf 1098955282677858316) (lf 1843423) (lf 1843423)) (lf 1827007)) (node (node (lf 85232590957988797898440714) (lf 105565330604086) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 1630279) (lf 882808887433527356) (lf 1630279) (lf 1630279)) (node (lf 13282196226605860044900) (lf 8560172046994641551398) (lf 13282196226605860044900) (lf 13282196226605860044900)) (lf 3326257)) (node (node (lf 10805813393) (lf 860278797419986952) (lf 10805813393) (lf 10805813393)) (node (lf 62127843434513) (lf 111063493083210) (lf 62127843434513) (lf 62127843434513)) (node (lf 1153054011731804368) (lf 8117513249515194957880) (lf 1153054011731804368) (lf 1153054011731804368)) (lf 3309929))) (node (node (node (lf 756683911430455428) (lf 105563585773596) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 7583686697) (lf 1004403881905946644) (lf 7583686697) (lf 7583686697)) (node (lf 136354476007638) (lf 7674674271766769500168) (lf 136354476007638) (lf 136354476007638)) (lf 16846315739)) (node (node (lf 936836693155233928) (lf 9298023799943902789678) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 103916399648923) (lf 936853737262678058) (lf 103916399648923) (lf 103916399648923)) (node (lf 8302034753247350751392) (lf 7453313349478921994260) (lf 8302034753247350751392) (lf 8302034753247350751392)) (lf 17249050817)) (node (node (lf 51131384569877) (lf 8043708263219759530048) (lf 51131384569877) (lf 51131384569877)) (node (lf 1486246157188972619) (lf 909834883244310596) (lf 1486246157188972619) (lf 1486246157188972619)) (node (lf 1117024664621465768) (lf 8560118005998136262698) (lf 1117024664621465768) (lf 1117024664621465768)) (lf 3506497)) (node (node (lf 10847144907794660253702) (lf 936853734980976648) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 7718232147) (lf 122609506025552) (lf 7718232147) (lf 7718232147)) (node (lf 2007157) (lf 7969930296323065118788) (lf 2007157) (lf 2007157)) (lf 3187075)))) (node (node (node (node (lf 1204357) (lf 95667175669776) (lf 1204357) (lf 1204357)) (node (lf 57727112241161) (lf 1004384090159480844) (lf 57727112241161) (lf 57727112241161)) (node (lf 6241804309) (lf 122610042896472) (lf 6241804309) (lf 6241804309)) (node (lf 16577880279) (lf 9002984000946279481426) (lf 16577880279) (lf 16577880279))) (node (node (lf 1206973497100812292) (lf 102265856147496) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 133603213598867) (lf 1004423673115541524) (lf 133603213598867) (lf 133603213598867)) (node (lf 1810525) (lf 9002983960264349253640) (lf 1810525) (lf 1810525)) (lf 139104664395965)) (node (node (lf 85771907383428) (lf 136351656640566) (lf 85771907383428) (lf 85771907383428)) (node (lf 12953559197) (lf 972882534818578482) (lf 12953559197) (lf 12953559197)) (node (lf 7047258181) (lf 7969876226739257507860) (lf 7047258181) (lf 7047258181)) (lf 3178765)) (node (node (lf 778263) (lf 138553095848026) (lf 778263) (lf 778263)) (node (lf 14832672909) (lf 1099000917779185732) (lf 14832672909) (lf 14832672909)) (node (lf 1957999) (lf 9003056040948131495986) (lf 1957999) (lf 1957999)) (lf 3457359))) (node (node (node (lf 10000375941) (lf 119856431841296) (lf 10000375941) (lf 10000375941)) (node (lf 1400875) (lf 1004411577950584844) (lf 1400875) (lf 1400875)) (node (lf 65426781003847) (lf 134148204101727) (lf 65426781003847) (lf 65426781003847)) (lf 136905775554777)) (node (node (lf 5301985295) (lf 119858042454056) (lf 5301985295) (lf 5301985295)) (node (lf 9076653869361651925158) (lf 882796792805621798) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 14832853149) (lf 7969822179145682452492) (lf 14832853149) (lf 14832853149)) (lf 2105583)) (node (node (lf 3825377289) (lf 1785946) (lf 3825377289) (lf 3825377289)) (node (lf 8657575997) (lf 1004417078461595704) (lf 8657575997) (lf 8657575997)) (node (lf 16040927463) (lf 6789167522324991524902) (lf 16040927463) (lf 16040927463)) (lf 3162407)) (node (node (lf 8191210140627507527822) (lf 9150566962934502342742) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 131405666967695) (lf 936859779543466058) (lf 131405666967695) (lf 131405666967695)) (node (lf 7584211053) (lf 7969885253729721565240) (lf 7584211053) (lf 7584211053)) (lf 3473761))) (node (node (node (lf 11208417415) (lf 7895990175650529263644) (lf 11208417415) (lf 11208417415)) (node (lf 1433647) (lf 76973062479884) (lf 1433647) (lf 1433647)) (node (lf 6510288983) (lf 7969741112153366380552) (lf 6510288983) (lf 6510288983)) (lf 9445854497302812360888)) (node (node (lf 2214731785) (lf 131953073193006) (lf 2214731785) (lf 2214731785)) (node (lf 105565532897448) (lf 105014501408806) (lf 105565532897448) (lf 105565532897448)) (node (lf 1843297) (lf 7748380189865518874644) (lf 1843297) (lf 1843297)) (lf 8658067569)) (node (node (lf 14698127515) (lf 7896134305132256542774) (lf 14698127515) (lf 14698127515)) (node (lf 1468229559387742214) (lf 972882535489667132) (lf 1468229559387742214) (lf 1468229559387742214)) (node (lf 13282196226605860044840) (lf 8560235097389424853030) (lf 13282196226605860044840) (lf 13282196226605860044840)) (lf 3408183)) (node (node (lf 15100813457) (lf 860288693024784392) (lf 15100813457) (lf 15100813457)) (node (lf 1513271052884099088) (lf 1099000918181838922) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 7852679219) (lf 972878681830260792) (lf 7852679219) (lf 7852679219)) (lf 3244397))) (node (node (node (lf 1138699) (lf 123155772080156) (lf 1138699) (lf 1138699)) (node (lf 4362412049) (lf 1004406080929234964) (lf 4362412049) (lf 4362412049)) (node (lf 51133398278219) (lf 9002839845076273135624) (lf 51133398278219) (lf 51133398278219)) (lf 16846119099)) (node (node (lf 3422773267) (lf 136351119769646) (lf 3422773267) (lf 3422773267)) (node (lf 7010609527555859234970) (lf 1004418177033715754) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 843877) (lf 8117396136133673811988) (lf 843877) (lf 843877)) (lf 17248952545)) (node (node (lf 103914386186389) (lf 9298140903429819285568) (lf 103914386186389) (lf 103914386186389)) (node (lf 14698537163) (lf 1004417079266902084) (lf 14698537163) (lf 14698537163)) (node (lf 8255283307) (lf 7453376411968333201450) (lf 8255283307) (lf 8255283307)) (lf 3195205)) (node (node (lf 127005338443943) (lf 1004418174752014344) (lf 127005338443943) (lf 127005338443943)) (node (lf 12470512453668972421138) (lf 1004421478253002834) (lf 12470512453668972421138) (lf 12470512453668972421138)) (node (lf 139104933028083) (lf 7969939303522319876164) (lf 139104933028083) (lf 139104933028083)) (lf 3539325)))) (node (node (node (node (lf 80273610948740) (lf 105562780467216) (lf 80273610948740) (lf 80273610948740)) (node (lf 57728185999369) (lf 860280996711710732) (lf 57728185999369) (lf 57728185999369)) (node (lf 6241853509) (lf 1044956066809110620) (lf 6241853509) (lf 6241853509)) (node (lf 16577650871) (lf 9003056061838852423768) (lf 16577650871) (lf 16577650871))) (node (node (lf 9731940491) (lf 138549740404776) (lf 9731940491) (lf 9731940491)) (node (lf 133053390676114) (lf 81371108990996) (lf 133053390676114) (lf 133053390676114)) (node (lf 8389369947) (lf 6936642381429482881036) (lf 8389369947) (lf 8389369947)) (lf 1153060609606779068)) (node (node (lf 10470203524) (lf 113262180548666) (lf 10470203524) (lf 10470203524)) (node (lf 1135012671898730652) (lf 122607492759602) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 16443580645) (lf 9002920916466635718676) (lf 16443580645) (lf 16443580645)) (lf 3326221)) (node (node (lf 1319055) (lf 138554572243056) (lf 1319055) (lf 1319055)) (node (lf 120959836651660) (lf 945864779774967878) (lf 120959836651660) (lf 120959836651660)) (node (lf 16175194347) (lf 8117414170323392626744) (lf 16175194347) (lf 16175194347)) (lf 3293521))) (node (node (node (lf 13221666949) (lf 138548129792016) (lf 13221666949) (lf 13221666949)) (node (lf 12550791339) (lf 936825694683004940) (lf 12550791339) (lf 12550791339)) (node (lf 135804250415315) (lf 7969624018563054534664) (lf 135804250415315) (lf 135804250415315)) (lf 136905775325369)) (node (node (lf 13892722831) (lf 138549740404776) (lf 13892722831) (lf 13892722831)) (node (lf 1515577) (lf 909818390569893926) (lf 1515577) (lf 1515577)) (node (lf 139103322218653) (lf 9002839847275296391180) (lf 139103322218653) (lf 139103322218653)) (lf 2056431)) (node (node (lf 10330573028833030750228) (lf 2064508) (lf 10330573028833030750228) (lf 10330573028833030750228)) (node (lf 869299194305118368) (lf 972878680957845560) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 16040911047) (lf 7231952430489609371686) (lf 16040911047) (lf 16040911047)) (lf 3162411)) (node (node (lf 4362346525) (lf 9298167939321234718810) (lf 4362346525) (lf 4362346525)) (node (lf 8781650092566125297862) (lf 972888583004946506) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 7584194641) (lf 8560199078488010473528) (lf 7584194641) (lf 7584194641)) (lf 3162467))) (node (node (node (lf 1122313) (lf 102265050841116) (lf 1122313) (lf 1122313)) (node (lf 96218744414351) (lf 860278798225293332) (lf 96218744414351) (lf 96218744414351)) (node (lf 8120901719) (lf 7231889363602151653384) (lf 8120901719) (lf 8120901719)) (lf 9445854496202495295672)) (node (node (lf 114908697059465) (lf 8264961095818015064110) (lf 114908697059465) (lf 114908697059465)) (node (lf 136352328261800) (lf 1098969576328912934) (lf 136352328261800) (lf 136352328261800)) (node (lf 106390194929471083827036192) (lf 6936741465019331723284) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (lf 8658034785)) (node (node (lf 14698111115) (lf 9298239979323086733370) (lf 14698111115) (lf 14698111115)) (node (lf 127007486173319) (lf 1004423675799896124) (lf 127007486173319) (lf 127007486173319)) (node (lf 136904835915945) (lf 9002983976757023670310) (lf 136904835915945) (lf 136904835915945)) (lf 3391803)) (node (node (lf 1876137) (lf 882780300131205128) (lf 1876137) (lf 1876137)) (node (lf 14027448465) (lf 1004421478118785104) (lf 14027448465) (lf 14027448465)) (node (lf 16443662547) (lf 7674728343549600366652) (lf 16443662547) (lf 16443662547)) (lf 3285391))) (node (node (node (lf 5033271307) (lf 8855364982673246896156) (lf 5033271307) (lf 5033271307)) (node (lf 1369129474180055056) (lf 891794096455729172) (lf 1369129474180055056) (lf 1369129474180055056)) (node (lf 138003542139091) (lf 7748515291257270468616) (lf 138003542139091) (lf 138003542139091)) (lf 68727329366109)) (node (node (lf 10403094675) (lf 9298140893534214635566) (lf 10403094675) (lf 10403094675)) (node (lf 9224227823600260169882) (lf 1044940128319766570) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 942187) (lf 7231970434992514236436) (lf 942187) (lf 942187)) (lf 3162371)) (node (node (lf 121506572181645) (lf 117661569302606) (lf 121506572181645) (lf 121506572181645)) (node (lf 14698504331) (lf 972885278027612228) (lf 14698504331) (lf 14698504331)) (node (lf 16040943819) (lf 8117540263416377835562) (lf 16040943819) (lf 16040943819)) (lf 3162439)) (node (node (lf 127005875364007) (lf 990866691188293640) (lf 127005875364007) (lf 127005875364007)) (node (lf 133605361344659) (lf 1044957723190165586) (lf 133605361344659) (lf 133605361344659)) (node (lf 138555110105330) (lf 972885278900027460) (lf 138555110105330) (lf 138555110105330)) (lf 3539327))))) (node (node (node (node (node (lf 90117) (lf 6420223621556246741008) (lf 90117) (lf 90117)) (node (lf 1035927981531652230) (lf 105012488142856) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 1089990970954113170) (lf 990910678095855704) (lf 1089990970954113170) (lf 1089990970954113170)) (node (lf 8121147447) (lf 1098987168515063878) (lf 8121147447) (lf 8121147447))) (node (node (lf 13624254603) (lf 95668786282536) (lf 13624254603) (lf 13624254603)) (node (lf 1369155863667081232) (lf 1004417076045676564) (lf 1369155863667081232) (lf 1369155863667081232)) (node (lf 138003407855771) (lf 7969885227341442498568) (lf 138003407855771) (lf 138003407855771)) (lf 114852675792889672121417788)) (node (node (lf 12013756563) (lf 102266795671606) (lf 12013756563) (lf 12013756563)) (node (lf 68723839311901) (lf 1098971775352168490) (lf 68723839311901) (lf 68723839311901)) (node (lf 1925351) (lf 7969840197942238478356) (lf 1925351) (lf 1925351)) (lf 3293443)) (node (node (lf 8117414157133615939724) (lf 138552290541646) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 14027415693) (lf 1044942872669577284) (lf 14027415693) (lf 14027415693)) (node (lf 1126030764498567338) (lf 9002857882564526833714) (lf 1126030764498567338) (lf 1126030764498567338)) (lf 3342663))) (node (node (node (lf 1409392645) (lf 7084369458605781860368) (lf 1409392645) (lf 1409392645)) (node (lf 128105521160359) (lf 846753702135431180) (lf 128105521160359) (lf 128105521160359)) (node (lf 7852466197) (lf 1099000919389798492) (lf 7852466197) (lf 7852466197)) (lf 70926621024313)) (node (node (lf 10537279629) (lf 102265856147496) (lf 10537279629) (lf 10537279629)) (node (lf 65424767508519) (lf 860280998456541222) (lf 65424767508519) (lf 65424767508519)) (node (lf 68725987057693) (lf 7969741114352389636108) (lf 68725987057693) (lf 68725987057693)) (lf 1007735)) (node (node (lf 12282159251) (lf 1572928) (lf 12282159251) (lf 12282159251)) (node (lf 1581247) (lf 882806688410271800) (lf 1581247) (lf 1581247)) (node (lf 1876165) (lf 8117540251321749930004) (lf 1876165) (lf 1876165)) (lf 3391773)) (node (node (lf 1564827) (lf 8855419053356566134862) (lf 1564827) (lf 1564827)) (node (lf 43435743043599) (lf 1044943978019749958) (lf 43435743043599) (lf 43435743043599)) (node (lf 16040943791) (lf 7748515317645549535288) (lf 16040943791) (lf 16040943791)) (lf 3490135))) (node (node (node (lf 4765048839) (lf 9298239956233342550032) (lf 4765048839) (lf 4765048839)) (node (lf 129205167022219) (lf 1004421473555382284) (lf 129205167022219) (lf 129205167022219)) (node (lf 118211661586583) (lf 7748299118475156291592) (lf 118211661586583) (lf 118211661586583)) (lf 136905641238713)) (node (node (lf 13892968591) (lf 9298239969427482083368) (lf 13892968591) (lf 13892968591)) (node (lf 4362543145) (lf 972868785353195558) (lf 4362543145) (lf 4362543145)) (node (lf 778331) (lf 7969930265536739541004) (lf 778331) (lf 778331)) (lf 2023615)) (node (node (lf 3959660571) (lf 131956428636256) (lf 3959660571) (lf 3959660571)) (node (lf 1613893) (lf 122607895412792) (lf 1613893) (lf 1613893)) (node (lf 9076870068535266164902) (lf 828753598149492774) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3211569)) (node (node (lf 4362346513) (lf 1004379691844468744) (lf 4362346513) (lf 4362346513)) (node (lf 1712209) (lf 1044946177043005514) (lf 1712209) (lf 1712209)) (node (lf 140753663541480) (lf 936849884811231288) (lf 140753663541480) (lf 140753663541480)) (lf 3178857))) (node (node (node (lf 92918464454789) (lf 131951865233436) (lf 92918464454789) (lf 92918464454789)) (node (lf 1071961176664227982) (lf 1004396185324437524) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 136904298930391) (lf 6936804508817045258248) (lf 136904298930391) (lf 136904298930391)) (lf 16980599019)) (node (node (lf 7674566190327676371080) (lf 105564793733166) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 94905178124558541550665754) (lf 1004410480452206634) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 141302345441489) (lf 6936804515414115024916) (lf 141302345441489) (lf 141302345441489)) (lf 17249050873)) (node (node (lf 33537319477261) (lf 136352327729216) (lf 33537319477261) (lf 33537319477261)) (node (lf 126458200121478) (lf 891820484734795844) (lf 126458200121478) (lf 126458200121478)) (node (lf 1117024664621465828) (lf 7453313361573549899818) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 3375425)) (node (node (lf 56628540203047) (lf 909832137216704520) (lf 56628540203047) (lf 56628540203047)) (node (lf 132506252353681) (lf 1044949469739343952) (lf 132506252353681) (lf 132506252353681)) (node (lf 16846315699) (lf 9002983988851651575868) (lf 16846315699) (lf 16846315699)) (lf 3449251)))) (node (node (node (node (lf 1161938600137375748) (lf 8855193839290336739344) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 7046766631) (lf 1099000913752653832) (lf 7046766631) (lf 7046766631)) (node (lf 5973368853) (lf 1044957723592818776) (lf 5973368853) (lf 5973368853)) (node (lf 16712130791) (lf 972891875969794128) (lf 16712130791) (lf 16712130791))) (node (node (lf 13624500363) (lf 95668786282536) (lf 13624500363) (lf 13624500363)) (node (lf 102816619585683) (lf 972858889748545556) (lf 102816619585683) (lf 102816619585683)) (node (lf 9224371956933029675162) (lf 8117540244724680163336) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 141304224719069)) (node (node (lf 1220629) (lf 117659958689846) (lf 1220629) (lf 1220629)) (node (lf 12685107357) (lf 1004410480989077554) (lf 12685107357) (lf 12685107357)) (node (lf 1876069) (lf 9002857866071852417044) (lf 1876069) (lf 1876069)) (lf 3227913)) (node (node (lf 221207) (lf 123159932829786) (lf 221207) (lf 221207)) (node (lf 14832771269) (lf 122608700719172) (lf 14832771269) (lf 14832771269)) (node (lf 1639378441600868458) (lf 9002920932959310135346) (lf 1639378441600868458) (lf 1639378441600868458)) (lf 3293515))) (node (node (node (lf 10000343173) (lf 8855301925681393827856) (lf 10000343173) (lf 10000343173)) (node (lf 15637749897) (lf 1004410478438940684) (lf 15637749897) (lf 15637749897)) (node (lf 7852302357) (lf 1099005860212703327) (lf 7852302357) (lf 7852302357)) (lf 113643749955258445145505848)) (node (node (lf 1286285) (lf 9150449844055423057960) (lf 1286285) (lf 1286285)) (node (lf 135802102669491) (lf 860290894061338662) (lf 135802102669491) (lf 135802102669491)) (node (lf 139103322218715) (lf 6936804511016068513804) (lf 139103322218715) (lf 139103322218715)) (lf 115457138689183988937637950)) (node (node (lf 14429905047) (lf 138551351017536) (lf 14429905047) (lf 14429905047)) (node (lf 1581121) (lf 1004411580903374904) (lf 1581121) (lf 1581121)) (node (lf 7047274535) (lf 9003001981259928535060) (lf 7047274535) (lf 7047274535)) (lf 3440927)) (node (node (lf 1826967) (lf 9298239990318203011150) (lf 1826967) (lf 1826967)) (node (lf 131405666967755) (lf 1098987168514957382) (lf 131405666967755) (lf 131405666967755)) (node (lf 8855513644349823500462) (lf 882806689282687032) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3375457))) (node (node (node (lf 13355786375) (lf 92369446043676) (lf 13355786375) (lf 13355786375)) (node (lf 12684976269) (lf 1044912086343999500) (lf 12684976269) (lf 12684976269)) (node (lf 9076798002144061472918) (lf 6789149491433807593480) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 141303956054201)) (node (node (lf 1140957193) (lf 1425454) (lf 1140957193) (lf 1140957193)) (node (lf 136902151184567) (lf 1044940128051331110) (lf 136902151184567) (lf 136902151184567)) (node (lf 1827035) (lf 6789149498030877360148) (lf 1827035) (lf 1827035)) (lf 9445859000902036996286)) (node (node (lf 10537361555) (lf 8855301946572114755638) (lf 10537361555) (lf 10537361555)) (node (lf 1468229559387799623) (lf 1004413780195098684) (lf 1468229559387799623) (lf 1468229559387799623)) (node (lf 108807751488355205487820840) (lf 9002893904764476096550) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (lf 3162419)) (node (node (lf 12953329821) (lf 747672311309844488) (lf 12953329821) (lf 12953329821)) (node (lf 62128917192721) (lf 111057922941002) (lf 62128917192721) (lf 62128917192721)) (node (lf 140753663492304) (lf 9002956965054864048184) (lf 140753663492304) (lf 140753663492304)) (lf 3342697))) (node (node (node (lf 92368171745412) (lf 8043645193033766928412) (lf 92368171745412) (lf 92368171745412)) (node (lf 4362461201) (lf 846758098034458644) (lf 4362461201) (lf 4362461201)) (node (lf 136354476007638) (lf 7969822176946659196936) (lf 136354476007638) (lf 136354476007638)) (lf 16846315707)) (node (node (lf 936836693155217544) (lf 113261375242286) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 138001394393267) (lf 936842187357421610) (lf 138001394393267) (lf 138001394393267)) (node (lf 9445746397716005191840) (lf 7674674278363839266836) (lf 9445746397716005191840) (lf 9445746397716005191840)) (lf 17249018097)) (node (node (lf 51131384569869) (lf 8855365002464456196160) (lf 51131384569869) (lf 51131384569869)) (node (lf 1486237360290619402) (lf 1004413780731969604) (lf 1486237360290619402) (lf 1486237360290619402)) (node (lf 1117024664621449384) (lf 828755797172748330) (lf 1117024664621449384) (lf 1117024664621449384)) (lf 3522881)) (node (node (lf 10847144912192706764806) (lf 936823495659749384) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 7718264915) (lf 1098992666073096272) (lf 7718264915) (lf 7718264915)) (node (lf 68727597867109) (lf 8560226106682844512324) (lf 68727597867109) (lf 68727597867109)) (lf 3219847)))) (node (node (node (node (lf 1138823) (lf 8855220860888101011472) (lf 1138823) (lf 1138823)) (node (lf 3825541129) (lf 860278797688422412) (lf 3825541129) (lf 3825541129)) (node (lf 7852417093) (lf 1098997069152944216) (lf 7852417093) (lf 7852417093)) (node (lf 16577880247) (lf 9003002015344788996178) (lf 16577880247) (lf 16577880247))) (node (node (lf 1206980094371930122) (lf 105564391079976) (lf 1206980094371930122) (lf 1206980094371930122)) (node (lf 102266796662930) (lf 1044916484390510612) (lf 102266796662930) (lf 102266796662930)) (node (lf 6510321755) (lf 9003001974662858768392) (lf 6510321755) (lf 6510321755)) (lf 1153060609606975708)) (node (node (lf 10470203538) (lf 138550679928886) (lf 10470203538) (lf 10470203538)) (node (lf 16980123837) (lf 990889780932476978) (lf 16980123837) (lf 16980123837)) (node (lf 7852630117) (lf 8117450179329202356244) (lf 7852630117) (lf 7852630117)) (lf 3195149)) (node (node (lf 86441664369572614215221262) (lf 131956428636256) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 120960239354052) (lf 909835989198389318) (lf 120960239354052) (lf 120960239354052)) (node (lf 7584211023) (lf 1098976173398786098) (lf 7584211023) (lf 7584211023)) (lf 3178833))) (node (node (node (lf 1155205) (lf 123154966773776) (lf 1155205) (lf 1155205)) (node (lf 1342130966965370923) (lf 909832137485139980) (lf 1342130966965370923) (lf 1342130966965370923)) (node (lf 47834326425623) (lf 134155384815724) (lf 47834326425623) (lf 47834326425623)) (lf 136905775554745)) (node (node (lf 9731956875) (lf 123156577386536) (lf 9731956875) (lf 9731956875)) (node (lf 9076653869361651925142) (lf 1004410480183771174) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 139103053766813) (lf 8117396131735627300876) (lf 139103053766813) (lf 139103053766813)) (lf 2105567)) (node (node (lf 5972860937) (lf 1835104) (lf 5972860937) (lf 5972860937)) (node (lf 96718788228421268288241696) (lf 1004418177973239864) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 16577798375) (lf 7453250308979743342630) (lf 16577798375) (lf 16577798375)) (lf 3211559)) (node (node (lf 1318945) (lf 9298140915524447191126) (lf 1318945) (lf 1318945)) (node (lf 131405532717255) (lf 1004417079669555274) (lf 131405532717255) (lf 131405532717255)) (node (lf 70926084186217) (lf 7748542339243313807416) (lf 70926084186217) (lf 70926084186217)) (lf 3490145))) (node (node (node (lf 13355901063) (lf 8264925057125391384604) (lf 13355901063) (lf 13355901063)) (node (lf 3154468903) (lf 122604942622732) (lf 3154468903) (lf 3154468903)) (node (lf 729175) (lf 8560036922513145774088) (lf 729175) (lf 729175)) (lf 9445854497302812229816)) (node (node (lf 5435957257) (lf 138550143057966) (lf 5435957257) (lf 5435957257)) (node (lf 1116998273120780456) (lf 91266713640998) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 106389051217826615441096736) (lf 8560036929110215540756) (lf 106389051217826615441096736) (lf 106389051217826615441096736)) (lf 8658067553)) (node (node (lf 12550627475) (lf 9298023806540972556346) (lf 12550627475) (lf 12550627475)) (node (lf 12027736550504854511622) (lf 972880879981101116) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 13282196226605860028456) (lf 9002956955159259398182) (lf 13282196226605860028456) (lf 13282196226605860028456)) (lf 3424567)) (node (node (lf 15101075617) (lf 1004403881100640264) (lf 15101075617) (lf 15101075617)) (node (lf 1513271053890756624) (lf 945870277333106768) (lf 1513271053890756624) (lf 1513271053890756624)) (node (lf 7718199347) (lf 9002983986652628320312) (lf 7718199347) (lf 7718199347)) (lf 3260781))) (node (node (node (lf 1006739467) (lf 138548935098396) (lf 1006739467) (lf 1006739467)) (node (lf 7583834153) (lf 882810540257738772) (lf 7583834153) (lf 7583834153)) (node (lf 67626072694859) (lf 7969840191345168711688) (lf 67626072694859) (lf 67626072694859)) (lf 9298289549712696230074)) (node (node (lf 5570256915) (lf 8855364992568851546158) (lf 5570256915) (lf 5570256915)) (node (lf 9224227824150620029098) (lf 972882534281707562) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 876645) (lf 8560117993903508357140) (lf 876645) (lf 876645)) (lf 17248952513)) (node (node (lf 121506572230805) (lf 9150593972437638709312) (lf 121506572230805) (lf 121506572230805)) (node (lf 15772278987) (lf 945863686705791044) (lf 15772278987) (lf 15772278987)) (node (lf 7315742795) (lf 8560199070791429079082) (lf 7315742795) (lf 7315742795)) (lf 3227973)) (node (node (lf 100616656707719) (lf 972882532000006152) (lf 100616656707719) (lf 100616656707719)) (node (lf 133605361377491) (lf 990907373118521426) (lf 133605361377491) (lf 133605361377491)) (node (lf 139104933028069) (lf 8117513256112264724548) (lf 139104933028069) (lf 139104933028069)) (lf 3359103)))) (node (node (node (node (lf 1089541) (lf 1179664) (lf 1089541) (lf 1089541)) (node (lf 12416524455) (lf 1004396184787566604) (lf 12416524455) (lf 12416524455)) (node (lf 7852499033) (lf 1044957723861254236) (lf 7852499033) (lf 7852499033)) (node (lf 2039929) (lf 1098997064119713880) (lf 2039929) (lf 2039929))) (node (node (lf 10537246859) (lf 7084369471799921393704) (lf 10537246859) (lf 10537246859)) (node (lf 1089973376620322962) (lf 122605479493652) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 6241869853) (lf 7231790286609372577804) (lf 6241869853) (lf 6241869853)) (lf 1139548161054572732)) (node (node (lf 1237015) (lf 117660227125306) (lf 1237015) (lf 1237015)) (node (lf 532543) (lf 1098976173398417458) (lf 532543) (lf 532543)) (node (lf 15638241477) (lf 9002947938064399990804) (lf 15638241477) (lf 15638241477)) (lf 3457297)) (node (node (lf 1564833) (lf 8043744299713359953998) (lf 1564833) (lf 1564833)) (node (lf 120960239304844) (lf 1004418178912763974) (lf 120960239304844) (lf 120960239304844)) (node (lf 16175194343) (lf 8560136028093227171896) (lf 16175194343) (lf 16175194343)) (lf 3342673))) (node (node (node (lf 1613957) (lf 8855364976076177129488) (lf 1613957) (lf 1613957)) (node (lf 11745452171) (lf 945832893937762316) (lf 11745452171) (lf 11745452171)) (node (lf 119311441748119) (lf 6124985639985762959368) (lf 119311441748119) (lf 119311441748119)) (lf 141303956283625)) (node (node (lf 11745222795) (lf 8265105207707556298792) (lf 11745222795) (lf 11745222795)) (node (lf 4362543159) (lf 936839988334166054) (lf 4362543159) (lf 4362543159)) (node (lf 16980353181) (lf 7969840193544191967244) (lf 16980353181) (lf 16980353181)) (lf 2056415)) (node (node (lf 10330573028833030750216) (lf 123159127523406) (lf 10330573028833030750216) (lf 10330573028833030750216)) (node (lf 1153027620231151800) (lf 1004421476508172344) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 16040911015) (lf 7453313359374526644262) (lf 16040911015) (lf 16040911015)) (lf 3195179)) (node (node (lf 6509830173) (lf 9298239996915272777818) (lf 6509830173) (lf 6509830173)) (node (lf 8191291231262545068174) (lf 972888576562495562) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 7584161873) (lf 909828287046959160) (lf 7584161873) (lf 7584161873)) (lf 3195235))) (node (node (node (lf 1140924423) (lf 105563585773596) (lf 1140924423) (lf 1140924423)) (node (lf 131403384971431) (lf 747678908379611156) (lf 131403384971431) (lf 131403384971431)) (node (lf 8120967257) (lf 7453250292487068925960) (lf 8120967257) (lf 8120967257)) (lf 8389615723)) (node (node (lf 114908697043081) (lf 8855256906177794457646) (lf 114908697043081) (lf 114908697043081)) (node (lf 1531963) (lf 1099000915765919782) (lf 1531963) (lf 1531963)) (node (lf 123709890961617) (lf 7231889370199221420052) (lf 123709890961617) (lf 123709890961617)) (lf 8658034753)) (node (node (lf 14698373275) (lf 113262583201856) (lf 14698373275) (lf 14698373275)) (node (lf 127008023044231) (lf 1044957721713770556) (lf 127008023044231) (lf 127008023044231)) (node (lf 136905372803301) (lf 9003056034351061729318) (lf 136905372803301) (lf 136905372803301)) (lf 3506491)) (node (node (lf 15302197380) (lf 1004410478170505224) (lf 15302197380) (lf 15302197380)) (node (lf 123709085573265) (lf 990906280049344592) (lf 123709085573265) (lf 123709085573265)) (node (lf 16443662515) (lf 7969876248729490063420) (lf 16443662515) (lf 16443662515)) (lf 3482023))) (node (node (node (lf 2885902347) (lf 9150512887853136592924) (lf 2885902347) (lf 2885902347)) (node (lf 1369155863667130408) (lf 1004411578487455764) (lf 1369155863667130408) (lf 1369155863667130408)) (node (lf 121510733439131) (lf 7969876220142187741192) (lf 121510733439131) (lf 121510733439131)) (lf 68727329366077)) (node (node (lf 12013707411) (lf 8855446057362144362542) (lf 12013707411) (lf 12013707411)) (node (lf 1548349) (lf 1044957720505810986) (lf 1548349) (lf 1548349)) (node (lf 1594336947366314084) (lf 7305757411287486660628) (lf 1594336947366314084) (lf 1594336947366314084)) (lf 3187075)) (node (node (lf 121508719730837) (lf 119860592590926) (lf 121508719730837) (lf 121508719730837)) (node (lf 129207314800843) (lf 1004421477313478724) (lf 129207314800843) (lf 129207314800843)) (node (lf 16040943787) (lf 9002983978956046925866) (lf 16040943787) (lf 16040943787)) (lf 3211591)) (node (node (lf 819750800968704134) (lf 1004423672310235144) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 133055538446547) (lf 115455969452114) (lf 133055538446547) (lf 133055538446547)) (node (lf 136355885498596) (lf 9002983993249698086980) (lf 136355885498596) (lf 136355885498596)) (lf 85771570872336))))) (node (node (node (node (node (lf 155653) (lf 92368640737296) (lf 155653) (lf 155653)) (node (lf 1384489) (lf 74774039224328) (lf 1384489) (lf 1384489)) (node (lf 6241853523) (lf 990910671653404760) (lf 6241853523) (lf 6241853523)) (node (lf 7986798647) (lf 8560235120479169036368) (lf 7986798647) (lf 7986798647))) (node (node (lf 11476787339) (lf 6715398561528040243240) (lf 11476787339) (lf 11476787339)) (node (lf 1466419) (lf 945837291984273428) (lf 1466419) (lf 1466419)) (node (lf 138003407790235) (lf 7969930263337716285448) (lf 138003407790235) (lf 138003407790235)) (lf 139105067245789)) (node (node (lf 14161240211) (lf 105565330604086) (lf 14161240211) (lf 14161240211)) (node (lf 1423205656265465884) (lf 1099000916034355242) (lf 1423205656265465884) (lf 1423205656265465884)) (node (lf 1990887) (lf 8117414150532183326740) (lf 1990887) (lf 1990887)) (lf 3318163)) (node (node (lf 8117414155484147122316) (lf 119861129461846) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 14832722117) (lf 1044957722250641476) (lf 14832722117) (lf 14832722117)) (node (lf 13429788193594314408036) (lf 7674728338052042227762) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3162443))) (node (node (node (lf 4630618117) (lf 100065222246416) (lf 4630618117) (lf 4630618117)) (node (lf 128104447402121) (lf 1004406080392364044) (lf 128104447402121) (lf 128104447402121)) (node (lf 7852499013) (lf 127556167499880) (lf 7852499013) (lf 7852499013)) (lf 66527500640313)) (node (node (lf 1187981) (lf 8855274917277769089064) (lf 1187981) (lf 1187981)) (node (lf 93696104730989123407855638) (lf 860285396503117862) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 8389369885) (lf 7453250294686092181516) (lf 8389369885) (lf 8389369885)) (lf 1007711)) (node (node (lf 14429642899) (lf 123158187999296) (lf 14429642899) (lf 14429642899)) (node (lf 1564859) (lf 1004410481391730744) (lf 1564859) (lf 1564859)) (node (lf 1892455) (lf 8560262109091584475156) (lf 1892455) (lf 1892455)) (lf 3490077)) (node (node (lf 1826971) (lf 9150566958536455831630) (lf 1826971) (lf 1826971)) (node (lf 100949364644900102929465358) (lf 108864469827654) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16040911055) (lf 7969876246530466807864) (lf 16040911055) (lf 16040911055)) (lf 3178845))) (node (node (node (lf 9597689991) (lf 9298275985030361579536) (lf 9597689991) (lf 9597689991)) (node (lf 1053944579064422538) (lf 990868890211549196) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 9076798002144061571270) (lf 7969660047360073564168) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 136905641107641)) (node (node (lf 7600842263877932630150) (lf 100067235512366) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 8120705081) (lf 1004421475300212774) (lf 8120705081) (lf 8120705081)) (node (lf 778327) (lf 8117540246923703418892) (lf 778327) (lf 778327)) (lf 1958111)) (node (node (lf 6107144219) (lf 138553498501216) (lf 6107144219) (lf 6107144219)) (node (lf 178127595151364) (lf 1098979471933562936) (lf 178127595151364) (lf 178127595151364)) (node (lf 1908841) (lf 7674728331454972461094) (lf 1908841) (lf 1908841)) (lf 3244337)) (node (node (lf 6509830161) (lf 666607518017028104) (lf 6509830161) (lf 6509830161)) (node (lf 62128917192783) (lf 1044946171204460618) (lf 62128917192783) (lf 62128917192783)) (node (lf 132507124957392) (lf 9002947957855609290808) (lf 132507124957392) (lf 132507124957392)) (lf 3211625))) (node (node (node (lf 756683911430455428) (lf 138548935098396) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 4362461225) (lf 1004400583371014164) (lf 4362461225) (lf 4362461225)) (node (lf 136354476007638) (lf 7231952413996934955016) (lf 136354476007638) (lf 136354476007638)) (lf 16980599003)) (node (node (lf 936828446616682632) (lf 7600923345159537033262) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 94905178124558541550600218) (lf 891817740988891178) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 123709622460577) (lf 7231952420594004721684) (lf 123709622460577) (lf 123709622460577)) (lf 17249050865)) (node (node (lf 33537050976269) (lf 138551351017536) (lf 33537050976269) (lf 33537050976269)) (node (lf 1035945575865442438) (lf 1004411581708681284) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 1080992019110461608) (lf 7674674290458467172394) (lf 1080992019110461608) (lf 1080992019110461608)) (lf 3408193)) (node (node (lf 10846928735012546469894) (lf 909801897895477256) (lf 10846928735012546469894) (lf 10846928735012546469894)) (node (lf 1080987069898670224) (lf 114362027966544) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 16309182643) (lf 7674737355146901635140) (lf 16309182643) (lf 16309182643)) (lf 3506553)))) (node (node (node (node (lf 1106053) (lf 95667175669776) (lf 1106053) (lf 1106053)) (node (lf 31338833174537) (lf 860268902083624972) (lf 31338833174537) (lf 31338833174537)) (node (lf 6241804357) (lf 118760074477656) (lf 6241804357) (lf 6241804357)) (node (lf 16712130775) (lf 9003056057440805912656) (lf 16712130775) (lf 16712130775))) (node (node (lf 7453250302387237781643) (lf 8855220874082240544808) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 133603213631667) (lf 1004421474092253204) (lf 133603213631667) (lf 133603213631667)) (node (lf 9224371956933029609626) (lf 8560262102494514708488) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 141304224719037)) (node (node (lf 237589) (lf 119858981978166) (lf 237589) (lf 237589)) (node (lf 16980091067) (lf 936853737799548978) (lf 16980091067) (lf 16980091067)) (node (lf 7315726437) (lf 7674728321559367811092) (lf 7315726437) (lf 7315726437)) (lf 3293449)) (node (node (lf 778267) (lf 131956025983066) (lf 778267) (lf 778267)) (node (lf 14027366541) (lf 1098986074036666436) (lf 14027366541) (lf 14027366541)) (node (lf 1639378441399517284) (lf 9002947954557074407474) (lf 1639378441399517284) (lf 1639378441399517284)) (lf 3342667))) (node (node (node (lf 1122437) (lf 9298023783451228373008) (lf 1122437) (lf 1122437)) (node (lf 128105521160329) (lf 891817738975625228) (lf 128105521160329) (lf 128105521160329)) (node (lf 1761367) (lf 1099005867393450088) (lf 1761367) (lf 1761367)) (lf 113643749955257345633878072)) (node (node (lf 3154255887) (lf 9298023796645367906344) (lf 3154255887) (lf 3154255887)) (node (lf 101717107859607) (lf 1004406082137194534) (lf 101717107859607) (lf 101717107859607)) (node (lf 123709890977949) (lf 7231952416195958210572) (lf 123709890977949) (lf 123709890977949)) (lf 2105595)) (node (node (lf 963870385950048390) (lf 1687630) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 4362575929) (lf 1004413779926663224) (lf 4362575929) (lf 4362575929)) (node (lf 7986798631) (lf 9003056024455457079316) (lf 7986798631) (lf 7986798631)) (lf 3490079)) (node (node (lf 1564815) (lf 9298276019115222040654) (lf 1564815) (lf 1564815)) (node (lf 131405666967751) (lf 1099000917913403462) (lf 131405666967751) (lf 131405666967751)) (node (lf 1974385) (lf 9002893914660080746552) (lf 1974385) (lf 1974385)) (lf 3408225))) (node (node (node (lf 11208351879) (lf 95667980976156) (lf 11208351879) (lf 11208351879)) (node (lf 1548429) (lf 1044957718492545036) (lf 1548429) (lf 1548429)) (node (lf 9076798001593970114710) (lf 7231871349203642138632) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 136904835801273)) (node (node (lf 44531361882121) (lf 113261375242286) (lf 44531361882121) (lf 44531361882121)) (node (lf 136901614297257) (lf 1044926379995160614) (lf 136901614297257) (lf 136901614297257)) (node (lf 1827031) (lf 6936723450620822208532) (lf 1827031) (lf 1827031)) (lf 2105473)) (node (node (lf 10537361547) (lf 9150449851752004452406) (lf 10537361547) (lf 10537361547)) (node (lf 1468220762757849094) (lf 936853738470637628) (lf 1468220762757849094) (lf 1468220762757849094)) (node (lf 13282160193960349040680) (lf 7969885243834116915238) (lf 13282160193960349040680) (lf 13282160193960349040680)) (lf 3309875)) (node (node (lf 15100813469) (lf 860280996443275272) (lf 15100813469) (lf 15100813469)) (node (lf 1513271053890756686) (lf 122609103372362) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 1990771) (lf 8117540271112959230008) (lf 1990771) (lf 1990771)) (lf 3178861))) (node (node (node (lf 92368641532038) (lf 113260167282716) (lf 92368641532038) (lf 92368641532038)) (node (lf 7583834159) (lf 860290892853379092) (lf 7583834159) (lf 7583834159)) (node (lf 16644833497) (lf 8560117987306438590472) (lf 16644833497) (lf 16644833497)) (lf 16846250203)) (node (node (lf 3422724115) (lf 123156980039726) (lf 3422724115) (lf 3422724115)) (node (lf 102816351084699) (lf 1004417077522071594) (lf 102816351084699) (lf 102816351084699)) (node (lf 9445746397716005126304) (lf 7748461254658811691028) (lf 9445746397716005126304) (lf 9445746397716005126304)) (lf 17249018081)) (node (node (lf 85837127663781805736280084) (lf 8855401031261475225664) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1486246156383641610) (lf 936856487451033668) (lf 1486246156383641610) (lf 1486246156383641610)) (node (lf 1925227) (lf 7453367404769078444074) (lf 1925227) (lf 1925227)) (lf 3547567)) (node (node (lf 100617059377319) (lf 1004417075240370184) (lf 100617059377319) (lf 100617059377319)) (node (lf 6107586579) (lf 972892981051457618) (lf 6107586579) (lf 6107586579)) (node (lf 8389599349) (lf 936856481880997956) (lf 8389599349) (lf 8389599349)) (lf 3391869)))) (node (node (node (node (lf 1204359) (lf 100065222246416) (lf 1204359) (lf 1204359)) (node (lf 7046897705) (lf 747674510333100044) (lf 7046897705) (lf 7046897705)) (node (lf 5570600981) (lf 1098997064119607384) (lf 5570600981) (lf 5570600981)) (node (lf 16577781975) (lf 9003002018643323879512) (lf 16577781975) (lf 16577781975))) (node (node (lf 1206980094170578948) (lf 1376296) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 133053390700723) (lf 1044957719029415956) (lf 133053390700723) (lf 133053390700723)) (node (lf 68725987057755) (lf 9003056017858387312648) (lf 68725987057755) (lf 68725987057755)) (lf 1153060609606975676)) (node (node (lf 10000416900) (lf 105565599039546) (lf 10000416900) (lf 10000416900)) (node (lf 139101174472861) (lf 1004423675128807474) (lf 139101174472861) (lf 139101174472861)) (node (lf 7315693637) (lf 882786898073387028) (lf 7315693637) (lf 7315693637)) (lf 3244301)) (node (node (lf 1319067) (lf 136354475212896) (lf 1319067) (lf 1319067)) (node (lf 114362766885004) (lf 909835982755938374) (lf 114362766885004) (lf 114362766885004)) (node (lf 7449927727) (lf 7231970454783723536440) (lf 7449927727) (lf 7449927727)) (lf 3211601))) (node (node (node (lf 13221601413) (lf 131951059927056) (lf 13221601413) (lf 13221601413)) (node (lf 1342130966160039946) (lf 909804096918732812) (lf 1342130966160039946) (lf 1342130966160039946)) (node (lf 103367511432038939215151126) (lf 5460866824533992112136) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 136905775456473)) (node (node (lf 9731956871) (lf 131952670539816) (lf 9731956871) (lf 9731956871)) (node (lf 9076653869361651826838) (lf 1004411579695415334) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 16980386013) (lf 8560117989505461846028) (lf 16980386013) (lf 16980386013)) (lf 2105535)) (node (node (lf 5973155861) (lf 1966192) (lf 5973155861) (lf 5973155861)) (node (lf 106115557171361) (lf 972878680487878712) (lf 106115557171361) (lf 106115557171361)) (node (lf 15638257863) (lf 9002812839971183280166) (lf 15638257863) (lf 15638257863)) (lf 3227943)) (node (node (lf 270365) (lf 9298167937122211463254) (lf 270365) (lf 270365)) (node (lf 113813078204559) (lf 945866978798223434) (lf 113813078204559) (lf 113813078204559)) (node (lf 62129722695761) (lf 7969903268128231079992) (lf 62129722695761) (lf 62129722695761)) (lf 3514795))) (node (node (node (lf 13356032135) (lf 9150368772665060474908) (lf 13356032135) (lf 13356032135)) (node (lf 3154436111) (lf 1098955282677751820) (lf 3154436111) (lf 3154436111)) (node (lf 66526963769431) (lf 9002758780282980319240) (lf 66526963769431) (lf 66526963769431)) (lf 9187586568371679461560)) (node (node (lf 82209907356971112272592904) (lf 6863008546213539004462) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 136352328261814) (lf 122606687453222) (lf 136352328261814) (lf 136352328261814)) (node (lf 106390194929471084095537184) (lf 9002758786880050085908) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (lf 8658067521)) (node (node (lf 14698111123) (lf 123157785346106) (lf 14698111123) (lf 14698111123)) (node (lf 127008023109831) (lf 1004421476776607804) (lf 127008023109831) (lf 127008023109831)) (node (lf 136905372803303) (lf 8117540261217354580006) (lf 136905372803303) (lf 136905372803303)) (lf 3506487)) (node (node (lf 1008911880453062800) (lf 860290892048072712) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 15101206735) (lf 1004418179583852624) (lf 15101206735) (lf 15101206735)) (node (lf 16577896691) (lf 1044936275868319800) (lf 16577896691) (lf 16577896691)) (lf 3309933))) (node (node (node (lf 1812045835) (lf 7896134290838605381660) (lf 1812045835) (lf 1812045835)) (node (lf 7583637521) (lf 882786897200971796) (lf 7583637521) (lf 7583637521)) (node (lf 50033349713947) (lf 8560136001704948105224) (lf 50033349713947) (lf 50033349713947)) (lf 2072701)) (node (node (lf 5570453523) (lf 8855401021365870575662) (lf 5570453523) (lf 5570453523)) (node (lf 9224227824150620029082) (lf 972870984376451114) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 876647) (lf 828743702544842772) (lf 876647) (lf 876647)) (lf 17248821441)) (node (node (lf 103914654638229) (lf 9298167925027583557696) (lf 103914654638229) (lf 103914654638229)) (node (lf 13893197963) (lf 945863680263340100) (lf 13893197963) (lf 13893197963)) (node (lf 7315742763) (lf 909820590465564714) (lf 7315742763) (lf 7315742763)) (lf 3293509)) (node (node (lf 127005875314855) (lf 972852292678778888) (lf 127005875314855) (lf 127005875314855)) (node (lf 120410953375891) (lf 1004423677276291154) (lf 120410953375891) (lf 120410953375891)) (node (lf 1135043461982863588) (lf 9002956971651933814852) (lf 1135043461982863588) (lf 1135043461982863588)) (lf 3383707)))) (node (node (node (node (lf 872488965) (lf 123154966773776) (lf 872488965) (lf 872488965)) (node (lf 11342766217) (lf 801717705861644300) (lf 11342766217) (lf 11342766217)) (node (lf 6241853461) (lf 120953527591004) (lf 6241853461) (lf 6241853461)) (node (lf 66528306077785) (lf 1099005860212736104) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 1155211) (lf 100066832859176) (lf 1155211) (lf 1155211)) (node (lf 1499191) (lf 1098983322371915796) (lf 1499191) (lf 1499191)) (node (lf 68725718605853) (lf 7969660049559096819724) (lf 68725718605853) (lf 68725718605853)) (lf 1153060609204125884)) (node (node (lf 450583) (lf 119859250413626) (lf 450583) (lf 450583)) (node (lf 516155) (lf 1098976173398679602) (lf 516155) (lf 516155)) (node (lf 1908965) (lf 7969939277134040809492) (lf 1908965) (lf 1908965)) (lf 3424537)) (node (node (lf 1826977) (lf 8265105228598277226574) (lf 1826977) (lf 1826977)) (node (lf 1695823) (lf 1004421477447696454) (lf 1695823) (lf 1695823)) (node (lf 16175194319) (lf 846777892263657528) (lf 16175194319) (lf 16175194319)) (lf 3162451))) (node (node (node (lf 1105927) (lf 8855401004873196158992) (lf 1105927) (lf 1105927)) (node (lf 15772016811) (lf 1004418175020449804) (lf 15772016811) (lf 15772016811)) (node (lf 135804250415303) (lf 6789068426640514777096) (lf 135804250415303) (lf 135804250415303)) (lf 141303956283609)) (node (node (lf 13892706443) (lf 8855401018067335692328) (lf 13892706443) (lf 13892706443)) (node (lf 66524816023607) (lf 945847187588923430) (lf 66524816023607) (lf 66524816023607)) (node (lf 1135030266232520860) (lf 7674728317161321299980) (lf 1135030266232520860) (lf 1135030266232520860)) (lf 2056383)) (node (node (lf 10330573028833030733832) (lf 123159664394326) (lf 10330573028833030733832) (lf 10330573028833030733832)) (node (lf 9445602264933595545760) (lf 1004423675531460664) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 16577781959) (lf 7674674288259443916838) (lf 16577781959) (lf 16577781959)) (lf 3244331)) (node (node (lf 270353) (lf 122604942254092) (lf 270353) (lf 270353)) (node (lf 8781650092566125297806) (lf 1004421477716131914) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 132507192074449) (lf 9002920936257845018680) (lf 132507192074449) (lf 132507192074449)) (lf 3228003))) (node (node (node (lf 1140924421) (lf 1277980) (lf 1140924421) (lf 1140924421)) (node (lf 855780147877691534) (lf 1004393986301149204) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 794713) (lf 7969759126551875895304) (lf 794713) (lf 794713)) (lf 8389615707)) (node (node (lf 114909770817677) (lf 8043618181331607306286) (lf 114909770817677) (lf 114909770817677)) (node (lf 33539064487979) (lf 1004406082405629994) (lf 33539064487979) (lf 33539064487979)) (node (lf 123709890961569) (lf 9002776801278559600660) (lf 123709890961569) (lf 123709890961569)) (lf 8657969249)) (node (node (lf 8043618171440365453450) (lf 119859653066816) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 126458200178887) (lf 122608163848252) (lf 126458200178887) (lf 126458200178887)) (node (lf 132506789388457) (lf 1098969576329019430) (lf 132506789388457) (lf 132506789388457)) (lf 3522875)) (node (node (lf 1368103) (lf 891817738707189768) (lf 1368103) (lf 1368103)) (node (lf 16175079633) (lf 990906273606893648) (lf 16175079633) (lf 16175079633)) (node (lf 16577880275) (lf 9002893916859104002108) (lf 16577880275) (lf 16577880275)) (lf 3277173))) (node (node (node (lf 5033385995) (lf 8265123215508996046876) (lf 5033385995) (lf 5033385995)) (node (lf 1369155862459121680) (lf 909808494965243924) (lf 1369155862459121680) (lf 1369155862459121680)) (node (lf 121510733373595) (lf 8117450172732132589576) (lf 121510733373595) (lf 121510733373595)) (lf 68727329235005)) (node (node (lf 14161191059) (lf 9150593962542034059310) (lf 14161191059) (lf 14161191059)) (node (lf 35738222026781) (lf 105014769844266) (lf 35738222026781) (lf 35738222026781)) (node (lf 1892581) (lf 7453331363877431509012) (lf 1892581) (lf 1892581)) (lf 3219847)) (node (node (lf 6936696433977169445004) (lf 123159127523406) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 1053962173398212746) (lf 990899676537126980) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 16846250187) (lf 1098971775352274986) (lf 16846250187) (lf 16846250187)) (lf 3227975)) (node (node (lf 1035927981531660455) (lf 1044940126038065160) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 119861130453138) (lf 122609640243282) (lf 119861130453138) (lf 119861130453138)) (node (lf 138554908754148) (lf 9003002007648207601732) (lf 138554908754148) (lf 138554908754148)) (lf 7084252365015470014480))))) (node (node (node (node (node (lf 90119) (lf 7084306408210998558736) (lf 90119) (lf 90119)) (node (lf 3825541159) (lf 122604674187272) (lf 3825541159) (lf 3825541159)) (node (lf 5973368901) (lf 1004423677678944344) (lf 5973368901) (lf 5973368901)) (node (lf 7986667575) (lf 945870278205522000) (lf 7986667575) (lf 7986667575))) (node (node (lf 11476885643) (lf 6862972514117985091624) (lf 11476885643) (lf 11476885643)) (node (lf 1378164161762451474) (lf 1004418175557320724) (lf 1378164161762451474) (lf 1378164161762451474)) (node (lf 9224371956933029675210) (lf 8560235080896750436360) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 139105067245757)) (node (node (lf 14161436819) (lf 1490998) (lf 14161436819) (lf 14161436819)) (node (lf 12953559227) (lf 882810542271004722) (lf 12953559227) (lf 12953559227)) (node (lf 1990891) (lf 8560136008302017871892) (lf 1990891) (lf 1990891)) (lf 3178761)) (node (node (lf 8117414157133615890572) (lf 123159664394326) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 13624713357) (lf 107764958199876) (lf 13624713357) (lf 13624713357)) (node (lf 13429788193594314408036) (lf 9002893911361545863218) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3195211))) (node (node (node (lf 4630683653) (lf 8855256889685120040976) (lf 4630683653) (lf 4630683653)) (node (lf 12416524425) (lf 882810539720867852) (lf 12416524425) (lf 12416524425)) (node (lf 6241689621) (lf 127550597431391) (lf 6241689621) (lf 6241689621)) (lf 113643749955258445950812216)) (node (node (lf 10537246853) (lf 105564391079976) (lf 10537246853) (lf 10537246853)) (node (lf 93696104730989123407757334) (lf 860288695038050342) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 12839492374438441861148) (lf 7969759128750899150860) (lf 12839492374438441861148) (lf 12839492374438441861148)) (lf 974959)) (node (node (lf 12282159239) (lf 131954281152576) (lf 12282159239) (lf 12282159239)) (node (lf 1564855) (lf 891817741928415288) (lf 1564855) (lf 1564855)) (node (lf 7986815079) (lf 972858890620960788) (lf 7986815079) (lf 7986815079)) (lf 3522845)) (node (node (lf 1237135) (lf 9298140911126400680014) (lf 1237135) (lf 1237135)) (node (lf 100949364644900102929432590) (lf 108858899685446) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16040911023) (lf 8117450199120411656248) (lf 16040911023) (lf 16040911023)) (lf 3277149))) (node (node (node (lf 10134560903) (lf 92369446043676) (lf 10134560903) (lf 10134560903)) (node (lf 1548459) (lf 1004423672578670604) (lf 1548459) (lf 1548459)) (node (lf 8191327264458147414166) (lf 8559955857719852957704) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 141303956185305)) (node (node (lf 1187857) (lf 102266258800686) (lf 1187857) (lf 1187857)) (node (lf 8120639529) (lf 990896932522786854) (lf 8120639529) (lf 8120639529)) (node (lf 778319) (lf 972854492574449676) (lf 778319) (lf 778319)) (lf 1958079)) (node (node (lf 3959644179) (lf 138554572243056) (lf 3959644179) (lf 3959644179)) (node (lf 15302434948) (lf 882810542942093372) (lf 15302434948) (lf 15302434948)) (node (lf 66528037642343) (lf 7748515307749944885286) (lf 66528037642343) (lf 66528037642343)) (lf 3309873)) (node (node (lf 6510092321) (lf 1004384089891045384) (lf 6510092321) (lf 6510092321)) (node (lf 53331750412305) (lf 1044957722653294666) (lf 53331750412305) (lf 53331750412305)) (node (lf 140753663541456) (lf 7969939296925250109496) (lf 140753663541456) (lf 140753663541456)) (lf 3228009))) (node (node (node (lf 79174032212100) (lf 7084369465202851627036) (lf 79174032212100) (lf 79174032212100)) (node (lf 3154452497) (lf 828743699524943892) (lf 3154452497) (lf 3154452497)) (node (lf 15034163414) (lf 7453313342881852227592) (lf 15034163414) (lf 15034163414)) (lf 16980598971)) (node (node (lf 936836693155233932) (lf 8855301942174068244526) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 103916399648939) (lf 909820589593149482) (lf 103916399648939) (lf 103916399648939)) (node (lf 9445746397716005191888) (lf 7305739396888977145876) (lf 9445746397716005191888) (lf 9445746397716005191888)) (lf 17249050849)) (node (node (lf 51129237020685) (lf 7896134310629814681664) (lf 51129237020685) (lf 51129237020685)) (node (lf 1663051) (lf 909834889686761540) (lf 1663051) (lf 1663051)) (node (lf 1117020816129425576) (lf 7969822195638356869162) (lf 1117020816129425576) (lf 1117020816129425576)) (lf 3440961)) (node (node (lf 10847144912193109426215) (lf 1004413776705437704) (lf 10847144912193109426215) (lf 10847144912193109426215)) (node (lf 6107619411) (lf 114356457824336) (lf 6107619411) (lf 6107619411)) (node (lf 9224480056519836713138) (lf 7674755369545411149892) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 3539321)))) (node (node (node (node (lf 1138821) (lf 7084333429808762830864) (lf 1138821) (lf 1138821)) (node (lf 57728185999399) (lf 666609717040283660) (lf 57728185999399) (lf 57728185999399)) (node (lf 7852499027) (lf 118754504335448) (lf 7852499027) (lf 7852499027)) (node (lf 16712130743) (lf 8117540285406610391122) (lf 16712130743) (lf 16712130743))) (node (node (lf 1155085) (lf 100066832859176) (lf 1155085) (lf 1155085)) (node (lf 133602945163411) (lf 990873288258060308) (lf 133602945163411) (lf 133602945163411)) (node (lf 9224371956382669815962) (lf 972852293551194120) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 141304224522429)) (node (node (lf 85771907383428) (lf 131953610063926) (lf 85771907383428) (lf 85771907383428)) (node (lf 139100906021021) (lf 936846585403932722) (lf 139100906021021) (lf 139100906021021)) (node (lf 7852597349) (lf 7748515297854340235284) (lf 7852597349) (lf 7852597349)) (lf 3326217)) (node (node (lf 188431) (lf 136354072559706) (lf 188431) (lf 188431)) (node (lf 14832771213) (lf 1098986069003329604) (lf 14832771213) (lf 14832771213)) (node (lf 1639378441600868452) (lf 9003001997752602951730) (lf 1639378441600868452) (lf 1639378441600868452)) (lf 3359055))) (node (node (node (lf 13221568645) (lf 113259361976336) (lf 13221568645) (lf 13221568645)) (node (lf 1044936279962468488) (lf 891789698409218060) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 48934106587207) (lf 134153237332076) (lf 48934106587207) (lf 48934106587207)) (lf 136905775554793)) (node (node (lf 5301739535) (lf 113260972589096) (lf 5301739535) (lf 5301739535)) (node (lf 7010591510958326464662) (lf 882810541465698342) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 16980353243) (lf 7674674273965792755724) (lf 16980353243) (lf 16980353243)) (lf 2105591)) (node (node (lf 3825393673) (lf 1753174) (lf 3825393673) (lf 3825393673)) (node (lf 4362575905) (lf 936849883938816056) (lf 4362575905) (lf 4362575905)) (node (lf 6912794663) (lf 1098959680724369428) (lf 6912794663) (lf 6912794663)) (lf 3522847)) (node (node (lf 1826959) (lf 8855419057754612645974) (lf 1826959) (lf 1826959)) (node (lf 114912858267791) (lf 936859785985917002) (lf 114912858267791) (lf 114912858267791)) (node (lf 62129856946281) (lf 7453376419664914595896) (lf 62129856946281) (lf 62129856946281)) (lf 3440993))) (node (node (node (lf 13355835527) (lf 95667980976156) (lf 13355835527) (lf 13355835527)) (node (lf 12617859212) (lf 105012756578316) (lf 12617859212) (lf 12617859212)) (node (lf 1777753) (lf 7748380183268449107976) (lf 1777753) (lf 1777753)) (lf 9445854497302812360920)) (node (node (lf 5435957261) (lf 123156980039726) (lf 5435957261) (lf 5435957261)) (node (lf 136902151184553) (lf 1044957720237375526) (lf 136902151184553) (lf 136902151184553)) (node (lf 1827023) (lf 7231871355800711905300) (lf 1827023) (lf 1827023)) (lf 8658067577)) (node (node (lf 12550643867) (lf 117659958689846) (lf 12550643867) (lf 12550643867)) (node (lf 1468229558850871302) (lf 936852082962071612) (lf 1468229558850871302) (lf 1468229558850871302)) (node (lf 13282196222757368004648) (lf 7969930279830390702118) (lf 13282196222757368004648) (lf 13282196222757368004648)) (lf 3359031)) (node (node (lf 12953329809) (lf 860285394489851912) (lf 12953329809) (lf 12953329809)) (node (lf 1513262256791076880) (lf 1098989367538212938) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 7852679251) (lf 8560262128882793775160) (lf 7852679251) (lf 7852679251)) (lf 3195245))) (node (node (node (lf 92368641532036) (lf 119857237147676) (lf 92368641532036) (lf 92368641532036)) (node (lf 7583686673) (lf 846758100181942292) (lf 7583686673) (lf 7583686673)) (node (lf 1794139) (lf 828737105475076104) (lf 1794139) (lf 1794139)) (lf 16846250171)) (node (node (lf 5570207763) (lf 131953073193006) (lf 5570207763) (lf 5570207763)) (node (lf 138001260109995) (lf 945849386612178986) (lf 138001260109995) (lf 138001260109995)) (node (lf 9445746397715736690848) (lf 7969822183543728963604) (lf 9445746397715736690848) (lf 9445746397715736690848)) (lf 17249018049)) (node (node (lf 85837127663781805736280076) (lf 8855419045659984740416) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1486246157188947978) (lf 936856481008582724) (lf 1486246157188947978) (lf 1486246157188947978)) (node (lf 7449976939) (lf 7674728333653995716650) (lf 7449976939) (lf 7449976939)) (lf 3178821)) (node (node (lf 96218610196615) (lf 945830694914506760) (lf 96218610196615) (lf 96218610196615)) (node (lf 63228026183699) (lf 972892974609006674) (lf 63228026183699) (lf 63228026183699)) (node (lf 13724936103172250681444) (lf 9002947964452679057476) (lf 13724936103172250681444) (lf 13724936103172250681444)) (lf 3416479)))) (node (node (node (node (lf 1204363) (lf 102264245534736) (lf 1204363) (lf 1204363)) (node (lf 7046766601) (lf 1004393985764278284) (lf 7046766601) (lf 7046766601)) (node (lf 7852417045) (lf 1099000919121363032) (lf 7852417045) (lf 7852417045)) (node (lf 16577781943) (lf 1044953868054364248) (lf 16577781943) (lf 16577781943))) (node (node (lf 1206980094371930116) (lf 123156577386536) (lf 1206980094371930116) (lf 1206980094371930116)) (node (lf 133053122240658) (lf 105013293449236) (lf 133053122240658) (lf 133053122240658)) (node (lf 53332555816989) (lf 6789068428839538032652) (lf 53332555816989) (lf 53332555816989)) (lf 9445872513900345000124)) (node (node (lf 85771907383428) (lf 1523770) (lf 85771907383428) (lf 85771907383428)) (node (lf 16980091037) (lf 1044957721042681906) (lf 16980091037) (lf 16980091037)) (node (lf 7852564549) (lf 9002893894868871446548) (lf 7852564549) (lf 7852564549)) (lf 3293453)) (node (node (lf 1319063) (lf 138553498501216) (lf 1319063) (lf 1319063)) (node (lf 120960239353996) (lf 936857580520210502) (lf 120960239353996) (lf 120960239353996)) (node (lf 7449731119) (lf 7969840217733447778360) (lf 7449731119) (lf 7449731119)) (lf 3244369))) (node (node (node (lf 1220741) (lf 136349106503696) (lf 1220741) (lf 1220741)) (node (lf 1342130966965346314) (lf 1004413776973873164) (lf 1342130966965346314) (lf 1342130966965346314)) (node (lf 119311441748167) (lf 6789032397843495747592) (lf 119311441748167) (lf 119311441748167)) (lf 136905775456441)) (node (node (lf 11745239183) (lf 136350717116456) (lf 11745239183) (lf 11745239183)) (node (lf 9076653868811560468630) (lf 909832139229970470) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15101304989) (lf 828739304498331660) (lf 15101304989) (lf 15101304989)) (lf 2056439)) (node (node (lf 5973155849) (lf 2031736) (lf 5973155849) (lf 5973155849)) (node (lf 141300197728441) (lf 972882535221231672) (lf 141300197728441) (lf 141300197728441)) (node (lf 15638257831) (lf 6936804525309719674918) (lf 15638257831) (lf 15638257831)) (lf 3309863)) (node (node (lf 2214830097) (lf 8855446081551400173658) (lf 2214830097) (lf 2214830097)) (node (lf 131405532684431) (lf 1004418179181199434) (lf 131405532684431) (lf 131405532684431)) (node (lf 7584194665) (lf 8117477220718175928376) (lf 7584194665) (lf 7584194665)) (lf 3539297))) (node (node (node (lf 7305658333200028598407) (lf 100066027552796) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 7449468967) (lf 1099000914021089292) (lf 7449468967) (lf 7449468967)) (node (lf 6510288983) (lf 6789167505832317108232) (lf 6510288983) (lf 6510288983)) (lf 9445854497302006923448)) (node (node (lf 114908697059469) (lf 100067235512366) (lf 114908697059469) (lf 114908697059469)) (node (lf 136351858475176) (lf 1098983323579875366) (lf 136351858475176) (lf 136351858475176)) (node (lf 106390194929471084095471648) (lf 6789167512429386874900) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (lf 8658034801)) (node (node (lf 12550627467) (lf 9150566947541339553850) (lf 12550627467) (lf 12550627467)) (node (lf 118211393151111) (lf 990895278490615868) (lf 118211393151111) (lf 118211393151111)) (node (lf 132506789404841) (lf 8560262118987189125158) (lf 132506789404841) (lf 132506789404841)) (lf 3359035)) (node (node (lf 1384581) (lf 882810539452432392) (lf 1384581) (lf 1384581)) (node (lf 16174948559) (lf 972891875097378896) (lf 16174948559) (lf 16174948559)) (node (lf 16846332147) (lf 1098979471933669432) (lf 16846332147) (lf 16846332147)) (lf 3342701))) (node (node (node (lf 2885787659) (lf 8043708243428550230044) (lf 2885787659) (lf 2885787659)) (node (lf 7583834129) (lf 1004410478975811604) (lf 7583834129) (lf 7583834129)) (node (lf 121510733439179) (lf 7674728314962298044424) (lf 121510733439179) (lf 121510733439179)) (lf 68727732019293)) (node (node (lf 10134659219) (lf 8855419035764380090414) (lf 10134659219) (lf 10134659219)) (node (lf 9224227824150619963546) (lf 1004423674591936554) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 942183) (lf 9002839851673342902292) (lf 942183) (lf 942183)) (lf 9482761497348356702400)) (node (node (lf 121506840682645) (lf 9298239982621621616704) (lf 121506840682645) (lf 121506840682645)) (node (lf 15772377291) (lf 1004418178778546244) (lf 15772377291) (lf 15772377291)) (node (lf 7181262891) (lf 7969930282029413957674) (lf 7181262891) (lf 7181262891)) (lf 3342661)) (node (node (lf 100617059360903) (lf 1004421473286946824) (lf 100617059360903) (lf 100617059360903)) (node (lf 133605092909203) (lf 1044950569250971730) (lf 133605092909203) (lf 133605092909203)) (node (lf 1135043461982863588) (lf 8117540277710028996676) (lf 1135043461982863588) (lf 1135043461982863588)) (lf 3506559)))) (node (node (node (node (lf 1409359877) (lf 131951059927056) (lf 1409359877) (lf 1409359877)) (node (lf 15637749927) (lf 1004400582834143244) (lf 15637749927) (lf 15637749927)) (node (lf 7852466245) (lf 122610311331932) (lf 7852466245) (lf 7852466245)) (lf 66528306077753)) (node (node (lf 9731940485) (lf 9150404808059149271080) (lf 9731940485) (lf 9731940485)) (node (lf 31339772796967) (lf 1098959680724262932) (lf 31339772796967) (lf 31339772796967)) (node (lf 8389402717) (lf 9002677717688710758412) (lf 8389402717) (lf 8389402717)) (lf 1056887)) (node (node (lf 712727) (lf 131953878499386) (lf 712727) (lf 712727)) (node (lf 516151) (lf 1099000916571226162) (lf 516151) (lf 516151)) (node (lf 16443547845) (lf 8117513229723985657876) (lf 16443547845) (lf 16443547845)) (lf 3490073)) (node (node (lf 1269911) (lf 9298122896727891165262) (lf 1269911) (lf 1269911)) (node (lf 44535523139655) (lf 990900776048754758) (lf 44535523139655) (lf 44535523139655)) (node (lf 16175194287) (lf 7453367412465659838520) (lf 16175194287) (lf 16175194287)) (lf 3195219))) (node (node (node (lf 2617319431) (lf 8855419019271705673744) (lf 2617319431) (lf 2617319431)) (node (lf 12550758539) (lf 972882532268441612) (lf 12550758539) (lf 12550758539)) (node (lf 119311441649815) (lf 6936642379230459625480) (lf 119311441649815) (lf 119311441649815)) (lf 141303956283577)) (node (node (lf 11745222791) (lf 8855446054063609479208) (lf 11745222791) (lf 11745222791)) (node (lf 3825655849) (lf 1004418176765280294) (lf 3825655849) (lf 3825655849)) (node (lf 1826911) (lf 7969876222341210996748) (lf 1826911) (lf 1826911)) (lf 2023663)) (node (node (lf 1269787) (lf 123159932829786) (lf 1269787) (lf 1269787)) (node (lf 1153027620231151776) (lf 1044957721445335096) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 16577781927) (lf 7969822193439333613606) (lf 16577781927) (lf 16577781927)) (lf 3309867)) (node (node (lf 532513) (lf 860264503768612872) (lf 532513) (lf 532513)) (node (lf 8781650092566125265038) (lf 990902975072010314) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 141303419314385) (lf 7748569360841078079544) (lf 141303419314385) (lf 141303419314385)) (lf 3309923))) (node (node (node (lf 9740061023700435124228) (lf 113260167282716) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 1071961176664260774) (lf 860280997248581652) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 991321) (lf 7969795155348894924808) (lf 991321) (lf 991321)) (lf 8389615675)) (node (node (lf 114909770817673) (lf 8264979110216524578862) (lf 114909770817673) (lf 114909770817673)) (node (lf 32439015923739) (lf 882810541734133802) (lf 32439015923739) (lf 32439015923739)) (node (lf 141302345474257) (lf 6936777493816350752788) (lf 141302345474257) (lf 141302345474257)) (lf 8657969217)) (node (node (lf 1286173) (lf 123158187999296) (lf 1286173) (lf 1286173)) (node (lf 117661570228358) (lf 1099000917242314812) (lf 117661570228358) (lf 117661570228358)) (node (lf 136904835899561) (lf 9002812842170206535722) (lf 136904835899561) (lf 136904835899561)) (lf 3326269)) (node (node (lf 30239724216359) (lf 891787499385962504) (lf 30239724216359) (lf 30239724216359)) (node (lf 15101206673) (lf 1004423677142073424) (lf 15101206673) (lf 15101206673)) (node (lf 16577880243) (lf 7969930291925018607676) (lf 16577880243) (lf 16577880243)) (lf 3252619))) (node (node (node (lf 5033517067) (lf 9298140883638609985564) (lf 5033517067) (lf 5033517067)) (node (lf 1369155863667130384) (lf 1004413777510744084) (lf 1369155863667130384) (lf 1369155863667130384)) (node (lf 138003407855819) (lf 8560172030501967134728) (lf 138003407855819) (lf 138003407855819)) (lf 68726792364093)) (node (node (lf 12013723795) (lf 9298167915131978907694) (lf 12013723795) (lf 12013723795)) (node (lf 68723839311931) (lf 93465736896554) (lf 68723839311931) (lf 68723839311931)) (node (lf 1925349) (lf 7674692292762348781588) (lf 1925349) (lf 1925349)) (lf 3227907)) (node (node (lf 8117288054694580748428) (lf 131955220676686) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 14027415749) (lf 1004423676336767044) (lf 14027415749) (lf 14027415749)) (node (lf 16846250155) (lf 7969822200036403380274) (lf 16846250155) (lf 16846250155)) (lf 3260743)) (node (node (lf 1035923583082487942) (lf 1044909887320743944) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 133055269986450) (lf 1098993770618060882) (lf 133055269986450) (lf 133055269986450)) (node (lf 138555110105316) (lf 1044942872938086468) (lf 138555110105316) (lf 138555110105316)) (lf 85771570872336))))))
set_option maxRecDepth 524288 in
private def p25637 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x41c1ff494d8b02142217ac32505e922ae016804900c9227e45582c30576227a455c8ab057e253278bc0fd08013c5626684c908d13c4e26584cd07f53c4629f853b0d953c3e07e83fe9e1b199c17a4f0b8aea371a757c6e51d5d3c26374833c9e0f1f24386c7a90e193c1615a812700d53c0e29a83609e0314dc0fe42f7864a0bda77fc3250cce0bda77ec1c90142039a131c32904c53bee19181cb06713be6288854e9def200c403826d10153bd612f8ef38b4e168c2844ef180ee08da777ceef026e04cc64b4eef996204c464e43418dea0d02776c21b0566080a1d5c37d07560e6a494c0cf01a630da488c929120a0b14488492985760b044944eeb864a175c2ed82f89c9315dc7248ee980fe08da3bac7a90ee93b9e291803b03b53b9629085f69dc71a442fc4ee18a0614143394e358a8238d276fc45b09a93b7619186f503a60cf276dc6f503a60cfa76cc3151daf1ba419f46d58daa0cca76ac1cf067d3b4e28a83448df701dc37d4e538a26394a768cec10dc61b2a767c4cf099a0d9275fc1d11d7d13be37a84ee997f18dc32486ca993701fc11a474b8fd21d2a075ccbf0266326a072c0eb03320392766c03703b5203e1348273101d13be26481d309dd3b2e0838402854b0c7c1524ec98e121dc2763c02106893b1602780c306c90a3e00c8e39051e0aca761c7ad0e471fbc3914ec18cc619842844ebf816e03a275ec5790b553aee19186ef05960d0275cc32306813ade0e780ea877b133c06183bc9d6b1da43d9c7b50f653ace18986949d6300c473680189d5f16643654eab89960c9433886ca9d37074c1a04e8f8bca041c14b4e85816e374e0e780e0830f1754284860b0bf506160c28195030d371e27d8eab0b191f46297804306a11c263f5870880d3036c03447398b3e171a173c2e70a3a373a380c5731b690b9e1738c6b0a4636946e387391b6a142c6e883450ee61c043e886598ae63a3232ac6590d5e19526e3c0211d351ce639c8e9a9aff199434947398a421ce46e94785806e045a39cc42b084a104c6778dcd1b8e03f474747318cf2163237dc01d019a0242173c2e71d3513de3bc876e85cf1cc41738cb10102359c2908dd30a163a143b786fb0e7214846e987850ba235fc27c873100e2005c2808eae85cf14846e987850ba235fc27c84f70e6201c400b850b0a023a143b786fb0e720b9c6b38eaf846e3a4e16d829885cf00941734e8f8a02104c74947859ba21cc42908dd30a16148c6d28e850ede1bec3c28db50116020c6b38cb1004a3a3a3c2c5730e6201c4009850b0f0a1ee41b6839d1d5e36c429484fa9d5f13f41b04ead89f63aae3e687e90f713aa61c28db49d4f16d4752c5730b111cc639885211ba600b400c85231b4a10ac677841301fa371a74ec5750b11394633d858a9c9700b403347319d3a37443988d970a463694012824d19611cc60248d3f0416142c2908dd3007a012469f804b1b6214a400a8e9d1d4a359c2ba867b0e621bec72547318aea000c28087310e721d2c0f582371ca20a7416d829b1afd3a9674e85231b4a00941248cb09d3b3a746b385231b4a012c6d88529002a142c6e883450ee61c043e885211ba60b9c2b98db5048e365c33d858b0b6a37041c084251b990b9e28583450ede1bec3dc8dd109f63a8c2e8867b1afe0b9c6cb4e9d809234fc2918da51ba2012c6d88529007a14846e9850b0aea3a742ba824d1b2e19ec2db820b04a6161c0f48e3f0f993a8e1a2858d1d431dcc74fc7df0fa13a766588077068a1dbc37d873904a608d274dc5231b493a660af8110869f14a4020834e9d2f186409582b29d2b032c04842e78a020b9c14c4e939b8e11dc2004e918f0a1fa43b74e8f9ba215d42918da50a3a373c1a287730e021f44746c5b70b113a2e009800f00cd3a26009800f1d0f036c0334e85885633bc00b800f068a10940128dcd196205e40884e838c3204ac2244e818c5e18ec3654e7f82ce025a73ec71f0f6a1f9273dc3d71cf316742e34e778332065c13186bf056904662cf826282271994245406f82320044089406d80de00340364e75899213ba739c6350c8e1b2a156c53704460ab42c7c0510401162e2c784f30b15172e736810e8b8b171435885ca9ce315cc2c64e6f8a1216ac2eb86ca9cdb03e407b81b09cbb397439843bd8b520ef2130c32904c11a7626785a907811a6e34d86ad0d3939ae0018e4e9cd3133c1de47818f521e02733c52300360d1a3c5c78b0e7139963f487848ef31bec3bc4e638002398629581e89ca300147284e5f8ef239763f487c29cb71fa439c4e598ef61e1a72bc0031cab15d411a4e538cf616323e2c0010a520d3a37ec6fd0f89394616e85d105111dee37e877a9c9f15cc1b64e4d8f121f7c3d04e4b8f9a1632724c36d1c8f1c1439f4e458b1a390e3c2878b8fd21f32399c7eb0e650976194825c8e0b1c143c54e418e661fac39d4e3f8fd21cc239ec7df0e7938f607e81168e371f6c38d4e3b824a04a400c4e39824e048c00c433f86460cfa71bc66502a2122a71ac055040117fe0308063003117e62ff85010bf138ce71984050832368a719cda5081a371a718c0fb0bb60a5a717c197033e060a716c1990342060a715c2a905a938a635a86ad047e0bda713c04d00a206c2712c6b30d5a056c2454e238062045a710c4070832347a70fc1c70665) (q (ReplayFast.packedGroup 6 0x1a027edc0fb05253bd6095844a8d03117426a8ef50d013f661888eda9faf02ec1314fd58186098a7e8c3711fa13f4e14785088deb1bd42764fd18d5a1ac42468fcf834239a24abc65f0cba255a7e6c2c91d723f0635786b11f813f2e1838eda8eb71c943ad47218e3a1c827e4c51106893f1e0ff82b48fe31fc43404fc5847609827bdc1ed04be097435f8f7a9f870e042474fc183da098c7bdc1a7056938960ad8f7b1c493efe2a0805506c53dfe1838f7e9f7b08e4790c0c31e413eee0128fb9868a3ede0488fb58e321dda7d9c54f1f631bf43b84faf80b207742a2822e9f5b1af434c4f79839a3de26edcde31a0610ac6ed4fab834203a27aac6651ea904f60dd845d021a04f44b74fa981f604527d3c4ff0a0e17ea7d0c23f1f413e967d18f450b893e8e11585c49eb71b9c7ad4f818a3a08a47664f7f9f0208e419f819503323dfa7d0c28b00313e7e28e85668297052c0a685fe9daf050c76b4f7d8296053400c4ed786023df23f1c1cf1dad04f63f1813c9f3b1abc35b86989f3716347ccc7190fad3e5e10f8f3c9f2b18443654f938b2e0e922efc5df0d953e46379833e9f1f1ac41314f8d8ed23e2e3d984d89f13009404a4f878afe09127c2c5d50bf53e0e0db84d70b2b0c042ca44d789461b4c26b4f8184721ab435882f703423d9a7bfcf670d720bda7bec65f05c93dee74782f49ef31bc42764f778a3e0d1a7bac6f11dd93dce33281511ea93dc626c87e302753dbe37e87ce9edb018c04f80e49ecb38e415a47f781620e9a3e0c671091d1a0e04f8099003118167b2844c8b2b197c0a1831d09461b4c0dd84c10f561eb43ab87230f820b94171816d02de1a0c34087f700ee15d42e880ed0b121f3472d874b0e5e08d414386050b2a1eea7b5c66b02a60a4417c4f69816e3d9e11c82609ecb3a3c17c4f6386fa0e523f8c7270fe13bf605b8efc9ec301240ff4f5f83fe0ada7aec53703fd3d6e0e684b909d93d6625a84ec9ddb07347764f5782a212327aac37109193d4e086816c9ea302940734f4f816e09827a6c02d03b53d2e75a84d69e9314642b34f47814a0e6a7a2c02d1d5d3d0e2cf82609e4316a41304f05805a01aa77ac7c10f590d0619183409ddb12dc2764edf806e3abe28e81da9d371c0c3d54045808a011c0d84e7f80161caa73bc1930f79392600980649c3f16742e04c9b8da6227e25184d49137167c12f475d8eba1eda407c1070bca0a623fcc00d002a045a3fbc6810a261a0a3faceed03fd0a3e193828e8fe70c9c78247ef86523bd23f6cd471e411fae36c8ede8fd3008c73f47318a261cc2178c32505e11f7e3318eae8fbb01fc72447db9136227a36ac275101d0c6e18d86d48fb315dc64d47b58de6171a3d4c19b1ced1db63788e9a80d300a403444d78982135a153c31f054d1dae18d8e1e86670c6c19943a5898e0e92394c76d0e511d863b6876a8ebb1db43ae41938f6a064a392c7b50e491c7e3da871e82931d840a4475f8ec21d7a3a4c7610e911c663b087188e1f1d84387400b8f52002a3ccc7a90f311c5e3d487168f231f6c3c847c18fde1fb23acc7ef0eb11eee3fa87ba8e071fd4381478f8fea1e3a3abc7f50ead1d3e3fa874e8f7f1f643ee47a78fb21e9a3cbc7df0f2d1e263ef87888e8b1f7c3a247158fbe1c523cac7eb0f291d0e3f587428e5f1fa439746f98fd21be23cec7e90f391aae3fc86aa8f7b1fdc35547bb8fe61aaa27dc7bd09f51ee63dd84fa8e5f1ee427d472d8f8213ea395c7bf09f5064e39681928e531cbc0c947218e56064a381c72903250526390814880171c0c00546ff8dfe002a37cc6f900153d061be83a907350b8e18e82e285cb0c741724435898a10d21d3c4c7074d135626084d489a713042694e2188423882714c1c71c51044e2658112915708744554f0986463c221a0c1d306813c361928f0c9dd315dc7744ecb8bca3b2a08cc32902313cfe28d83469c6f12cc71b425f8652097a1e0c4cf0781121e26584868777133c1dd43b9899e0ee21dfc4cf077d0ac619382b0856b0c9c15a42b7864e0ada17cc32505f10bce19282f2889b1334226444b899a112a224c4cd08910abe19382ae85670c9c1594445899a1112223c4cd088d0cee191833a867b0c8c19e433986460ce2275c4c909d5123e265848e8917132c245448989961222246c4cb091913a626484e889cf132427344ed899213b279ec5211d993b660e58ed89d0713347414e97864e3a5a79dc5190bed3ce609c87e38f5e1c763f1871c9e6f097405f80b700c93cd628285f68f471ed43d147538fc61d4a799c59f0b850bc611c82f09e63053c0be4d4b83f607f400684fd03b5333e6678d4a9e5f14fc29b865086cb01542a08364817702fc05d80189c53130437084d49be3055c7144d479a8e1024211841f1a1d351e6a38417082634426a3cd1d085637c2668ccd105860aec44e4cd192920afc4534ccf999e33442158d46999f105c2098cce9e5b105c6f94f2b8db2116c250896f03761edc0b687278eda1c9a26cc4c109b13ca601783469e4f14dc2b34f258b3616642844f238f5e1f863f187e092df13040dd84a109a9226e16382c50582226a4b6c96d07ce25ba790cd171bf6102c6fa4f1f9a5637f420a8e129e3b1abc35b86929e33179478c4d538dca1a526a5ccd51aa610546a54f1b9542300420a8b909e33) (ReplayFast.packedGroup 6 0x418a837cad116c214a4102906b0a9a16dc5c3506d95a22e8c83489fd008200840d6819b06520c8c7c58bc3184a15cc1a287770ee61c3c74f82490b12292407086d520c541ae8358b810a2a3092835c50d0a222e1a834c21d203d419e0bd81109cfb39f409c506588ee0fea81dd03b1245418e065805ea0c30c9416e8916a0bf141c2fb505d8bb23c3a169c32706460b4a14dc325064e0ca40fd81fd002a0a6a82cc2950526141400a8202a09f0c941938b8d05be2c1a040c0810489413603b8090a08f1bf42a6502b95a20c9c19485250a52080c02489dca0531dd47634f8b864a0ca4795c58101160912778c5b70a993ba62ba872e95af086c76647559f161d5214dc50505352b4619383290a8201541014acb8a520d2a563c5b50b112b0621b8ab780960d8a557c07f0aee0dba555c4db08cd2a9e0258e86954b003c1224aa38bb217d252cc325064e284e08385e50535272626d846c922b00e479f403b8076219629183468fa700ec1a342338466006c81587d3045627240108f3f155d1f4e56586c70d6a0c8c3e98ad10b8616dc49347d3864e0c9448a8fdb154a2b2c36386b515a2170c2db891f10ca1f4c124824d205121961938865121d2456565823320561b1c35a83270646296400f8ad10b8627242db890f044e249c432c2bb154d08ce19286c70d6a0c8c1198ad114262aac48a88651596170c55185b7124e247c05082fd10c521961198a59205608a41158865154d2a8e56886c70d6a0ca41918acb0b86411a509c233049a2452495c92704d6234248ac7d3154e2b4481586c70d6a0c9c191891504562b2c2e185b71243243c15d8926922b1f4c5538a5910cb04c44e447d394262b4481586c7035a1ad40cd8227045227240708acb0b86032c2db881e8f7f143474642df8bb60a52119cad1158208cc56b83250d7a1ad419182df15561a5433d892b10ca17be17e892085bf08cc56b851315820c9c1928fdb154a042c35e86b506460bec18c86750d262adc1268aa3142615d403b858d0f9a1f5472d8717046a02444a9826b0cea144c2ba858d0fa61efc2e88323122a0b7c2f78f2b096a249248ac575064a0ca41918915118e3bc41368e5b0f9a161a560cad1064e0c947ed8aa504662adc551815f15ae15d4560824d02f6284c56380770e623e6404a4ac195ae1af419286b515561a5433d82dd12412ade56b902b0d7a1b1c35a83290646091c5688695155619ec49588d3065a09b455389470452170a119c325065208cc037815f156e2a8c1248a13012a01c403c904c956f057c4a980ab1425254e03b809484672b4456087190fae1c4472d8aab064e0c947ed8aa50646413c509824915460b742ba8ee904662adc82c905b158e19fc4a9826d0b15416e0bc806ea0b31af435a83890d31413e5558327064a3f6c552904f158e414c551806f097600dc2908325065217f4283824520af005c08a50558cea17f2829c2dd20a315d4778504f811e1af435a819b034612440b5867f03061a644324ac18e321f5c01b8521064a0c8c1238ad1154615d456083190cea41442c64ac1862e17e401b8521048e2a8c56885750e321f5c38986fd0c36413c560858920a314541a38aae95832a9c81585b7159608ac32089c9026e2b02827cad1205608141148acb0a1a16dc2a9504d956e1604122504b80723dda824c5190bf5388e0bc8e22a08f16dc49388d104d6207a822c85b10b20bfc43250438a5241060208350a07f14a477c503d886e3c3a81dc8cb04da24d281cc02b206f03f408a5035920e0aec491502995560b7455142d3a0520b4a819c039068d40ae815832706520c8c482888f04ca2312815c32706460b4481550318a3e3ca2815c32320562a9a817c51b1e5140b62ec8f16a0570afc15d8892a0531ad419386c306460b443285027805a409629081daa0470c94193829505264086280801103b5407e1938329009207ea80ec31d0cbe1eea7eec19903423f7280dc92305fe245a3a7c74f0ec50f2680c901b12fa0f24419501b87960f144175019906a25fc1e38992a02f217449c8301122d0fde282836107ee11322f1c6eb0ac2170a2efc5e30bbd3f1600c80bb1f890f8e37881d107c613b20f8c26104c608f40f885089f27067c24740b181623e4a80ac6af0d7e170a1d2c1c5015e0e9426c5013814607240c1501182b619c4245500f8dda194a806c0b3016a00627acc6e71eb10b8e0a1865f05c53bfe1868efe8deb074c37a500b8c2e0ada804c1cd09d5181e188833e8243181c09082a6a00f073c802c2cf200905be251816ea00b1bbc75c4eb181023ac27fcc2c11ff1400e1ec83608c4b0b0408e8603054d18863128dd50c423872312c61d0c4a375a800c16902d632727ffc12b08993dc60e08f709ffb070409d4ffb8c02189a7fcc11d1fe90406082810103613fde007801300d53fd636c81c108c23dc27f9c4ad09d93fc60a782f69fdf16a406183be8ecb1d643b24fb39f660d127b9c4af1ee53fb641b83c713013fae25d86989fd3053c786456b8bb617ea2b4c56909fa15aa7f3c37d073107de05f81f704c538963568e249d37130422b811f1d3613627f0cfe102aa0a4a7f2c03f03d53f562d48fd49fc7069c15b4fe19d1e3f8414a475b8eb605b27f0c5e309153f7e01580668f23048c15743a5874a1e443d84fdd815605f2340c49f0382))) (q (ReplayFast.packedGroup 6 0x5ec58b8a4d16b630a40128515068a22943bb8afb0e3241a45e380949fb7133426583fd1e2600542828ece985b30b426484cd210a2a542118fdaa10b30b426484cd17ca2fe42048fda978f01e45e3508381f600dc08a507f82f601ba83ec11f0382115c3698f3909a941ee2b9847106d141ce1fe8f13002214041a35071899a133c5e4506fa0662a52201c507080541ae13688f8a0d3132c267904f811616041be50478d2212f21d1c5db05310e86219843107460e8473b502b89921334233501f833a069405581829fff13342658eca9def3bdc0374fe58bb617f277bc6bb0d663bda7efc65108d53f6e2338c0a9eeb10ac20a8c2d17fe2fe277bc3170d3139ae024806a9cb3094c0f44e4f840a3cf2722c4cd099617342e78a3d01fa100a22cc45912792f9626684cb17c930be07d8784984b10ac20a8a57147a2ffe2ec8f1297cb03f41fe49dd8a9a277402f4be18992133430d846a9793012c1af4bc38dce12e48044baf8ce2056c17b4ba587ba3dd23f5c4c1093e17b43f58f230c4d2e8e375865697273ec42a64b6d842e3bc25a6c04303d12bf6326856695d314dc5274ae59d5a2b1a568c0cd012d2a9e065882681e703cc03a86f8953b11b453686eb0d952a5e0a8848e94db11b4306846694bf01e47274a4f85520802524c52b1fc928ce1548296945b18647ff436d80f215cc722836c943307a413e8a0d8e8a1cd24f4c325064605ec4f44a0388ee3c5a4fec5190bb219042fd49e98d220c624f1c0090511277613781e893ab15d42c649cd8c8a17ea489c7610fcd078e11986bd0d6a0c9c19485e90cf61a544698dc703c6244a4dfc029154d256619283270646240c48282fd10ad1cc652c870b107625643988a9d082a2ffa4acc325064e0a4c14a85070652005c122895910761c2c4e682330d7a1ad41948a0d14be093434a89bf14d92736192832705260a542838329002e09144ac883b04661af435a842b144e2b7c1268695168e26fe129867b11a5256641d8c2f0e162e1c2158a9690770c9419382de8e630a14827470b864a0c9c7ed427b84a609ea2bbc5750e61154e2da854c8aa3017c783854c853716ec2a64233846641a42a8829b1cce1f7214dc5530aa241ec11985770536008428a89fd205609244e6907f0b6e15d44ea429b8aee154c83d823315a21b1c0d686b503361c2c14d8389070e0e0c2768b6d077e170407483c88e1741ec0d6819b17020e34074870a853715dc2a9907b04662b4436381ad0d6a066c41d89bf16c20a6c4ee483ba0f61b1c0d686b503362d9c4f1829b871a170414d80e9107625624dfc5530ae614a42bb85510f8a0a6c1c689d70a1a085c2db89d4853706b40cd80e910760a6c1248ae88f8b0e7c7358e590f8915de83482328aa7154411990690aa615da3eec7dd0042007451347dd93ae00944df4577949e00745014553800641ec1198ad10aa60e341c38be5179230945d2839f0f8a1df43c4836d0aee092457e4553846641a45c38021140515462a985510fba2e1c119906920f61b1c0d686b503360e342e08be501d2309450185bb01a6207a3eec5510fba154c052883b8d8e1ad483d85c3046641a438585b71076207c2ba857320e60e341c38baf01a6278a385d07b17021c2c1c38bc2907700cc119907b0a1a16dc2c487cf0dfa2194837470b8d8e08cc56881ad06ce0f0435a907b0b862e045d189fd071a2f842dc839f01a620ea2a8c7dd040a154c83d823315a21b1c0d686b5033641a407085c30aa22e045d189fd184a292402080cb103e16e45f0837f178601e404887130e12017a2a8c6c70d6a41ec11985c3035a066c83480e1043608142a88a2d0aea15cc4f485b70e1527a650c8f8b14651c2e1199069103e032c06789d713d20dfc4f145518d8e1ad483d85c3035a066c070823315a22e1c5d28a031682293c29480410196017c385870f0e2a1f2c2a885bb17ca0dfc5e4882780f202422a8c3270646154441582bd104d28b63df823320d2081456887d50f9e1c5c37e8a2d169a14342db8bdb04662b444ee8ae501963e2c0488079172528b62868a2d0b6e2f6e294854c969b1f5438b87cd1cb601dc11a8091064616dc593c26b124d273e4e787d4961b411c3e74af980923f7a4eac54d1ede16224e7c717209925660698af8914b414c39f871712a51f761198329064e352a14dc2330536407c83d8ad10d8e1ad4052824d0b8622944ee89d7139e27541c6838705ba27a44f1839f0fb922964528b07071a2be40698b0c914b0c944ac8b87168e085c2db82dd1149256635e83250d6a0e341c8869915f2034c5f28b4d17b616dc16e867f12b12be61948323042e3bda2a9c23320d20d0c83d823320d6154c4fe902b068a1dc437e907f0a9a16dc501455384660c9c194907d15f20d0c83d906b1d8e1dc437e908304662b441938329064642142a685530a4a07f410d9071164d42161198ad10b6e2e92841caf9068641ec8358ec70ee21bf43bb870f06520c8c020852900be1534840c26f20db09dc4714af984660d0c83d906b1d8e1dcc74f87770e1e1dbc72d8ad1174641b457c80412102017c06580d314922f841c18c25178615d43ec826f0b114206119907f864e0ca483ec2051a9541ee11983270652087c78050798a320d1a83bc6410ac541d603b807920e72b7c7c58b66a0e3186c4885063803a) (q (ReplayFast.packedGroup 6 0x271a18ec8a5053606dc1f5906914c62a4404786c5035e1acc0ce8bff150e0c7453b837f2062170454189c701c60fbe2da80cd10790c7629085751852143401287151d46173482a41b7914a0a6c28683eb20d22ea41f78a1914ba22941f5829b17520fbc4f38be520d206dc2038af0836f229414d850d004a0fac5d483ef13ce0d143b98e9f0eee1c643b78e5b1432113c24890690d6612fc36084cb00ee15d430e854720a2024475189530b121cbc327831d05b6255c0a18301036e16bc2d9852702da1c9c3554a1997ca143483484f90b9a2b9401283450ede396c50c85cf0ba6187458f8b0501f63a4c8284a198a1a00941a287731d3e2b1c1c08bd493cf2f9450c89e720d2173c30e902b182d2b965f286bb034a2ddc2e785d317222c2c32c82f715f528662869069143229765718b650aea2b941c08b7094332f94834902b17e218742098c168c3b023c30e47c58aea01dc0128a5c8dff3ec477c43ef975241a41f78af715c62f942068af087df2ea4452850d20d22f9450c8b2d0f8a2ddc37f87cd07dd1f164528ba917ca286459685750a1a00943e287150b9a2d2c2068c009697148477b85fc965b41a445286c90d8a06bc0d586c10996133c292852b0a522eb42908ef70bfa141c2ed837d00263b3c55a82610fe91c56012857509f6371c38a84a512a51f1601b88a50996133c60d8c230a423bdc2fe85cd0a0e13ec1be8715002e1f1250cca19084a104c5fa4a198aea14345bb8b6516fe19e42e78dc6940f057c3c245478aea14341a2876f0ee61cbc74f85470b110a6e4528a9b006e0a6c2858511068e2e2a395c699062e01ba30ec659049d0a6e452872b07d641a4580829b0002009400e8b8b140e0dfc5f48ee7040a087456a80cf0b76094c50c429b914a0fac36286b30c3a0d145c5837f0b820dfc5f490691dce081414d87c90e2e2c0426484cf209a031c1e4461d8ee21bf430e837f17d20a6c1028ee685371cac14d461d8ee21bf43bb8719153600dc39590691602132c2678b8b165a153c30d861d186614842fd850712a60df40af8b3f802e045a30ec61b0c3a3c546084b2d8ede2f945fe906916021cac26584cf040a3cf461985cf0e5e15b41be80170eee1c6401b87c59d32254a395c4cd099e14ac294872a8dff15d472d872f20a2174c2e782db16162bec5c843ef97162b8c2ba8e8c87db03ec08743eb967e0fbc1f688a5003a009400d8be50dfe0fac5db8b7713e241c41c58b9b0f8a2f521f5ce670a1a00940018b6b16ca15cc74687cd1cca1cbc1f5836e907b1334265883c8dff21945c543ed87de2f941f686ff17fa40ac2048c108c3b1334267861d1df240fc295872a93cf40ac5f846ff8d8a1acc2e18b3f07de0fb45f288a50d6606745fe8c330cb23cf45ae833f0dfe16ec5f4838b171640ac2038c1093c3032c7dc46ff811e06bc266819d099625b41968b43044e281c0708bb287db0fbc59f88a50d8a1acc2e18b9d17ca279c1f685730a1a13242678e8d0faa1c5c41380c7019e0f945ea43ed8ae601e428684c909963a343e687d51d3e399438b836f104e0254065815f097a19d428683ed07d61bfc6e3803d0a4a14ac2948ecf175a278455a821d1e79279e5f2808f035e1acc266819d09962edc5e885b70cb23cf419f8b4b12da0cb4596822701c2279c5d9c0cb10792e7636286b30b86229459f83ef17ca2e745db85b717660e2c2098b6a9767023c0d784cd033a132c5d980e7019e20f25cec8a50a1a2f9453d8b9d175300e44324b9d8ae62294286834516ee2d942e78ead1d1929ee2b9807914bb132426587770ee61c6474f80950b1a057c33a84bc907f14ac01f821103d120f641f83e710791cae5d4836515a919660bd84c90996411a2a9cfb506890fbe59f8a7f07de154c53b8025114a14441a287731d3e196454d45538716229436286b3099e2a0c1cf8a9b0b8216d44bf43ef94fe2cfc4528a7b173a1cac53b8a9b099e13341b28a5d20e2271c01f8211003a3f6c5438079185214342b983ef0f86154c1c58a8287df1be41f7872e8e572cfc53f8b9d114a30a42888025068a1dd454d85730e56173478983eb150d2e7653d8b9d14ee41c44e3808f114a1b140d786b3033a132c1c58a8301c62a6c2e080cd0b6a20fa5cec8a500f2144401283450ede39945f0836e967f2cfc5ce8a91177a301a614c4cd099e14ac2948a5d06ca29ea603caa11522109453b4bbd95422ef42078a8697c315cc54d4bbd899a132c8394b9d967e301c5de8be120562f9435986c10c9e2e742658bf108e2263a5f0cc07167e2f945f08c29182e10146004c29914a18742078bf0977b22945e88c2d1852187478a8bbc985b1acc26484cd0d82119c3274c29973a40ac5de4b9d8992133422bc99508ae26225b2c4cd099e14ac2948ab306ca2d92562c4cd099e2b141b28b9c975b13342678adb06ca2eb2603cb3f18462f945fa902b0812301a60dc4cd099e14ac2948c0b95920d945d04bf9807a1334267835e978f10342028b85a0562dea5adc08f07312cfe04783990a3e1f4a58bc6fd0a912bee2ed8a9581f60a62526c67f1ce128061138f4c914b30b44528b850a3e41bc61688a5170a147c5268c0b02663ca45004a4d914a2e1461684c9099a40c42348a010c8a04c459f48a5985a2ffc5fc840d18363dd454a8037022a01bc07d815f02f2) (ReplayFast.packedGroup 6 0x187c70d4b0b87b203a204bc6030c55024e04b800301252b960108ae4960b012c7814af189ee3b1a572c05f1d923b1a56ecf2309b1028e0e480a301c12b6e6ad820919292b5605b825c95a3249c1628936959f096c2d54ac9832a068407043a1804200fc41f83a100bd2b1e0e4817c957f012c1b04ab58a5615343e187c91c7e1dd4731834495670094556cb9306892aa61d688f6950714ac5414aa18a56153254dc57314e11bee07686fa87cf0aa41f38a4e950700844eeca1b007e1dbc3bb87711c7e1c3c37e89dc94ff14447d941f19de607c253dc1c11d350eae2bc83aa94e314547514a4d8a2a2932532c02506891fae36787ea94c700745684a5d8a1a2db21d2c3c7074905be0dd816e8d031b4c340445788be115a52bc5151ce1270e11289c294a71bcc75c48f3824e23ca524c21114910b8e18082e2947b07347f944d78376135a51bc4af1ea91db6191876c8ed71b843b547c587aa1f12518c4cb1c6d28962e78ace943f06540d080e6943714447634a1980ee395250bc03720cd2846015811493cf186477a49c38a32190479349bd8a6214cc36546078396181a3f5c45b0fd50a9630182a492e31474117496d84722eba4abc151091524360e684e89217067c0cb817e87ef005409283f6920315e41be48fb845a01b247bc53906c123d602781b091e707cc15a48e181a6033c61c48df990a032c66148dd839202d40d848db84563d12169cf3d1d9a147416948c18bbe0a6242dc4cf017206c2421c5411d811c1e22a8706907b043442d47f586261f8a2d0c5a10a111f1625483710f733f44276819503321234397c6b91cd11cae35886b90d251c9e1ec80b9039e3d4238ac3e10b8d1c1e36c8ffa8df7174414346c98fc2189a355c0291d0d19f6290821b03b5187629085fa8b9f151422c829a8b5f089c0354459807615142d785cf0216133426584590cfa10ac78d861d15b519f626684cb15662ddc30ec21b07fa408478944598c3a2e44211845916f51876215842108b2305a2e7c5af00762ffc5bb8abf0a22173c1f58b33026227c22e7cbff084e2fd42108bf10a42009c26584cf043615dc0ed8507001e00cc5fe837d184a2edc53d83448b5f00ec20a840b170915de29089cc8a4f10742088bf089f7005c1be43eb843a409a1f3c015052d0d96295852907ce0d945b2852507d62ad4238c21b1dcd0d96294852b08e210ac20a8365175911d6113802d1cd50d965ff836488e7042c14d43e78a8a0a6c81585290a562b1409a83e686cb13342678abf06ca2e6a238c5450535116635984c9099a1b047ef43eb899a133c1ae43e7899a133c595836515510e8671f87068663094c3ec432f899213342308458863b0aa414a429b914a0a6c18e8033065e30a41988521072229dc2888a9b07120e3c53f8a830b6a076c1028b0d1d4d0cc61978aa1065e0cc4452850f18520c7414d8389071e29fc54d8a830ae616d43dc8b1709f63a7c2f685848663133426585cf0ba22a1c7658a64865f0a6c82d831d853606dc508831d114a0f9c518852914a614345298a5707d639147858a1b20d228dc2b98dc6863b0f9c518831d14a62f9451e89bd114a1b140d786b3099a067425f84cb099e148479e865915ae089c512833f0b86098c070824f0b6e25b441e9069065e0cc41358a3711e623d447b847508e60e821f3c31d14a62f9451e88a50d8a06bc35984cd033a132c267836508e2295c79e8659044e0cfc2e1826301c216dc4b6883d04d623d41f388f687d7132426586750cf612f40bd8a24863b06ac3608a21063a0ad450b83eb14ae11c65f28a3d006e104c4328a2a87d72f9451e84cd099638c450f829f121a0fa61f3890a863b133c26683651462288452988a50d8a1acc0ce86c11d7208542e185b7063a087479e865114ae187c460431d8b6e14a42868be5147a133426589c300822db43e1877906a20fa418e8a1b12da0cb41238a2487d32f941f48a3c863b1434774429b8d761acc14d872b053606dc45286c50d7606bc35984c9034a132c18e84710b5e093412485c304c20bdc1f585270a422bec56b8577183e2b545ae8b011632094c16e88dd092a237a2bbc1a50d760bdc0d786c504c215dc58a8b5915ee2b242db82dd04a623822bbc1af0d8a098426484cb0cfe2ab42bb8adc8b5f229436281af0d6613242658a4714a619e433f8a57144a14841238ad704c2286c2e18a170aef094c2db88f7092a23ea238c8a50d8a06bc0d586b30d8211c415a8547148e294c5108a170cf219fc52b8a251c62091c50f82611436170c14f82530b6e236a2a3c0ab00dd149e6198c230cfe2d7a238c4710a4217f428285db006e1b2436281af035606740d286c100de045400a87f504c20924123818288e30fac52b8c33184619fc1268b5e87d70fac33c867d14a609345ae43eb948e307c33d824d16b10c7614d81b7114a1b1435985c307d60c7460f85b7128d0fae36281af0d66067426589bb0b6e294c1268249067e09848358970863b251c2db85bb14a62fa41c18be5179a11c45fe429b95222a6c0db8a11114a1b1435d81af0d6606741268249014a29c434c82610b860cfc33f85b712ee24041358842836f0fac452829b036e0c748348a630a1a0e1453b80250f8a0d1218ec1b707d641a4531829b15220c7455084250aee29dc3ea852306fe3ca438b8a830df6)))) (q (q (ReplayFast.packedGroup 6 0xf0c10282b904360214164881b068e11ac22b811b129e093c2e283c3010e005c11f808b0f0a405c33a80eb1265046e63980cb1975021e7c88195049e166435c891d208e30bc0438d53061217ea043ce8f1fb6351c5414085857207640eb824f08ae11ac34086c70d8a075440d893316be3c948338017010a08fc043808b0f0a406c0d8811b068e03ae0de83990922134c3d7871d0276032c64e80eb19822a6c663506785aa1afc48e8e39051a41aa470c24d11c12d7e22b881b126606f458f892291c3429446f85c50d020e341c7846b08ae1ac4470833b10363e8c1248d971ba231ac6b38dcd1b4a19fc02e8b5e91c31ac485288df0b8a0e3c35c8699070611ac22b88e121423e42470d0a511be171404e80a907860b540ec84571e4a38e483348dfa14a115c23586810b7a238446f881a91c309344704eb59d72377e0cb82b491c342942ae85bd0b32166c22b846b0d021ac435f8229043e0cec40d88df03ae092447080d318d6027483748e19bbe370475a832d11c5237e47088dea15723b41358832a153032c41a4bd597aa2f4413790a791ae0b0447850a58d02428e465893504de206a850c195091a092410d88cb1af235527d1c937058a248a756c6b90d7e3ab2340c68121423b0c2de8fa28f5b38ec3d64c298d8e1b1407f8c28a1431a04358903b044e2c5a84fc23f01192f860ab8be087b7074405c83db01cd42766ce85b71b351b7e36f8332a137089c10e82b4a13311b417350978db60cca636c0a518d93fee7fd892692271b6c4894057816a015a0b7c14302dd42562128c8a975314545d44a95985e0c2c54a50939ba216dc6e750918a52297264ec01d003e3272843c0511f653536020803f1a991a0634090509af324e44998495126135566bc82531aa91a061ef8680923b15ec1224681a10e1ac48488ed5162e0bec15c893312721a0449b4145828a050c48e509187c240ea847c9e708ad423628c8f1aa117091400b8298a11314e41ae4b2d832e2cb2843c3e10fea40ea7bac4fd1ee93f7e5b68fdea10b004c00681f31c72015a839c05511ed253e08f811d129d41c6479828ea0df24447e9c8f31fa541ae18d82d4a0cf1afc15c82d504360adc14685db124624cc35c8b6d05f6406c6a98938a0b711ac3d6c6bf0f5941567ef895e950737ec70c85111505414605280e4a08f093c17a824487c302941f04f7589fe16aa3b5cb2b0ed612443b3872b0fc23dd2810c51515c93ff6426830311a53fee43182fd123d3ece36386b90d8a1ac47d94ff385f20c627efc94304da233a1d5c3ab07313f6e2ed8ee4818b003400780c485d3040c1748292809f013c1b04fcd87f2122a7d9cf1104053ebe298853b045d3eae0ca8faa9f1b11744ca4f758bd218a2791c1971e4539f61628e7c86131ae435883090d2a3e442ed81951e1939f622f81389ccf203c159416f8946399c0b7462b9cfa18aa4a3c90f10c6251c7b8c6cf036a117c08685ed1e95356e08e8d5a9eaf17642368ef69eab1ae435886949ea307141e384d88e4b141428385aa8637086c15b4139821a06fc18184a506361d9c3b4871d0e4a04e27a5c11d0c063a9a7a2c19708913ce615982b1024e07fa791c1a701cd3ba623684488f5b11b422543e187c20392391c1c11d363c8c23086d91dd113562cd856682db06d426a87af0f5a1c74391813982da04e23adc4a505c60c040a1875a9e3714c42b145a18b4a1682789c4670ca53c2e69385b71a493c1e0e990049def1124222812906c13bd62f285088f530b247e681ed0f513ba63aa8ff91f5e025a767c4a909d925be22e81c1021a3ce44b74ecb80a60ada34fce3b089518b62ec85fa8c5318b434f86289d9306ec3fe4dc78896371c2224ec387c2171275acd4f04a635da756c48f033e1132749c1c1023a3a4a3f5c11f0da63dc23b0c2fb0ec11a060e087eb0bda1a8c34044b389663d5a753ce7d0c4d3a8e301901c9d37118436c84d89d330f742e24e939e72134a095c12b056d3a3608688629d0f0b2c3284e679d86135238fc11d0dae3fe47fe85bb0e3e1f9404b4e638e36035272ec4a909cd39560ca848a9c8b072442d4e3789460c0c5954dc7824a1002152c11d0549356e14282a49a831b847a5876a992b1b643aac1c10ea93216255848c8eab1894230875498db0f640724c338252080a58ccb1917b530b664685b7191d1c8639081389853040c0d84c25885a11aa611c52f06a5306e3e18e3f1699301e09582b498033b642fc4b4d8a5e2d325cec103173906e60dc830306352ff60e883df01cd062e326856882db062c0b641418282002a05fc361017e09725f2c00106891e0629780430f0207a25f0c1530bfd2f5649b82c110292f4649b82c1121d28365068c6d0416312a506c21704123502140ce61141a0a025e6c04708992ef62578692976f056c17c4bb380aa07fa5d6c52b107e39742a6474f8db606fc3a749138666244c3154ba9807e2b92541cc911c3237ec5418d58973b0ba414c4b9b8b6e37b25a5c6b90d622d2a5c9c603023a39da5c8c049008e0ada5c2c6d90382118426c4b719c8207a23c0c7370f021f425b6c1c7163d2dae02a8f028e9f18943a7833296cb0f7c2364b5f8aea29c23b0c76106652d7679c84d8969712d43494b2d834e0382595ce291d6a1daa58fc6e11f1a1daa58ccf0700bd2c5e0e78eb8961b) (q (ReplayFast.packedGroup 6 0xf1c496407da14a167409f81c11d361eac3c784610db213042c8884d10be0c8405683a5074e0d2404b8857058201f204bc6b10b221afc164833b1d720c1c0cb8859056640744078601145a218203ec1c11d361ebc3f087530f56118436c84c110ae04f4301811d0eaa0a9404b82db0f76189c381852b0ba203c432e865b0bd601f40a4872c827f070474d87ab0f1e1d5c23086d90d6242942ce85ad0d72164435f813f05720b0419d8eb9060e06540cb8309064202b40a083a5074e0d9c1a481c5028a0aca0e2c595120504fe0e08e9b0f561e3c3ab84610db21ac485285ad0d72164435f81c5015e0e941d38367069204fc164833b1d720c1c0ca819706120acc1908145850a203c1718a2d091e246c0a28a7a827f02bc36c81c10982241c3d787530f561ae42c8831f0c060474152901d0e06245c142813f060e0bd20e2c7af0ea61ac42ce85ad0d72165448c830706760cfc16481951212356c17a416f901e28b206ac681214a16740b780d511be07144af826b1cfa214a06ac681214a16740b7893708c20354491428f85aa1c8c48240d584d603540e1c3c711d505be40e81c30382206461c86e106661da43d9828f107205bc3fd428f900221147f684d6838b25d413588fe837f0c5c35c86b11fd5063e2528f5282df1b3c230889e827709bc476409d8276249202dc05b037e02742e283dd12650276055805b0d0202744a783131db61c741898edb103902764a7805b126e017404e816f06820b244a3826f119505be02d871c813b0ae41a0871c80bb1a0440d405b837e016c3f286b100ba0a3c22e82490d720934358805d067e065417b819700b6181c0df85c50ed6086c164809d126e0e3c0e286d909b21eac3c7859d0b5a1344260859112720c2409e84a31aaa416c1a487f70283165448c413d90ae3a8c42c409d8d620174303805b126e06fc04786810d72093412485c5067e1dac0d9819505ee1fec40b8821060205ba02ec0ab126e11840df805b0b3a04f43f2818f038a24dc36c84d1011e13643d8871b00ba016411781d7013a41cc3d6808481ab0b140a0405d838a035402e80af015a0b144724309909a3e0c463418f8156063a17fc1c504d62c7c46382ff11a5063e49b8461057204f402d81bf0d721ac412685c5071e1a644918141838a09ac7fe8b1e80bb071402e413d80b606fc3f2893708c202ac02d81bf0d021ae435885c5071e070c3b08309103230e458f405b8d62253c02d828e80bb118436c84d91fea1ec40c78e6280b7253c3f382b905921ac430389370db21ae402d80d3079604f4431405b838a3a6c3d787530f56130402d88d1121e218c19080ad023a0a94381824d04920a140a182f3123d016e0e28e9b0f5e1f843a987ab08c21b64260826f109a231418f811d0e3e1d54152809716ba032402d805d107e03b438181410e6d1f9e4a78681126e0b2415c86b10c0e1b643fd8815023a25ba3f2c3c30b891dae35c86b1071e1d8612686988e3b233c36dc26f128506fe35881bf04520a3e126833a82df1b643fd8817104211840b741bf8db61afc11481bf11e60a3a36dc71d04521afc0df88f312560a3e2ae86bf1e4a0274054828e8c53041c20041c3926e0b1440c41bf8d02253c2de81bf0386046c22f844f1505070e22f8836837f253c2ce85bd0aba1ae435887fd037e12d42768693032a02740549079072624043168112837f06fc3fe894f0b3a24442a2891311b21ae435881c304d61dac17d86950d3217a424886290fca1ecc71488ec837f1ff44a789110a8a1a0441288190a8a24dc36d81bf0d721ac45a585e9096a18a434c87610fcd209648880ab1052235c17d882c8ffb253c2de891104521ff4412822b043e092462e80d318ae23f46254c5d9a7a359447ec25311c5209648887fd11fa02ac2a288248ffb1a0440c8681126e1514055891118721ff246cc94911b2257a489c94f0b3a16f448882290d02237c7f68dc11226092469e8d6504a6232a269c71d09a5308e0218c22988b00a403349138b3a41cc843905a91b31b6404b895b0fca1ecc7a8482584d63ff4412476b92261dac30188d8905b24dc416876b103930e641083030ff5235e49b88290d721ac44168d530d3217a424886290fca1ecc714881c905b42ac41c8e370ff520960e1826b1226180c46b47fd8ffa06fc489860310491ff6411882d1ee21ff25afc19509d92c9e35c86b11d652a6e0e68e74950713bc47e49738d0220da4a7c92b129e09bc593494f925641b4477492b8d02134e41484d3106923f64b188e184d623c246fc8fd04d625ca38ed0811255134e13688108613071c764413b84d6233a08dc45f1f190216852859d2112115c23586810d621afc46f85c50786238404282fb023608bc0eb81d9048e0c2418983071d72206c0ca81970332134c159871d185e3f6c046813b19220e041bf909518f5134e2e286b91f66134c00a837f07161e14246813b1af2322a38ec6bf20e23c92269cfb31e4a00f400a85cd0f0a0a4c09d8c5f191e31ec61c8c8d1906317462280ed004a145429480770aea39fa184cfa316bd04ee0658eee82370214470845708d61a0440d88cb048e086c075c0eb019631741298c5081d7328c1298ca6810b238422b846b0d021ac4042833b1036046c043832d1245021e63580cb1961021647081d903ae1a0485288df0b8a) (ReplayFast.packedGroup 6 0x1fa428e886492270e2453e48799476283c517903d148121964ff8865084a3062432c50b08262fdc28088651e2e10ac549486588ee2f14763876f1cca23ec61347e982221474016842b08262a4c81b8bf68f37107c2128c0517de280c5dd46cf983a29441c48bca828f10942158b9f05ca29e2088c147171e0444504802f10c904463678b45022204c454f46cf828e2e3c0888a9f098e130c3678a0910f21e4c3cd8e650e32244c52a80cd0fd223645e747e9870a1fa46104913986223ec1c38bce91f7131c261857306d121e647d8879185523ee0888a9f0d9e282400f84c7098223ec102822315b2034c01f83cf00be1c3c3cd48fb8d9e282426384c111f61df43cb80d3079d23ee0a38b8f0a361b3c5048111153e131447d885f0ace2b6429a87d1175523ee326813318291b3e0a38b8f005e23ec3c987790d9e244c615822d00d5244e47d87930ef21b3c3cc87c90f2a1f3c0a38b8f005e30c42da850d12261534102806a922730c4286890f89ea1622484c4c7098a2b2a47dc4c709820f3c063887911f630aa46cc07906d504460a38b8f0222245461548318b6a0f32088c111179e20c43c98879898e13042dd83cc9063131c2618e6506d215cc6184111828e2e3c1c28110872f03f400c4111898e13041cb8371022225f21f1c4c7098225f2088cc311842051c5c780390786245461585b507c6113c37a810b0d52131c0c481910d4204447bc8eed12d61bb44d482c51d4d044671e811101f2122c08986ad0d72170443c84a513550f8e273890d09d21ab471e8e54872f20c40a38b8f070e30c401c84c709860f0c48a8c2b0b6a0f8c4d18ba5167e0e5a1f1cc31028e2e3c48a8c2b0b6a20c41c384c3098a0f0c1f18909135d0f8e6188147171e245461585b514aa00e41f18a0911b20d5c1ed806691b3130c1e188d8906330c40a38b8f098613041e18915185616d42e289b687c7130c26080cd131626341f1883091b323644c649098de2387a482c04106991b3e26384c5007a012c1a68baa828f051c52a84c7098209245818c310aea16e428a85890d9e0f320a3c0cf004a131c26083cf0f2a1dc47698c3080f7396c03d8237028e1be23fec4bb0ff9240e374833a91ff15cc1b748fd803a017a475cf4d09fa3d820e3c1c71a812396193860f0d95234e02a88d291c3156c2aa850891bf183432848d98de216742768199077d235e713820291a715041b048c78c2a112a462c5df052922ee49c88ad8bda24da454c5e10bba1b2a451c6110d96178422648a19cbe2f6a44fc59f0de622361ee85c691133c0c29a804f00aa0462435c3d310c71e5c3b948618bae1754365485f84463c9a42cc5210bf9215e375873890a72cec59b81b0909f182c304850890931bbc58b48458dc61a4a41cc58b1f32024a41bc60d089520b601a8f3e901713f42808ef71b8e100400a83609007200c446880b04d622a2412c53d0d95201e4de8562872f0e5c1be84ff068e0e6a401c80704ee09b44014807911209bc4034821803202ec0248262903b14142fd48198a32158c282904890030f0c40048178a0a158a400cf5b0bf11ffe282804e8ffb0c5c34d47e78d721ab42e147e5815606123d9c6b90d5a171a2aec55b0aaa3b022abc5570aba3b022e7c5cf11491ec63768e748f5b14d42b2476d808216dc286821716311dae29890768ed3228c42582fd114d1d7642488ad060222823aac4a1092621aa396c51114c91c8e28a8a6488ab15ec22a42e582f20b9238ec66519090a9616082a48b2f165c3fb43f78c220fda259c66509651c6e30c8c068e0f15045d9430f861e3fa20f1c51303c51b860258bcc8d9f1e543e746a3840e08546ab468180220054035465d809623da32dc5310b5518a63f68d470842101c69042e385c6180630088ef04ca2582300c26904e6238a2f5c0b701c117966e7820b1a7d166e29d81fc8b23373c10b8c6a88b7229c16288b688a7114c45d44558a762b3a1e3c531077714742b243a78a720eb42d543a58816107470943a18846106c2048d1e8643094c190433399ca33dc2098cec864308441d04309861210ac20a8dca861336b420b8da285ff0bfc6208c430826312217fc2ff0856105464442ff9902105c63c42e5806238f2171c88b114e09b445a42db916e116c459428f87663af20e2c5e50c51070e2ba80771f3602420dfc2c11e95052622f84531311051668f84131a2505062258456827f0dc41dd413d8d460b92078c0a50729027635c815318520be204bc0a517f9021607e85e680fb135c3ae8ed680bb1b6422a8add0e0d016e852807d174a01f40df805b00fa1ac4303892280b7017413588ed00ba09ac852859d038624dc02e805b08c20b1417f405b80fa0c2c0eb90a503b21ae47f8823f0d62181c2cd85990d7e016a03ed0a50b3a166c35886bf00fa03c41898b2706763b6c0ec82270bf63d5c042405b813a025c02d906f051e1c8c13588c481e3017406ac92304d6232a02dd0a50b36166402d86bf049e025c0eb81d9047e3f4a04bd0a50b36166402d824f03ae076411f90670a1101f6852807d012e1db41ee82290b89025e04b86810ffe21a4135884e812f429403e809700b63e8c1ee85c51f4a08a4056c929195e032c6344097812e1a040568e7d103102b63408820812f258c470897280fb24cc06a90a50b3a017449b893900fa))) (q (q (ReplayFast.packedGroup 6 0x10842038a991e2e2fea041c3c3010610f209cc8610bb217540d484488107044401c83c3010617642d041118a4200e2041c6bf079a11241d9850e80730f0c09c81d3077a39740e983bd095200e41e1813903a60ef4356811109d2065426e848c80730f0c09c81d3077a1cbc357871d01061e6c08883470952003401c84e9032e112c781862a8e5f131c26289790e3b0ef436dc7c503a518ae6048423152517b60aa801889bb137420f841b08122df423b8b7489bb2de4209842517de11dc60243bd898e13041de897c88830fcc3088ef6877b074c09c879b022212fc26083c309ba13b41f985a10c5611041aa82e50a120dec1de8e6911da06b405c86cb10661b6c25f84c10fbe1bac4cb85ed132918ae2d083b9077e0dec0d388c70a11137626284c109ba24f2287c19f034e1cbc24744dd83a604e41e183cd09ba1afc35c83b31f26112226ec3c303a613740d3843c89bb0f0c09c83cd03a6112435b83b5087b0dc473443b583420ed424743cd888e11140d386bf077d0a163d8860d1e89074e2618930828f0dcc28441398272130c260898b09ba04e40a3879b098a1304142843d0a1e0f340e989b48a1f131426083c31cd20ee40d08437146e26d221ec4dd028e04e414283c3091213042578996850b04e426284c1127a051c1e1879b09ba1e641e1814709ba143c315843d079e04e43cd818909821ae454b887112aa16842f38285021a1d6a287c3c30f36051c09c84dd09da10dc1f985a1077113b626284c11279122624384890d723f3a26ec4c7098204e449d43cf82b61f021e6c13901061e6c08884af0cca143c23686470d25074e1f985a08273051c1e6871d02720f0c27684c7098a1f144cf4139879e1bb41e1871d147a0f340a3844f01061e6c08884c7098a1e4c0ca8197033213740e9848d0912143c35b86b91e32193473482b310ea259c4a882bb02711e4e38e83cf07861bb4767471d879a244a276c6e70e390f3e1e68111079e12a426184c5136212d42f689b2879f0f34489814707861ee446c83cd8222118c1e1879b0106051c1e68831079e143c27684c70f2513b673483b903320d5427686f10ac50f3e1e181110f36020c0a38463079a130c1e74831878604443cd8083028e118c1e684c31062143c1e7c4a9079d20c678d85310b3e1b3e02d8566879b12d47ac850f03321b3c41883cd1cd120c626384c312f51c762558b5f0e391e661dc8e69086e0d540d0879785ca123a3c9c793130118ae75683b885cb19a43368508828f1314263862b06e225e4315837105ca04442638797028e118c36788ad1359051e26384c1028e18aa3cbc62b0982131c1b8893b0c560dc417286cf0222131c3c9c5ed13051b3e3738d7e8c570b9422786cf0a920f0c37a80830222130c1e7898f12ba3d6c162886f021a1aa40c481910d4218aa367c91309861304231898a8a1f30642128429170640cc54942e5898613141728985098e131426084a906e22672172c2e50222130c28782e50a93130c260898a8a1f118c25a83cf932217b44c743cd8b3a3c6a172c4c7098212a40a3c3711275020e172814702220f3c04185b50a1e131c26083cd0f2a1e643e787c90a9227644878a5c8a93143c02589290b5e152430f8b2285cb1e6c3e94147879e16d40a38111098e13041e687930f2a1de43e78909173e19e42c5414782220f3c04185b5123e051c1e785b50f2d051e5b183851729020e2da850f1062247c20f87930f2a1de43b8890908563b4c76384250826006c012887905ca104c212814701060e245f9408381061094763842b07122a3c4fc80fd009600620a3c413028e2e621e7c1110a1e0f3c5c4841f181e10942158413183a2a645fd8947086e2e9c484877900061dbc5e58345004a1b3a4a3c0fd098a13041fe84a9130d000e26384c30005250e2128c04925724945dd43cf8f360f3c5288865806a0d1a1e7c79b1e52281408884c7098203341e787931cca21945e58385068e307401c842915311b3e1b386ce924b00944328e91068921e651d8879145e2704282892485cb28d45df8bb505ca29f2494c02d009614ac558821d00d516be01685ae924b2b0452045858ae623ec7218584923f131c26088fb079a246e3ca878692331834327479792121df43cb84c709820f323f4c4c3098212c425b898a8f37148c3cd8b890222131c260851d170616d41e687950f9e1fa47288b488fd32e0c26384c1171216d41e687950f9e142c74e824715c11e6e08887e90f36246401384250a0230745478831083e1e4c602877912122e7c209903d17e524662858413083e0d141e1876f0ee21de43ca890910622fec5d38c0f086e244c1c9837111b120c626384c11061244e26184c51309236626384c512f11e6e3f481110a02142c26384c10f36009420f8413068a1dbc3b887791cca1e544848865079a16d45fd8ba71796303c23b843707f51e6e08884130f35000e3be87790f121dbc1b5800306891e6e08887e911b212444898909083e10ac3cd49138a16131c26184c10efa1de43cb87890ede0f341a285b500060dac367479b8a02131c260879b079a16d45fd8a99181e40f45d3479b8a02142c26384c30f261e547328771068a000c1b589130f360e245da903d1729236628084c7098229442da83cd0f261de4484842b083e104c43c4865898e130c46c47e98222) (ReplayFast.packedGroup 6 0x8c56f8b87076a286472d87cd0aea1b1c3df8b81077a0e4c21ec3a916090ef60118adf170e0ed450c873f0e2e41d404789d70fba3a52169c02315be2e1c1da8a191cb61f3439f87050e2e023c2ba8a5f0f7e0e745c08b0513ae1f745534023970e0c941948f2b16ce15cc1248a2700460b4c06589d7048e2d1c25a8b0709d212aa169c2d3048e2d1a169c4ad004609241198327065212d458384ab077a2214169843c877b092401182fb170e289c25a8b0709560ca41928f2b16ce41d42b983bd012213a43ee43bd895a008c38887131c7e1d0c24483bd04f112ae17d8a270336068c1948a7302fa12aa256c23303c3082410589d703bf236c5c0402384661b1c35a83270646008c133826504d2077c4a587151045008e19483251e562d9c5c38249144e41d42b981e104de09ac06589d7048e2d1c25a8b07095a1f5438b802309d229ca011c02302ca0252256cb8704920ca41928f2b16ce15cc1238b470336068c1918e530f7e162c5c68b810cea1374115817d0eb9078619483251e562d9c5c38249144e15cc1238b47096a2c1c0f087dd095a209c5c687190fae394a25ac325064e284c41d870b16e62e3420b8a7283c312d41238b4706520c947958b67170e15cc0f084e989ba2e342e881e289bb2e1c36386b506463cf446d82271702170c59085b7097f0cb449341e1968e0ca41928f2b16ce2e1c1248a2720ea15cc119819b03460c9c1918a7302fa008c0768165104e1c4438c86f90fae07842c4826d10cd12d65c385130a1a2e345c0883b160e236c256c329064a3cac5b38b870492289c83a823313ae1f7401f88270e22399437c88ff01ea03b42378b73205a29ca255c1651099122611982270452275c41f8b80887b0a7c59043bd865a2c821dac23304a62b7a1c9c535045614742b285670dd6171a0c0c6411e9103be7368a1080ff01fc07788a50b761b1435983c30b9211cc35d819d034a0e4c124824d16b20bdc19f81811ff50e4e03f80ef0d8a1acc1e185c9035e13240ce84cf01ce0f22077c39301de01fc1e1839a8727307c03f80ef16fe14542dc83930ee63a7c1248e9d15ed0e4e0778b7f0a2a3b1c1de40ef80fe0f0c36281af0d6613240ce84cf07260e1c07380ee87272f0460f83b5174201fc1cf83c30d8a1acc26785c70b7225fa077c5c7079101fe5ef803b16fe0e4c45285110536009c1a287731d3e1ddc38c876f087a2f042448a4704922bdc03f80ee891300ec5bf8393114a144414d8027068a1dbc3bb87190ee63a7c21e8b5a81df00ec5bf83930536009c07786f917f22e8402185ce887b396c01d8b7f07260a6c01388a50a2241a41c18af7148e307c50c904d04de3a721c9c393183d0f3e3208464879b00844f04393879a2f0401d8b7f11b627ec28e85150ae63b1c3b98e9f07262a441e781db00660e621e7c22902622cf21c9c51511b627ec1c9851d0d8a06bc359819d1d9a081410f82290b122b941318eb921010f3601d8b7f11b627ec010906907062bdc5238c1f00ee14544f043bd91b627ea1dcc0cb0ed90ed626684cf07710ece7db8ec687271334267803f0082302a077c0ef01da2c547ff8bf4850b1b1435985c283232dc411a418d8de6170a0c4c7070186234a09fc1971d710446306844481070ca42d386ca80730f0c26286a1032206240c684c3098e1a9435480390bd2020c08883b5089e04fc4cd8463134a0e4c43b83b305720b144b486f5050a3b7434889a68727131c09f808309860ed408884c51336118c4008038827f131c04183c3022212a437a895b077a0e4c08883b508c604fa1c9c111076a0ef423183c30952020c01c86a9098e062435086e70cca1a644c082c507250ef604188d8877314d41ae43b58106131c261897b078604442778083098e0ed41dc83bd09ce1bb44c1895b1cfa26021dec4a902210ee61e18083098e044443684ad12190ed637384ab09cd05660ac85ec8767043422f8ea682230f8c041c1110786020c1da83b300723f4434585fc876f073c19c43b5898613044c580830de2130c4c680830dce0ed430d83b3007217d428c85b90b76309a1dac54901061bb4261898e8767020c1d986e70dda04fa1d9c5490072176404186b10d5a0f0c1b883b9076a39a21bdc2e50a120dec24643938bd20bec348909709ce1d9c22786c8850b04340a38ea705f60ae476e41d38bae17644ab415b82b619c417a418f97f610545c44083810613b43e289130107020c0e9413f8bf200e209cc7cd1d39020e09f8083034228dc0d684bf00722184772813f07860dc41dc83550106068451b81ad097e00e443081a70d4a06340c486a10982183475586cb0cda04e40c7844908f20e4a0c7c7c506e217a421b84890962063a09fc083034e130435f83b7089604fc2318932827f1afc04181a7076e112c3e2846c8107074c1e1843d03a61ae404186db027e10dc1d983cf0786122454b80390bd21a940c681890d421304257818f932e21c40c78954827f0f0c09f4147894a051a0c7c4a50602051e3f8818e8273147c28440838072130c26083c3010604e435f81470bb211240cb8e751315051e01c85210b4104e60418039098612fc26083c31cd20efc09c8355079a0ef40a385190b82262c2738a9b096a0f0c27784c312ba21bc4c68991021a16d473e8a93131e3c5c14243cd8a3e051a1decb89181e)) (q (ReplayFast.packedGroup 6 0x1afc2f1440188021764330869693e7003c72449eb8cca2ef24f4cd231c42344a157c3dd055e169a334c66907f2255a47ac5190bf9114649784511265014e02988f493c73df40bf40c18182006213ec27d1431257608e895c93c3199434a416f82de234c38d49d78d7e1ac432849b98a121f7c2b149b7862e06124dac5370a3218ec74088610afe14224c1c5db0a420e8c14a801103da076a22fd0430ef21f0c22f903e904b14e4412494793060e520d1c1a3128d118616084608bdf0cac2f744418a0a11023b5c5190ed521de377887683c7167c0f149b38de61ce2475c21d11d500e601c8a80936300e45b749af807227aa4d6c03917c526ae01c8bdc935300e455d49a780722c3a4d2c039165d268e01c8aea933f00e451c499b80722f9a4cac0391761263e01c8bd2931b00e45f5498980722e5a4c2c03917ad1c7e18f8b9288c3118438f428184160a021d2c42307491d3e15d874e93070e6c258837c9303065c15b497580722d3a1dec2cf123d0abe1de8392827f0ac415786af027d25ce30782d092df10dc7df48d98c6218f4365480389ee0d1224ec99710e212744c547ed8d7e1ac432746298c16150a252cd470fda18a446c44a18cd619bc470449b8936129425089b88dab1b54401496b859e12d24b4c6eb1e650bc67b381a105e1259e30782b492c7104c703495d83822d724adc3930b8525660e480a10bd50b1e163893692a302dc0f1494f881637ca4a5c4051a1d251e0d286ca927b183c158493b97b63dbc74e4931898a130c1f847658dde3b522f7c7650bdd24a628a8552923f1bbc19d4913843e0802487c5151d8d243628a89038b123a8476348ed8d6e1ab432948d99a52105470848d58ca222b635b86948c53113c314488d88ce29b422641cb83964012445c3131db5221e7168262862b072c18a8f08910b06647a1469d84563cf2061c0c30d39220e1d1880f0206044a43bc2cb0675219e165860f0566065c75d41df89fa14142aa81de90c738d47ea4765860641122f7c5ef208906e63b281b8909b1b2c23f883a907f218c1e8426984d2204241dc8a9080120c6795839886170c2c798482b916a09bc445482382ae427a409c6e308ce195a29ec53d0c1a2ada400c04b1e091ec60e887b084d7224c402826b11051ca6394833e8fe31ab42f347dd8c1e1f0637186568f7311dc25e479b89fe417a3ccc1990d6209823c5ce9d0f161f623c9c6bf0d62195a3b6c5f10be614223aec3111df51d6e3ad85bb17351d6e6f585b91bfd1cfe5868e168e77074407347339bb61ccc67c841f1a151cce21084231bb91cc66d080cf19591cbe68b841b1a251c7638e8d27083e34ba38ec4210856386a11ac2530aea3984003823486630cc46b74715844e409a352c5070d491b5636a871d0e291ca60cc82628e3b099c132882a8e2b204c13888e68e17009c1a247059a7e094c6b346ff8a222ad237cc0250deb14442958aac8727167c02d42dd8a22033c1c9423785ba278c11b46db816e098a095c61902551b2637f8a1a8d7b11dc0e246a9848219bc17c46a5847a1fba13ec73b0e8609f215ec20b0b6e14ac286829f04a61cec39986fd0e86079c2a582bd04f50ee600e83b88d43094450c466d8752234a315c55b109d123628285010ac50dbe1008f01009a09820f1c1ed04c505be0b78e96812b13fc28385fc8047025401d8022812b3034192832703c6304c04a82df1621025604a8af306de09348308b5087d311dc816436f947e009404a8af30a2a0fa40af824f04660c9419183190cea27541b787cc87d308cc4a9871106df396c14fc253143102560f18c130a2a08cc0d48325035a066c0d183270d860ca47958bb90ae61234350862b02be092451f817d00f202543888f3d1cca0dbc237866d205a214c2248bed053e0fa2350c025049228fa315c48d16a2078c6098515046606a40d6819b034618ac1248a3f1e7a19b4429829f12b119b61028233044e27cc01f80cb15c918ae2468b5106520c947958bb9151203b41248573046606b451f807902ca025438887191cca1be43eb836f007a00fc52b8a4d08de27cc33a8c03005a12f45fe8066891b0ca41928f2b03c6304c1a1824b091a18ac3488398891b078c6098329064a3cac125848d151210545f685d90336068c0bf869110b118ae1928323063112360f18c130d7a068c4f4848d180640b42068bec83c7104c5f6842b151203f42128c0303c6388c51f41e388562a242128c0308262fb407e8a1716a219ec52c8b110a2a078c5dc8f8b15e627543c5905283c710ac54484251806104c5f680fd142e2d4452c8b110ba215cc0f145ed899a3e522e4c5050a02159a2d3c6f11119025e05b80968a1f39b408a439780560e5a276c31f023a1ca2274c59d07ae172226ec6f3067512d61898902895b234c4f344ab89fa14142fe433386120cca244c5030a0e0a6479c43bd8ac217121dac5590abe14221c9c55301250b4e4f387070e35078630782b283bf3c942e1402384660c94193832900462b7c1da81e1144e1cc458382d303be275c104824d168e0b7446a8887053e08a459042d380460ed45c386c70d6a0ca45c085c30b6e23420efc1df03c21cc45838a2700460ed456f8325065209341158b4705ba221a0efc2330416077a0f0c23303c2008c56f8b87076a286439d873304662d345b082d316ce) (ReplayFast.packedGroup 6 0x20a635786bf0b8d05760ae819c84e3099c13888c89023183477b4265902220a4132880890c30fbc14b4485890a120e2be837c8347120c0d144a1864a12840d2437982b20de4046485386461bcc22c484d926a24b41e28932892b128c24a886e907702947914825803a3a52220c2cd1ef50d761ae8441209d205e4a68394900f06940298aa880a30144026819c8fbf11240928114828b05143ef8d21084a343a3efc40d081e345a0a2c1451a551b2e3078e868d8b0b3c26e45f58bea01fc2ea85d70b7a16fc0d2407f902e17d2029c07f00a51b0603f89b48d7701fc41246b380fe26e232cc07f11b1177e03f88c48b9f01fc42645cb80fe20ea287c07f0a1d170603f8e72810701fc04140ef80fe03ba293c07f1145133e03f88c0899b01fc40344cb80fe22a2264c07f10c1127e03f88d6893701fc472447380fe237222cc07f1379114e03f8a9c87df01fc2ef43cf80fe3ac2080c07f0201011603f804486cb01fc3ef433d80fe3c4214dc07f197d06de03f8ed0836301fc73741af80fe172a0d5c07f1cd9069603f86ca833b01fc0d8413588ba114a002c009000a0242071c6ed08c6246203fc07f01c60a6a03fc07f01c7236c07140e98b6a3a7203fc5cf114a082c09a802700fe03a47e488a480ff03a43b886fd026a22941b285110a9a01fc2dd88a481d3038c115807f07861b1435984c9099e22cc45783c50b8e22d203fc0e9067a01fc26484cd08d606740d581a5035e214c07186b30d8200b40db909b1d7227ea0dbc0e303561acc0ce86c11cd60ad475c87da80ff0cf40748f1517b201fc1e78a43151a3e040db43cf826a0cf40748f15079e10ac60b43cf8e2a038a19ec33d01c61c5481580e30d661b0446d8656867b40ac07186b30d82236c327432f809208947ae42858a0a14042b241358076132426680e908ce2dea03fc3cf071e01fa074c4c9099a1142071c6b3033a0a1409a84731d721b040d58a03056a038c26484cd065e11a448880e8865f1acc26484cd0d823c4a09ac4c9099a119c14280e30d66132426686c10ca6115c24d40e981c60a140d781ab0d661324266819d034a1b0432989ec81c703a414281af03561324266819d034a038c228885281c7038c4a088a481d3038c452894101d2038c45283cf00fe0a1436281af03561acc0ce86c1093619648418f3d1f2e01bc19e82b304c627ec0bc80e1140903a609b84cd0992115c07188a5035e133c09a8f3d00de158407480a307c904d607181351149038e142854505360cbc1e7807f17fe1b140d786b3033a116424f8b33164a0e441c58a211662038c2e083ef1685127e2a2829b02621166142854505360cbc01d89da865f2ffc26484cd08b2119c197445982621054599432f93e2102c4fb428588b22ffc197820504520a6c10d8a25050a229424f841513e1127e288802706ca277222cc32f040a08a414d821b144a0a144528511004e0d944ee842b14150a1622c832f04520a14265849f065e06bc362821b04c61acc0ce8249048e038429344cb8d660cbc11486c50b86086c5128253035e098c45283cf00fe132426788cd119e23442db83c507162fa224fc32f0452229436286b30b862c042db83cf00fe06bc0ce83910716038443e8aec88b30cbc0d786c50436098c1148a25114a1acc22c85c311022344129824915c51166197822913b628ac45286c5035e1acc0ce80e10b862204854432fa0563b9c24f829b065e2dec09989da865f127c4528511127e132c1978ee7138e0d147d88458865f22940d586b30d822ffc7ff864f05ae24dc15b832f03ba27dc5218c1107722b1222cc49f0536229422c8ee7093e0a6c35d832f146e27da35dc8a506ca082c77c44cb893e1acc3608033204a09343278033204a127c45283cf00fe1b1435d86b30992133434a838f0b82115c60b8b5518222f6433d85b51331127e28e81db001a0044773893f079e01fc36281af148e098c52684cb093e1a447ed8a26893f132c24f81ab0d82129443f82d68997190c32684cd09960ff42524a4d8a3a076c019893f079e01fc35d86b3099206740d284cb02fa0cfc16c86430d2a12f2523c19d035e14740ed803301c2003436286b31eba0984123833f147f22544918271103528f61118ae89473244c00681da946f28dc0998b7a946f108420a8bf0944f0f3c03f81ab0d821a4432185f705ae14147af4a058ac2134a501c51d043e3b324e3ca03004e00844e34a0394ee007c4ed49138a6e244a4fdc1af03561324266819d034a115c488885293db115c429449b835e06ac0ce81a50935274e1c685c6928b14dc2b2493f9f0211ca201c40306f922062db8b8a90ff3ffc15b487d8992133c80c4527867e134a24fc4c9099a280a074c1af0992067426780e9079227b224dc85313ee04c454644938c8615a209ac4c9099a115c321813514d204dc4e34135826604d44e943cf89261324266849b0822101424f8527079e147c8198a8c8a4f126c208829a893f2f1c24dc49317fe24fc24d8b77084e01bc543449b89262ffc28f849b20662a1a24dc49317fe40ac29344938d661aec2488693127e1324265849b093e124c24c8880893f132c264849b10fe127c43e49418c823c5249fc9fb062e24fc24c894109922512501c64d08d124fe4a084c9099624fa4a0c9fb0996127c2498317128127ee248901e8d2f))))) (q (q (q (ReplayFast.packedGroup 6 0xc9c03687f515ba01941e185691002279c22b82b900b200b473588bb1c32386c45e85b70fd50c9e16c845b064d07563408ff700ca00b47a68e6b03a901f649c891700fa21720eace390a020752176c2ed126d0c9e1738f4c85db225c7fc888e84e300ac34081148347019406f80d915ba00b47a685af048e39ac37080451e6e3dd40d14243972216ba0d1c1a30bc5075606f80d9064e183c1fc8ab3173a0a64176824e8207040c07f8aa7052905761918335060e05720cdc95706310196773806d15d60192035c24304ea3a32032c2c31e9a13fc0168add10022c44032819b143e3c8c0ea8ff70d0201ac80684730e762c7c1cd837d095e29b43dc41d580ca3d34290802d1d5e200456e82e3160239ac0358fef1dfa1fb479b87f911860b6419940659e9a13fc0168b1115ba27cc36a8b2f0d460194194894704e20e6c54481d496631db425e4b2f90023fbc36a4b258e4a13222bec5790af92c8605c8880963f3fbc17141d583aa011258cc4831202126a1fec47707f92bae340802d15d50c2e0e4830a85872254161892293ef126c4fb4b158be606da588c06d1dce03c2587c6ef0c0d2c362bf857b11c906a60d485ec90c7218c7f74b07998a05946914b0387fe12923dccf230f720e6a574c23d15d111f628184ff08f920e633f816b1071159628184ff0ac911ee1ef86c7070212f423d8eac8f73119c3dc844c96033fdc340882105c511ee21d847b15652aa60258aa895ef1adc356864e937b26f4795475f8ebe1f5a575d00d11012a5e3dc839a937b056c82748c3872a26f41cd48bf952e0e6a351c02d15d61b522f2c6a30bc922f670c820b1ab11fae45e88c30fd622fa579cef304c52bb635c854288b70b1c22d4aeb91563cda3f9ce6b0fe52ba60fc850895c7185c7b24adf8d7e0ada56ec3e100d92abe3ec8e47155d25061658eb486bb14141ae44a18dd61282074c50d01d122e6211894085bb009416e46a589fe1a92453c8b9114d2b3e0dd8c9a867b077419e4147836a051a1d9c02107651e2e28a878a950308445d6429182a60a4249fc41915011cbe567893f0e5d2b3e6fb8dfb08523442540c41f1501205e203842119d911f6283881684e311f41ca426584e20992084c5db02110fe65c883f892cb3d740068eae8bdf17bc4b249f19c720aca4b2d01b12c9257e20889f11be90c866bd8c911c3237ec1908d5884fb1c1413e8d668e03257c3808dd09597091c7f942f9847e0be20a0c44f0281077e2b081de85230a4417b4ac59a7e082463549d18206067245cc2070465229e119820913a1128e25188b3038e229a1f0c8b907c12a962bf8aa49583209c7cc8ea492bf36946588dd11b6a145401285891f32209a45cc8db1d85228e45181da9097212c45c8303114d2556375865090ab366c10b8c628373265c438895f0372215243dceeb10b121564388ed712a9165e42a859710f50a46120829105e92aee71d8448956b018c2ff8e3b020211324f6cf1f13da3cb40a248dd90ba248c18189388bc704042e545578c1a1f021b2c5570349077e37288dd202a077c2f183650ed92ace06f80d9033917b62f681a4945b157414d40518dd6077a024c1dd046601247d580508213176408444cf80a207fa175c2eb099d273e35c86989323273c74e48738bb63c9224ec1dd03fa0cf6119833c892f1c1c29a8ecb06c504ae09587071459125624e849510e6125c4c844a3917222cc251884a833f067c0468e38955b3c64252486185ee054c43082f287f30c9c71c8019033a040c15b411387f2044a553c325033921ae4358a648aa308442a84a9f89fa3cd223ec37d08fa0e6a48dc08902b20df241fc83f1da50e7e1cf8a5f12360f4221fc053087e0672256c4ad025525264a4883d1d250ab60d382ad04c52a767f18118952f12a47b14a91826210ac2148c7c951b04c4649842719012a26254904e950f185c15b4a838412333a266c5190d0e1332337c2f90cd619ba540c93f1a5520462ec881094f71afc358865294ef1cac0db41a98d8606a42254a598d6e2962539c84f0c9d29a679786510c1e080a52cc5830c2d29363388bb6948f01842d74a4389960ffa1bac3751cd128de2648ee48d971bbc3654a2b8426081c6284a2780a207ea4ccc1c902fd0376344899881af037406b819c944b01341004a218dc6126a505c437211128162cf83290dd6213c0d249fb889e423a4fbc33d040127c6213814493db05142158f1e93bb042400c45ed8bda185428449db802a392a4e3cf4f0d622c5a337c66f0a111cfe310873e937b11dc82749b9a09e12bc1cd49b582020ffa4ccc68f03491ee63dc8394928310ac2148df6927f1084211841d1bf9246635d83608c2f185c30985088afb15f40d248f18e3a37e2472c6330c7e0692454c2171151233e2ab8698826f04dc46748e38e3611aa46ec6b50d8e170a46cc339067606647c748d781a64082468ccdb026235822f1c9d70bc5233e0988d02919b1b8c34a4737969a40a439b48c98a2a20fc76348c58d6e1ab4328429185221422460c4c90a111bfe12986fe887f10fc1af48a98a222ab2452c5111565228e00888609103073c0734551807e14ac2a842c591c60b14478487f809631123fdc0fb0031090e08687fa835b0a2c12180188337066c0d680e690fb40442458f2b0d721b6a243c2e5090d20ee023883b00cd) (q (ReplayFast.packedGroup 6 0x21612f87ef04ba1afc35c80bb01f6021213bc591022a38e407d82b683f7206c49182771269030603c83b2809b1c1c0fd859b009a0f0205ec0bd01810676223844882ef206c1e5893282e705dc0b9819c8b23003c82b45619bd638142098e0c8a4f38e415b44e789963c3a26ac1c5175e203a244c48909470a5439285de89130bdc43081a10e4a1f6a223c6b70d7e1b0c2f6410382060a5a106c20d0b110ffe6d084131b7d0fee42584a285a7284c33881c485833b0434a40eb80220a62011c0eb1d32008a135c3411f4503ae01183dd004609ac2b080eb04d6158445b426b80460f7437885c70a621ce428e86ce81d71bc42e385991cf222fc0078eae815b10e42e740a79e56093a011c0a7015a08bc01182d319a21c6c23340a781d61bac30384dd060e0c4c056822f014e0b4c160826a85b7119c48c844c85a702b41178a0d11290b061098207042a314a135c5ad04d50afe1ff833282330bbc339411199f21b2468340ad81d61bac1f08561015a259c3078941034e046413240ad81d615841f0811101d6158415f80ac84d7226444888970b2a211a056c0eb0dd60b6c169855b0aaa158401180ad0b7a17041728ecd1d5e00442e58332815b03ac2ad85610b5a2254410888f049a3b341238515015a0b04340899104d50b6e07585610dd6008c31a82db0b7a12840d283fb1faa04643528889034e2384293846687f722dc7578aa5049d0b6e26e856107c2215c13242d38ac21904011411186520c8c13240eb82223e8c52981990232137418983070de60444053824d048e03ac38d8eb5027e11ac3098a95101e3f6c25240eb87c2206c853846d01d50b1e129880c858330dc1048ca083c3094c540411183c2029c160811084d7315c1048d3083c3078405382c108da16b413542c183c2029c23685ad1b4a37441248d670e0a1e2c13ec3831b690786053846d03c109ae6358dd11962365c065870110720e046e6411188da16b46358dd1022232c4065824704f908367508344833f069c0cf41898d6e150a053c44f004608bc2b0811a8047029c011901517460b1c2c88894814f0834011901517460fec1068023202a2e8c053845705a6111c79986f3031218ea106c0230b8a0f7401190151746029c22b82db05a6111c799859f0de61b940c4844b034e3d0c7b3824707f221520c4c59f031238d42218f671ccd029e0118e99004640545d180a70236083416082b5032e294c22d40a7804640545d183e10b5a283416d8dcf0df231ac6e88d3f0a1a2a04128870504ca092c26e409b814e026c7b24149927a3342011c02306820b0c13581490ab61f4a135c14904d612241ee802284d7008c1ee84d484cb099413544d580460d040a4855b0de20f8442b8a9b1052171c0f0900f1e4a17640378817104209aa0a4c14900460fee1a0845a8293008c37883dd1cf6139c41484a907f60b9c405814887f7008c26a85a686df132c1fd41e1822231ac69f803f118d04465158ac4804722f402881e1022222f4375802311da29ec3274023822222f42ad80231e4a176c49e82be804722f41b780230ab601442f2436f822222f4375836f0b7a18ac476864f89360afa315c1110c5604d438d82be8c5722f41b785bd0ab6014445385e486df22f42ad86eb1052194c3278450822322f4028811103c312242de81e106dd12262ad80510dd6215c41485c71e023ce4439865286df1bac4768653093618ac44e81fc83c316f40ee82330dd618bc36084c909420dbc47084891e86069c4c181e0822304446358d3f04122252463cda51ba2204646b8dc08c9f014437585c71cf2204479241118dda22f42ad80511d9a3abc773800d104204442de88c70c9d044637588290b8e39e43298f2511ee17640888450918f229c2ad85e4917b0b1c45e851d1e4d22f628e8ee7116e159c29a811b18d6374469f8da51962353410480cb204122de0198eae913b08f41b7488f98de08246a1482198ca082469c46738afe19ca3f9c33d099d1fae1f085688fb7068c14b47b9834a11642d545958b2a2b3a10cc64f19ca108c6d6420f8c2e0ad2106c20d04323142106c20f041a323210cc219041a355a37ccc6b1a7e373c6588da504221be2160c89d058222da1b7c53706dd1bb622e88b28dc3185c15846d58a3a2512351c5110a2a3752340c021004e30f2327c41f084233da31dc9e70fb512267ae80150911163e71a858f106d179631d862f036e132447a44479d0638d422284470a7e163a169c2d303f61c1c0fe8129118d0b1e1638894857f241c15f8894883b38842f2841d12951796710894f13d1178e6888d1d081a348a0cdd011033516be49f872e87f3406c49c4335928e2a5a193c9b90729019603680a500c90bb6172848a84e31afc52c42438032068e07f89d080cb09c4773806500da0f7c0d1414593da0514214895e83ab1bb437385f88347236c813824300ca11b4536846700da037c0ea832310921bbc19f83d90345075656e82e3048611b43408ff700da00b40ea882105a2275a121d02711b6090c176806500da037c06c865505a20c8c377864f0c1218344da84a48487200456e89e704860a143408b0284870bb440089e70c1e1954556824285db0c9c16b806515ba15a41e18059023600b473585e505d90c9e813880113ce115c0368327066a2c5c357802d0fe50cd640089e708ae) (ReplayFast.packedGroup 6 0x7c40558e2d049e1a1411e8082813712ec18a809b08b6060c3ee84690e3607d474b83170d363e9c2ed85210a11026e37383170dc6183c32885f310161a14760809b03ea3cf440e409b8c1e026c7178966903b21844db480b8dc60c5c7f547dd8dce1f7418a8fa28f6302ac3d887b88fe33bcc48e47b1a0961ff2160c6e30ab2157c16046e78ffa14643d883170dce1b8c2ac8ec11fd51b9e37388188fcb1abc45647b9862e0e9a3d8c31701561ff479e83a68dcf1b9418b80ab09761ff41d388cf1e790fd611483f480db0f84036469382364262036cf2700da008a2aec55d0fcd12e640e85211181060e18b84b903061f92330c2d5210a0b62242c6930de6198c33083b483071ec47ad83830f623d6c5e184e50dce12e418b81830d320f5424247b1862e12e405586d88de7231434946d98d36412c1cc46cf92a63e644ea46bb8de63cca34ac8d118b10f9e28084fd07cd1a3e2da820c8c933a3c8088fe0846707741198b148c7308947ea462b859e077a314c3e1109917d603280e48bdb019475b43db980201ba071c8db07b6038c5e442b18562176c28445eb8afa1ee20a4c14908b5177e1f08920831314bc0c4453988c61ec203fc51900fd123e7198da71b92101c6e644838d62273a240c6490b7e15a2155c1a50556177a1fac21f0456008a1f9c67f0b190fbe32085f4874f12ec0c2415586aa112a02bc15500ae02940e485eb200e041a02bc06f00ad0dde35787f082ab015c15c80a502aa0b2407283df039e038405c810b06ed0556052805702aa01ba1bbc3e1126e046c483884d12661b644ae43218642400458343219a0632ec0b38de080af08a402b428f8a720a3a081c2a90205015e0528056832310ec4da411987de04640d2418984a6010c0c840579592015c563831100ae05560e485eb020f0f8481d4057820e015c5968ac902aa073c80282c91d0a3b6c3f1833f10b61ab4072803b1592093c0c483991e5638948274189823612f41c0848f1d1e056c45d90171bc5055608380570436055416687ed0db6039401d81d9049e0f7c57b88cd01ca2b240c483d907323cac82785811c4a29ca0c4c4bd0702123c747815b0bde18aa0aac10700ae086c01d82d503b2055446e862a82ab093c5968f550db605543578b2d056e1a6c25781c50949055634a82c10cc61984333908b2015041e02b8107059a401c0ec824715ee039401d8ac902aa2b2c74784a482ab1fb457b86e3108a2244539410781ca0f7c083411193d6120c349410780ae00ec10d80c7048e046c19081070fea22ea083c21b048e2b540ec805701ca00ec5968ac907c20b540c48111056e0e640a28f19020e203c0e289e702aa0c341bb86cf074e17b20c4c2d501ca00ec10d8057048e031c08d832115aa07641f0868f070209c445d89eb1131044635b82ab1e3a2b2a02bc8f50c9618e416680e50076086c15c862907be0f64233811107322cb456481d7049e022c8278057086e21f202bc057089a0fd400c411181ca0e0424883df08ce401c30d844f00762b2410281d9031210dc1f984bd0902123c3cb85ef0d72149436d811087e7186c5648f55119a0b0436d86610cce149414a86bb0223235c0884189892203941e18b2d089a3a3c0c484bd10160fcc0ad8ef30bde23da0c4cf55031118a647a8639059a086c15c80e507be119c803803b165a2b240ec824715aa24643148437028918a6123844d1d1e18a418c8acb15da19ba314c72b0c5229da48cc0e507be113c48c48d787c2235a48cc49105f603941e188f787c241547ef894891eb2d9407248d7907a2cac82a48c78caa1f042fe48bd8a2a0eca35dc8dd1e1a0bf21b1c6bb06c51a3e34786ce91531a147a348a7937a0e62451c667119922762819046913312f402d80dc912f334c6a884151a9122461c08582903b13f440e44818ce23f0c8084403888e1132082c6b51f59022608280890902100a447c32315923a1451348738d062cb2430c03303b5062634a81890581212e0128c34908f07b47ea44459e86289412f41a9888e11140d4482189821314263899c902f3bac18c40838eda213c041411580620452406cf7d13b9202e0d2854305c91ce61458738846b082c11a45af889e16ba20ec64120910bae227841c82ab1ab4175411382aa044a185c0a10615121604484848fff408c45144cd8d1a13323efca91151917d628c85f485d71ae4175473f85721cfa3edc02111511e6619d879906711e2e3c2816b02d2325a088c111187d1e166718d9902ce32aa1ffc3ff1b89111e3578446835f00dc0d7417783ea0ad20a6c1a3052502360a6808c818705dc49a404d9c6a030c02647399be2006220bcd231c2a105c707461183de3f122f0c6110fbd08b6116806482eb00445198505149d05c6306869e808b05d40b88044888b178422240bd817a0efa399c1590f2d1c0611d80ba86eb006405e837482fb089c03240ef81de05f237cc8010cba3f5402d46cf866e1bda111c223128902fe79080be8b2b1fbc7b580ba817f165446984fd017d1a06340893285ff2a0c17f40bb81760972361c20b042e3152340c937192a241a339c5950e0d189e36c86268c9f3b14131463b9f6a286a315c06f0e65173e00383b28b830aa482c45a78d723d3a17ec91712460bf442e45959e42234c3f787ff04b90f2e1b88ee081ef30bc3c280f7056d))) (q (q (ReplayFast.packedGroup 6 0xfd20c8c5d903210c967ae8022856f16dc28681e08547366c6ca8d9d0906318a150c6eb0ca509de16a82d9043609da12dc6af0d6e1afc04d416386460ca40b186c70d6a170c12d80311d5d096e36386b513a60fd20d7c23b04b61afc0eb8f64813f149c15b809f1659053e19281950342053c0d742718156251a12bc05705b1090e7c5808b04850956773851d11b606120f4c855042a084c63a40f183d2316c12a80f10a46089c6b1821d11b635cc01683e1014a35d42db82570bbe401c5e84257833e09c415a40f19aea07a462d88db1ae616dc6b68257194a036c078425783d2316c46d8d7304aa0874699852b040a229212ac1e900ca316a0f4c1e9007635b20f4c2551aea08140f48d33007e031c810425583d234cc01f80c71dce35b46ba81eb841240820f4c1e91ada008412a821f03d635ca12ac3e104aa1b546b9425583d235b401081eb86e635d20f4c1e91ae2148c1f081eb1ae6089610f894483d70164828838d194a0ee46ba41e980b2150402a8c6d06c1064e28c9076830b15a4793802282c300ac71e413f808223f2079c22500c902163d1819301e610d200fc085049a091c6c98ca91abe15d400f8c61003a032c82687110e32396c3eb829f14321efc69a825102fa364200fc0851b26091c6af8575049a32a400f8d8111b6364415e87bf1a6a1f344758e5b0d4102462db86f4810b360c00f8d81012232a401982491b26357c19681611b22236c28e88b7043e34d4129813f010a06146c383911b1e1a6c33f88e8830b0244654824902c2364445b821f003e36046af8d3504a6061409fc91f0f3204fc8534185812232a40b08d91116e0d0c1fa8249043e147446d8033010a058e05284d2810b318400f8d81010a12ea0b0c16302c2361a0b1c0911952364c2db854502c60e342e24163803e36040488ca902c6360c1968d930722363c34d867f12ed058e26e8339123e0cec0cb86af05662f420b0cd930b6e360c00f8d81065a05841f083b712c105860488ca91b2609246af857502c236240c28d930b6e14344818c6082c3007c6c082150b6e143449d4091812211c46308161043a34d410280cf1b1a236c6c8852b02c6361c1bf8d931b1614342db854d1ede3a920b1c025091e1bd20b0c8db1b223b9c7a68d931b0e142c0128161068a1dc437e88010b6e2f6c6c4416191b6364400f82151b0102462388c6111b6364400f8d81042a11c463088db1b22360c00f8d81163a2c6c0488553043a154469a87410e8e1d242958e3f0e2e1f2c3eb81e903d6095412b82a10546364c28685b70f7e024c2a5857102c2058a2a9c47100ca3182048c47118c2360c003800101221c4c3a1855191b6364400f8d81065a0a0c247c5b71b25058e0b186231ced11c600e801f1b02364c2388d8706e636442478d35140612ee0988ce0891f364c2388d87003e360410980cb175111c66c1801f1b0211c46c88131122a3382238c01f1b020cb410980cb003a16dc41c82831b1e1d1c38b8827070a362a0bec21f12c9007e0be8c611b26007c7c08d910a1a123c6c38ee708e2081469a85b70a5600fc5408a5d04a61f246af870d0492418c654448f9b26007c7c08d9102fa3184241c02106e5007e0be8c611b26120c6c1824d1952007c6c88229048e3b9c6af8d8700ee032c45e401f9b2614342418d83049a32a40be8c6119c2007c06583730b6e361c2a884711a69120e0be8c611b26120c01984b31b2214342478d8708e234d412485b703c2357a259c2291d5d123e6c9817d18c2338400f8372890733840be8c611b2632a40b2803b1b0e145476387770e32032c04944498a3a08a429a8afc874f145410643738b6e14343ed84f504190c56113805685bb1b0c56d41df868a3b1c4254105804e009464f409b834a19647c240478156026c37387b1008e36ac5a08dd5062e057c65b82dd1b86041406381c901261c643bb8a1b18de01940a580d901dd04163d8809b008e36ac65b80250dce1a8c2a98104830b012c7254105808e026c0af8cb7062e024c0658c6f0976276c5088184808f041404d87b1015632b43738da9062a1ff418b81830cea057c2db858b0faa1c5c04980c70e62032c63290271d16077c72583e50976011c1d386d906e63dcc7ce844883bf077c23641058156026c37386a30cea057c0828cb5004a029c6dc86cf1ad21ff418a8317097606147178f9d011616043d886e70306123a082c317049e026c37386a3062a060c33a815f096616343ea87cf0eea1bf450d8105014e30dc0328205043a328429585b70a96186c2364105896612ec18a87fd01361ec4373831703063e7424181051c5e06142c8856d205a11b42f981b70a06155c224840d1b6515b633a8a31206e006c53844b38ae615b404d86e7062a1ff43d88317030612ec7ce8e2f030a155c2c8840d091e12cc8168db28aaf0c543fe809b0f621b9c18b81831f3a38bc0c28db70116123e22481f5146111268168f4108da113440943158ffa026c3d88317062a112405584bb030a4174247444981561b9c2ab82e7062e12ec7ce8e2f0c5a112218ac0ab0dce0c5c0c184bb1f3a38bc0c287c108ae11240fac037206d029e03c8a571f323e2204dc3150dce0c5c04d89110dc6235418a809b19a224440fa83170f621f7433386850156029c1cc47dd862a026c405891083eb17c42f986e3062e) (ReplayFast.packedGroup 6 0x10ac210841505ba323409b8c8683e7081401b8f3d05ba104c81b8c8683df07ac1028215041628340f78c3b006e3cf416e8413206e313a0f7c42b0842105416e8c51026e313a0f5c20503d6085c1048ee71a9107ae10281eb04163b9c62641eb840a3b9c63f41378bb215da097c23f0031034e10d83e703b503467d081f303dd019e07d8e22800b001401d8cf8800b001461f8067026e22aa064c7c300f7396c71f823480cf001461f8ccd00f6341c0648cfb005a012c09b8066819314ac68485b7041612241298cd90492229464c407b800a236c61f40059a1200142418d06800b14740108d090a2a3b1c3b787770e961c6403d8c99019620940028827209a051c0038cfd19b2333481085810a6e084c2848ce30b9a12cc0068913147a0a741438cde80f700cc2598d090a2a3b1c010876f0ee63a7c0698cff03d6088c6668209007e03440648a6b14de338c097838f1a0a01ec1248cd880f738fc28a857513aa3a7472c807b0da219dc2d8852d1ced088e684824919b23a742d6822483d7342428a8ec70ee63a7c1248cd91d3a16b42ca8147807e07aa069cd0900420ba42ba8cd901a6092464c40d39a120084174857519b2034c28a8ec70ee21e542dc83d1073a1dcc74f858b07a61b4c2b883c30eee1c641a1808f104a298c46180751a02104c0a341e7884a002209bc03b19f234241118d07026e120c61f41378646088c6838d090b6e04dc004803b19f214541f0802d00ca08140ec8315043a338c1db8ccd0c3e2484295829d0a961f0c3e38e5b1c7e3a7c11a81e708f633641288cfd03de3caa111c8db187e1474684803b19f214541f080c7014a32641d980072042084c1048ce30446333209bc1370486341c3f5822919c60edc7d142438486185c61f4243826e0f84684871519c60edc2db8ad0826f0f846848765026e075c1588d070b6e185c61f871507d6018467189210c1e3d9449e8967002e026405983a3032e093c1218822856304dc3b285210c5e190c10f855919c640d406a86a5056104de2908f4d187e185c68386430c8204dc67146179a1200ec2418cf88b2b0894666448998360f3a17bc32b11b90bce11c859483df090411f8ae282af0e3c127415382a617bc17d8615049d054e2f782fb116e02a419186b90c2a0bdc0ab8153032a0bcc35886bf003207bc244822911e507be0f780ba8c2b08e4120865a8bcb190c84645e386460c5411743298c3629fa191c329064603520f2c1e5143117462ba83a68727031c43583d109a20e74314418d872606322d9d02500220e8a1edc861049d096e01b864507b6096c13b456d8aea0ba21d2c39b07320f5c827401f803e0e9421484111c21155e65e81651bb1154e39788b90b5e109c70a43c584523e7a11bc67b0a2615d44ea87cd1cb61d2c2e8823685d316e41d34293878a2e1207fc3e105260ba425180ff10b5154629b87ee8a9b3b0434c43898d720e247e6890083cb39040f2447b8a2a3a921e7c51117b5058e0b183ce82ab18540aa42f982ae0be216dca6d05b50de6554847a862322fc19a415d86220572056c0ad14850d66009837885d70bac2f1428d8a321792083c1d703b209047d0828d0c2e0d6206ac10701a9148e0a58ac881ab035440d450b83ae1ce21acc1d9213614241ac908484cf22544658267103513e63708910888f115411743fb80ae0b42181c78b0f0a32cc0b28cf08603111c427846a85130b0c1fd4283816e2bca0f8c0b703e109fe28284fd13990846725822e820b20d447782671169007e1d284168013041469780091a5a00ec29140098012236c624801f040a082436a8cd4803f236c624803b1a2e34bc28a8211193e032c00f421184fe00ec68b8d2f0a2a0d143b98e9f042209241268d1b19ba342c2ba83f3071e34aa13fc03b1a2e0084082421191b63124697803b1a2e16e414141bf807e008428a8a1b042214ac3b786f515ca1b2471f85b3037a06fc52442258a3a0892106c3a9157d077e288801e820b041462440098b5a04146248d2f0a16327c00e80cb001234b42e2850d0906345c1bf8ac11a310026697850b193e041462480cb0076345c28a8009003f173c572400980760fd42d68d2f0a16327c0828c49003a032c68b852719ba08241098cd519ee14dc1238d0b0a16327c6978515020a3124065801d0b5a077c10683b30ede1ddc3b984f900121d2c38c87491d3e024c2c5830106060a2413f801f04a20aa40fe45278a2a2642285c03b1a5e142c68c8573020a31242d6890d1a2d148e2418d168a1734bc0828c490b5a0e1c68b82838a2a0084106857504923372082cd2f020a345c2858c9f0a4e091c685852311b634b42db850d040a089c10e8cf719aa0cb455087cb0f8e1d2474f82831d4a033c68c837f1a35148e2918f4c8a4f327c46d8d2d0b6e143466e8e9d0f9a396c50c829f04a223ac66a450b91b634b42db850d0a15041646d8d2d0a22149c68d8d2f0b6e153408280db0492337474e87cd1cb638fc11a88ab19a9153646d8d2d1a5e16dc2938d1b0a220d1410687730aea15cc74f8cdd1a32162c1238d0b0cfe0e0469545279a5e236c69685bb0a22149c64f810514ca08343b884f50dfa153410280648a4f236c69685bb0a22142e1248cdd1d3a1f3472d8e3f046a335425dc21d00c9123e378895a88e3276c5084435834206640bf43738076)) (q (ReplayFast.packedGroup 6 0x1dbc2538ec702be05844e0406980d22914213803b145102f63c488fa80d3267c034838b145101a64cf8045082a009c2108a3b1482176426d8069149614641f786410d0a1a2c232832508721252034c99f0a220e0452886451469011601d804500d202f41a78a2916fa10a42a38a7486db23ec5b4434f817a011403484250826188c5228bf304df00c481b42378706279205ec0bd008a01a41c7838114a228a451a857311f639943e6842b141e01145288069082628ec07e8a171ca6288a05ec0bd008a267c11b8391136108de0348237085600e211bc0450a8e267a05ec9ab133601a433c8513008a267c2128429136200e448a89ad070e26542db8584808b01a402280bd1356109404440bd808a01a405e842b011102f6022806913360d3c4c783b1130a144c04784c7098600e407e8397006e25d433d836d132a0e1423b86bd07fa269c21b82371346230c05e8fef0b3a3d5447c85f5137609bc42043b18076107c4d8439781fa285a1a7c413011300ec4d8404580d20d3c02280890cb200ec5be4089808a02240348397076210241c580fd08760e045b4443b898e15cc52f8e650f9a285c7298b4888130ec42048423071629d2204c38b16f10ec6289841f070224aa1cbc38b072e107c2098bee872f2de42048b74808b01a40448513007601141cb83b1098e0e041b68b68876301141cb80690112144c2638413085610ec1c083b106da29f221dc4c707020db45da441b898e131461143b1808a0e5c555843b09b611b403784db098205cc20d83b108f21b8c4cb441b898e130c26084b113410e5e01d834f00d202242898b7d0c46104c5f980fd0cee00944928345177e1dbc02987790cb62e7a022c03b069e01a40448513011e19ec20d8b7d0c462d5c012841317e62df41cc8053173e0f8c1ef804513f2200c32d404582c23a2c022839687c7130c26083e306e2262a20dc4db081f1304499434f80d21094207842908360d3c01d8b748837106c212835f80762de21a7c08900d21244047834f00762d8c0298398869f19e426384c3098200ec53a80fd140e129c3d287791cca0d3c52f8b68869f03f43178041098e13141a78353170614bc55882250b7a16fc0564089811200ec5c4408980d21a8420f8c0e80a710dc1d4835f1042022427280528d4301a428b84c309822494209842517962fec60e84db08ee262a273c4f71da511e622984e71e2e10e423c81a48cef28444fc4659883e250a182c32d060918be50889d88beb17d401c898f1eda40da27bc4f71211188e212842b151d01a66188069131a19645e783a9098e13043178a091552236c615897d0b6e188c4bf462f931a01a432c8bcf06fe2e3c3178a550196051c3368ad88c5f19643178bce8cb326342b98659171e0e3452a88fb00f21e3473287190f9a20943df8a09205e30aa32cc8fb0c8e39942db876f1856243c46d8a088c8f23ec721847a80d32eac3238a090cb21de43b78677205e2e3c034872314a919de3238a090cb21de43e1867715b214bc61586998a1a07ac77846778c8e12ec5044659898a1f444848ad901e630aa034c6471412263426384c50a8e002432c876f0ef20d343e88909007a2b64615821f00d119660138ed28c8f131c2628041069a1de43b7890f0cb22954323898c8cb3131c2628041069a1de43b7877d0f12263400e8a5f179e3b4c32c465b898e1314482465986fe2e3a323c38d171d19161a28e9111f518be1c1898c81e301dc03c80f08c5b352c74282d08c471bc42e1461f80a60d7a30bc54503d504960928682829702942fa40ef8392052c06d80ee8c23091c12e402b88b200ac01880e08bd711b455d4417917600221fdc3e111b6015c2b443a1840a15a40f5401f87f6007c1d0800887f7007c20b8009081e3472191c32307f5096e191825a81ff0c8c07f4191864606422e5c3231c89095e1918256808b0c8c02244b9864612e204dc32301350c56191831480af0c8c02b43ef86460fba155c32305550d8e191836282330c8c08c414d86460532267c323099d128e19184a281df0c8c07744e78646139a0b9c32302e502b619180ac86df0c8c1b742db86460b6a2d8c3230fe50a36191828c83470c8c0d1459586462c322bec3230af915de1918b248a970c8c4fb452d864628b2287c323156913ae1918ab2887f0c8c21f40dd86460372266c3230999132e1918a3681af0c8c06b44c98646239225bc323100d014e1918052893f0c8c360449586461aca244c3230cb111ce19185ca88b30c8c28744538646132a1e9c32309910f46191849e87470c8c42d4365864611ca192c32308b10b76191845282030c8c080429b86460a6a0dbc323036d06c619181b083570c8c0d541a586460692158ceaf1dce003419242a791ba125425e84511bc1079e21381e6850f0c8c39284ca8227005c7d385fb02260df2134c3230c8e17aa121cef31e9d08fe1f284eb096e01ba105c00f002e082a111c00f044504f63b387630ea61d5c09e82a6846b17cc2f881f0835f3dec0f681af0db5088e00b8700841718447eb41e9848e07a20f9d01506461b941b285c283df0c8c22c833d045d0416102810504ea09a20f5c20500ca07ac10281ef0426085c1048a0d03e6334c01b8f3d05ba104c81b8d5083e70d0c085842b0842225c16e81371aad07be0f581ef18a6081c50681f3188e) (ReplayFast.packedGroup 6 0x26b454980fd01f60d3401e8e89003103ee00080f5000626b207ac0f3006a03d44c79039007103d6484800380be009c029838f0706000a079c05f004e014c0348985084e045a034c42100bf000403389b1170603d4484400180ce017c00080890f0e1dec0df400180a6017c1c1838f004e0004001c00300d22eea001c77d0f12131c261800309e60da2034c419177d0006029805f0706131c26184c50cb6106c1a6834b000e000427883450ede39941b589e501e62ae202fc99b11b6019c4d889af0a2a2bc432d4027806a017c013805300d20e0c5da4069806a017c0338b7517f6131c262851511f6000c732834d0ede2f9202fc067004e017c03489d90cb603d63be87890113014c1c1836d171101a602f802700ce014c022838317122da447d87870ef6106c4848ab113862e0a02fc05f008a176403485110a5224243bc87c300a601142fd88610c3608142a74069804e014c034877d0ef21e243b78089030609bc5494089898e130c38584f30a2a0da40298383179501a601384c70986131432d834d0696001c000803d09e20d143b78e6506d601a4013823700a501a6355805280bf1484022402780ce26c401389af00420222013c05f0ef21dbc013405f808a106c484805e804f019c4d880530a8e00e401380688113196c3bc876f00d30d1428a899a80cf011428f886500a500d60298067006a3ddc022406780d226c4029806702ce10440e9406780ce01a45bc89b100a603ec07a879f0ef6106c558810b01122762085c9b1008a131c262804120860d4c5c185250a3219042b183dd08d903ee0858b0901f60452033c06900a610142058167039a03d4033838d03a70e3c5be41cd8f421e243cf877b00d2014c26381bf071a0e444cd89ab070e41ec4ca41bf921206fc5c1411580a604540b3c053029f29d41c6803880d3101c029840d00d2261408bc38f180901a62068415022e03d43cf877b00d1045e0a7865b0ef21dbc50d811680cf014c4d380671355045e02981170062059c1c7817907da269a0b3c04518322c4c28c86410ad5045e08b8052829f053c029811700a600a40b38fa9134d059e02980db08e1053e02989af071e27e208bc039071e2a3a034c909083601a446d8053152626b4566808981b62be2034c41b0cb6272c4e280bd1f2e011202fc9a9138626b2029c14f01120e0402f8167022e109c20a8c0517e6014c5cf81cd00d230620e6c05f022e109c0b38c05082a2fcc0c1c9fd0089045e0b3811700be2a3c545840d150a014c53c806903062a4a029c14f00a60222034c05f0a2201a401284f70689060e022811700be2a3c2068a850bb2059c20e8a8a82cf045c02f815188421064547414f829e103c254840f02ce022208bc151022e017c1a1806f09620e620a8c1510a91058672680f482a302241ea83df07ba054426d84e109be08fa0a8c117029f017c1a18398822f02241f183d500de011408b83e303aa131c2628183201217e42318978822f0e0404440a795f6176c71885211e7a00dc42c814f0ad60b340688efe8113017c4cd8515014e022401c8069004a011476989250ede26543ce8151134e03d408b41518112420c01c411787d2263a053c05f06860e6a044c05f0112109c4d5408980be022421089848113266c05389ad022e26240228089131e017c2ec8343086e41941ca411780d2017c01284e6814f0114044898f00d2017c4cd85150bb2009428c8421130a190455186750d0a1a2c348832512ea14240b286cf014e268c2c089948113105402fc089098e1314260805f130e0f544bc405f80be00ec53a806902a2058408b8b7c82c302240aac4c70986103c1ea84a912f505463f4803b0112131c260815102aa25f41d4839882ab022402f82ae82a3022402f84c7098605540e6817f02a205820aac05f1216011426384c30982262c4be81d302a205fc0cc852106f6168428181550782100c236847f09110abe0e6817f02a2059e26384c302c30f544bd411782ce131c26184c110da21c43e2886e80bf011402f904b1361017e034805f008a130c26284c102c20abc1d483af006e14841a7898b130e0d5c1aa873301fa110c0b98116869f00dc2708458855f131c26184c112f612a44be416180d2011402f904b1e7a01a45c484c709820e641d4897d055e0f7c4bf882f0b6e032c5c1843d13b1017e022805f20962d8a02fc05f02c106fe20d865b156203cc4ec405f808a057c02f869d13b1017e022801d0082196c3c1870f0196393c02f416182be05845c48b8312121de43e18529170601141f5869882c3057c5c189090ef21f0c29489d914ba2e220afd04b008902f6484865b13fd01a60228069141e02f48258a28817b02f40348a0f008a10642038a45147640b4258806e81eb174c07a8930817b29045288515008a267c05e83ef1496057c4e08065040a16dc0b088a1121105864cf8a4102be29440228069017a0fbc52585b70c8e28d41c08a45081a21e20afca41008a01a44cf80bd07de292c52885e9143606fc3b78a150ef2399432d88fb145e19b451a40bd94a2057c4cf8045098613142e685d90bb628ec50e840d01ea29141f883810f4202f451a415f808a057c20e8a4a82bf267c26184c102be28ec2068a4509b612bc4c5415f8cea294428a8069141e011426184c1205a40f42578a2f148a24243bf87790f4e)))) (q (q (ReplayFast.packedGroup 6 0x19d425e81c906ca256425b80290c02339c09f8c3c80e3009408c8513018e3ee41ec81150c9a00ac01d853111b60f84038811101e2319c2bd84550b5634ec128895904121cdc0378daf19d2282c184411182320f6435881150c9a2c5c46d802b0d721afc1f08381022209a44ac8153022e25641f080c708aa08e418c8c63028e34da08cc3d90d6204543268b17005600ec35c86bf11b60f840638dab1bae32dc28b811900e201e403b8dbb1ad60e0408882690472256418c85ef1b3904666378cb7076636aa08bc22515a904561f088db005629ec02b83c6805700ac01d85790d621ae404a81150ec20e6208ac0950af6044e34881568057236c1f086b1211a14641ef85310d7e14242ec81150056044c1c0838f01462b243cb8b30805701bc0e4802a822b0f8405c80b70361044e1f0908d11b614c428c83df007617943b580a50a1217642ed876d0d622c5c35c8ac9165a2664245819d054e0c6417c83aa8217146c3e94107965a04a409240fd9f0e046454e40a981520dcc45b40a981521bac2e180fd12d20354365859b020707ac44a40fd92d203f2054c969015203f606a824d0d8902a6054902481f71adc306836281eb15542ad86eb09360b9430781b706e615fc08c88e108a63a0c24b8fbf0c9d039e22b89fb1866050201cc37307c200e410840d78d4a2b8a042c087196237446e688391b2d020e123833a80db141c0d4405d845640c411685190c8201b200bc52101ce176c07a8195032e01743338299063a005c1418f870106035c127405d80ba020e500905080bb176c2fd80e701f603f402e87e30b2a020c06a405d8bb6039c3f186e31c560a0c16a828b05b21a2c35886af0d9a03d40ca819709d6035c1e181d1033206cc0228229020604bc042805d048214241ad846a8207039c3f186e303ae0b6202ec2d9045230bc16a828b1c560ae42ed85e9025e02141a48241020e14241ad8457064221c426c87af0f561f843c7859700ba189c43a88510d4e1fda07ec0fb0bb60a6414a80170fe228842fd40fb81ea06540cb80d701ce093a07ac5db01ea039c3f180d481eb0a0c05b810281cf1a4434380fb007617cc12685db0d1a03d424d85a1061a039c1cc40fb8bb61872073c6910d1a176c14c888301cd03d618682de81e738246e08d4f1aee382c15e8cc281cf005c1be8b1909fe044a042c6610a8606b428440018002021205ec0010e41029e00084ec80d3000438f406780021c0a02fc0010f79015600087ba80a71a3434381a4808b011c3fe8ed9008a014c01b85211f4e061c13b40538ffa011c02285f315ae01143fe80470b2217c42f98317014e151c187824f0fe2165426482450d0a221a022c0ab0f7100f63fd89f08073012c11740358dc61212018c55d093500a61f082db050e3c5a013c0e7017218a2001c5af0e5e154c0f38d228003011402980310a32000429a800300ce20b432089b10ac600d40aa80288007009c0298003130a045c0138003181e009c00189850a2a014c1c18bbb11f615cc73287cd07e609345a94029806216fc0008535008a146402984c7098613041c183dd1cf6121c4d04003868600c400080450a3214d4320856307ea0602000c00100a626241c68b63000629e42138028806b131c262843712f20f542324031807a00e40188053049a00ec5a489b1006a05545be8169164609245708b890aea14342db867f0b0e1d7c182403980be00f401380391672000c0988a8a8073000402280bd000601540aa8989007210544c785d9086e41944ca80691335015602f8003007a01544d281310071015602f803d0002000c02a8a7902622ca202ac05f00b200f426384c3098203cc05f805503d608bc45888b30f8a22ba079c24900a50156022852100a6093401984c3098225bc2a08fbf00aa19b410187331d2e262c2ed84e308c615342fb40bd817a014a02fc05300be02f64d6800315260e3c2138c1880bf014c013805f130a0e0c5dd8069181d017e000805f017a277c4e5896f000627bc20a89c4817b017c25d805313522b4c1c180691571017e029824900bd01a62db864680bf014c02f89a315fe0e0c2db864715cd017e02984c304a6017c4cd8383155e2f2a02fc51100f616dc09c403d808a14840138715007a27d409b825b007627bc4e2841513b100f60298045049200cc33e802700d200f46048ac315ea017c607403d80d200f40298045049200cc33e8137017a105455e40bd817a10545fb40bd882a2bbc288834303c216dc0c7406980a6011412480330cfa00c4034803b15c20adc5c440898a1a2a02034c05315620e344d44067804e0d7a01ec053008a0924019867d007a000c01a8a9314b6298454c805f8a2216dc0f0403d808a1484013898504b600e201ac053000600f2018c05317060e344d64027804e10840008053006a014c03389b1006226fc4ec40318266009e02980270062053a01ec38d14e900c60138045007a412c4d88053006240dc1f68b7516120584044403d80a600c40bc903702be2dd42028b7c806b2d8c1c68988804f000c0134029871e2e7a013c03900a60e3c0a840038a8e014a000c045098a00d4013800100be00a40018bef13de2fdc034845f1c9e2a12001c02700be014c001898500d200e420c80fd1c4626aa001c0010052000c05e4029800200d402984c7098a00a407980f517ee) (q (ReplayFast.packedGroup 6 0x369428a801d0fb22abc72d838f0f9a373424c858c804301ac6d28021003a16b41248dd10ba2359a035c05f1b9e20b400ecdd119620164043806b1b6200ec6d2806d1ace091c6cb805f1b9e14d400e82e700e6209c0498db502d625346e6835d07020e746e085b9119101ce00e892880db007402f8dcf0a4e41342d687111cb6089414f8d3e80d701640438cb100da359c1238d9700f20214035838b1b820e7c754406b808201640438cb1003a2cd46d2806b0a2a3b1c1d3807500e61dbc3bb84f50ef21c641a88093023e06d40b280bc80f3010402c808700be373c17385ad021636948108205128a2b12036c059010e32c402f8dcf0aea01dc0358ee7040a087c0c48d3e80d732c445e8da480bf017c01d8da480bf120c6e8405d8a0613fc0044051864a0022018c1c913c5007e09188728013159c1b98562800f19342cf86eb12d2002414d855506e6001c222857f11c2114c296855b05ca190c018889f161e12f4037801e806325a4004837305a2001e00489690aaa156c2cf829b05ca18dc25086430a5a0ab405483730dd600c411d80f501fa001c12c836f00a201bc48a81730749014601d84a4806325a41b980090aaa156c2cf829b05ca190c375889b0ce6001c7738edf06de1292004c9690ab61bac2cf80090c1e00c424d82a10bae17f2004c9690ab615541b9859f088a0a34476823d1409001e4f3858e8003001c0008ceb00120e2c672400999ea001c0008ceb00120e3c64b40098a2a001c0008ceb070233a403c8009079a30f2004c007000233ac1c08ce90ae6020c01285b7074d001e01d8ce519ea001c102800919e6120c0328c3c80133394003820519e214740f3841919de19042b4805d0309001e6728cf50a2a001c64b8009187a032c2e790208013020c67a8007192e15142418c3d00d60192003c06d000e33946788cf5000233ac1c18ce900be023c2b98ce50a2a39c41f9867919c60144004408f8faa1dd446d890f1879017e0008ceb19e616dc241805f187a1f3c06d88ab0dfa07ac1e7887f19cd01b6678800719ca1064677405f800233ac2db806c800f00041c68cea8003000401d8ce4800333d42dc8001192e001c1248cd6800f001c61e8cf50a2a15d42c487cd1cb6017c67983a71cae0944129832f1995017e67a85750a2a0d0c048868f1cae09444754007804215b467a4001800230f406680c519e600940038ce719ea20fc0a3839d16d6332a003ccf5000230f40668025011e0d0c1e185151da60ba41cd886b0ede1dcc27a84910ef23a7c820907d0b1500060628cf3004a023c1a183c314ce33d428a80cf0a4e335c53283a710d620fc7dd876f0eee1dcc27a856f0ae20e7400380730ef21c6474f8b051186024c2c58ce719da06ec36983510862017c219842f0001031639687731d3e03a467a80c519c639440048cf506860fac04840e9987a033410b81de818b1cb43b98e9f01d2091c66b409199ca16d42a28ccb0a56024464b81eb114902466728ccb0b6a151412481eb0dfe335a041c8db19e501b623d838319d101ae102803b19ca009467a8cf3043a024466540518c8209540288373099a2a7a028c19306e60602026c06d040a0134365886710ee0c1c2d9404d80a2081403681eb009a031403583130dde0cf418383ca80d7014403681eb040a38d406285a50dde0cfc0cc83bf123e3b5419e84fd009a181c041837f07020dc43ff81db1d9a352c17880111dc21a6c200827f00d60baa062c20500da07ac028804d0dde181c032820103fa003400a87f90b523c8443180c506fe0e041b8867d08e60512062c33b05f607a2041c06d00a21bbc274406d80a21bbc73d806d044a3f52036c10500a2081403280b9039e2c2a028c6ef040a03c4028806d03d6170c79981fd0b321b2c43385210eda3f92036c0f1040a019403682b100da03c43778eb90332020c7a1406d81e2156c10282cb147203c4377806d0b3e0432036c6ef0c8618dc32682cb01e2156c1f08051040a044477384b3116e00340078011018a3c0c08a85bd053612841728f87049e0574096806d1b8d04562e38b270b32081403284ef066a0bfa088c55b040a3b32078c20501e204440f58065022a045e49a8275103504561658765049a18b2088c0f1040a3b9c377806503160a1432184b31f0222dc11283c7001a0044781810d020a2cb441b8b02821b097c123872881e308143778b1706823ae419d81970332091c07882850a3a08943f7810481e307ac469810504c21afc4eb87930a76168c290850908ce176422640c186e61712038c10d10b900ae2d480bf0cba111a014c0a507c200a428e8f1a8053236c59686b107c204543268b17005208944b390348053046408a864d005600ec46d80c7005236b46388cb90a2a01c40608dbc80531ac408a864d162e00ec0148cad01aa236c4ac806f0856325a038c3d9022a1ae435f83e104d2044411282228053046428983d90d6204543268b17005600ec35c86bf11b60f84063802918ca0074038838104d21cac6d3895902a619e46ca81c3063218546b0407191b6319400e83e1018e0e646cf88270ae61c4438c8e5b0fae08947298d391b2a0a7c83f82470d2900a608c83df07b21ac408a864d162e236c5968ac900761ae435f83e1018e0094038836700f2209c1cc87110e261c6473287090fae23fc2158a5708de) (ReplayFast.packedGroup 6 0x940198cbd005a31dc1098090805b009401680db1d5e02ea06dcda1040e12ec6a240339b42092412680331bb21e641968893042a3abc6f540bb8b8a023e3ad88b4804b36847f782511bca08140eb81d901b6087c1158d450446009463b8b4d0e6a1cf43a2808f049202ec12e87ef04be04b40d08388811f012c65e80cb011d036e6d080db04920934060875b1bb21e6425f40db9bca09446f58529040a32f406d821d1a8a2d3471f87c30d3237b206dcdeb1bca31dc1dc8dec81b30a7415486fb1b09031663b80b1826637a204ac06518ed02460658808811f09e415d88148097012c82840598eb6085c45a404b87c2023c032821d11b636846a2875b009609241268d6f15aa37641db8253065a239a025c8db0eb637ac032821d1a8a07640478da11bda32f479182bd1ade11f4123820f076e177a018cfa3019d00be018844f005e236c03283150caa055a018c065005e0c5403288db009600bc803803101b2275c13080d480970f7c02580591f46031202cc04b07b200c44e388cb125a24dc02c808d87c224d202cc3df1266045435780650062018c06d83c300b20a4c23087ab0f1e02c41b38907033e426a025c065005e0c52018c03b0062091c04280d48063019401781d907b20f7c030806301b2037c11e823b03e2006404881a302020fdc1bb80310bce0c042524031822a00bc03280d911b61adc35c826312a211d43288911019d00be0aa85f902aa0194074863d00622aac025802f06f20432025c0e90062136c5558155012a019406c80df095618c406d804b0a1e091c04640318076036c1cc806500c6036406f845901b603a4030803102aa12ac3189007041a049418c8be109d6045c80883d9209e21ea092c06501b6036406f824f01160f7c2878466821b0f4c42c40e980ca089c0328155095601848018065200e049481a810d003a0194803806301aa0f7c11d80e8824b019480388db059a1e4c4a880d4811b0e04092808d16610436032900711b6035408687931e9d05560aa85f10be61fd425d828301a9056617e800482ab1fd45b2815502af0f7c08d415580ca3e9c0ec856b044e076425d84f90039012e1ec806500c2036406f8361087e40c41ef83d900ca036c291804b00c6056425e850312360e62068c2b309aa0344407415385c60f8413240a98152247a0a6c4a301720532054c2cf015101fe37786e900fd04a63578dde81af114400e407380e6190c0038229092501ce32181290c8614641b982d9066e035c039415198ee04c4686414f896a03520a4c5370a3a00220a3c0a507c9005600a87f9057d04fe22d80ce800301bc7468000825b379c1988d44815b01c420b405d815a11fc27d400f8dc60b0446a400786e60b64003800f0a3a0dcc2e48f250f69003e1e2853300ba12cc0078373116e05f428e85bf049e014412282ef05b20cfc4c082d6800f0dcc2cf8007027e16fc28e885f025904fe4d9800706e60b62096c72905b1035e3438050804b3dec11d80d6804301941138dd711b612ec6ae812d004a380c025821100861be47d180210db60d04123846b1afa1c6c12990a68087275c80386db01a900966eb81eb1aba3874295803b1c02010c6be824704923324012832900433e8c1a0818d11c60082021c0430a5639641298e3f0f021f0c216903f0c3609ac235412d91b60194113812d0caa24da09cc3e105c504de668801c81a7034c0068174825f1a1425e412d8c421cfc00e4129899a01fa092c00f06b1048e0e7888e823f0ae40a441198dc61bca08bc1a7032104560418b16822322dc2e2410d8442020c56a80d4821700742108000814f029c3db4103800e25a207fc3d9209d03f610c801c81f723c438e8d150846380207ac4fd0a0a182c46340f18ab20a32077c06f03921162074c11b02e21142067c45708d60072066c083109103263718fbf01f608cc46f40c588da007205ec083068102460d581630bfe0382039ca9f00e5021e1b9848e810b0edc041c1cf014a1c9c04383df011e374c5648e85016a02cc0488083067e1d94356848105ae02140f581ff05522272042c0a50e4e023c5648e851ba602cc04888948107023c5648e851ba602cc04880b5039e0f841838337017a020c04285c105960e8444a40bd8a0615940ff81028107023c6e980b51d0a2cb43fa80830153013444a40839dce020c16b80a91dca040c0ff84fd08da3b340ed84ad00222c0a054c5050a0207fc54340918fea0f8416783151fb61e6c77285d70aee0cdc823408f948e0192043c5ed044e0392042c0ff016e0532013c3c3014a009a041c3e1091a0fec79d84cd0fc501e608b889480eb244400e40738a320022036c0230f5901ae29a800880bf01bc41e8000805f03640774021876e247c46c8bd4803b007463584bb00be00846e78d3f0a5600bc1248dd11ace032434c402f8042373c69f852b03d637042dd8cb1005e22946d2405f80be32c41c6838f0a8e36946e684270001017e6e8803b1b4a14540128ed30ee21dcc3ca8e9f00d611ec02f8db51b9a0e046e080210b8a033c1c9881e80d7007463588db2125017e0128ed3074e1dcc2ba8e9f1ace162c123867f1b2d00be00e8c6b005e0b9c1a34021803a31ac173822b1e99007602f8dcf00d6369401082251a7e00fc1048dd110220074124827d1ba2359c2ba802100be373c112870500d6))) (q (q (ReplayFast.packedGroup 6 0xbc00d81db00160c641cc8581049d002e008800d0a0e13fc281802f014a2b2459682410d52090c7e382968003012c06a800f002e17c42f98001009608d41218ef300160b4200bc00f0002005c025802f05aa0b6400e895103da007c56f401d801e012c00082d905aa005c017805b00460074596831a80473e9c35784b8803b02640078001002e00bc10d809e8003008c025801d08b6011c0004029916a1da484e400180960f84000805f04e6225200ec0230096003c2f985f1003a3bcc09c401d808e003c011804b07be0f84014860f0c621834668801d0002017c13981348053011c00785f10be61b8c011804b00760f7c1e183e100a606941ed86630cca199c09780290db6002c24f8cd10cae01644998001089e2db41398768805302044184023801e0f7c011802d0dc600a432b8467005e00d4007802d046a17cc3718023008e00ec1ef83e10cae08bc0eb8041089a0f640a380451f5e3af422a811307310116029809b049e0344332812f05a6229a020c8d3075a0d5c1aa80c8805b003c1f08819004600bc007804b00760f7c117852103ae00c401a802d0cda234c1d68355108606943458ee90a42176428483990492160a016c3df08da00b201ac02f020d00b6017844b009a1a7a011c00f0096008c11a80d48047003c2ea861c801f008c15c804b005a00d4488800f19a100d601687e500460ae41ef80350dc601ac329804108cd00d601687e50046011403782b9009600ec1ef802f08b6007c1598035101e3c640e2805d13c100d623684a4805b008c022806f0572012c01d802f061a00b4488801f006a3c747338144806b008c025802d12220ae422d81af058a0f84568804500de00ec1ef80350c2618642348457160603ec556826d0f2216dc41e81491a4900d602d80dc805b00d434480230572012c1ef802d144203746688a6d0c1219542af81f1029d00d637180230572012c1ef83e11e3a194c233806d006a3342036c1190e3600d436a402387b2008a02ec8f30a163a5a011c04b00da1ff401783c300ee0bec03d82570dc627ac03f875507c2258436e883d0646183c03780a50076017406e8023089e05b4434405d8dc61cac1cc8845028a000c2be805c80ff01bc01d83c3038e2db424885ae80f7017c22e8b6c80ef1ff403b806d00960f0c1f0869b1eaa124403d800100be09cc0e381391ed21da203dc02f0d3612443fe807700da012c1e183e104ae01ac03d81c70ed209cc7fd407b809601bc41e815880ef01dc0178057008e01b4025803b078602941cc806f00be12440e382fb01fa003c4e4407787021a6c17d802f00ae00d4023806d00960f7c1e1805f00e7046c5b6406d87be24ca00fc127003d01ae18688a2805300a40784059808a017a026c0991659012e0e7802f014a038405a80b3165a0134066804b07be0f0c0418b170d5e01640a08895045e02340eb81dd0d0211b401e8c2d003a04c47854059839e00bc5968ac90746013402588d3045e2252026c04b03d608140e7802f0106021408a86af049a2cb45648e8502460acc26784fd0a0a0c1c07581da809703341f0811500fe1fd4041875d00de02b2020c3d902dd00fe2d48f688067366c6318cab1b2a18ec049402d8052275a011c0290fd9006e0e480a3014206840bf400b95d21b6a004c0230016006c0048fd50a3a089442b806a804b00dc3fd40098016008c004801b0a6a22241dd4009803600241148da08013006c15c821f0016006c01180250a6a3f5411186a512e2075c17980bf0012092412383271bb2251c05485ee804b18e458240238036002c46d8c77004636847c0844901623432011c00b0036236c28e82b900461c1c03640238036087c6a2837311b631dc02584d3004609341238cbd1ade032c1634023857200ca00dc5c50eb6009465e801b04a237ac005804b004602fc11e823b005a091c113821b1bb231dc6a28fd5019600fc193827118720a02016c01b001637ac05f8023048e36846ec832d124e1ea448f8bd0804b092400580bf0035008e0058801116a085c63b401b8eb637b400d82051bd6012c011832b004a089c10d8c771a8a00b46b78249215232f2016c27b00f61d02012cda1004a00b463b80cb197a151c0a8402d9b42012c475802d00670ef419d833902522f52012c04b103d008e02584d28037002c38381eb011d002e005801b004637ac2e2875b116a085c30b88eb18ed008e025800b0036008c08280248047002c06a80231bd220a43d9801b0016214c277806518ee1bb4104804d01ce3512011c0230036193416b8de5004608b463b80410c9a37b400d800b053a001c0be8111048e351465e8d6f0412094c0f2402380360194011801b00163d74006801b1d5d0096415880880370304012801b0066089c6d040338036002c01682b90036002c02583bd06760ce45ea86af032e426a016c8eb045609341238d451bda37ac65e82bd1add006e00d82291b4200943ae806f02a1009600580d48037002c06a8deb18ee37946f683b9212232f43e1824d0a8e1de41de8edb1a1a410c61280c4801709440128ded001608a4113821b1bd61d6c63b80891a89002e04a800b1bd6171402c400b9bca0104012804b1d5e22dc7c08073001a006c65e8d0d1bde032c40282091a8a034c4898d8501b203b43a6800b0e2e01dc6b782470aae024a012c04b1b42) (ReplayFast.packedGroup 6 0xdcc0f989690b8a021c80a87e70b860f0c0048fc103c607b40fb8a9d0572097c01282310472203c00580ab1fba10d41c58ee305ba1292005c07d0371002600280d50b3e0dcc0f98969010e40543f385c50786244406a82d5019e002c004893280173d9c11c81a1034e02fc302400992220fe40398922800b00140049005032e0b3c78383730c5617141eb800b11a600e2005c3730d2e2e8c4aa800b10b10026002837303190016002800d001e00440044005801a1ea416483410009003e7e58f7f000900260068933001a0024496881b126a245c49b800f120e02bc44581bd0b261b5c42e89390286197c034400d801a00248518f7f0382004c18f811d125a206c49a8917126e02bc14985930dba180c3d787ab0ea6015403382e10549004e3d48906801b0b3c48f90050366072c00484d10792428c4b58307125a206c48b885d0f5224e40578143120e029c26b4009801a0024008cf071265002600690a31e4208c47ea81dd1f7a211c0078933120e245c49b885d1116189449c80090ea1003e7ec8932801b428c79082311faa07747de884709a2030c3408b0f12d601f2004c7591dad00164c9813b1065000e000800300760022001c00311b60d0c000806500c6029441d8a1f044e12ec00280bd11022c840e78085022a03343fa80b3048e1abc006804f0c3e140c18885ea801b050423680f2800b000c032822700c6001400680d51f4602dc077810a801b11b404b80d4800b01940ec84bb044e0004031883b11b6001402180d50db607c404b879300171764446400580ca089c00080a511b60d0c1f0800500560a3c1ca40058002236c032806300c220ec0528a1f044e076400284bb12ce0d0c00580e308ce10dc1a1800111b615841f08065044e0ffc49085b70002258c010400b800218f424483d311522162002c53d0caa03d43c988c7157e2adc1ba81090bb21782001c0a501ca00060018001000a18dc31a860d0c1e012c1ef903501ad001600186af0002001435b81d900a100163f58001800a0044002800f0016000c35f86b70d5e0004025802f0c1e0c8c668800d03d612747b483190bde2152006c005009600bc001860f0646002c668800f0d7e00041f0800d1ed20c64014400d8016012c09c40058016000c35f86b70d5e000402583df0baa132c29080050c1e183424481db026e00342a581eb02690046007800b00061afc02580131ed204e2007c00b00061afc35b86af00960f7c01783e10392028c4ac80b3016a00440078025061600540a6400f8016000c025802f001e25cc12b4011800600042ea8858801f0724005802f12b2000c35786b701422b242d8804b023e028c05c80b501662cb4007803b002200dc199401183b6203427f904702f6255c7f3400b80061adc357804b07be00bc00b80570bc607bc00881c90142028c4ac8ac9016a0f44534800a8023000c00b802f00ae004400c801b0076003c199401b8006075c0ec8017005e1adc357805703de004400c8001009600ec617810f01f22b2c14885ef0545006602583df005e015c00589108023000c0ec86090021005e0ec8003009617540f880d4802b0aac3078619027d003e00185dd0d7e1adc357804b007600bc00780b712b23da413086db047a14fc284852103b21474009860f0c1a152c1918cd10029004e02580010bde0c6401783e104ae116c00e400b8c3200c2002c6331dc9000e001802f12b2003a001c3df1266012c1e1800309220004005806f00e2001417b81c701aa0b0c81a8fa304721102005c04b1245001618c85ef0009000e052803b0732002c052802f15922cb4000804b07be000c0e480a312b2172c0bf901306ca02cc1be80370ff600640fa866910b2066c009825708da046c01e80748027000442c804b07be00bc0098af7118a119c19180570255004e1da8ede8007012c001801b03b2147400b80230026275c7a780d4802700bc052800b000613f400d81d90a3a005c127804b00020c6419183d9005a004c00f82a903fe169c17c401f8002012c1ef83c3003d00b60258001049e0c641ef83c306fa29341f3801e804700bc025825708b60f7c3494017848e03fc001801b03b20004025800f12da17bc161801680371484001c01b0046000a00ec8550051000e01680ff0116006c282800b005e02945648b2d0002012c00181f1003a09143248040800700b407f808b0036002c052802f1592000402580330646000c15481f90089000e017804b003600b404580ff0066095c191800100760f7c1e180f70006193400f40338a0a002c01780a51592000402580350c9200cc1418045848a01063388acb02b500ce01d804b19a2000401780c70a6e14ec6a58f69063217bc7668303006500d601780a5165a012c15a81f902a500b600d85050096090c06a40238a0a00042fe401f83d60a2200ec05702ed006e00580a5005e2b24000804b0a12006c2ec82ed01fe205c127401b80160294037802f15920004025803b003a093c18c801b0cdd0076284806f005e2b24000804b0076091c00e85ef000a1f7c00b401d80de00ec33582f500373bd40a2401780de012c1ef8005126601fc41e400b805e0294000804b00760f7c1f084ff0016005c2be86f70c7e192c02b8ecd0005005e01d83988017141c27f800b002307c4007c04b01a9002e27f8ecd09fe0294000804b0076)) (q (ReplayFast.packedGroup 3 0x1cec25d8fd5000500260528004800f0014000800701aa002c004847501ca3afc125800c801702dc0008fd504ba000c125873a801300141f0800701aa002c05b82fb001224d444a8923122e06d40d78143206a241c36f800f03ba1842007c7670ea60474000874f024204f449b892f046214e4006cf21000718a4001400b800602dc1f08f69007e08e456a884d0002074439d809d00921a0a004c0011dfa2172003c00501060d040e780270005001600380050012099a003c0050012002c00384dd14a6091c44240078d76040c2e48007078a14741238550801700140048a3e800b07ec00280788013001406a859f0416) (ReplayFast.packedGroup 0 0x50002000c102814a800700140008007010a035405b800901ca))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25637 : (runProg 6 (evenMask 217) (s25637,get4 s25637 0) p25637).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1.H1 := by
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
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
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
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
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
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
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
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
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
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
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
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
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
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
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
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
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
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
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
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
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
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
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
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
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
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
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
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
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
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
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
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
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
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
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
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4381 := (m.poolC true [25, 35] [16] 0 0 (by decide))
  have Z4382 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4383 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5878 := (m.poolC false [5] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5967 := (m.poolC false [3, 18] [46] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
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
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6039 := (m.poolC false [5, 18] [46] 0 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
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
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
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
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6111 := (m.poolC false [9, 20] [46] 0 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6121 := (m.poolC false [9, 27] [30] 0 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6125 := (m.poolC false [9, 29] [30] 0 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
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
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6263 := (m.poolC false [18, 36] [46] 0 0 (by decide))
  have Z6267 := (m.poolC false [18, 39] [46] 0 0 (by decide))
  have Z6271 := (m.poolC false [18, 40] [46] 0 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6275 := (m.poolC false [18, 43] [46] 0 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6319 := (m.poolC false [20, 36] [46] 0 0 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6324 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6327 := (m.poolC false [20, 40] [46] 0 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6331 := (m.poolC false [20, 43] [46] 0 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6435 := (m.poolC false [24, 45] [46] 0 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6445 := (m.poolC false [24, 57] [30] 0 0 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6473 := (m.poolC false [27, 43] [30] 0 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6475 := (m.poolC false [27, 43] [46] 0 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6506 := (m.poolC false [29, 39] [30] 1 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6515 := (m.poolC false [29, 43] [46] 0 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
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
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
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
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6646 := (m.poolC false [39, 53] [30] 1 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [27, 36, 40] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h24 h26 h36 h76 h82 h86 h88 h90 h100 h102 h106 h118
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u38 := (R u102 Z1924 102)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u17 := (R (R (R (R Z4381 u26 26) u36 36) u90 90) u100 100)
  have u81 := (R (R (R (R Z4382 u26 26) u36 36) u90 90) u100 100)
  have u33 := (R (R (R (R Z4383 u26 26) u36 36) u90 90) u100 100)
  have u97 := (R (R (R (R Z4384 u26 26) u36 36) u90 90) u100 100)
  have u12 := (R (R (R (R (R Z4969 u26 26) u36 36) u76 76) u90 90) u100 100)
  have u42 := (R (R (R (R (R Z5544 u26 26) u36 36) u90 90) u100 100) u106 106)
  have good : Claims4 f s25637 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4766,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z967 u81 81),Z6020,(R Z967 u81 81),(R Z967 u81 81)⟩,⟨(R (R Z2134 u97 97) u106 106),Z6672,(R (R Z2134 u97 97) u106 106),(R (R Z2134 u97 97) u106 106)⟩,⟨(R u63 Z3024 63),(R Z7768 u118 118),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u65 Z226 65),Z5189,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u24 Z1207 24),Z6143,(R u24 Z1207 24),(R u24 Z1207 24)⟩,⟨Z2339,Z6847,Z2339,Z2339⟩,Z3200⟩,⟨⟨(R u65 Z447 65),Z5507,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1510,(R Z6344 u118 118),Z1510,Z1510⟩,⟨(R u113 Z2527 113),Z7122,(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3322⟩,⟨⟨Z720,(R (R Z5766 u36 36) u100 100),Z720,Z720⟩,⟨(R u102 Z1952 102),Z6558,(R u102 Z1952 102),(R u102 Z1952 102)⟩,⟨(R u113 Z2745 113),Z7577,(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3649⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4825 u26 26) u90 90),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1004,Z6056,Z1004,Z1004⟩,⟨(R u42 Z2151 42),Z6699,(R u42 Z2151 42),(R u42 Z2151 42)⟩,Z3087⟩,⟨⟨(R u86 Z287 86),Z5247,(R u86 Z287 86),(R u86 Z287 86)⟩,⟨Z1349,Z6168,Z1349,Z1349⟩,⟨(R u42 Z2361 42),Z6920,(R u42 Z2361 42),(R u42 Z2361 42)⟩,(R u63 Z3235 63)⟩,⟨⟨(R u15 Z531 15),(R (R Z5531 u26 26) u90 90),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z6454,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 (R u82 Z2576 82) 113),Z7162,(R u113 (R u82 Z2576 82) 113),(R u113 (R u82 Z2576 82) 113)⟩,Z3449⟩,⟨⟨(R u79 Z748 79),Z5828,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1989,Z6588,Z1989,Z1989⟩,⟨(R u127 Z2846 127),Z7645,(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3701⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4897,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u86 Z1058 86),Z6083,(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨Z2229,Z6738,Z2229,Z2229⟩,Z3111⟩,⟨⟨(R u79 Z344 79),Z5310,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u12 Z1404 12),Z6274,(R u12 Z1404 12),(R u12 Z1404 12)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z7011,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,(R u127 Z3258 127)⟩,⟨⟨(R u15 Z620 15),(R (R Z5580 u26 26) u90 90),(R u15 Z620 15),(R u15 Z620 15)⟩,⟨(R Z1657 u88 88),(R Z6486 u118 118),(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u113 Z2636 113),Z7340,(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3545⟩,⟨⟨(R u15 (R u12 Z765 12) 15),Z5955,(R u15 (R u12 Z765 12) 15),(R u15 (R u12 Z765 12) 15)⟩,⟨Z2029,Z6616,Z2029,Z2029⟩,⟨(R Z2906 u118 118),Z7668,(R Z2906 u118 118),(R Z2906 u118 118)⟩,Z3774⟩⟩,⟨⟨⟨Z173,(R (R Z5109 u26 26) u90 90),Z173,Z173⟩,⟨(R Z1179 u88 88),Z6111,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R u12 Z2261 12),Z6817,(R u12 Z2261 12),(R u12 Z2261 12)⟩,(R u127 Z3151 127)⟩,⟨⟨(R Z400 u88 88),Z5451,(R Z400 u88 88),(R Z400 u88 88)⟩,⟨Z1466,Z6311,Z1466,Z1466⟩,⟨Z2495,Z7106,Z2495,Z2495⟩,(R u63 Z3274 63)⟩,⟨⟨Z679,(R (R Z5714 u36 36) u100 100),Z679,Z679⟩,⟨(R (R Z1814 u97 97) u100 100),Z6534,(R (R Z1814 u97 97) u100 100),(R (R Z1814 u97 97) u100 100)⟩,⟨Z2691,Z7424,Z2691,Z2691⟩,Z3613⟩,⟨⟨Z934,Z5996,Z934,Z934⟩,⟨(R u102 Z2072 102),Z6642,(R u102 Z2072 102),(R u102 Z2072 102)⟩,⟨(R u113 Z2955 113),Z7723,(R u113 Z2955 113),(R u113 Z2955 113)⟩,Z3860⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4774 u36 36) u100 100),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u24 Z976 24),Z6027,(R u24 Z976 24),(R u24 Z976 24)⟩,⟨(R u42 Z2139 42),Z6679,(R u42 Z2139 42),(R u42 Z2139 42)⟩,⟨(R u127 Z3045 127),Z7824,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u65 Z238 65),Z5211,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R (R Z1260 u17 17) u26 26),Z6150,(R (R Z1260 u17 17) u26 26),(R (R Z1260 u17 17) u26 26)⟩,⟨Z2343,Z6873,Z2343,Z2343⟩,Z3213⟩,⟨⟨Z455,(R (R Z5513 u26 26) u90 90),Z455,Z455⟩,⟨Z1530,Z6411,Z1530,Z1530⟩,⟨(R u113 (R (R Z2540 u81 81) u97 97) 113),(R Z7126 u118 118),(R u113 (R (R Z2540 u81 81) u97 97) 113),(R u113 (R (R Z2540 u81 81) u97 97) 113)⟩,Z3352⟩,⟨⟨(R u15 Z730 15),(R (R Z5777 u36 36) u100 100),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u102 Z1959 102),(R Z6563 u118 118),(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R (R Z2776 u22 22) u38 38),Z7604,(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩,Z3665⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4849 u36 36) u100 100),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u82 Z1011 82),Z6063,(R u82 Z1011 82),(R u82 Z1011 82)⟩,⟨(R u42 Z2155 42),(R Z6704 u118 118),(R u42 Z2155 42),(R u42 Z2155 42)⟩,Z3095⟩,⟨⟨(R u102 (R u86 Z292 86) 102),Z5265,(R u102 (R u86 Z292 86) 102),(R u102 (R u86 Z292 86) 102)⟩,⟨Z1369,Z6248,Z1369,Z1369⟩,⟨(R u102 Z2376 102),Z6970,(R u102 Z2376 102),(R u102 Z2376 102)⟩,(R u63 Z3242 63)⟩,⟨⟨(R u79 Z556 79),(R (R Z5540 u26 26) u90 90),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z6459,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2597 49),Z7166,(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3460⟩,⟨⟨(R u79 Z752 79),Z5835,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z2004,(R Z6596 u118 118),Z2004,Z2004⟩,⟨(R u127 Z2852 127),Z7649,(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z117 65),Z5062,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u86 (R u82 Z1108 82) 86),Z6090,(R u86 (R u82 Z1108 82) 86),(R u86 (R u82 Z1108 82) 86)⟩,⟨Z2238,Z6747,Z2238,Z2238⟩,Z3115⟩,⟨⟨(R u24 Z359 24),(R (R Z5420 u26 26) u90 90),(R u24 Z359 24),(R u24 Z359 24)⟩,⟨Z1425,Z6280,Z1425,Z1425⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z7036 u118 118),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,(R u127 Z3262 127)⟩,⟨⟨Z643,(R (R Z5598 u36 36) u100 100),Z643,Z643⟩,⟨Z1765,Z6495,Z1765,Z1765⟩,⟨(R Z2668 u36 36),Z7359,(R Z2668 u36 36),(R Z2668 u36 36)⟩,Z3551⟩,⟨⟨(R u79 Z786 79),Z5966,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z2040,(R Z6622 u118 118),Z2040,Z2040⟩,⟨(R Z2910 u88 88),Z7674,(R Z2910 u88 88),(R Z2910 u88 88)⟩,Z3799⟩⟩,⟨⟨⟨(R Z190 u100 100),(R (R Z5138 u36 36) u100 100),(R Z190 u100 100),(R Z190 u100 100)⟩,⟨(R u24 Z1189 24),Z6124,(R u24 Z1189 24),(R u24 Z1189 24)⟩,⟨(R (R Z2291 u76 76) u106 106),Z6822,(R (R Z2291 u76 76) u106 106),(R (R Z2291 u76 76) u106 106)⟩,(R u127 Z3162 127)⟩,⟨⟨(R Z404 u88 88),Z5463,(R Z404 u88 88),(R Z404 u88 88)⟩,⟨Z1479,Z6322,Z1479,Z1479⟩,⟨Z2502,Z7110,Z2502,Z2502⟩,(R u127 Z3294 127)⟩,⟨⟨Z690,Z5727,Z690,Z690⟩,⟨(R (R Z1892 u33 33) u38 38),Z6539,(R (R Z1892 u33 33) u38 38),(R (R Z1892 u33 33) u38 38)⟩,⟨(R Z2698 u100 100),Z7431,(R Z2698 u100 100),(R Z2698 u100 100)⟩,Z3618⟩,⟨⟨(R Z940 u17 17),Z6002,(R Z940 u17 17),(R Z940 u17 17)⟩,⟨(R u42 Z2086 42),(R Z6648 u118 118),(R u42 Z2086 42),(R u42 Z2086 42)⟩,⟨Z2965,Z7749,Z2965,Z2965⟩,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4803 u36 36) u100 100),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z980,Z6032,Z980,Z980⟩,⟨(R u42 Z2143 42),(R Z6684 u118 118),(R u42 Z2143 42),(R u42 Z2143 42)⟩,⟨(R u127 Z3056 127),Z7836,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),(R (R Z5223 u26 26) u90 90),(R (R Z270 u22 22) u38 38),(R (R Z270 u22 22) u38 38)⟩,⟨Z1280,Z6156,Z1280,Z1280⟩,⟨Z2348,Z6877,Z2348,Z2348⟩,Z3222⟩,⟨⟨(R (R Z507 u76 76) u106 106),(R (R Z5519 u26 26) u90 90),(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,⟨(R u86 Z1540 86),Z6430,(R u86 Z1540 86),(R u86 Z1540 86)⟩,⟨(R u49 Z2544 49),Z7132,(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3372⟩,⟨⟨(R u15 Z737 15),(R (R Z5782 u36 36) u100 100),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R u102 Z1968 102),Z6568,(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨Z2806,Z7631,Z2806,Z2806⟩,Z3684⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4863 u36 36) u100 100),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1023,Z6068,Z1023,Z1023⟩,⟨Z2203,(R Z6711 u118 118),Z2203,Z2203⟩,Z3100⟩,⟨⟨(R u15 Z320 15),(R (R Z5272 u36 36) u100 100),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1389,Z6255,Z1389,Z1389⟩,⟨(R u102 Z2383 102),Z6977,(R u102 Z2383 102),(R u102 Z2383 102)⟩,(R u127 Z3250 127)⟩,⟨⟨(R u12 Z579 12),(R (R (R (R Z5546 u26 26) u36 36) u90 90) u100 100),(R u12 Z579 12),(R u12 Z579 12)⟩,⟨(R u24 Z1621 24),Z6468,(R u24 Z1621 24),(R u24 Z1621 24)⟩,⟨(R u113 Z2621 113),Z7295,(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3498⟩,⟨⟨(R u79 Z757 79),Z5855,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z2013,Z6603,Z2013,Z2013⟩,⟨(R u24 Z2863 24),Z7655,(R u24 Z2863 24),(R u24 Z2863 24)⟩,Z3761⟩⟩,⟨⟨⟨(R u65 Z128 65),Z5096,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1129,(R Z6095 u118 118),Z1129,Z1129⟩,⟨(R u42 Z2243 42),Z6774,(R u42 Z2243 42),(R u42 Z2243 42)⟩,Z3119⟩,⟨⟨(R u24 Z370 24),(R (R Z5428 u26 26) u90 90),(R u24 Z370 24),(R u24 Z370 24)⟩,⟨(R (R Z1441 u76 76) u90 90),(R Z6286 u118 118),(R (R Z1441 u76 76) u90 90),(R (R Z1441 u76 76) u90 90)⟩,⟨Z2454,Z7062,Z2454,Z2454⟩,(R u63 Z3266 63)⟩,⟨⟨(R u79 Z648 79),Z5626,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R (R Z1789 u33 33) u36 36),Z6514,(R (R Z1789 u33 33) u36 36),(R (R Z1789 u33 33) u36 36)⟩,⟨(R Z2672 u36 36),Z7385,(R Z2672 u36 36),(R Z2672 u36 36)⟩,Z3574⟩,⟨⟨(R u79 Z793 79),Z5982,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R (R Z2053 u36 36) u38 38),Z6628,(R (R Z2053 u36 36) u38 38),(R (R Z2053 u36 36) u38 38)⟩,⟨(R u49 Z2921 49),(R Z7680 u118 118),(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3813⟩⟩,⟨⟨⟨Z194,(R (R Z5153 u36 36) u100 100),Z194,Z194⟩,⟨(R u24 Z1199 24),Z6128,(R u24 Z1199 24),(R u24 Z1199 24)⟩,⟨Z2300,Z6828,Z2300,Z2300⟩,(R u127 Z3166 127)⟩,⟨⟨(R u1 Z423 1),(R (R Z5471 u36 36) u100 100),(R u1 Z423 1),(R u1 Z423 1)⟩,⟨Z1494,Z6328,Z1494,Z1494⟩,⟨(R u49 Z2509 49),Z7114,(R u49 Z2509 49),(R u49 Z2509 49)⟩,(R u127 Z3298 127)⟩,⟨⟨Z703,Z5746,Z703,Z703⟩,⟨(R u102 Z1899 102),Z6544,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u49 Z2705 49),Z7453,(R u49 Z2705 49),(R u49 Z2705 49)⟩,Z3633⟩,⟨⟨Z950,Z6008,Z950,Z950⟩,⟨(R Z2109 u33 33),Z6656,(R Z2109 u33 33),(R Z2109 u33 33)⟩,⟨Z2992,Z7754,Z2992,Z2992⟩,Z3879⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),(R (R Z4815 u26 26) u90 90),(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨Z990,Z6042,Z990,Z990⟩,⟨(R u42 Z2147 42),Z6691,(R u42 Z2147 42),(R u42 Z2147 42)⟩,⟨(R u127 Z3063 127),Z7847,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u86 Z276 86),(R (R Z5234 u26 26) u90 90),(R u86 Z276 86),(R u86 Z276 86)⟩,⟨(R (R Z1286 u81 81) u90 90),(R Z6163 u118 118),(R (R Z1286 u81 81) u90 90),(R (R Z1286 u81 81) u90 90)⟩,⟨(R u42 Z2354 42),Z6890,(R u42 Z2354 42),(R u42 Z2354 42)⟩,(R Z3227 u118 118)⟩,⟨⟨(R (R (R Z511 u76 76) u90 90) u106 106),(R (R Z5524 u26 26) u90 90),(R (R (R Z511 u76 76) u90 90) u106 106),(R (R (R Z511 u76 76) u90 90) u106 106)⟩,⟨(R Z1549 u90 90),(R Z6444 u118 118),(R Z1549 u90 90),(R Z1549 u90 90)⟩,⟨(R u113 Z2569 113),Z7151,(R u113 Z2569 113),(R u113 Z2569 113)⟩,Z3380⟩,⟨⟨(R u79 Z744 79),(R (R Z5787 u36 36) u100 100),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R (R u102 Z1975 102) u118 118),Z6579,(R (R u102 Z1975 102) u118 118),(R (R u102 Z1975 102) u118 118)⟩,⟨(R u127 Z2834 127),Z7639,(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3694⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4867 u36 36) u100 100),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u86 Z1051 86),Z6075,(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨Z2218,Z6726,Z2218,Z2218⟩,Z3107⟩,⟨⟨(R u79 Z335 79),(R (R Z5276 u36 36) u100 100),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1394,Z6263,Z1394,Z1394⟩,⟨Z2390,Z6981,Z2390,Z2390⟩,(R u127 Z3254 127)⟩,⟨⟨(R u12 Z588 12),(R (R (R (R Z5550 u26 26) u36 36) u90 90) u100 100),(R u12 Z588 12),(R u12 Z588 12)⟩,⟨(R Z1653 u88 88),Z6475,(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R u113 Z2632 113),Z7333,(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3517⟩,⟨⟨(R u15 Z761 15),Z5865,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z2024,Z6610,Z2024,Z2024⟩,⟨(R u24 Z2875 24),Z7664,(R u24 Z2875 24),(R u24 Z2875 24)⟩,Z3765⟩⟩,⟨⟨⟨Z141,(R (R Z5103 u26 26) u90 90),Z141,Z141⟩,⟨Z1167,Z6106,Z1167,Z1167⟩,⟨(R u12 Z2252 12),Z6783,(R u12 Z2252 12),(R u12 Z2252 12)⟩,Z3123⟩,⟨⟨Z386,Z5439,Z386,Z386⟩,⟨(R (R Z1446 u76 76) u90 90),Z6291,(R (R Z1446 u76 76) u90 90),(R (R Z1446 u76 76) u90 90)⟩,⟨Z2479,Z7071,Z2479,Z2479⟩,(R u63 Z3270 63)⟩,⟨⟨(R u79 Z659 79),Z5706,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1810,Z6520,Z1810,Z1810⟩,⟨Z2682,Z7391,Z2682,Z2682⟩,Z3591⟩,⟨⟨(R u86 (R u82 Z903 82) 86),Z5991,(R u86 (R u82 Z903 82) 86),(R u86 (R u82 Z903 82) 86)⟩,⟨(R u102 Z2060 102),Z6636,(R u102 Z2060 102),(R u102 Z2060 102)⟩,⟨(R u113 Z2946 113),Z7690,(R u113 Z2946 113),(R u113 Z2946 113)⟩,Z3823⟩⟩,⟨⟨⟨(R u1 Z201 1),Z5169,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u24 (R Z1203 u22 22) 24),Z6135,(R u24 (R Z1203 u22 22) 24),(R u24 (R Z1203 u22 22) 24)⟩,⟨Z2327,Z6842,Z2327,Z2327⟩,Z3194⟩,⟨⟨(R u65 Z437 65),Z5502,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1499,Z6338,Z1499,Z1499⟩,⟨(R u49 Z2518 49),Z7118,(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3317⟩,⟨⟨Z715,(R (R Z5762 u36 36) u100 100),Z715,Z715⟩,⟨(R u102 Z1906 102),Z6551,(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u113 Z2738 113),Z7479,(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3642⟩,⟨⟨Z961,Z6015,Z961,Z961⟩,⟨Z2128,Z6664,Z2128,Z2128⟩,⟨(R (R Z3014 u90 90) u106 106),(R Z7761 u118 118),(R (R Z3014 u90 90) u106 106),(R (R Z3014 u90 90) u106 106)⟩,Z3886⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4769,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z969 u81 81),(R Z6022 u118 118),(R Z969 u81 81),(R Z969 u81 81)⟩,⟨(R Z2135 u97 97),Z6674,(R Z2135 u97 97),(R Z2135 u97 97)⟩,⟨(R u63 Z3025 63),(R Z7796 u118 118),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z5208 u26 26) u90 90),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u24 (R Z1208 u22 22) 24),Z6144,(R u24 (R Z1208 u22 22) 24),(R u24 (R Z1208 u22 22) 24)⟩,⟨Z2340,Z6851,Z2340,Z2340⟩,Z3201⟩,⟨⟨(R u65 Z449 65),(R (R Z5509 u26 26) u90 90),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1516,Z6347,Z1516,Z1516⟩,⟨(R u113 Z2530 113),Z7123,(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3325⟩,⟨⟨Z721,(R (R Z5767 u36 36) u100 100),Z721,Z721⟩,⟨(R u102 Z1954 102),Z6559,(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨(R Z2750 u118 118),Z7587,(R Z2750 u118 118),(R Z2750 u118 118)⟩,Z3651⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4827,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1005,Z6059,Z1005,Z1005⟩,⟨(R u42 Z2152 42),Z6700,(R u42 Z2152 42),(R u42 Z2152 42)⟩,Z3089⟩,⟨⟨(R u102 Z288 102),(R (R Z5248 u36 36) u100 100),(R u102 Z288 102),(R u102 Z288 102)⟩,⟨Z1350,Z6234,Z1350,Z1350⟩,⟨Z2364,Z6927,Z2364,Z2364⟩,(R u63 Z3237 63)⟩,⟨⟨(R u79 Z550 79),(R (R (R (R Z5532 u26 26) u36 36) u90 90) u100 100),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z6455,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 (R u82 Z2577 82) 113),Z7163,(R u113 (R u82 Z2577 82) 113),(R u113 (R u82 Z2577 82) 113)⟩,Z3452⟩,⟨⟨(R u79 Z749 79),Z5829,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1990,Z6590,Z1990,Z1990⟩,⟨(R u127 Z2847 127),Z7646,(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3722⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4902,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1069,Z6084,Z1069,Z1069⟩,⟨Z2230,Z6742,Z2230,Z2230⟩,Z3112⟩,⟨⟨(R u79 Z346 79),Z5311,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u12 Z1411 12),Z6275,(R u12 Z1411 12),(R u12 Z1411 12)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z7017,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,(R u127 Z3259 127)⟩,⟨⟨(R u15 Z621 15),(R (R Z5581 u26 26) u90 90),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1712,(R Z6488 u118 118),Z1712,Z1712⟩,⟨Z2645,(R Z7341 u118 118),Z2645,Z2645⟩,Z3546⟩,⟨⟨(R u15 Z766 15),Z5956,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z2030,Z6618,Z2030,Z2030⟩,⟨(R (R Z2907 u88 88) u118 118),(R Z7671 u118 118),(R (R Z2907 u88 88) u118 118),(R (R Z2907 u88 88) u118 118)⟩,Z3793⟩⟩,⟨⟨⟨Z179,(R (R Z5112 u26 26) u90 90),Z179,Z179⟩,⟨(R Z1180 u88 88),Z6112,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2274,Z6818,Z2274,Z2274⟩,(R u127 Z3152 127)⟩,⟨⟨Z401,(R (R Z5454 u36 36) u100 100),Z401,Z401⟩,⟨Z1470,Z6312,Z1470,Z1470⟩,⟨Z2497,Z7107,Z2497,Z2497⟩,(R u127 Z3291 127)⟩,⟨⟨Z685,(R (R Z5715 u36 36) u100 100),Z685,Z685⟩,⟨(R (R Z1815 u97 97) u100 100),Z6535,(R (R Z1815 u97 97) u100 100),(R (R Z1815 u97 97) u100 100)⟩,⟨(R Z2694 u100 100),Z7426,(R Z2694 u100 100),(R Z2694 u100 100)⟩,Z3614⟩,⟨⟨Z935,Z5998,Z935,Z935⟩,⟨Z2076,Z6643,Z2076,Z2076⟩,⟨(R u113 Z2956 113),Z7726,(R u113 Z2956 113),(R u113 Z2956 113)⟩,Z3861⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z4781,(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨(R u24 Z977 24),Z6028,(R u24 Z977 24),(R u24 Z977 24)⟩,⟨(R u42 Z2140 42),Z6680,(R u42 Z2140 42),(R u42 Z2140 42)⟩,⟨(R u127 Z3049 127),(R Z7825 u118 118),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z5212 u36 36) u100 100),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1273,Z6151,Z1273,Z1273⟩,⟨Z2344,Z6874,Z2344,Z2344⟩,Z3215⟩,⟨⟨Z459,(R (R Z5515 u26 26) u90 90),Z459,Z459⟩,⟨(R u86 Z1534 86),Z6412,(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨Z2541,Z7127,Z2541,Z2541⟩,Z3353⟩,⟨⟨(R u15 Z731 15),(R (R Z5779 u36 36) u100 100),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u102 Z1961 102),(R Z6564 u118 118),(R u102 Z1961 102),(R u102 Z1961 102)⟩,⟨(R (R Z2777 u22 22) u38 38),Z7611,(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩,Z3668⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4856,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u82 Z1012 82),Z6064,(R u82 Z1012 82),(R u82 Z1012 82)⟩,⟨(R u42 Z2156 42),Z6707,(R u42 Z2156 42),(R u42 Z2156 42)⟩,Z3096⟩,⟨⟨(R u102 (R u86 Z293 86) 102),Z5266,(R u102 (R u86 Z293 86) 102),(R u102 (R u86 Z293 86) 102)⟩,⟨Z1371,Z6250,Z1371,Z1371⟩,⟨Z2377,Z6971,Z2377,Z2377⟩,(R u63 Z3247 63)⟩,⟨⟨(R u79 Z557 79),(R (R Z5541 u26 26) u90 90),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1606,Z6460,Z1606,Z1606⟩,⟨(R u49 Z2598 49),Z7169,(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3463⟩,⟨⟨(R u79 Z753 79),Z5836,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z2006,Z6599,Z2006,Z2006⟩,⟨Z2855,(R Z7650 u118 118),Z2855,Z2855⟩,Z3758⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z5063 u36 36) u100 100),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u86 Z1110 86),Z6091,(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨Z2240,Z6767,Z2240,Z2240⟩,Z3116⟩,⟨⟨(R u24 Z365 24),(R (R (R (R Z5421 u26 26) u36 36) u90 90) u100 100),(R u24 Z365 24),(R u24 Z365 24)⟩,⟨Z1427,Z6282,Z1427,Z1427⟩,⟨(R u127 (R u79 Z2443 79) 127),Z7056,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,(R u127 Z3263 127)⟩,⟨⟨(R u79 Z645 79),Z5605,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R (R Z1786 u33 33) u36 36),Z6504,(R (R Z1786 u33 33) u36 36),(R (R Z1786 u33 33) u36 36)⟩,⟨Z2669,Z7361,Z2669,Z2669⟩,Z3553⟩,⟨⟨(R u79 Z787 79),Z5967,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z2050,(R Z6623 u118 118),Z2050,Z2050⟩,⟨(R (R Z2911 u88 88) u118 118),Z7677,(R (R Z2911 u88 88) u118 118),(R (R Z2911 u88 88) u118 118)⟩,Z3800⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),Z5143,(R (R Z191 u76 76) u100 100),(R (R Z191 u76 76) u100 100)⟩,⟨(R u24 Z1190 24),Z6125,(R u24 Z1190 24),(R u24 Z1190 24)⟩,⟨(R (R Z2293 u76 76) u100 100),Z6824,(R (R Z2293 u76 76) u100 100),(R (R Z2293 u76 76) u100 100)⟩,(R u127 Z3163 127)⟩,⟨⟨(R Z405 u88 88),(R (R Z5465 u36 36) u100 100),(R Z405 u88 88),(R Z405 u88 88)⟩,⟨Z1480,Z6323,Z1480,Z1480⟩,⟨Z2503,Z7111,Z2503,Z2503⟩,(R u127 Z3295 127)⟩,⟨⟨Z691,Z5729,Z691,Z691⟩,⟨(R (R Z1893 u33 33) u38 38),Z6540,(R (R Z1893 u33 33) u38 38),(R (R Z1893 u33 33) u38 38)⟩,⟨(R Z2699 u100 100),(R Z7432 u118 118),(R Z2699 u100 100),(R Z2699 u100 100)⟩,Z3619⟩,⟨⟨(R Z941 u17 17),Z6003,(R Z941 u17 17),(R Z941 u17 17)⟩,⟨(R u42 Z2089 42),Z6651,(R u42 Z2089 42),(R u42 Z2089 42)⟩,⟨Z2976,Z7751,Z2976,Z2976⟩,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4810,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u24 Z987 24),Z6038,(R u24 Z987 24),(R u24 Z987 24)⟩,⟨(R u42 Z2144 42),Z6686,(R u42 Z2144 42),(R u42 Z2144 42)⟩,⟨(R u127 Z3057 127),Z7839,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),(R (R Z5224 u26 26) u90 90),(R (R Z271 u22 22) u38 38),(R (R Z271 u22 22) u38 38)⟩,⟨(R (R Z1282 u81 81) u90 90),Z6159,(R (R Z1282 u81 81) u90 90),(R (R Z1282 u81 81) u90 90)⟩,⟨(R u42 Z2349 42),Z6880,(R u42 Z2349 42),(R u42 Z2349 42)⟩,(R Z3224 u118 118)⟩,⟨⟨(R (R (R Z508 u76 76) u90 90) u106 106),(R (R Z5520 u26 26) u90 90),(R (R (R Z508 u76 76) u90 90) u106 106),(R (R (R Z508 u76 76) u90 90) u106 106)⟩,⟨(R u86 Z1541 86),Z6435,(R u86 Z1541 86),(R u86 Z1541 86)⟩,⟨(R u49 Z2546 49),Z7133,(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3373⟩,⟨⟨(R u15 Z741 15),(R (R Z5783 u36 36) u100 100),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R (R u102 Z1971 102) u118 118),Z6570,(R (R u102 Z1971 102) u118 118),(R (R u102 Z1971 102) u118 118)⟩,⟨(R u63 Z2814 63),(R Z7632 u118 118),(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3689⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),(R (R Z4864 u36 36) u100 100),(R u82 (R u65 Z67 65) 82),(R u82 (R u65 Z67 65) 82)⟩,⟨(R (R Z1045 u17 17) u22 22),Z6070,(R (R Z1045 u17 17) u22 22),(R (R Z1045 u17 17) u22 22)⟩,⟨Z2204,(R Z6712 u118 118),Z2204,Z2204⟩,Z3101⟩,⟨⟨(R u79 Z328 79),(R (R Z5273 u36 36) u100 100),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1390,Z6256,Z1390,Z1390⟩,⟨Z2384,Z6978,Z2384,Z2384⟩,(R u127 Z3251 127)⟩,⟨⟨(R u12 Z580 12),(R (R (R (R Z5547 u26 26) u36 36) u90 90) u100 100),(R u12 Z580 12),(R u12 Z580 12)⟩,⟨Z1629,Z6472,Z1629,Z1629⟩,⟨(R u113 Z2622 113),Z7299,(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3500⟩,⟨⟨Z758,Z5856,Z758,Z758⟩,⟨Z2015,Z6604,Z2015,Z2015⟩,⟨Z2870,Z7661,Z2870,Z2870⟩,Z3762⟩⟩,⟨⟨⟨(R u65 Z129 65),Z5098,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u24 Z1130 24),(R Z6096 u118 118),(R u24 Z1130 24),(R u24 Z1130 24)⟩,⟨(R u42 (R u12 Z2246 12) 42),Z6776,(R u42 (R u12 Z2246 12) 42),(R u42 (R u12 Z2246 12) 42)⟩,Z3120⟩,⟨⟨(R u24 Z372 24),(R (R Z5430 u26 26) u90 90),(R u24 Z372 24),(R u24 Z372 24)⟩,⟨(R Z1442 u90 90),(R Z6287 u118 118),(R Z1442 u90 90),(R Z1442 u90 90)⟩,⟨Z2476,Z7065,Z2476,Z2476⟩,(R u63 Z3267 63)⟩,⟨⟨(R u79 Z656 79),Z5662,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R Z1791 u33 33),Z6515,(R Z1791 u33 33),(R Z1791 u33 33)⟩,⟨(R Z2673 u36 36),Z7387,(R Z2673 u36 36),(R Z2673 u36 36)⟩,Z3575⟩,⟨⟨(R u79 Z794 79),Z5984,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R (R Z2056 u36 36) u38 38),Z6631,(R (R Z2056 u36 36) u38 38),(R (R Z2056 u36 36) u38 38)⟩,⟨(R u49 Z2932 49),Z7681,(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3814⟩⟩,⟨⟨⟨(R u1 Z195 1),(R (R Z5156 u36 36) u100 100),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u24 Z1200 24),Z6130,(R u24 Z1200 24),(R u24 Z1200 24)⟩,⟨Z2312,Z6834,Z2312,Z2312⟩,Z3175⟩,⟨⟨(R u1 Z424 1),Z5485,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1495,Z6330,Z1495,Z1495⟩,⟨(R u49 Z2510 49),Z7115,(R u49 Z2510 49),(R u49 Z2510 49)⟩,(R u127 Z3299 127)⟩,⟨⟨Z704,Z5748,Z704,Z704⟩,⟨(R u102 Z1900 102),Z6546,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u49 Z2706 49),Z7465,(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3635⟩,⟨⟨Z951,Z6010,Z951,Z951⟩,⟨Z2121,Z6659,Z2121,Z2121⟩,⟨Z3002,Z7755,Z3002,Z3002⟩,Z3880⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R (R (R Z4816 u26 26) u36 36) u90 90) u100 100),Z35,Z35⟩,⟨(R u82 Z998 82),Z6044,(R u82 Z998 82),(R u82 Z998 82)⟩,⟨(R u42 Z2148 42),Z6692,(R u42 Z2148 42),(R u42 Z2148 42)⟩,⟨Z3071,(R Z7848 u118 118),Z3071,Z3071⟩⟩,⟨⟨(R u86 Z281 86),Z5236,(R u86 Z281 86),(R u86 Z281 86)⟩,⟨(R Z1287 u81 81),(R Z6164 u118 118),(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨(R u42 Z2355 42),Z6891,(R u42 Z2355 42),(R u42 Z2355 42)⟩,(R Z3228 u118 118)⟩,⟨⟨Z512,(R (R Z5526 u26 26) u90 90),Z512,Z512⟩,⟨(R u63 (R u15 Z1563 15) 63),Z6445,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2570 113),Z7157,(R u113 Z2570 113),(R u113 Z2570 113)⟩,Z3395⟩,⟨⟨(R u79 Z745 79),Z5823,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R (R u102 Z1976 102) u118 118),Z6580,(R (R u102 Z1976 102) u118 118),(R (R u102 Z1976 102) u118 118)⟩,⟨(R u127 Z2837 127),Z7640,(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3696⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z4880,(R u82 (R u65 Z71 65) 82),(R u82 (R u65 Z71 65) 82)⟩,⟨(R u86 Z1052 86),Z6079,(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨Z2219,Z6732,Z2219,Z2219⟩,Z3108⟩,⟨⟨(R u79 Z340 79),Z5299,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u12 Z1400 12),Z6267,(R u12 Z1400 12),(R u12 Z1400 12)⟩,⟨(R u102 Z2394 102),Z6987,(R u102 Z2394 102),(R u102 Z2394 102)⟩,(R u127 Z3255 127)⟩,⟨⟨(R u12 Z590 12),(R (R Z5562 u26 26) u90 90),(R u12 Z590 12),(R u12 Z590 12)⟩,⟨(R Z1654 u88 88),Z6476,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u113 Z2633 113),Z7335,(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3519⟩,⟨⟨(R u15 Z762 15),Z5867,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z2025,Z6611,Z2025,Z2025⟩,⟨(R u24 Z2878 24),(R Z7665 u118 118),(R u24 Z2878 24),(R u24 Z2878 24)⟩,Z3767⟩⟩,⟨⟨⟨(R u12 Z146 12),(R (R Z5104 u26 26) u90 90),(R u12 Z146 12),(R u12 Z146 12)⟩,⟨Z1168,Z6107,Z1168,Z1168⟩,⟨(R u42 Z2254 42),Z6785,(R u42 Z2254 42),(R u42 Z2254 42)⟩,(R u63 Z3126 63)⟩,⟨⟨Z392,Z5440,Z392,Z392⟩,⟨Z1447,Z6292,Z1447,Z1447⟩,⟨Z2491,Z7072,Z2491,Z2491⟩,(R u63 Z3271 63)⟩,⟨⟨(R u79 Z660 79),(R (R Z5709 u36 36) u100 100),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1811,Z6524,Z1811,Z1811⟩,⟨Z2684,Z7396,Z2684,Z2684⟩,Z3595⟩,⟨⟨(R (R u82 (R Z914 u81 81) 82) u90 90),Z5992,(R (R u82 (R Z914 u81 81) 82) u90 90),(R (R u82 (R Z914 u81 81) 82) u90 90)⟩,⟨Z2065,Z6638,Z2065,Z2065⟩,⟨(R u113 Z2947 113),Z7692,(R u113 Z2947 113),(R u113 Z2947 113)⟩,Z3830⟩⟩,⟨⟨⟨(R u1 Z211 1),Z5170,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨(R u24 (R Z1204 u22 22) 24),Z6136,(R u24 (R Z1204 u22 22) 24),(R u24 (R Z1204 u22 22) 24)⟩,⟨Z2328,Z6843,Z2328,Z2328⟩,Z3195⟩,⟨⟨(R u65 Z440 65),Z5503,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1500,Z6340,Z1500,Z1500⟩,⟨(R u49 (R (R Z2524 u17 17) u33 33) 49),Z7119,(R u49 (R (R Z2524 u17 17) u33 33) 49),(R u49 (R (R Z2524 u17 17) u33 33) 49)⟩,Z3318⟩,⟨⟨Z716,(R (R Z5763 u36 36) u100 100),Z716,Z716⟩,⟨Z1911,Z6552,Z1911,Z1911⟩,⟨(R u113 Z2739 113),Z7482,(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3644⟩,⟨⟨(R Z964 u81 81),Z6016,(R Z964 u81 81),(R Z964 u81 81)⟩,⟨(R (R Z2130 u97 97) u106 106),(R Z6667 u118 118),(R (R Z2130 u97 97) u106 106),(R (R Z2130 u97 97) u106 106)⟩,⟨(R (R Z3015 u90 90) u106 106),Z7762,(R (R Z3015 u90 90) u106 106),(R (R Z3015 u90 90) u106 106)⟩,(R (R Z4754 u26 26) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4770 u26 26) u90 90),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z970,(R Z6023 u118 118),Z970,Z970⟩,⟨(R u42 Z2137 42),Z6675,(R u42 Z2137 42),(R u42 Z2137 42)⟩,⟨(R u63 Z3036 63),Z7820,(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u65 Z232 65),Z5209,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1235,Z6147,Z1235,Z1235⟩,⟨Z2341,Z6864,Z2341,Z2341⟩,Z3209⟩,⟨⟨(R u65 Z450 65),(R (R Z5510 u26 26) u90 90),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R (R Z1526 u22 22) u26 26),Z6348,(R (R Z1526 u22 22) u26 26),(R (R Z1526 u22 22) u26 26)⟩,⟨(R u113 Z2531 113),Z7124,(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3326⟩,⟨⟨Z722,(R (R Z5774 u36 36) u100 100),Z722,Z722⟩,⟨(R u102 Z1955 102),Z6560,(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R Z2774 u38 38),Z7590,(R Z2774 u38 38),(R Z2774 u38 38)⟩,Z3661⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4828 u36 36) u100 100),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1006,Z6060,Z1006,Z1006⟩,⟨(R u42 Z2153 42),(R Z6702 u118 118),(R u42 Z2153 42),(R u42 Z2153 42)⟩,Z3091⟩,⟨⟨(R u102 (R u86 Z289 86) 102),Z5255,(R u102 (R u86 Z289 86) 102),(R u102 (R u86 Z289 86) 102)⟩,⟨Z1364,Z6242,Z1364,Z1364⟩,⟨(R u42 Z2367 42),Z6938,(R u42 Z2367 42),(R u42 Z2367 42)⟩,(R u63 Z3239 63)⟩,⟨⟨(R u79 Z551 79),(R (R Z5538 u26 26) u90 90),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z6456,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2594,Z7164,Z2594,Z2594⟩,Z3456⟩,⟨⟨(R u79 Z750 79),Z5830,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z2001,(R Z6594 u118 118),Z2001,Z2001⟩,⟨(R u127 Z2849 127),Z7647,(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3742⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4903,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1075 u81 81),Z6087,(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨Z2236,Z6743,Z2236,Z2236⟩,Z3113⟩,⟨⟨Z349,(R (R Z5418 u26 26) u90 90),Z349,Z349⟩,⟨(R u12 Z1413 12),Z6276,(R u12 Z1413 12),(R u12 Z1413 12)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z7027,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,(R u127 Z3260 127)⟩,⟨⟨(R u15 Z622 15),(R (R Z5583 u26 26) u90 90),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R (R (R Z1735 u33 33) u36 36) u38 38),Z6491,(R (R (R Z1735 u33 33) u36 36) u38 38),(R (R (R Z1735 u33 33) u36 36) u38 38)⟩,⟨Z2647,Z7355,Z2647,Z2647⟩,Z3547⟩,⟨⟨(R u15 Z767 15),Z5959,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z2038,Z6619,Z2038,Z2038⟩,⟨(R (R Z2908 u88 88) u118 118),Z7672,(R (R Z2908 u88 88) u118 118),(R (R Z2908 u88 88) u118 118)⟩,Z3794⟩⟩,⟨⟨⟨(R Z188 u76 76),(R (R Z5114 u26 26) u90 90),(R Z188 u76 76),(R Z188 u76 76)⟩,⟨(R u24 Z1187 24),Z6120,(R u24 Z1187 24),(R u24 Z1187 24)⟩,⟨(R (R Z2289 u100 100) u106 106),Z6819,(R (R Z2289 u100 100) u106 106),(R (R Z2289 u100 100) u106 106)⟩,(R u127 Z3153 127)⟩,⟨⟨(R Z402 u88 88),Z5456,(R Z402 u88 88),(R Z402 u88 88)⟩,⟨Z1471,Z6314,Z1471,Z1471⟩,⟨Z2498,Z7108,Z2498,Z2498⟩,(R u127 Z3292 127)⟩,⟨⟨Z688,(R (R Z5716 u36 36) u100 100),Z688,Z688⟩,⟨(R Z1817 u97 97),Z6536,(R Z1817 u97 97),(R Z1817 u97 97)⟩,⟨(R Z2696 u100 100),Z7427,(R Z2696 u100 100),(R Z2696 u100 100)⟩,Z3615⟩,⟨⟨(R Z938 u17 17),Z5999,(R Z938 u17 17),(R Z938 u17 17)⟩,⟨(R Z2081 u100 100),(R Z6646 u118 118),(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨(R u113 Z2958 113),Z7734,(R u113 Z2958 113),(R u113 Z2958 113)⟩,Z3863⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4799 u26 26) u90 90),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z978,Z6030,Z978,Z978⟩,⟨(R u42 Z2141 42),(R Z6682 u118 118),(R u42 Z2141 42),(R u42 Z2141 42)⟩,⟨(R u127 Z3050 127),Z7831,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z244,Z5219,Z244,Z244⟩,⟨Z1274,Z6152,Z1274,Z1274⟩,⟨Z2345,Z6875,Z2345,Z2345⟩,Z3216⟩,⟨⟨(R u42 (R u12 Z472 12) 42),(R (R Z5516 u26 26) u90 90),(R u42 (R u12 Z472 12) 42),(R u42 (R u12 Z472 12) 42)⟩,⟨(R u86 Z1535 86),Z6422,(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨(R u49 Z2542 49),Z7130,(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3357⟩,⟨⟨(R u15 Z734 15),(R (R Z5780 u36 36) u100 100),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R u102 Z1963 102),Z6566,(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨(R (R Z2778 u22 22) u38 38),Z7617,(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩,Z3670⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z4858,(R u82 (R u65 Z64 65) 82),(R u82 (R u65 Z64 65) 82)⟩,⟨Z1016,Z6066,Z1016,Z1016⟩,⟨Z2189,Z6708,Z2189,Z2189⟩,Z3097⟩,⟨⟨(R u15 Z308 15),Z5267,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1375,Z6252,Z1375,Z1375⟩,⟨Z2378,Z6972,Z2378,Z2378⟩,(R u127 Z3248 127)⟩,⟨⟨(R Z562 u76 76),(R (R (R (R Z5543 u26 26) u36 36) u90 90) u100 100),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u24 Z1617 24),Z6464,(R u24 Z1617 24),(R u24 Z1617 24)⟩,⟨(R u49 Z2609 49),Z7171,(R u49 Z2609 49),(R u49 Z2609 49)⟩,Z3465⟩,⟨⟨(R u79 Z754 79),Z5837,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z2009,Z6600,Z2009,Z2009⟩,⟨Z2859,Z7651,Z2859,Z2859⟩,Z3759⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z5088 u26 26) u90 90),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u86 (R u82 Z1119 82) 86),Z6092,(R u86 (R u82 Z1119 82) 86),(R u86 (R u82 Z1119 82) 86)⟩,⟨Z2241,Z6769,Z2241,Z2241⟩,Z3117⟩,⟨⟨Z366,(R (R Z5423 u26 26) u90 90),Z366,Z366⟩,⟨Z1429,Z6283,Z1429,Z1429⟩,⟨(R u127 (R u79 Z2446 79) 127),Z7057,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,Z3264⟩,⟨⟨(R u79 Z646 79),Z5606,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R (R Z1787 u33 33) u36 36),Z6506,(R (R Z1787 u33 33) u36 36),(R (R Z1787 u33 33) u36 36)⟩,⟨(R Z2670 u36 36),Z7365,(R Z2670 u36 36),(R Z2670 u36 36)⟩,Z3560⟩,⟨⟨(R u79 Z788 79),Z5970,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R (R Z2051 u36 36) u38 38),(R Z6624 u118 118),(R (R Z2051 u36 36) u38 38),(R (R Z2051 u36 36) u38 38)⟩,⟨Z2912,Z7678,Z2912,Z2912⟩,Z3810⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u100 100),(R (R Z5149 u36 36) u100 100),(R (R Z192 u76 76) u100 100),(R (R Z192 u76 76) u100 100)⟩,⟨(R u24 Z1191 24),Z6126,(R u24 Z1191 24),(R u24 Z1191 24)⟩,⟨(R (R (R Z2294 u76 76) u100 100) u106 106),Z6826,(R (R (R Z2294 u76 76) u100 100) u106 106),(R (R (R Z2294 u76 76) u100 100) u106 106)⟩,(R u127 Z3164 127)⟩,⟨⟨(R u1 Z414 1),(R (R Z5469 u36 36) u100 100),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1490,Z6324,Z1490,Z1490⟩,⟨Z2504,Z7112,Z2504,Z2504⟩,(R u127 Z3296 127)⟩,⟨⟨Z694,Z5740,Z694,Z694⟩,⟨(R (R Z1894 u33 33) u38 38),Z6542,(R (R Z1894 u33 33) u38 38),(R (R Z1894 u33 33) u38 38)⟩,⟨Z2700,Z7445,Z2700,Z2700⟩,Z3620⟩,⟨⟨Z948,Z6004,Z948,Z948⟩,⟨(R u42 Z2090 42),Z6654,(R u42 Z2090 42),(R u42 Z2090 42)⟩,⟨(R u42 Z2977 42),(R Z7752 u118 118),(R u42 Z2977 42),(R u42 Z2977 42)⟩,Z3874⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4813 u26 26) u90 90),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u24 Z988 24),Z6039,(R u24 Z988 24),(R u24 Z988 24)⟩,⟨(R u42 Z2145 42),Z6687,(R u42 Z2145 42),(R u42 Z2145 42)⟩,⟨(R u127 Z3061 127),Z7845,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),(R (R (R (R Z5225 u26 26) u36 36) u90 90) u100 100),(R (R Z272 u22 22) u38 38),(R (R Z272 u22 22) u38 38)⟩,⟨(R (R Z1283 u81 81) u90 90),Z6160,(R (R Z1283 u81 81) u90 90),(R (R Z1283 u81 81) u90 90)⟩,⟨Z2351,Z6882,Z2351,Z2351⟩,(R Z3225 u118 118)⟩,⟨⟨(R (R (R Z509 u76 76) u90 90) u106 106),(R (R Z5521 u26 26) u90 90),(R (R (R Z509 u76 76) u90 90) u106 106),(R (R (R Z509 u76 76) u90 90) u106 106)⟩,⟨Z1542,Z6436,Z1542,Z1542⟩,⟨(R u49 Z2547 49),(R Z7135 u118 118),(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3375⟩,⟨⟨(R u79 Z742 79),(R (R Z5784 u36 36) u100 100),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R (R u102 Z1973 102) u118 118),Z6571,(R (R u102 Z1973 102) u118 118),(R (R u102 Z1973 102) u118 118)⟩,⟨(R u63 Z2824 63),Z7633,(R u63 Z2824 63),(R u63 Z2824 63)⟩,Z3690⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4865 u36 36) u100 100),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R Z1046 u17 17) u22 22),Z6071,(R (R Z1046 u17 17) u22 22),(R (R Z1046 u17 17) u22 22)⟩,⟨Z2212,Z6713,Z2212,Z2212⟩,Z3105⟩,⟨⟨(R u79 Z331 79),(R (R Z5274 u36 36) u100 100),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1392,Z6260,Z1392,Z1392⟩,⟨(R u102 Z2388 102),Z6979,(R u102 Z2388 102),(R u102 Z2388 102)⟩,(R u127 Z3252 127)⟩,⟨⟨(R u12 Z581 12),(R (R (R (R Z5548 u26 26) u36 36) u90 90) u100 100),(R u12 Z581 12),(R u12 Z581 12)⟩,⟨Z1644,Z6473,Z1644,Z1644⟩,⟨(R u113 Z2623 113),Z7331,(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3501⟩,⟨⟨(R u15 (R u12 Z759 12) 15),Z5859,(R u15 (R u12 Z759 12) 15),(R u15 (R u12 Z759 12) 15)⟩,⟨Z2016,Z6607,Z2016,Z2016⟩,⟨Z2871,Z7662,Z2871,Z2871⟩,Z3763⟩⟩,⟨⟨⟨(R u65 Z130 65),Z5100,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u24 Z1135 24),Z6099,(R u24 Z1135 24),(R u24 Z1135 24)⟩,⟨Z2248,Z6778,Z2248,Z2248⟩,Z3121⟩,⟨⟨Z375,Z5431,Z375,Z375⟩,⟨(R (R Z1443 u76 76) u90 90),(R Z6288 u118 118),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨Z2477,Z7067,Z2477,Z2477⟩,(R u63 Z3268 63)⟩,⟨⟨(R u79 Z657 79),(R (R Z5668 u36 36) u100 100),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1808,Z6516,Z1808,Z1808⟩,⟨Z2678,Z7388,Z2678,Z2678⟩,Z3578⟩,⟨⟨(R Z810 u76 76),Z5986,(R Z810 u76 76),(R Z810 u76 76)⟩,⟨(R u102 Z2058 102),Z6632,(R u102 Z2058 102),(R u102 Z2058 102)⟩,⟨(R u113 Z2940 113),(R Z7685 u118 118),(R u113 Z2940 113),(R u113 Z2940 113)⟩,Z3816⟩⟩,⟨⟨⟨(R u1 Z199 1),Z5166,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R u24 Z1201 24),Z6131,(R u24 Z1201 24),(R u24 Z1201 24)⟩,⟨Z2313,Z6836,Z2313,Z2313⟩,Z3177⟩,⟨⟨(R u1 Z426 1),Z5496,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1496,Z6331,Z1496,Z1496⟩,⟨(R u49 Z2514 49),(R Z7116 u118 118),(R u49 Z2514 49),(R u49 Z2514 49)⟩,(R u127 Z3300 127)⟩,⟨⟨Z709,Z5749,Z709,Z709⟩,⟨(R u102 Z1901 102),Z6547,(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R u49 Z2707 49),(R Z7466 u118 118),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3639⟩,⟨⟨Z952,Z6011,Z952,Z952⟩,⟨Z2122,Z6660,Z2122,Z2122⟩,⟨(R Z3012 u106 106),Z7758,(R Z3012 u106 106),(R Z3012 u106 106)⟩,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R Z4822 u26 26) u90 90),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u82 Z999 82),Z6051,(R u82 Z999 82),(R u82 Z999 82)⟩,⟨(R u42 Z2149 42),(R Z6695 u118 118),(R u42 Z2149 42),(R u42 Z2149 42)⟩,⟨Z3085,(R Z7852 u118 118),Z3085,Z3085⟩⟩,⟨⟨(R u102 (R u86 Z283 86) 102),(R (R Z5237 u36 36) u100 100),(R u102 (R u86 Z283 86) 102),(R u102 (R u86 Z283 86) 102)⟩,⟨Z1341,Z6166,Z1341,Z1341⟩,⟨Z2358,Z6896,Z2358,Z2358⟩,(R Z3229 u118 118)⟩,⟨⟨(R u15 (R u12 Z518 12) 15),(R (R Z5527 u26 26) u90 90),(R u15 (R u12 Z518 12) 15),(R u15 (R u12 Z518 12) 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z6447,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 (R u82 Z2571 82) 113),Z7158,(R u113 (R u82 Z2571 82) 113),(R u113 (R u82 Z2571 82) 113)⟩,Z3434⟩,⟨⟨(R u79 Z746 79),Z5824,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1977,Z6584,Z1977,Z1977⟩,⟨(R u127 Z2840 127),(R Z7641 u118 118),(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3697⟩⟩,⟨⟨⟨Z88,Z4891,Z88,Z88⟩,⟨(R u86 Z1053 86),Z6080,(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨Z2223,Z6736,Z2223,Z2223⟩,Z3109⟩,⟨⟨(R u79 Z341 79),Z5300,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1401,Z6271,Z1401,Z1401⟩,⟨(R Z2397 u106 106),Z6994,(R Z2397 u106 106),(R Z2397 u106 106)⟩,(R u127 Z3256 127)⟩,⟨⟨(R u12 Z591 12),(R (R Z5573 u26 26) u90 90),(R u12 Z591 12),(R u12 Z591 12)⟩,⟨Z1655,Z6480,Z1655,Z1655⟩,⟨(R u113 Z2634 113),Z7336,(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3521⟩,⟨⟨(R u15 (R u12 Z763 12) 15),Z5878,(R u15 (R u12 Z763 12) 15),(R u15 (R u12 Z763 12) 15)⟩,⟨Z2027,Z6612,Z2027,Z2027⟩,⟨Z2891,Z7666,Z2891,Z2891⟩,Z3769⟩⟩,⟨⟨⟨(R u12 Z152 12),(R (R (R (R Z5105 u26 26) u36 36) u90 90) u100 100),(R u12 Z152 12),(R u12 Z152 12)⟩,⟨(R Z1176 u88 88),Z6108,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R u42 (R u12 Z2255 12) 42),Z6788,(R u42 (R u12 Z2255 12) 42),(R u42 (R u12 Z2255 12) 42)⟩,(R u63 Z3127 63)⟩,⟨⟨Z394,Z5449,Z394,Z394⟩,⟨Z1452,Z6308,Z1452,Z1452⟩,⟨Z2493,Z7081,Z2493,Z2493⟩,(R u63 Z3272 63)⟩,⟨⟨Z669,(R (R Z5712 u36 36) u100 100),Z669,Z669⟩,⟨(R (R Z1812 u97 97) u100 100),(R Z6528 u118 118),(R (R Z1812 u97 97) u100 100),(R (R Z1812 u97 97) u100 100)⟩,⟨Z2686,(R Z7397 u118 118),Z2686,Z2686⟩,Z3596⟩,⟨⟨Z917,Z5994,Z917,Z917⟩,⟨(R u102 Z2070 102),Z6639,(R u102 Z2070 102),(R u102 Z2070 102)⟩,⟨(R u113 Z2952 113),Z7696,(R u113 Z2952 113),(R u113 Z2952 113)⟩,Z3847⟩⟩,⟨⟨⟨(R u1 Z212 1),Z5183,(R u1 Z212 1),(R u1 Z212 1)⟩,⟨(R u24 (R Z1205 u22 22) 24),Z6139,(R u24 (R Z1205 u22 22) 24),(R u24 (R Z1205 u22 22) 24)⟩,⟨Z2330,Z6844,Z2330,Z2330⟩,Z3196⟩,⟨⟨(R u65 Z441 65),Z5504,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1503,(R Z6342 u118 118),Z1503,Z1503⟩,⟨(R u113 Z2525 113),Z7120,(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3320⟩,⟨⟨Z718,(R (R Z5764 u36 36) u100 100),Z718,Z718⟩,⟨(R Z1923 u97 97),Z6555,(R Z1923 u97 97),(R Z1923 u97 97)⟩,⟨(R u113 Z2743 113),(R Z7488 u118 118),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3645⟩,⟨⟨(R Z965 u81 81),Z6018,(R Z965 u81 81),(R Z965 u81 81)⟩,⟨(R (R Z2131 u97 97) u106 106),(R Z6668 u118 118),(R (R Z2131 u97 97) u106 106),(R (R Z2131 u97 97) u106 106)⟩,⟨(R (R Z3016 u90 90) u106 106),Z7765,(R (R Z3016 u90 90) u106 106),(R (R Z3016 u90 90) u106 106)⟩,Z4757⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z4773,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u24 Z975 24),(R Z6024 u118 118),(R u24 Z975 24),(R u24 Z975 24)⟩,⟨(R u42 Z2138 42),Z6676,(R u42 Z2138 42),(R u42 Z2138 42)⟩,⟨(R u63 Z3037 63),(R Z7821 u118 118),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u65 Z237 65),Z5210,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R (R Z1259 u17 17) u26 26),Z6148,(R (R Z1259 u17 17) u26 26),(R (R Z1259 u17 17) u26 26)⟩,⟨Z2342,Z6871,Z2342,Z2342⟩,Z3210⟩,⟨⟨(R u65 Z452 65),(R (R (R (R Z5511 u26 26) u36 36) u90 90) u100 100),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u86 Z1528 86),Z6410,(R u86 Z1528 86),(R u86 Z1528 86)⟩,⟨(R u113 Z2534 113),Z7125,(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3351⟩,⟨⟨Z723,(R (R Z5775 u36 36) u100 100),Z723,Z723⟩,⟨(R u102 Z1957 102),(R Z6562 u118 118),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R Z2775 u22 22),Z7596,(R Z2775 u22 22),(R Z2775 u22 22)⟩,Z3663⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4835,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u82 Z1010 82),Z6062,(R u82 Z1010 82),(R u82 Z1010 82)⟩,⟨(R u42 Z2154 42),(R Z6703 u118 118),(R u42 Z2154 42),(R u42 Z2154 42)⟩,Z3094⟩,⟨⟨(R u86 Z290 86),(R (R Z5258 u36 36) u100 100),(R u86 Z290 86),(R u86 Z290 86)⟩,⟨Z1366,Z6246,Z1366,Z1366⟩,⟨(R Z2372 u38 38),Z6941,(R Z2372 u38 38),(R Z2372 u38 38)⟩,(R u63 Z3241 63)⟩,⟨⟨(R u79 Z555 79),(R (R Z5539 u26 26) u90 90),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z6458,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2596 49),(R Z7165 u118 118),(R u49 Z2596 49),(R u49 Z2596 49)⟩,Z3458⟩,⟨⟨(R u79 Z751 79),Z5831,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z2002,(R Z6595 u118 118),Z2002,Z2002⟩,⟨(R u127 Z2850 127),Z7648,(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3746⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z5059 u26 26) u90 90),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u86 (R u82 Z1107 82) 86),Z6088,(R u86 (R u82 Z1107 82) 86),(R u86 (R u82 Z1107 82) 86)⟩,⟨Z2237,Z6745,Z2237,Z2237⟩,Z3114⟩,⟨⟨Z353,(R (R Z5419 u26 26) u90 90),Z353,Z353⟩,⟨(R u12 Z1414 12),Z6278,(R u12 Z1414 12),(R u12 Z1414 12)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z7029 u118 118),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,(R u127 Z3261 127)⟩,⟨⟨(R u15 Z630 15),(R (R Z5585 u26 26) u90 90),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R (R (R Z1762 u97 97) u100 100) u106 106),Z6494,(R (R (R Z1762 u97 97) u100 100) u106 106),(R (R (R Z1762 u97 97) u100 100) u106 106)⟩,⟨Z2652,Z7356,Z2652,Z2652⟩,Z3550⟩,⟨⟨(R u15 Z768 15),Z5960,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z2039,Z6620,Z2039,Z2039⟩,⟨(R (R Z2909 u88 88) u118 118),Z7673,(R (R Z2909 u88 88) u118 118),(R (R Z2909 u88 88) u118 118)⟩,Z3795⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),Z5116,(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨(R u24 Z1188 24),Z6121,(R u24 Z1188 24),(R u24 Z1188 24)⟩,⟨(R (R (R Z2290 u76 76) u100 100) u106 106),Z6821,(R (R (R Z2290 u76 76) u100 100) u106 106),(R (R (R Z2290 u76 76) u100 100) u106 106)⟩,(R u127 Z3154 127)⟩,⟨⟨(R Z403 u88 88),Z5461,(R Z403 u88 88),(R Z403 u88 88)⟩,⟨Z1478,Z6319,Z1478,Z1478⟩,⟨Z2501,Z7109,Z2501,Z2501⟩,(R u127 Z3293 127)⟩,⟨⟨Z689,Z5726,Z689,Z689⟩,⟨Z1871,Z6538,Z1871,Z1871⟩,⟨(R Z2697 u100 100),Z7429,(R Z2697 u100 100),(R Z2697 u100 100)⟩,Z3616⟩,⟨⟨(R Z939 u17 17),Z6000,(R Z939 u17 17),(R Z939 u17 17)⟩,⟨(R u42 Z2084 42),(R Z6647 u118 118),(R u42 Z2084 42),(R u42 Z2084 42)⟩,⟨Z2961,Z7741,Z2961,Z2961⟩,Z3864⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4802,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z979,Z6031,Z979,Z979⟩,⟨(R u42 Z2142 42),(R Z6683 u118 118),(R u42 Z2142 42),(R u42 Z2142 42)⟩,⟨(R u127 Z3051 127),Z7833,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z247,(R (R Z5222 u26 26) u90 90),Z247,Z247⟩,⟨Z1277,Z6155,Z1277,Z1277⟩,⟨Z2347,(R Z6876 u118 118),Z2347,Z2347⟩,Z3219⟩,⟨⟨(R (R Z506 u76 76) u90 90),(R (R Z5518 u26 26) u90 90),(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,⟨Z1536,Z6423,Z1536,Z1536⟩,⟨(R u49 Z2543 49),Z7131,(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3359⟩,⟨⟨(R u15 Z735 15),(R (R Z5781 u36 36) u100 100),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u102 Z1965 102),Z6567,(R u102 Z1965 102),(R u102 Z1965 102)⟩,⟨(R (R Z2779 u22 22) u38 38),Z7629,(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩,Z3680⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4860 u36 36) u100 100),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1021 u88 88),Z6067,(R Z1021 u88 88),(R Z1021 u88 88)⟩,⟨Z2191,(R Z6710 u118 118),Z2191,Z2191⟩,Z3099⟩,⟨⟨(R u15 Z309 15),(R (R Z5269 u36 36) u100 100),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1388,Z6254,Z1388,Z1388⟩,⟨(R u102 Z2382 102),Z6975,(R u102 Z2382 102),(R u102 Z2382 102)⟩,(R u127 Z3249 127)⟩,⟨⟨(R u12 Z573 12),(R (R (R (R Z5545 u26 26) u36 36) u90 90) u100 100),(R u12 Z573 12),(R u12 Z573 12)⟩,⟨(R u24 Z1620 24),Z6467,(R u24 Z1620 24),(R u24 Z1620 24)⟩,⟨(R u49 Z2610 49),(R Z7172 u118 118),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3467⟩,⟨⟨(R u79 Z755 79),Z5854,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z2010,Z6602,Z2010,Z2010⟩,⟨Z2860,Z7652,Z2860,Z2860⟩,Z3760⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z5092 u36 36) u100 100),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R (R (R u86 Z1126 86) u88 88) u118 118),(R Z6094 u118 118),(R (R (R u86 Z1126 86) u88 88) u118 118),(R (R (R u86 Z1126 86) u88 88) u118 118)⟩,⟨Z2242,Z6773,Z2242,Z2242⟩,Z3118⟩,⟨⟨(R u24 Z369 24),(R (R Z5427 u26 26) u90 90),(R u24 Z369 24),(R u24 Z369 24)⟩,⟨Z1438,Z6284,Z1438,Z1438⟩,⟨(R u127 (R u79 Z2447 79) 127),Z7058,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,(R u63 Z3265 63)⟩,⟨⟨(R u79 Z647 79),(R (R Z5611 u36 36) u100 100),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R (R Z1788 u33 33) u36 36),Z6507,(R (R Z1788 u33 33) u36 36),(R (R Z1788 u33 33) u36 36)⟩,⟨(R Z2671 u36 36),Z7378,(R Z2671 u36 36),(R Z2671 u36 36)⟩,Z3572⟩,⟨⟨(R u79 Z792 79),Z5978,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R (R Z2052 u36 36) u38 38),Z6627,(R (R Z2052 u36 36) u38 38),(R (R Z2052 u36 36) u38 38)⟩,⟨(R u49 Z2920 49),Z7679,(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3811⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u100 100),(R (R Z5152 u36 36) u100 100),(R (R Z193 u76 76) u100 100),(R (R Z193 u76 76) u100 100)⟩,⟨(R u24 Z1192 24),Z6127,(R u24 Z1192 24),(R u24 Z1192 24)⟩,⟨Z2295,(R Z6827 u118 118),Z2295,Z2295⟩,(R u127 Z3165 127)⟩,⟨⟨(R u1 Z415 1),(R (R Z5470 u36 36) u100 100),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1491,Z6327,Z1491,Z1491⟩,⟨Z2505,Z7113,Z2505,Z2505⟩,(R u127 Z3297 127)⟩,⟨⟨Z695,Z5744,Z695,Z695⟩,⟨(R (R Z1896 u33 33) u38 38),Z6543,(R (R Z1896 u33 33) u38 38),(R (R Z1896 u33 33) u38 38)⟩,⟨(R u49 Z2701 49),Z7446,(R u49 Z2701 49),(R u49 Z2701 49)⟩,Z3632⟩,⟨⟨Z949,Z6007,Z949,Z949⟩,⟨Z2102,Z6655,Z2102,Z2102⟩,⟨(R Z2987 u26 26),Z7753,(R Z2987 u26 26),(R Z2987 u26 26)⟩,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4814 u26 26) u90 90),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u24 Z989 24),Z6040,(R u24 Z989 24),(R u24 Z989 24)⟩,⟨(R u42 Z2146 42),Z6688,(R u42 Z2146 42),(R u42 Z2146 42)⟩,⟨(R u127 Z3062 127),(R Z7846 u118 118),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R (R Z273 u22 22) u38 38),(R (R Z5231 u26 26) u90 90),(R (R Z273 u22 22) u38 38),(R (R Z273 u22 22) u38 38)⟩,⟨(R (R Z1285 u81 81) u90 90),(R Z6162 u118 118),(R (R Z1285 u81 81) u90 90),(R (R Z1285 u81 81) u90 90)⟩,⟨Z2352,Z6889,Z2352,Z2352⟩,Z3226⟩,⟨⟨(R (R Z510 u90 90) u106 106),(R (R (R (R Z5522 u26 26) u36 36) u90 90) u100 100),(R (R Z510 u90 90) u106 106),(R (R Z510 u90 90) u106 106)⟩,⟨(R u86 Z1546 86),Z6440,(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨(R u49 Z2549 49),Z7136,(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3378⟩,⟨⟨(R u79 Z743 79),(R (R Z5785 u36 36) u100 100),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R (R u102 Z1974 102) u118 118),Z6575,(R (R u102 Z1974 102) u118 118),(R (R u102 Z1974 102) u118 118)⟩,⟨(R u63 Z2826 63),Z7638,(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3691⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),(R (R Z4866 u36 36) u100 100),(R u82 (R u65 Z69 65) 82),(R u82 (R u65 Z69 65) 82)⟩,⟨(R (R Z1048 u17 17) u22 22),Z6072,(R (R Z1048 u17 17) u22 22),(R (R Z1048 u17 17) u22 22)⟩,⟨Z2217,Z6719,Z2217,Z2217⟩,Z3106⟩,⟨⟨(R u79 Z334 79),(R (R Z5275 u36 36) u100 100),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1393,Z6262,Z1393,Z1393⟩,⟨(R u102 Z2389 102),(R Z6980 u118 118),(R u102 Z2389 102),(R u102 Z2389 102)⟩,(R u127 Z3253 127)⟩,⟨⟨(R u12 Z585 12),(R (R (R (R Z5549 u26 26) u36 36) u90 90) u100 100),(R u12 Z585 12),(R u12 Z585 12)⟩,⟨Z1645,Z6474,Z1645,Z1645⟩,⟨(R u113 Z2624 113),Z7332,(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3505⟩,⟨⟨(R u15 Z760 15),Z5863,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z2022,Z6608,Z2022,Z2022⟩,⟨(R u24 Z2872 24),Z7663,(R u24 Z2872 24),(R u24 Z2872 24)⟩,Z3764⟩⟩,⟨⟨⟨Z139,(R (R Z5102 u26 26) u90 90),Z139,Z139⟩,⟨(R u24 Z1136 24),Z6100,(R u24 Z1136 24),(R u24 Z1136 24)⟩,⟨(R u12 Z2249 12),Z6781,(R u12 Z2249 12),(R u12 Z2249 12)⟩,Z3122⟩,⟨⟨Z383,(R (R Z5433 u36 36) u100 100),Z383,Z383⟩,⟨(R (R Z1444 u76 76) u90 90),Z6290,(R (R Z1444 u76 76) u90 90),(R (R Z1444 u76 76) u90 90)⟩,⟨Z2478,Z7070,Z2478,Z2478⟩,(R u63 Z3269 63)⟩,⟨⟨(R u79 Z658 79),Z5700,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1809,Z6519,Z1809,Z1809⟩,⟨Z2680,Z7389,Z2680,Z2680⟩,Z3589⟩,⟨⟨(R u86 (R u82 Z902 82) 86),Z5990,(R u86 (R u82 Z902 82) 86),(R u86 (R u82 Z902 82) 86)⟩,⟨(R u102 Z2059 102),Z6635,(R u102 Z2059 102),(R u102 Z2059 102)⟩,⟨(R u113 Z2943 113),(R Z7687 u118 118),(R u113 Z2943 113),(R u113 Z2943 113)⟩,Z3817⟩⟩,⟨⟨⟨(R u1 Z200 1),Z5167,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u24 Z1202 24),Z6132,(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨Z2326,Z6841,Z2326,Z2326⟩,Z3185⟩,⟨⟨(R u65 Z434 65),Z5500,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1497,Z6336,Z1497,Z1497⟩,⟨(R u49 Z2515 49),Z7117,(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3316⟩,⟨⟨Z710,Z5751,Z710,Z710⟩,⟨(R u102 Z1905 102),Z6548,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u49 Z2719 49),Z7469,(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3641⟩,⟨⟨Z960,Z6012,Z960,Z960⟩,⟨Z2125,Z6663,Z2125,Z2125⟩,⟨(R Z3013 u90 90),Z7759,(R Z3013 u90 90),(R Z3013 u90 90)⟩,Z3885⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R (R Z4823 u26 26) u90 90),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u82 Z1000 82),Z6052,(R u82 Z1000 82),(R u82 Z1000 82)⟩,⟨(R u42 Z2150 42),(R Z6696 u118 118),(R u42 Z2150 42),(R u42 Z2150 42)⟩,Z3086⟩,⟨⟨(R u86 Z285 86),Z5245,(R u86 Z285 86),(R u86 Z285 86)⟩,⟨Z1343,Z6167,Z1343,Z1343⟩,⟨(R u42 Z2360 42),Z6900,(R u42 Z2360 42),(R u42 Z2360 42)⟩,(R u63 Z3233 63)⟩,⟨⟨(R u15 (R u12 Z519 12) 15),(R (R Z5529 u26 26) u90 90),(R u15 (R u12 Z519 12) 15),(R u15 (R u12 Z519 12) 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z6448,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2575 113),Z7159,(R u113 Z2575 113),(R u113 Z2575 113)⟩,Z3437⟩,⟨⟨(R u79 Z747 79),Z5827,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1978,Z6587,Z1978,Z1978⟩,⟨(R u127 Z2841 127),Z7644,(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3699⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4895,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u86 Z1057 86),Z6082,(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨Z2224,Z6737,Z2224,Z2224⟩,Z3110⟩,⟨⟨(R u79 Z343 79),Z5307,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u12 Z1402 12),Z6272,(R u12 Z1402 12),(R u12 Z1402 12)⟩,⟨Z2401,Z6996,Z2401,Z2401⟩,(R u127 Z3257 127)⟩,⟨⟨Z618,(R (R Z5577 u26 26) u90 90),Z618,Z618⟩,⟨(R Z1656 u88 88),Z6484,(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u113 Z2635 113),Z7338,(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3524⟩,⟨⟨(R u15 (R u12 Z764 12) 15),Z5954,(R u15 (R u12 Z764 12) 15),(R u15 (R u12 Z764 12) 15)⟩,⟨Z2028,Z6615,Z2028,Z2028⟩,⟨Z2902,Z7667,Z2902,Z2902⟩,Z3773⟩⟩,⟨⟨⟨(R Z164 u36 36),(R (R Z5107 u26 26) u90 90),(R Z164 u36 36),(R Z164 u36 36)⟩,⟨(R Z1177 u88 88),Z6110,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R u42 (R u12 Z2258 12) 42),Z6813,(R u42 (R u12 Z2258 12) 42),(R u42 (R u12 Z2258 12) 42)⟩,(R u63 Z3128 63)⟩,⟨⟨Z397,Z5450,Z397,Z397⟩,⟨Z1464,Z6310,Z1464,Z1464⟩,⟨Z2494,Z7096,Z2494,Z2494⟩,(R u63 Z3273 63)⟩,⟨⟨Z671,(R (R Z5713 u36 36) u100 100),Z671,Z671⟩,⟨(R (R Z1813 u97 97) u100 100),Z6532,(R (R Z1813 u97 97) u100 100),(R (R Z1813 u97 97) u100 100)⟩,⟨Z2688,Z7422,Z2688,Z2688⟩,Z3604⟩,⟨⟨Z922,Z5995,Z922,Z922⟩,⟨(R u102 Z2071 102),Z6640,(R u102 Z2071 102),(R u102 Z2071 102)⟩,⟨(R u113 Z2953 113),Z7713,(R u113 Z2953 113),(R u113 Z2953 113)⟩,Z3854⟩⟩,⟨⟨⟨(R u1 Z213 1),Z5186,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u24 (R Z1206 u22 22) 24),Z6140,(R u24 (R Z1206 u22 22) 24),(R u24 (R Z1206 u22 22) 24)⟩,⟨Z2338,Z6845,Z2338,Z2338⟩,Z3197⟩,⟨⟨(R u65 Z446 65),Z5505,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1504,(R Z6343 u118 118),Z1504,Z1504⟩,⟨(R u113 Z2526 113),Z7121,(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3321⟩,⟨⟨Z719,(R (R Z5765 u36 36) u100 100),Z719,Z719⟩,⟨(R u102 Z1951 102),Z6556,(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨(R u113 Z2744 113),Z7573,(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3647⟩,⟨⟨(R Z966 u81 81),Z6019,(R Z966 u81 81),(R Z966 u81 81)⟩,⟨(R (R Z2133 u97 97) u106 106),Z6670,(R (R Z2133 u97 97) u106 106),(R (R Z2133 u97 97) u106 106)⟩,⟨(R (R Z3017 u90 90) u106 106),(R Z7766 u118 118),(R (R Z3017 u90 90) u106 106),(R (R Z3017 u90 90) u106 106)⟩,(R (R Z4758 u36 36) u100 100)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25637 ok25637)
