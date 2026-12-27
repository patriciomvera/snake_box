import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1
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
private def s27146 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3342667) (lf 57349) (lf 57349)) (node (lf 1319063) (lf 6863008536317934354460) (lf 1319063) (lf 1319063)) (node (lf 1663117) (lf 14966669354) (lf 1663117) (lf 1663117)) (node (lf 1957999) (lf 13959299128) (lf 1957999) (lf 1957999))) (node (node (lf 9740061028098951421958) (lf 3539325) (lf 9740061028098951421958) (lf 9740061028098951421958)) (node (lf 127554691580040) (lf 954855486422417448) (lf 127554691580040) (lf 127554691580040)) (node (lf 48933972369429) (lf 1004421476776607804) (lf 48933972369429) (lf 48933972369429)) (node (lf 16980549845) (lf 1062963868517138488) (lf 16980549845) (lf 16980549845))) (node (node (lf 13892968591) (lf 14362894422) (lf 13892968591) (lf 13892968591)) (node (lf 1548437) (lf 131953610063926) (lf 1548437) (lf 1548437)) (node (lf 16846119123) (lf 93467615510536) (lf 16846119123) (lf 16846119123)) (lf 16980484285)) (node (node (lf 14429642887) (lf 954855485616750616) (lf 14429642887) (lf 14429642887)) (node (lf 516143) (lf 8043735292514105196622) (lf 516143) (lf 516143)) (node (lf 7047274535) (lf 118757188632596) (lf 7047274535) (lf 7047274535)) (lf 3375389))) (node (node (node (lf 1204363) (lf 3227993) (lf 1204363) (lf 1204363)) (node (lf 6509830173) (lf 117658213859356) (lf 6509830173) (lf 6509830173)) (node (lf 61028197556295) (lf 13153894463) (lf 61028197556295) (lf 61028197556295)) (node (lf 16040714415) (lf 111063828348996) (lf 16040714415) (lf 16040714415))) (node (node (lf 2885902347) (lf 13087014936) (lf 2885902347) (lf 2885902347)) (node (lf 1053944579064430763) (lf 7600878308063751618604) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 117112149942421) (lf 1099000917779185732) (lf 117112149942421) (lf 117112149942421)) (node (lf 16577781975) (lf 9003074065242245660740) (lf 16577781975) (lf 16577781975))) (node (node (lf 7674566190327676371080) (lf 131954482479200) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 35737953558553) (lf 116560715481146) (lf 35737953558553) (lf 35737953558553)) (node (lf 778331) (lf 7969795155348894924808) (lf 778331) (lf 778331)) (lf 2056415)) (node (node (lf 1269787) (lf 864786790262095896) (lf 1269787) (lf 1269787)) (node (lf 565315) (lf 1004384089891045384) (lf 565315) (lf 565315)) (node (lf 13282160193960349040680) (lf 8707836061681529323540) (lf 13282160193960349040680) (lf 13282160193960349040680)) (lf 3162411))) (node (node (node (lf 1155205) (lf 3228003) (lf 1155205) (lf 1155205)) (node (lf 1876137) (lf 774711501327269928) (lf 1876137) (lf 1876137)) (node (lf 53331750412305) (lf 14497079384) (lf 53331750412305) (lf 53331750412305)) (node (lf 1085498367919587536) (lf 127556905664586) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 9887652997286160605194) (lf 878301994438541356) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 15906218125) (lf 116559775957036) (lf 15906218125) (lf 15906218125)) (node (lf 47834326425623) (lf 1062960569982378058) (lf 47834326425623) (lf 47834326425623)) (lf 2056315)) (node (node (lf 14161191059) (lf 92368640737296) (lf 14161191059) (lf 14161191059)) (node (lf 7010609527555859234970) (lf 7896134310629814681664) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 942183) (lf 6272640659568023879692) (lf 942183) (lf 942183)) (lf 17249050817)) (node (node (lf 14698373275) (lf 1135009369000722456) (lf 14698373275) (lf 14698373275)) (node (lf 47834057990151) (lf 1004418175020449804) (lf 47834057990151) (lf 47834057990151)) (node (lf 15906726091) (lf 7969840207837843128358) (lf 15906726091) (lf 15906726091)) (lf 3178809))) (node (node (node (lf 11208351879) (lf 3375473) (lf 11208351879) (lf 11208351879)) (node (lf 127005875364007) (lf 9297996775047603634216) (lf 127005875364007) (lf 127005875364007)) (node (lf 102158438020456222074355730) (lf 1004413779524010034) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 16309182643) (lf 134155988795496) (lf 16309182643) (lf 16309182643))) (node (node (lf 11610988677) (lf 927848737836482614) (lf 11610988677) (lf 11610988677)) (node (lf 11289668611578869858322) (lf 113261375242286) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 53332287348821) (lf 1062968266563772504) (lf 53332287348821) (lf 53332287348821)) (lf 14020102025499227619436)) (node (node (lf 10537312403) (lf 138548129792016) (lf 10537312403) (lf 10537312403)) (node (lf 12953559227) (lf 131955220676686) (lf 12953559227) (lf 12953559227)) (node (lf 7852597349) (lf 846753699786588172) (lf 7852597349) (lf 7852597349)) (lf 3293449)) (node (node (lf 103914386186381) (lf 1135023662652096536) (lf 103914386186381) (lf 103914386186381)) (node (lf 12175328519691862294538) (lf 945837291984273428) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 16175177963) (lf 7453331375972059414570) (lf 16175177963) (lf 16175177963)) (lf 3178821)))) (node (node (node (node (lf 548869) (lf 3211601) (lf 548869) (lf 548869)) (node (lf 1269911) (lf 7822257242551085383708) (lf 1269911) (lf 1269911)) (node (lf 14027366541) (lf 1004410480452206634) (lf 14027366541) (lf 14027366541)) (node (lf 7584210991) (lf 15838576696) (lf 7584210991) (lf 7584210991))) (node (node (lf 756683911430455428) (lf 3539327) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 58827026571307) (lf 8855401018067335692328) (lf 58827026571307) (lf 58827026571307)) (node (lf 64327403610181) (lf 1004411581708681284) (lf 64327403610181) (lf 64327403610181)) (node (lf 2007253) (lf 8707746011679214305340) (lf 2007253) (lf 2007253))) (node (node (lf 44531361882121) (lf 16107044931) (lf 44531361882121) (lf 44531361882121)) (node (lf 1499191) (lf 8855392018564662329398) (lf 1499191) (lf 1499191)) (node (lf 9224371956382669815962) (lf 103363220307976) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 1056863)) (node (node (lf 31337759285257) (lf 1134999473395925016) (lf 31337759285257) (lf 31337759285257)) (node (lf 1564847) (lf 1135020364117311566) (lf 1564847) (lf 1564847)) (node (lf 15638257863) (lf 846758097833099284) (lf 15638257863) (lf 15638257863)) (lf 3522845))) (node (node (node (lf 1089541) (lf 3490139) (lf 1089541) (lf 1089541)) (node (lf 4362346513) (lf 954848889352650780) (lf 4362346513) (lf 4362346513)) (node (lf 131405666967751) (lf 13289119814) (lf 131405666967751) (lf 131405666967751)) (node (lf 62129722695761) (lf 127556503011396) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 11476770955) (lf 107212853477404) (lf 11476770955) (lf 11476770955)) (node (lf 1417261) (lf 102266124582956) (lf 1417261) (lf 1417261)) (node (lf 14564368533) (lf 1004417079401119814) (lf 14564368533) (lf 14564368533)) (node (lf 16577896665) (lf 8560262143176444936274) (lf 16577896665) (lf 16577896665))) (node (node (lf 936836693155217544) (lf 864770297587499024) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 1405158271937216536) (lf 8043735281518988918842) (lf 1405158271937216536) (lf 1405158271937216536)) (node (lf 1827031) (lf 972852292208754696) (lf 1827031) (lf 1827031)) (lf 1958111)) (node (node (lf 3959644179) (lf 837769590141796376) (lf 3959644179) (lf 3959644179)) (node (lf 1614019) (lf 1004410478170505224) (lf 1614019) (lf 1614019)) (node (lf 16175145191) (lf 103365233573926) (lf 16175145191) (lf 16175145191)) (lf 3359023))) (node (node (node (lf 1613957) (lf 3178857) (lf 1613957) (lf 1613957)) (node (lf 1368103) (lf 7084369471799921393704) (lf 1368103) (lf 1368103)) (node (lf 1513271052884099088) (lf 15570108511) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 1990771) (lf 118761215164496) (lf 1990771) (lf 1990771))) (node (node (lf 95117487743115) (lf 878301994572759086) (lf 95117487743115) (lf 95117487743115)) (node (lf 11142328850567594852390) (lf 138550008840236) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 119311441748119) (lf 972891875097378896) (lf 119311441748119) (lf 119311441748119)) (lf 16980599027)) (node (node (lf 14161240211) (lf 7822194185559232315408) (lf 14161240211) (lf 14161240211)) (node (lf 9224227823600260169882) (lf 954868680561950784) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1925349) (lf 765688906225369100) (lf 1925349) (lf 1925349)) (lf 3162371)) (node (node (lf 33537051025429) (lf 105559559241752) (lf 33537051025429) (lf 33537051025429)) (node (lf 12027736550504384708614) (lf 1099000914021089292) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16846250187) (lf 11408965674) (lf 16846250187) (lf 16846250187)) (lf 3391803))) (node (node (node (lf 13356032135) (lf 3539313) (lf 13356032135) (lf 13356032135)) (node (lf 1035923583082487942) (lf 864783493874843688) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 133604958691475) (lf 122608163455032) (lf 133604958691475) (lf 133604958691475)) (node (lf 13724936101522781798484) (lf 8707836078174203740210) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 1140973575) (lf 13087752250) (lf 1140973575) (lf 1140973575)) (node (lf 12282388627) (lf 7084387493895012302902) (lf 12282388627) (lf 12282388627)) (node (lf 1549291054346977364) (lf 1099008066416705644) (lf 1549291054346977364) (lf 1549291054346977364)) (lf 14020102025498824900668)) (node (node (lf 14295408773) (lf 756690501989793816) (lf 14295408773) (lf 14295408773)) (node (lf 16980091067) (lf 14227865684) (lf 16980091067) (lf 16980091067)) (node (lf 7852564549) (lf 8707745985290935238668) (lf 7852564549) (lf 7852564549)) (lf 3260685)) (node (node (lf 12684861589) (lf 119853210615832) (lf 12684861589) (lf 12684861589)) (node (lf 15772377291) (lf 1062930883168428052) (lf 15772377291) (lf 15772377291)) (node (lf 15906726061) (lf 107764085456946) (lf 15906726061) (lf 15906726061)) (lf 3293509)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3162451) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1237135) (lf 105563585773596) (lf 1237135) (lf 1237135)) (node (lf 1941701) (lf 1044940128319766570) (lf 1941701) (lf 1941701)) (node (lf 16175194347) (lf 111063291478076) (lf 16175194347) (lf 16175194347))) (node (node (lf 92368641532038) (lf 13087408144) (lf 92368641532038) (lf 92368641532038)) (node (lf 96218878664843) (lf 9298239969427482083368) (lf 96218878664843) (lf 96218878664843)) (node (lf 14564368595) (lf 945863680263340100) (lf 14564368595) (lf 14564368595)) (node (lf 7986798647) (lf 8707773037675025088580) (lf 7986798647) (lf 7986798647))) (node (node (lf 10035389081661512712200) (lf 963883583041880142) (lf 10035389081661512712200) (lf 10035389081661512712200)) (node (lf 93696104730989123407757334) (lf 1080963973644025910) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 2072795) (lf 114358336749576) (lf 2072795) (lf 2072795)) (lf 115457138689183988937637950)) (node (node (lf 48930482233353) (lf 11543085080) (lf 48930482233353) (lf 48930482233353)) (node (lf 11806492703664705601568) (lf 1135023662652194900) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 16577781959) (lf 1098959680723943444) (lf 16577781959) (lf 16577781959)) (lf 3490079))) (node (node (node (lf 1409392645) (lf 3408225) (lf 1409392645) (lf 1409392645)) (node (lf 12953329821) (lf 981870487116922908) (lf 12953329821) (lf 12953329821)) (node (lf 131405532684431) (lf 14966931530) (lf 131405532684431) (lf 131405532684431)) (node (lf 13577380161132323242064) (lf 114362497499206) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 13624500363) (lf 878301994170105896) (lf 13624500363) (lf 13624500363)) (node (lf 59927477723149) (lf 9297996777246626889772) (lf 59927477723149) (lf 59927477723149)) (node (lf 14295802005) (lf 1062958370959122502) (lf 14295802005) (lf 14295802005)) (node (lf 16443580633) (lf 9003074085033454960744) (lf 16443580633) (lf 16443580633))) (node (node (lf 3422724115) (lf 79171279847440) (lf 3422724115) (lf 3422724115)) (node (lf 94905178124558541550600218) (lf 9298239979323086733370) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 12987084341976450662432) (lf 9002956938666584981512) (lf 12987084341976450662432) (lf 12987084341976450662432)) (lf 8658067569)) (node (node (lf 10537361555) (lf 963870381587218456) (lf 10537361555) (lf 10537361555)) (node (lf 1613893) (lf 12818939916) (lf 1613893) (lf 1613893)) (node (lf 16175145129) (lf 114360350015526) (lf 16175145129) (lf 16175145129)) (lf 3522863))) (node (node (node (lf 2617319431) (lf 3309929) (lf 2617319431) (lf 2617319431)) (node (lf 88859811084653856798556166) (lf 819747497601056808) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 132505178595473) (lf 15838576735) (lf 132505178595473) (lf 132505178595473)) (node (lf 16577896691) (lf 118761349382226) (lf 16577896691) (lf 16577896691))) (node (node (lf 11610988683) (lf 954870335063883822) (lf 11610988683) (lf 11610988683)) (node (lf 131403384971431) (lf 963864884700430380) (lf 131403384971431) (lf 131403384971431)) (node (lf 118211661586583) (lf 1062972121565462608) (lf 118211661586583) (lf 118211661586583)) (lf 16846315739)) (node (node (lf 15944596496403) (lf 7822284257551779889168) (lf 15944596496403) (lf 15944596496403)) (node (lf 68723839311931) (lf 981890278326222912) (lf 68723839311931) (lf 68723839311931)) (node (lf 1990887) (lf 107761535320076) (lf 1990887) (lf 1990887)) (lf 3285391)) (node (node (lf 85835946946058649289785356) (lf 14227767320) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 963883583311200390) (lf 14966489108) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 1941613) (lf 114360618450986) (lf 1941613) (lf 1941613)) (lf 3350935))) (node (node (node (lf 22541129293831) (lf 3309941) (lf 22541129293831) (lf 22541129293831)) (node (lf 31338833174537) (lf 116559507521576) (lf 31338833174537) (lf 31338833174537)) (node (lf 8929206034056162730178) (lf 114355585286200) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 13724936101522781798484) (lf 945863679390810168) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 9731956875) (lf 1135014320964337722) (lf 9731956875) (lf 9731956875)) (node (lf 133602945163411) (lf 7600923349557583544374) (lf 133602945163411) (lf 133602945163411)) (node (lf 14564384981) (lf 7231754255613330292744) (lf 14564384981) (lf 14564384981)) (lf 16980598973)) (node (node (lf 1677910023) (lf 85768349646872) (lf 1677910023) (lf 1677910023)) (node (lf 106115557073053) (lf 14362083414) (lf 106115557073053) (lf 106115557073053)) (node (lf 1908965) (lf 93468420816916) (lf 1908965) (lf 1908965)) (lf 3490065)) (node (node (lf 270351) (lf 6862945485923151052828) (lf 270351) (lf 270351)) (node (lf 14027415749) (lf 12819152934) (lf 14027415749) (lf 14027415749)) (node (lf 16980517101) (lf 118759201898546) (lf 16980517101) (lf 16980517101)) (lf 3227975)))) (node (node (node (node (lf 1597573) (lf 3408215) (lf 1597573) (lf 1597573)) (node (lf 8191210140627507527822) (lf 8855301932278463594524) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 1062963874826322060) (lf 1564728) (lf 1062963874826322060) (lf 1062963874826322060)) (node (lf 16040943823) (lf 127555966140476) (lf 16040943823) (lf 16040943823))) (node (node (lf 1812045835) (lf 107214866432024) (lf 1812045835) (lf 1812045835)) (node (lf 102816082649227) (lf 783720899605282860) (lf 102816082649227) (lf 102816082649227)) (node (lf 14295916741) (lf 1044942878508122180) (lf 14295916741) (lf 14295916741)) (node (lf 2023639) (lf 8707809066472044118084) (lf 2023639) (lf 2023639))) (node (node (lf 88520417976457) (lf 981902379597906006) (lf 88520417976457) (lf 88520417976457)) (node (lf 1107989974220161190) (lf 7822284280641524072506) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 2072733) (lf 129751499767816) (lf 2072733) (lf 2072733)) (lf 2105567)) (node (node (lf 84628054252200188107210772) (lf 94564442800152) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 140750441922748) (lf 107764958093380) (lf 140750441922748) (lf 140750441922748)) (node (lf 1908841) (lf 8707745989688981749780) (lf 1908841) (lf 1908841)) (lf 3227943))) (node (node (node (lf 10000343173) (lf 3514795) (lf 10000343173) (lf 10000343173)) (node (lf 352291) (lf 6862963506918730334248) (lf 352291) (lf 352291)) (node (lf 8781650092566125265038) (lf 14966980688) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 132507192074449) (lf 134153707094086) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 15944059559941) (lf 13087604776) (lf 15944059559941) (lf 15944059559941)) (node (lf 15906218155) (lf 864785692898099244) (lf 15906218155) (lf 15906218155)) (node (lf 1761367) (lf 945866978798223434) (lf 1761367) (lf 1761367)) (lf 140753999134936)) (node (node (lf 5570453523) (lf 702640713149677584) (lf 5570453523) (lf 5570453523)) (node (lf 138001394393259) (lf 119859653066816) (lf 138001394393259) (lf 138001394393259)) (node (lf 876645) (lf 9003056017858387312648) (lf 876645) (lf 876645)) (lf 8657969217)) (node (node (lf 12550627475) (lf 864793387331960856) (lf 12550627475) (lf 12550627475)) (node (lf 11953940565910645915652) (lf 891789698409218060) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 7315742763) (lf 134151559610406) (lf 7315742763) (lf 7315742763)) (lf 3277107))) (node (node (node (lf 9597689991) (lf 3244397) (lf 9597689991) (lf 9597689991)) (node (lf 127005338443943) (lf 102265856147496) (lf 127005338443943) (lf 127005338443943)) (node (lf 50033618231379) (lf 16376389748) (lf 50033618231379) (lf 50033618231379)) (node (lf 16577880275) (lf 127557845188696) (lf 16577880275) (lf 16577880275))) (node (node (lf 95118293082253) (lf 1080971124630487086) (lf 95118293082253) (lf 95118293082253)) (node (lf 1071961176664260750) (lf 819750796135940142) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 9076798002144061571222) (lf 1044950569250971730) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 16846119099)) (node (node (lf 10182981046451145187346) (lf 117657408552976) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 35738221912093) (lf 116562057658446) (lf 35738221912093) (lf 35738221912093)) (node (lf 1990851) (lf 118756651761676) (lf 1990851) (lf 1990851)) (lf 3350935)) (node (node (lf 10478020865789331144716) (lf 16912449560) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 1663051) (lf 1004410478975811604) (lf 1663051) (lf 1663051)) (node (lf 13429788193594314408036) (lf 134151828045866) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3473729))) (node (node (node (lf 79790579942186610048679940) (lf 3187075) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 11342766217) (lf 131952670539816) (lf 11342766217) (lf 11342766217)) (node (lf 8929206034056095482002) (lf 882808887433527356) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 2007283) (lf 1098987168514752568) (lf 2007283) (lf 2007283))) (node (node (lf 11745222795) (lf 954868679756480547) (lf 11745222795) (lf 11745222795)) (node (lf 16443220147) (lf 9298023804341949300790) (lf 16443220147) (lf 16443220147)) (node (lf 50033349713947) (lf 6936642379230459625480) (lf 50033349713947) (lf 50033349713947)) (lf 17249050813)) (node (node (lf 5838921751) (lf 837761893560287256) (lf 5838921751) (lf 5838921751)) (node (lf 9298023808194401632412) (lf 138553095848026) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 2007269) (lf 107762072190996) (lf 2007269) (lf 2007269)) (lf 3277077)) (node (node (lf 778267) (lf 94568469331996) (lf 778267) (lf 778267)) (node (lf 1663173) (lf 1004413778718703654) (lf 1663173) (lf 1663173)) (node (lf 139104127590573) (lf 12616958008) (lf 139104127590573) (lf 139104127590573)) (lf 3195211))))) (node (node (node (node (node (lf 90117) (lf 3359055) (lf 90117) (lf 90117)) (node (lf 1319055) (lf 7084369465202851627036) (lf 1319055) (lf 1319055)) (node (lf 15906463885) (lf 1004400584847409194) (lf 15906463885) (lf 15906463885)) (node (lf 7584211051) (lf 14093533240) (lf 7584211051) (lf 7584211051))) (node (node (lf 9740061028098951421956) (lf 3359103) (lf 9740061028098951421956) (lf 9740061028098951421956)) (node (lf 1400875) (lf 8855392010868080934952) (lf 1400875) (lf 1400875)) (node (lf 64327135158341) (lf 1044940129527726140) (lf 64327135158341) (lf 64327135158341)) (node (lf 2072821) (lf 1098992666072973368) (lf 2072821) (lf 2072821))) (node (node (lf 1187857) (lf 14631329882) (lf 1187857) (lf 1187857)) (node (lf 2007229) (lf 138550679928886) (lf 2007229) (lf 2007229)) (node (lf 14698569883) (lf 765686707202113544) (lf 14698569883) (lf 14698569883)) (lf 9445872513900345131196)) (node (node (lf 14429905047) (lf 963862685005709336) (lf 14429905047) (lf 14429905047)) (node (lf 1581247) (lf 954876377143345230) (lf 1581247) (lf 1581247)) (node (lf 6912794663) (lf 127553281785876) (lf 6912794663) (lf 6912794663)) (lf 3391773))) (node (node (node (lf 1597579) (lf 3277145) (lf 1597579) (lf 1597579)) (node (lf 2214797329) (lf 10469769244) (lf 2214797329) (lf 2214797329)) (node (lf 43435743043599) (lf 13154902084) (lf 43435743043599) (lf 43435743043599)) (node (lf 8855513644349823500462) (lf 114362363281476) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 5033517067) (lf 131954482479128) (lf 5033517067) (lf 5033517067)) (node (lf 1053937981860438154) (lf 7822239236948668891180) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 134704470319253) (lf 909835982755938374) (lf 134704470319253) (lf 134704470319253)) (node (lf 16577781943) (lf 8560262136579375169606) (lf 16577781943) (lf 16577781943))) (node (node (lf 936828446616682632) (lf 138551552344160) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 31339772715033) (lf 12483035194) (lf 31339772715033) (lf 31339772715033)) (node (lf 778327) (lf 8560090965708674318344) (lf 778327) (lf 778327)) (lf 2023663)) (node (node (lf 1946378259) (lf 11677319192) (lf 1946378259) (lf 1946378259)) (node (lf 581699) (lf 860280996443275272) (lf 581699) (lf 581699)) (node (lf 1621353597059760168) (lf 9002983966861419020308) (lf 1621353597059760168) (lf 1621353597059760168)) (lf 3244331))) (node (node (node (lf 13221601413) (lf 3260771) (lf 13221601413) (lf 13221601413)) (node (lf 1417349) (lf 9297933724652820332584) (lf 1417349) (lf 1417349)) (node (lf 62127843434513) (lf 14496292952) (lf 62127843434513) (lf 62127843434513)) (node (lf 1153054011731837136) (lf 129755928952906) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 9887652997285959254020) (lf 11543085091) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 1062952877763674252) (lf 117659287601196) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 103367511432038939215151126) (lf 1099000918181838922) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 8389615707)) (node (node (lf 12013723795) (lf 756683908678221840) (lf 12013723795) (lf 12013723795)) (node (lf 9224227824150620029098) (lf 8043708263219759530048) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 942187) (lf 7969741114352389636108) (lf 942187) (lf 942187)) (lf 2105585)) (node (node (lf 8043618171440365453450) (lf 12885426200) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 56630687883271) (lf 972854491702034444) (lf 56630687883271) (lf 56630687883271)) (node (lf 15906726059) (lf 8707709970787567370278) (lf 15906726059) (lf 15906726059)) (lf 3277113))) (node (node (node (lf 13355835527) (lf 3457393) (lf 13355835527) (lf 13355835527)) (node (lf 127005875298439) (lf 105564391079976) (lf 127005875298439) (lf 127005875298439)) (node (lf 120410953392339) (lf 1004417078058942514) (lf 120410953392339) (lf 120410953392339)) (node (lf 9224480056519836713138) (lf 134156257230956) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 11611119757) (lf 981891933365026870) (lf 11611119757) (lf 11611119757)) (node (lf 11289920813158002606098) (lf 116559910174766) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 48934106603545) (lf 1099000919121363032) (lf 48934106603545) (lf 48934106603545)) (lf 14020102025499227619388)) (node (node (lf 14295408787) (lf 9298113855443775946768) (lf 14295408787) (lf 14295408787)) (node (lf 106115557187757) (lf 138552290541646) (lf 106115557187757) (lf 106115557187757)) (node (lf 7047258181) (lf 936825693676175372) (lf 7047258181) (lf 7047258181)) (lf 3326217)) (node (node (lf 10805813397) (lf 117654187327512) (lf 10805813397) (lf 10805813397)) (node (lf 14698537163) (lf 1004418175557320724) (lf 14698537163) (lf 14698537163)) (node (lf 132507057873069) (lf 7969885246033140170794) (lf 132507057873069) (lf 132507057873069)) (lf 3195205)))) (node (node (node (node (lf 90119) (lf 3244369) (lf 90119) (lf 90119)) (node (lf 1269903) (lf 837755299040804892) (lf 1269903) (lf 1269903)) (node (lf 1941713) (lf 945860936517435434) (lf 1941713) (lf 1941713)) (node (lf 7449960495) (lf 16375513144) (lf 7449960495) (lf 7449960495))) (node (node (lf 79174032212100) (lf 113262784528419) (lf 79174032212100) (lf 79174032212100)) (node (lf 90068884478223274941366282) (lf 8855419032465845207080) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 48933972254741) (lf 909834883244310596) (lf 48933972254741) (lf 48933972254741)) (node (lf 16980549861) (lf 7969885255928744820796) (lf 16980549861) (lf 16980549861))) (node (node (lf 10035172900632860393480) (lf 16107724912) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 31339772796967) (lf 9298113876334496874550) (lf 31339772796967) (lf 31339772796967)) (node (lf 1794261) (lf 107761266884616) (lf 1794261) (lf 1794261)) (lf 1007727)) (node (node (lf 48929945329673) (lf 819749693805658136) (lf 48929945329673) (lf 48929945329673)) (node (lf 1581121) (lf 963886874932985940) (lf 1581121) (lf 1581121)) (node (lf 15638257831) (lf 882786895388934164) (lf 15638257831) (lf 15638257831)) (lf 3359007))) (node (node (node (lf 872488965) (lf 3539291) (lf 872488965) (lf 872488965)) (node (lf 6509830161) (lf 8855392004271011168284) (lf 6509830161) (lf 6509830161)) (node (lf 114912858267791) (lf 14966898758) (lf 114912858267791) (lf 114912858267791)) (node (lf 70926084186193) (lf 129755526299716) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 13624254603) (lf 774711497837576227) (lf 13624254603) (lf 13624254603)) (node (lf 33538124898317) (lf 7822257251347178405932) (lf 33538124898317) (lf 33538124898317)) (node (lf 134704738771141) (lf 1004418178912763974) (lf 134704738771141) (lf 134704738771141)) (node (lf 16577798361) (lf 8707836095766389784658) (lf 16577798361) (lf 16577798361))) (node (node (lf 1204243) (lf 9663873040) (lf 1204243) (lf 1204243)) (node (lf 1531963) (lf 9298113878533520130106) (lf 1531963) (lf 1531963)) (node (lf 1827023) (lf 1062924286098341896) (lf 1827023) (lf 1827023)) (lf 1958079)) (node (node (lf 6107127827) (lf 12214255640) (lf 6107127827) (lf 6107127827)) (node (lf 1630403) (lf 1044940126038065160) (lf 1630403) (lf 1630403)) (node (lf 15638257833) (lf 107763280150566) (lf 15638257833) (lf 15638257833)) (lf 3408175))) (node (node (node (lf 1105927) (lf 3211625) (lf 1105927) (lf 1105927)) (node (lf 30239724216359) (lf 100066832859176) (lf 30239724216359) (lf 30239724216359)) (node (lf 1513271053890756624) (lf 15571083368) (lf 1513271053890756624) (lf 1513271053890756624)) (node (lf 7852679251) (lf 127557308317776) (lf 7852679251) (lf 7852679251))) (node (node (lf 9731940491) (lf 878304193596047406) (lf 9731940491) (lf 9731940491)) (node (lf 11142328850567594852366) (lf 7896161321232462676012) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 135804250415303) (lf 1004421478118785104) (lf 135804250415303) (lf 135804250415303)) (lf 16980599019)) (node (node (lf 14161436819) (lf 95667175669776) (lf 14161436819) (lf 14161436819)) (node (lf 1548349) (lf 8855392024062220468288) (lf 1548349) (lf 1548349)) (node (lf 1990885) (lf 97865930522636) (lf 1990885) (lf 1990885)) (lf 3187075)) (node (node (lf 33537051025421) (lf 1080969471201902616) (lf 33537051025421) (lf 33537051025421)) (node (lf 127008023109831) (lf 860280997248581652) (lf 127008023109831) (lf 127008023109831)) (node (lf 16846250155) (lf 103365502009386) (lf 16846250155) (lf 16846250155)) (lf 3473723))) (node (node (node (lf 7305658333200028598407) (lf 3178869) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1035927981128999046) (lf 8855301938875533361192) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 133605361377491) (lf 122608700391480) (lf 133605361377491) (lf 133605361377491)) (node (lf 1675407238955417700) (lf 972880879511109688) (lf 1675407238955417700) (lf 1675407238955417700))) (node (node (lf 3154255887) (lf 927848738104918074) (lf 3154255887) (lf 3154255887)) (node (lf 16308953267) (lf 102266795671606) (lf 16308953267) (lf 16308953267)) (node (lf 12691792317210438565912) (lf 5460866824533992112136) (lf 12691792317210438565912) (lf 12691792317210438565912)) (lf 139105067245805)) (node (node (lf 954848892909928580) (lf 837755296490422296) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 12953559213) (lf 131955623329876) (lf 12953559213) (lf 12953559213)) (node (lf 15906709733) (lf 9002956940865608237068) (lf 15906709733) (lf 15906709733)) (lf 3326221)) (node (node (lf 6936696433977169445004) (lf 131948912312344) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 14698504331) (lf 1062972117538930708) (lf 14698504331) (lf 14698504331)) (node (lf 139104396091621) (lf 111062620389426) (lf 139104396091621) (lf 139104396091621)) (lf 3342661)))) (node (node (node (node (lf 1106053) (lf 3227987) (lf 1106053) (lf 1106053)) (node (lf 1826967) (lf 7600923335263932383260) (lf 1826967) (lf 1826967)) (node (lf 1613965) (lf 1099000916034355242) (lf 1613965) (lf 1613965)) (node (lf 16175194343) (lf 114361826410556) (lf 16175194343) (lf 16175194343))) (node (node (lf 92368641532036) (lf 927848735286345744) (lf 92368641532036) (lf 92368641532036)) (node (lf 129204361732267) (lf 7084333445201925619756) (lf 129204361732267) (lf 129204361732267)) (node (lf 119311307530437) (lf 1004418178778546244) (lf 119311307530437) (lf 119311307530437)) (node (lf 7986667575) (lf 8707800059272789360708) (lf 7986667575) (lf 7986667575))) (node (node (lf 79724190736521) (lf 113262784675918) (lf 79724190736521) (lf 79724190736521)) (node (lf 100617327796375) (lf 1135007169977778230) (lf 100617327796375) (lf 100617327796375)) (node (lf 1794205) (lf 115457848393736) (lf 1794205) (lf 1794205)) (lf 2105595)) (node (node (lf 48932092846089) (lf 927836086473162776) (lf 48932092846089) (lf 48932092846089)) (node (lf 11806492703664705568800) (lf 981902372954128470) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 16577781927) (lf 7969840197942238478356) (lf 16577781927) (lf 16577781927)) (lf 3522847))) (node (node (node (lf 4630618117) (lf 3440993) (lf 4630618117) (lf 4630618117)) (node (lf 12953329809) (lf 1134992876326617116) (lf 12953329809) (lf 12953329809)) (node (lf 8781650092566125297862) (lf 13959299135) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 13577380161132323209296) (lf 115462009143366) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 7453250302387237781643) (lf 878304193193394216) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 11068532865973856059404) (lf 105564659515436) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 16443416725) (lf 1062972120894373958) (lf 16443416725) (lf 16443416725)) (lf 17248887001)) (node (node (lf 5570207763) (lf 6862891436130552741904) (lf 5570207763) (lf 5570207763)) (node (lf 94905178124557991190806554) (lf 113262583201856) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 12987084341976450596896) (lf 8560262102494514708488) (lf 12987084341976450596896) (lf 12987084341976450596896)) (lf 8658067553)) (node (node (lf 10537361547) (lf 100062001020952) (lf 10537361547) (lf 10537361547)) (node (lf 1459221260487139394) (lf 9396019212) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 1080992019110461608) (lf 118758396592166) (lf 1080992019110461608) (lf 1080992019110461608)) (lf 3162419))) (node (node (node (lf 4764803079) (lf 3342697) (lf 4764803079) (lf 4764803079)) (node (lf 88859811120682653817520134) (lf 8855256902879259574312) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 16174948497) (lf 15839518828) (lf 16174948497) (lf 16174948497)) (node (lf 16846332147) (lf 127557442535506) (lf 16846332147) (lf 16846332147))) (node (node (lf 86321394720901) (lf 963877534318641198) (lf 86321394720901) (lf 86321394720901)) (node (lf 131403384971407) (lf 1080958476085887020) (lf 131403384971407) (lf 131403384971407)) (node (lf 135804116066455) (lf 1099000918584492112) (lf 135804116066455) (lf 135804116066455)) (lf 16846315707)) (node (node (lf 15944596496389) (lf 864770299735310352) (lf 15944596496389) (lf 15944596496389)) (node (lf 33539064438813) (lf 1080969471202164800) (lf 33539064438813) (lf 33539064438813)) (node (lf 1892547) (lf 108861046964236) (lf 1892547) (lf 1892547)) (lf 3293443)) (node (node (lf 10477894764999764770828) (lf 14362001432) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 1035941177349128326) (lf 1004400583371014164) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 68727060930667) (lf 118758665027626) (lf 68727060930667) (lf 68727060930667)) (lf 3375425))) (node (node (node (lf 13745036271621) (lf 3342709) (lf 13745036271621) (lf 13745036271621)) (node (lf 57728185999399) (lf 117659019165736) (lf 57728185999399) (lf 57728185999399)) (node (lf 8043744303020015894674) (lf 122609640030264) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 1675407238955302996) (lf 1044942872669356088) (lf 1675407238955302996) (lf 1675407238955302996))) (node (node (lf 9731956871) (lf 12885426211) (lf 9731956871) (lf 9731956871)) (node (lf 1089973376620322962) (lf 7822284278442500816950) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 14564376788) (lf 7969624018563054534664) (lf 14564376788) (lf 14564376788)) (lf 141304224719085)) (node (node (lf 3691192343) (lf 1134992876326060056) (lf 3691192343) (lf 3691192343)) (node (lf 12684992669) (lf 131955757547606) (lf 12684992669) (lf 12684992669)) (node (lf 16443613413) (lf 765693304271880212) (lf 16443613413) (lf 16443613413)) (lf 3522833)) (node (node (lf 778273) (lf 7084306414808068325404) (lf 778273) (lf 778273)) (node (lf 1712331) (lf 14966636582) (lf 1712331) (lf 1712331)) (node (lf 139104396091565) (lf 127555295051826) (lf 139104396091565) (lf 139104396091565)) (lf 3293511)))) (node (node (node (node (lf 1138823) (lf 3490135) (lf 1138823) (lf 1138823)) (node (lf 2214830105) (lf 9298023790048298139676) (lf 2214830105) (lf 2214830105)) (node (lf 1695823) (lf 12616982588) (lf 1695823) (lf 1695823)) (node (lf 16040943791) (lf 129754989428796) (lf 16040943791) (lf 16040943791))) (node (node (lf 2885787659) (lf 1597464) (lf 2885787659) (lf 2885787659)) (node (lf 129205167055019) (lf 6863008545114027376684) (lf 129205167055019) (lf 129205167055019)) (node (lf 16443416787) (lf 1044942872669577284) (lf 16443416787) (lf 16443416787)) (node (lf 2023607) (lf 8707836088069808390212) (lf 2023607) (lf 2023607))) (node (node (lf 114908697043081) (lf 117660831187030) (lf 114908697043081) (lf 114908697043081)) (node (lf 1107989974220161174) (lf 864793389479493690) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 138553096568988) (lf 134149546344456) (lf 138553096568988) (lf 138553096568988)) (lf 2105535)) (node (node (lf 84628054252196339615170568) (lf 1080958476085461016) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 1153027620231151776) (lf 115461539487826) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 62129454227497) (lf 7969939277134040809492) (lf 62129454227497) (lf 62129454227497)) (lf 3260711))) (node (node (node (lf 1122437) (lf 3539297) (lf 1122437) (lf 1122437)) (node (lf 417827) (lf 7084324435803647606824) (lf 417827) (lf 417827)) (node (lf 8781650092016033906830) (lf 14094426194) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 141303419347177) (lf 114362765934666) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 24740957921293) (lf 927848736896958504) (lf 24740957921293) (lf 24740957921293)) (node (lf 130304812884139) (lf 8855301941074556616748) (lf 130304812884139) (lf 130304812884139)) (node (lf 48934106587207) (lf 1004418179181199434) (lf 48934106587207) (lf 48934106587207)) (lf 135256306680024)) (node (node (lf 10134659219) (lf 6715371526736136437776) (lf 10134659219) (lf 10134659219)) (node (lf 102816351084699) (lf 12885688384) (lf 102816351084699) (lf 102816351084699)) (node (lf 942181) (lf 81373255860236) (lf 942181) (lf 942181)) (lf 8657838145)) (node (node (lf 14698111123) (lf 12482723864) (lf 14698111123) (lf 14698111123)) (node (lf 11953940565910645915652) (lf 1004411577950584844) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 7181262891) (lf 882796790993584166) (lf 7181262891) (lf 7181262891)) (lf 3309875))) (node (node (node (lf 10134560903) (lf 3309933) (lf 10134560903) (lf 10134560903)) (node (lf 100616656707719) (lf 7822257249148155150376) (lf 100616656707719) (lf 100616656707719)) (node (lf 102158438020456222141603906) (lf 1004406082942500914) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16577880243) (lf 129756868477016) (lf 16577880243) (lf 16577880243))) (node (node (lf 10537279629) (lf 1135014320159031342) (lf 10537279629) (lf 10537279629)) (node (lf 1071961176664227982) (lf 7084387489496965791790) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 9076798002144061472918) (lf 1062964968028889170) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 9298289549712696230074)) (node (node (lf 10182981044251920580612) (lf 119856431841296) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 68723839311917) (lf 117661569302606) (lf 68723839311917) (lf 68723839311917)) (node (lf 1089999768121016514) (lf 127552744914956) (lf 1089999768121016514) (lf 1089999768121016514)) (lf 3178761)) (node (node (lf 10478020867438799912972) (lf 963886874261880856) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 12175328519692063694914) (lf 909808494965243924) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 13429734148749317144620) (lf 846770192461004842) (lf 13429734148749317144620) (lf 13429734148749317144620)) (lf 3506497))) (node (node (node (lf 9739988966106397196292) (lf 3219847) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 15637749927) (lf 138549740404776) (lf 15637749927) (lf 15637749927)) (node (lf 1744981) (lf 909830485197799484) (lf 1744981) (lf 1744981)) (node (lf 16980549875) (lf 936859778536783928) (lf 16980549875) (lf 16980549875))) (node (node (lf 13892706443) (lf 13825064995) (lf 13892706443) (lf 13892706443)) (node (lf 1466517) (lf 113261912113206) (lf 1466517) (lf 1466517)) (node (lf 12765696389844703002650) (lf 8707529810309797806088) (lf 12765696389844703002650) (lf 12765696389844703002650)) (lf 16980549869)) (node (node (lf 12282159251) (lf 864783491727163416) (lf 12282159251) (lf 12282159251)) (node (lf 532543) (lf 16107044960) (lf 532543) (lf 532543)) (node (lf 1876165) (lf 108861583835156) (lf 1876165) (lf 1876165)) (lf 3293461)) (node (node (lf 188431) (lf 7822194192156302082076) (lf 188431) (lf 188431)) (node (lf 15906463941) (lf 1004418176765280294) (lf 15906463941) (lf 15906463941)) (node (lf 15906676909) (lf 13153894456) (lf 15906676909) (lf 15906676909)) (lf 3244363))))) (node (node (node (node (node (lf 155653) (lf 3490127) (lf 155653) (lf 155653)) (node (lf 1564833) (lf 7084387479601361141788) (lf 1564833) (lf 1564833)) (node (lf 1712325) (lf 105014769418282) (lf 1712325) (lf 1712325)) (node (lf 7584211047) (lf 14496235576) (lf 7584211047) (lf 7584211047))) (node (node (lf 92918464454791) (lf 3383707) (lf 92918464454791) (lf 92918464454791)) (node (lf 32438747504683) (lf 9298113868637915480104) (lf 32438747504683) (lf 32438747504683)) (node (lf 46734814781461) (lf 891820491177246788) (lf 46734814781461) (lf 46734814781461)) (node (lf 16443547861) (lf 1098993765584617528) (lf 16443547861) (lf 16443547861))) (node (node (lf 9346855575561) (lf 1597536) (lf 9346855575561) (lf 9346855575561)) (node (lf 2007189) (lf 7896161326730020814902) (lf 2007189) (lf 2007189)) (node (lf 16846119115) (lf 97865662087176) (lf 16846119115) (lf 16846119115)) (lf 1056891)) (node (node (lf 48929945346069) (lf 92365419511832) (lf 48929945346069) (lf 48929945346069)) (node (lf 1564859) (lf 963883576398102606) (lf 1564859) (lf 1564859)) (node (lf 16040927463) (lf 129752305074196) (lf 16040927463) (lf 16040927463)) (lf 3473693))) (node (node (node (lf 1597587) (lf 3359067) (lf 1597587) (lf 1597587)) (node (lf 4362346521) (lf 131951865233436) (lf 4362346521) (lf 4362346521)) (node (lf 100949364644900102929465358) (lf 13154115652) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1974385) (lf 115461874925636) (lf 1974385) (lf 1974385))) (node (node (lf 9597722763) (lf 138551552344088) (lf 9597722763) (lf 9597722763)) (node (lf 1053944578930204810) (lf 819749696624312364) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 14564368581) (lf 1004413780866187334) (lf 14564368581) (lf 14564368581)) (node (lf 16577650871) (lf 8707836089169320017990) (lf 16577650871) (lf 16577650871))) (node (node (lf 936836693155233932) (lf 1135039060579942512) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 35737953443865) (lf 131953878499386) (lf 35737953443865) (lf 35737953443865)) (node (lf 778319) (lf 846751500763332616) (lf 778319) (lf 778319)) (lf 2023647)) (node (node (lf 3959660571) (lf 954858784151683096) (lf 3959660571) (lf 3959660571)) (node (lf 614467) (lf 12818907144) (lf 614467) (lf 614467)) (node (lf 1621357445551800360) (lf 97867675353126) (lf 1621357445551800360) (lf 1621357445551800360)) (lf 3309867))) (node (node (node (lf 1220741) (lf 3309923) (lf 1220741) (lf 1220741)) (node (lf 1876141) (lf 95668786282536) (lf 1876141) (lf 1876141)) (node (lf 62128917192721) (lf 14967046232) (lf 62128917192721) (lf 62128917192721)) (node (lf 1153054011731804368) (lf 134153975529546) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 9887652997286160605188) (lf 11543273516) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 1433647) (lf 11543511084) (lf 1433647) (lf 1433647)) (node (lf 119311441748167) (lf 945870277333106768) (lf 119311441748167) (lf 119311441748167)) (lf 8389615675)) (node (node (lf 14161207443) (lf 9297915697060171284496) (lf 14161207443) (lf 14161207443)) (node (lf 9224227824150620029082) (lf 9298086860234290741312) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 106994141370981130044981282) (lf 93467883945996) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 2105537)) (node (node (lf 1286173) (lf 927847081589604376) (lf 1286173) (lf 1286173)) (node (lf 12027736550504854511682) (lf 1004421473555382284) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 16040943819) (lf 8560262118987189125158) (lf 16040943819) (lf 16040943819)) (lf 3309881))) (node (node (node (lf 11208417415) (lf 3482023) (lf 11208417415) (lf 11208417415)) (node (lf 819750800968704134) (lf 7600923341861002149928) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 133605092925651) (lf 1044940128856637490) (lf 133605092925651) (lf 133605092925651)) (node (lf 2007157) (lf 7969840214434912895026) (lf 2007157) (lf 2007157))) (node (node (lf 6346382602072256233604) (lf 107214598307894) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 11289920815357025861650) (lf 11677728814) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 53332287348761) (lf 1062977068226936936) (lf 53332287348761) (lf 53332287348761)) (lf 14020102025499227553852)) (node (node (lf 10537312389) (lf 981863890047156240) (lf 10537312389) (lf 10537312389)) (node (lf 12685107373) (lf 117661971955796) (lf 12685107373) (lf 12685107373)) (node (lf 7852630117) (lf 972854491232010252) (lf 7852630117) (lf 7852630117)) (lf 3178765)) (node (node (lf 103914654638221) (lf 1080981565829988376) (lf 103914654638221) (lf 103914654638221)) (node (lf 15772278987) (lf 1044940126843371540) (lf 15772278987) (lf 15772278987)) (node (lf 16980484331) (lf 11945836594) (lf 16980484331) (lf 16980484331)) (lf 3227973)))) (node (node (node (node (lf 155655) (lf 3260753) (lf 155655) (lf 155655)) (node (lf 1564827) (lf 8855274910680699322396) (lf 1564827) (lf 1564827)) (node (lf 1712269) (lf 1004418177033715754) (lf 1712269) (lf 1712269)) (node (lf 7449927727) (lf 107764756545596) (lf 7449927727) (lf 7449927727))) (node (node (lf 756683911430455428) (lf 878297594512916496) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 90068884532266470469812234) (lf 1080956277062631464) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 64327403610133) (lf 936856481008582724) (lf 64327403610133) (lf 64327403610133)) (node (lf 2023543) (lf 7969939299124273365052) (lf 2023543) (lf 2023543))) (node (node (lf 10035389081661512728588) (lf 16913031292) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 65424767508519) (lf 963870382258569270) (lf 65424767508519) (lf 65424767508519)) (node (lf 16980336853) (lf 108860778528776) (lf 16980336853) (lf 16980336853)) (lf 1007711)) (node (node (lf 48932092846101) (lf 837764092583575576) (lf 48932092846101) (lf 48932092846101)) (node (lf 11806208975238779568160) (lf 8855401042256591503444) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 16040911047) (lf 945837291111645204) (lf 16040911047) (lf 16040911047)) (lf 3408159))) (node (node (node (lf 1409359877) (lf 3318163) (lf 1409359877) (lf 1409359877)) (node (lf 6510092321) (lf 9298113862040845713436) (lf 6510092321) (lf 6510092321)) (node (lf 131405532717255) (lf 13557555274) (lf 131405532717255) (lf 131405532717255)) (node (lf 13577380161132323242088) (lf 134153572876356) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 11476787339) (lf 774711499381112872) (lf 11476787339) (lf 11476787339)) (node (lf 59927477723179) (lf 837764095133827116) (lf 59927477723179) (lf 59927477723179)) (node (lf 119311307415701) (lf 1004421477447696454) (lf 119311307415701) (lf 119311307415701)) (node (lf 17248985321) (lf 9003056061838852423768) (lf 17248985321) (lf 17248985321))) (node (node (lf 1543675923) (lf 927820693310210064) (lf 1543675923) (lf 1543675923)) (node (lf 33539064487979) (lf 963872581281824826) (lf 33539064487979) (lf 33539064487979)) (node (lf 12987084341976450662480) (lf 8707709954294892953608) (lf 12987084341976450662480) (lf 12987084341976450662480)) (lf 9445859000902036996286)) (node (node (lf 6107127819) (lf 927841584031383576) (lf 6107127819) (lf 6107127819)) (node (lf 1663171) (lf 666609717040283660) (lf 1663171) (lf 1663171)) (node (lf 16175145189) (lf 108862791794726) (lf 16175145189) (lf 16175145189)) (lf 3457327))) (node (node (node (lf 1006706695) (lf 3228009) (lf 1006706695) (lf 1006706695)) (node (lf 30239321546759) (lf 7600878305864728363048) (lf 30239321546759) (lf 30239321546759)) (node (lf 16174948559) (lf 15838576703) (lf 16174948559) (lf 16174948559)) (node (lf 7852679219) (lf 129756331606096) (lf 7852679219) (lf 7852679219))) (node (node (lf 95118293049483) (lf 13087653934) (lf 95118293049483) (lf 95118293049483)) (node (lf 11142328850567594819598) (lf 954857685445673004) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 119311441649815) (lf 1044949469739343952) (lf 119311441649815) (lf 119311441649815)) (lf 16980599003)) (node (node (lf 7748434236364146507923) (lf 100065222246416) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 35738222026797) (lf 9298113881832055013440) (lf 35738222026797) (lf 35738222026797)) (node (lf 1876163) (lf 9395699724) (lf 1876163) (lf 1876163)) (lf 3219847)) (node (node (lf 33537319477269) (lf 1135012667535654936) (lf 33537319477269) (lf 33537319477269)) (node (lf 118211393151111) (lf 12819005460) (lf 118211393151111) (lf 118211393151111)) (node (lf 15772246187) (lf 107763548586026) (lf 15772246187) (lf 15772246187)) (lf 3506491))) (node (node (node (lf 1122313) (lf 3228021) (lf 1122313) (lf 1122313)) (node (lf 1035927981531652230) (lf 9298023796645367906344) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 120410953375891) (lf 122608834625592) (lf 120410953375891) (lf 120410953375891)) (node (lf 1675407238955417684) (lf 1044938474622779448) (lf 1675407238955417684) (lf 1675407238955417684))) (node (node (lf 5301739535) (lf 981891933633462330) (lf 5301739535) (lf 5301739535)) (node (lf 12550824083) (lf 9297996782744185028662) (lf 12550824083) (lf 12550824083)) (node (lf 1549287205854937112) (lf 76974940848136) (lf 1549287205854937112) (lf 1549287205854937112)) (lf 16980599029)) (node (node (lf 1237015) (lf 864776894657298456) (lf 1237015) (lf 1237015)) (node (lf 12953559197) (lf 138552693194836) (lf 12953559197) (lf 12953559197)) (node (lf 16443580645) (lf 91269397528596) (lf 16443580645) (lf 16443580645)) (lf 3375377)) (node (node (lf 270363) (lf 6346436651858344083484) (lf 270363) (lf 270363)) (node (lf 129207314800843) (lf 1099000914557960212) (lf 129207314800843) (lf 129207314800843)) (node (lf 16175177957) (lf 114361155321906) (lf 16175177957) (lf 16175177957)) (lf 3162439)))) (node (node (node (node (lf 1138821) (lf 3277139) (lf 1138821) (lf 1138821)) (node (lf 1564815) (lf 7822284264148849655836) (lf 1564815) (lf 1564815)) (node (lf 15906414733) (lf 12819251250) (lf 15906414733) (lf 15906414733)) (node (lf 16175194319) (lf 115461338054716) (lf 16175194319) (lf 16175194319))) (node (node (lf 1138699) (lf 1135014318145765392) (lf 1138699) (lf 1138699)) (node (lf 102815948431499) (lf 95669054717996) (lf 102815948431499) (lf 102815948431499)) (node (lf 134704738771155) (lf 972885278027612228) (lf 134704738771155) (lf 134704738771155)) (node (lf 2023667) (lf 9002947964452679057476) (lf 2023667) (lf 2023667))) (node (node (lf 114908697059469) (lf 1080977173353726030) (lf 114908697059469) (lf 114908697059469)) (node (lf 135801968418983) (lf 105565599039546) (lf 135801968418983) (lf 135801968418983)) (node (lf 2072789) (lf 118756383326216) (lf 2072789) (lf 2072789)) (lf 2105591)) (node (node (lf 84626873552489231146975240) (lf 954857684640038936) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 141300197728417) (lf 1080981565830070358) (lf 141300197728417) (lf 141300197728417)) (node (lf 15503777959) (lf 7748515297854340235284) (lf 15503777959) (lf 15503777959)) (lf 3162407))) (node (node (node (lf 4630683653) (lf 3473761) (lf 4630683653) (lf 4630683653)) (node (lf 105563922071696) (lf 9298239962830412316700) (lf 105563922071696) (lf 105563922071696)) (node (lf 8191291231262545068174) (lf 13960208464) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 13577380161132188991568) (lf 118760544075846) (lf 13577380161132188991568) (lf 13577380161132188991568))) (node (node (lf 1155085) (lf 11274616867) (lf 1155085) (lf 1155085)) (node (lf 12684992683) (lf 7600923344060025405484) (lf 12684992683) (lf 12684992683)) (node (lf 134704470204565) (lf 1099000917913403462) (lf 134704470204565) (lf 134704470204565)) (lf 1153056760913527000)) (node (node (lf 5570224147) (lf 85771570872336) (lf 5570224147) (lf 5570224147)) (node (lf 103916399648939) (lf 116561118134336) (lf 103916399648939) (lf 103916399648939)) (node (lf 106390194929471083827036192) (lf 8707836055084459556872) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (lf 8658067521)) (node (node (lf 12550643867) (lf 1080963973643681816) (lf 12550643867) (lf 12550643867)) (node (lf 1459212463387459588) (lf 1004400582834143244) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 1925227) (lf 127554489745446) (lf 1925227) (lf 1925227)) (lf 3195187))) (node (node (node (lf 4764852231) (lf 3178861) (lf 4764852231) (lf 4764852231)) (node (lf 100617059377319) (lf 9297978760649094119464) (lf 100617059377319) (lf 100617059377319)) (node (lf 131955422773392) (lf 16376127604) (lf 131955422773392) (lf 131955422773392)) (node (lf 16443662547) (lf 129756465823826) (lf 16443662547) (lf 16443662547))) (node (node (lf 95117487743109) (lf 981891932828155950) (lf 95117487743109) (lf 95117487743109)) (node (lf 855780147877691534) (lf 1135001672419639340) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 9076798002144061571270) (lf 972892974609006674) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 16846250203)) (node (node (lf 46731190542357) (lf 113259361976336) (lf 46731190542357) (lf 46731190542357)) (node (lf 68723570860077) (lf 1135012667535917120) (lf 68723570860077) (lf 68723570860077)) (node (lf 1990891) (lf 114358605185036) (lf 1990891) (lf 1990891)) (lf 3318163)) (node (node (lf 10478020867438799962132) (lf 786456) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 1035945575395639430) (lf 122605479067668) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 68727060930661) (lf 127554758180906) (lf 68727060930661) (lf 68727060930661)) (lf 3408193))) (node (node (node (lf 22541129293829) (lf 3252619) (lf 22541129293829) (lf 22541129293829)) (node (lf 57727112241161) (lf 119858042454056) (lf 57727112241161) (lf 57727112241161)) (node (lf 8929188018558074372242) (lf 127556167467064) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16980549875) (lf 1098986069003108408) (lf 16980549875) (lf 16980549875))) (node (node (lf 11745239183) (lf 12885450816) (lf 11745239183) (lf 11745239183)) (node (lf 1548467) (lf 864791190456238134) (lf 1548467) (lf 1548467)) (node (lf 1794139) (lf 6272559592575707807752) (lf 1794139) (lf 1794139)) (lf 17249050869)) (node (node (lf 5838675991) (lf 774711497837576216) (lf 5838675991) (lf 5838675991)) (node (lf 16980091053) (lf 14630518874) (lf 16980091053) (lf 16980091053)) (node (lf 1941733) (lf 9932570644) (lf 1941733) (lf 1941733)) (lf 3178773)) (node (node (lf 221207) (lf 92369446043676) (lf 221207) (lf 221207)) (node (lf 15906513099) (lf 882796792805621798) (lf 15906513099) (lf 15906513099)) (node (lf 16175177901) (lf 129754318340146) (lf 16175177901) (lf 16175177901)) (lf 3342663)))) (node (node (node (node (lf 1204359) (lf 3178841) (lf 1204359) (lf 1204359)) (node (lf 2214830097) (lf 113260167282716) (lf 2214830097) (lf 2214830097)) (node (lf 44535523139655) (lf 12819333180) (lf 44535523139655) (lf 44535523139655)) (node (lf 16040911055) (lf 134153036005436) (lf 16040911055) (lf 16040911055))) (node (node (lf 5033271307) (lf 113262784528408) (lf 5033271307) (lf 5033271307)) (node (lf 129204361715851) (lf 7084369473998944649260) (lf 129204361715851) (lf 129204361715851)) (node (lf 14295916693) (lf 1062957271447494724) (lf 14295916693) (lf 14295916693)) (node (lf 16577880279) (lf 8707908145663846449220) (lf 16577880279) (lf 16577880279))) (node (node (lf 114909770817673) (lf 1135024766928781398) (lf 114909770817673) (lf 114909770817673)) (node (lf 1107989974220062870) (lf 8855301948771138011194) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 1826911) (lf 7305712368694143107080) (lf 1826911) (lf 1826911)) (lf 2056439)) (node (node (lf 84628054252200188107210760) (lf 1135001672419213336) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 140750441922720) (lf 134155384815679) (lf 140750441922720) (lf 140750441922720)) (node (lf 1621357445551800420) (lf 8707809040083765051412) (lf 1621357445551800420) (lf 1621357445551800420)) (lf 3309863))) (node (node (node (lf 13221568645) (lf 3162467) (lf 13221568645) (lf 13221568645)) (node (lf 1417385) (lf 94569274638376) (lf 1417385) (lf 1417385)) (node (lf 1712209) (lf 14966997074) (lf 1712209) (lf 1712209)) (node (lf 132507057856721) (lf 115462277578826) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 9887580933094851559428) (lf 107213658783784) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 12684992653) (lf 9298023798844391161900) (lf 12684992653) (lf 12684992653)) (node (lf 48934106587159) (lf 972888576562495562) (lf 48934106587159) (lf 48934106587159)) (lf 140753999036632)) (node (node (lf 10403094675) (lf 6862945479326081286160) (lf 10403094675) (lf 10403094675)) (node (lf 138001260109995) (lf 131954281152576) (lf 138001260109995) (lf 138001260109995)) (node (lf 827427) (lf 666609714423037964) (lf 827427) (lf 827427)) (lf 2105597)) (node (node (lf 12550627467) (lf 954865381221548056) (lf 12550627467) (lf 12550627467)) (node (lf 1026937276495052932) (lf 909804096918732812) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16040960235) (lf 936839987327336486) (lf 16040960235) (lf 16040960235)) (lf 3326259))) (node (node (node (lf 11208302727) (lf 3342701) (lf 11208302727) (lf 11208302727)) (node (lf 127005875314855) (lf 837761896110571560) (lf 127005875314855) (lf 127005875314855)) (node (lf 102157552558725185994768402) (lf 1004410480989077554) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16846315731) (lf 134154915053656) (lf 16846315731) (lf 16846315731))) (node (node (lf 11611021453) (lf 878304194132918326) (lf 11611021453) (lf 11611021453)) (node (lf 8781505959233624260750) (lf 105564793733166) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 9076798001593970114710) (lf 1062972121699680338) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 2072701)) (node (node (lf 10182981046450943836164) (lf 9664462864) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 68723839311901) (lf 119860592590926) (lf 68723839311901) (lf 68723839311901)) (node (lf 1876069) (lf 129751768203276) (lf 1876069) (lf 1876069)) (lf 3211529)) (node (node (lf 86322065875085) (lf 116554675683352) (lf 86322065875085) (lf 86322065875085)) (node (lf 12175256455500754599946) (lf 936830092729516052) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 13429788191944845590572) (lf 972870983906426922) (lf 13429788191944845590572) (lf 13429788191944845590572)) (lf 3522881))) (node (node (node (lf 9740061023700435124228) (lf 3391869) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 128104447402121) (lf 927833888658145320) (lf 128104447402121) (lf 128104447402121)) (node (lf 48933972369477) (lf 945859282216828988) (lf 48933972369477) (lf 48933972369477)) (node (lf 16443662549) (lf 1098989367538040888) (lf 16443662549) (lf 16443662549))) (node (node (lf 11745222791) (lf 13826023502) (lf 11745222791) (lf 11745222791)) (node (lf 2007219) (lf 116560447045686) (lf 2007219) (lf 2007219)) (node (lf 12765696389844702937114) (lf 91268592222216) (lf 12765696389844702937114) (lf 12765696389844702937114)) (lf 139104664527037)) (node (node (lf 14429642899) (lf 11274616856) (lf 14429642899) (lf 14429642899)) (node (lf 516155) (lf 16912449632) (lf 516155) (lf 516155)) (node (lf 1892455) (lf 114359142055956) (lf 1892455) (lf 1892455)) (lf 3326229)) (node (node (lf 86441664369572614215221262) (lf 774704904257503260) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 13624713357) (lf 1004421475300212774) (lf 13624713357) (lf 13624713357)) (node (lf 16980484269) (lf 13288128568) (lf 16980484269) (lf 16980484269)) (lf 3260747))))) (node (node (node (node (node (lf 286725) (lf 3178833) (lf 286725) (lf 286725)) (node (lf 1826977) (lf 102265050841116) (lf 1826977) (lf 1826977)) (node (lf 15906513093) (lf 1004406082405629994) (lf 15906513093) (lf 15906513093)) (node (lf 7584211023) (lf 15570108472) (lf 7584211023) (lf 7584211023))) (node (node (lf 92918464454789) (lf 3506559) (lf 92918464454789) (lf 92918464454789)) (node (lf 25841543503883) (lf 963862685677174824) (lf 25841543503883) (lf 25841543503883)) (node (lf 64327135158293) (lf 891820484734795844) (lf 64327135158293) (lf 64327135158293)) (node (lf 2007269) (lf 1044953867785797688) (lf 2007269) (lf 2007269))) (node (node (lf 44531361898509) (lf 16107044899) (lf 44531361898509) (lf 44531361898509)) (node (lf 134153036513428) (lf 954863183003811894) (lf 134153036513428) (lf 134153036513428)) (node (lf 138003407790235) (lf 9127264264) (lf 138003407790235) (lf 138003407790235)) (lf 1056879)) (node (node (lf 31337759301641) (lf 1080956277062172696) (lf 31337759301641) (lf 31337759301641)) (node (lf 1564855) (lf 981897974907617358) (lf 1564855) (lf 1564855)) (node (lf 16577798375) (lf 134150351650836) (lf 16577798375) (lf 16577798375)) (lf 3490077))) (node (node (node (lf 873778601320824964) (lf 3391835) (lf 873778601320824964) (lf 873778601320824964)) (node (lf 6509830169) (lf 138548935098396) (lf 6509830169) (lf 6509830169)) (node (lf 100949364644900102929432590) (lf 14966882372) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 70926084186217) (lf 118760409858116) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 10403029131) (lf 13087506460) (lf 10403029131) (lf 10403029131)) (node (lf 1053944579064422538) (lf 7084387488397454164012) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 16443449557) (lf 936857580520210502) (lf 16443449557) (lf 16443449557)) (node (lf 16577896681) (lf 9003074071839315427408) (lf 16577896681) (lf 16577896681))) (node (node (lf 936836693155233928) (lf 756683904919994384) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 1405154423445192728) (lf 138550948364346) (lf 1405154423445192728) (lf 1405154423445192728)) (node (lf 1827035) (lf 882780298319167496) (lf 1827035) (lf 1827035)) (lf 2023615)) (node (node (lf 6107144219) (lf 95663954444312) (lf 6107144219) (lf 6107144219)) (node (lf 680003) (lf 14966390792) (lf 680003) (lf 680003)) (node (lf 1621357445551783976) (lf 11140530214) (lf 1621357445551783976) (lf 1621357445551783976)) (lf 3391789))) (node (node (node (lf 13221666949) (lf 3342691) (lf 13221666949) (lf 13221666949)) (node (lf 125355869667460) (lf 6863008542915004121128) (lf 125355869667460) (lf 125355869667460)) (node (lf 1513271053890756686) (lf 15570821224) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 1153054011597586640) (lf 115462680232016) (lf 1153054011597586640) (lf 1153054011597586640))) (node (node (lf 86321394720907) (lf 13087637548) (lf 86321394720907) (lf 86321394720907)) (node (lf 11142112669538808283150) (lf 131952938975276) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 135804250415315) (lf 1004418179583852624) (lf 135804250415315) (lf 135804250415315)) (lf 8255135803)) (node (node (lf 12013756563) (lf 94567664025616) (lf 12013756563) (lf 12013756563)) (node (lf 9224227824150619963546) (lf 7896161332227578953792) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1892581) (lf 6567806579146423091212) (lf 1892581) (lf 1892581)) (lf 17248952513)) (node (node (lf 15944730714125) (lf 963875879145439256) (lf 15944730714125) (lf 15944730714125)) (node (lf 12027736546106338197510) (lf 1062926485121916940) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16040943787) (lf 97867943788586) (lf 16040943787) (lf 16040943787)) (lf 3359035))) (node (node (node (lf 13355901063) (lf 3506545) (lf 13355901063) (lf 13355901063)) (node (lf 1035927981531660455) (lf 7822284270745919422504) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 118211795902611) (lf 1062972119552196658) (lf 118211795902611) (lf 118211795902611)) (node (lf 68727329415253) (lf 8560262125584258891826) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 1171471) (lf 1135014320695902262) (lf 1171471) (lf 1171471)) (node (lf 12550856883) (lf 131953073193006) (lf 12550856883) (lf 12550856883)) (node (lf 53332287332377) (lf 1099005865245966440) (lf 53332287332377) (lf 53332287332377)) (lf 14020088513050675347516)) (node (node (lf 14295474325) (lf 1080943082923098128) (lf 14295474325) (lf 14295474325)) (node (lf 12685107357) (lf 119860995244116) (lf 12685107357) (lf 12685107357)) (node (lf 7315693637) (lf 1062926485121597452) (lf 7315693637) (lf 7315693637)) (lf 3244301)) (node (node (lf 10537312397) (lf 1135024762163740696) (lf 10537312397) (lf 10537312397)) (node (lf 13893197963) (lf 1044916484390510612) (lf 13893197963) (lf 13893197963)) (node (lf 139104127639725) (lf 103366038880306) (lf 139104127639725) (lf 139104127639725)) (lf 3260741)))) (node (node (node (node (lf 155659) (lf 3293521) (lf 155659) (lf 155659)) (node (lf 1826971) (lf 9297996768450533867548) (lf 1826971) (lf 1826971)) (node (lf 15906513037) (lf 1004421475568648234) (lf 15906513037) (lf 15906513037)) (node (lf 7449731119) (lf 108864268189756) (lf 7449731119) (lf 7449731119))) (node (node (lf 92368171745412) (lf 878301992559493136) (lf 92368171745412) (lf 92368171745412)) (node (lf 102816082665643) (lf 1134999473396383784) (lf 102816082665643) (lf 102816082665643)) (node (lf 64327135043605) (lf 1004417079266902084) (lf 64327135043605) (lf 64327135043605)) (node (lf 7986896951) (lf 9002983988851651575868) (lf 7986896951) (lf 7986896951))) (node (node (lf 10035389081661512728584) (lf 954876383787122766) (lf 10035389081661512728584) (lf 10035389081661512728584)) (node (lf 30239992635415) (lf 981884780768084022) (lf 30239992635415) (lf 30239992635415)) (node (lf 14698586269) (lf 111059801817096) (lf 14698586269) (lf 14698586269)) (lf 909407)) (node (node (lf 31338296188937) (lf 864785690750451736) (lf 31338296188937) (lf 31338296188937)) (node (lf 96718788228421268288241696) (lf 1080980466318442580) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 16040911015) (lf 1062930883168108564) (lf 16040911015) (lf 16040911015)) (lf 3473695))) (node (node (node (lf 4630585349) (lf 3375457) (lf 4630585349) (lf 4630585349)) (node (lf 10805813393) (lf 963856088607408156) (lf 10805813393) (lf 10805813393)) (node (lf 113813078204559) (lf 13556768842) (lf 113813078204559) (lf 113813078204559)) (node (lf 13577312605488510992464) (lf 111063962566726) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 11476885643) (lf 878297596123529256) (lf 11476885643) (lf 11476885643)) (node (lf 59926403964941) (lf 8855274919476792344620) (lf 59926403964941) (lf 59926403964941)) (node (lf 16443416773) (lf 1044943978019749958) (lf 16443416773) (lf 16443416773)) (node (lf 17248985305) (lf 9003074076237361938520) (lf 17248985305) (lf 17248985305))) (node (node (lf 1812111379) (lf 954842291477086224) (lf 1812111379) (lf 1812111379)) (node (lf 94905178124558541550665754) (lf 8855419042361449857082) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 12986944728738332016672) (lf 9002902895471056437256) (lf 12986944728738332016672) (lf 12986944728738332016672)) (lf 2105473)) (node (node (lf 6107389979) (lf 954863182198259736) (lf 6107389979) (lf 6107389979)) (node (lf 1728707) (lf 1004384090159480844) (lf 1728707) (lf 1728707)) (node (lf 15638241449) (lf 111061815083046) (lf 15638241449) (lf 15638241449)) (lf 3506479))) (node (node (node (lf 1543577607) (lf 3260777) (lf 1543577607) (lf 1543577607)) (node (lf 88859811120685952419553314) (lf 7822239234749645635624) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 14027448465) (lf 15839256684) (lf 14027448465) (lf 14027448465)) (node (lf 7718199347) (lf 134154378182736) (lf 7718199347) (lf 7718199347))) (node (node (lf 10537246859) (lf 927848737299611694) (lf 10537246859) (lf 10537246859)) (node (lf 96218744414351) (lf 9298113870836938735660) (lf 96218744414351) (lf 96218744414351)) (node (lf 135804116164807) (lf 1062963868517261392) (lf 135804116164807) (lf 135804116164807)) (lf 16980598971)) (node (node (lf 1220629) (lf 105562780467216) (lf 1220629) (lf 1220629)) (node (lf 35738222026781) (lf 963875879816708160) (lf 35738222026781) (lf 35738222026781)) (node (lf 1925351) (lf 103363488743436) (lf 1925351) (lf 1925351)) (lf 3227907)) (node (node (lf 33537050976269) (lf 13825064984) (lf 33537050976269) (lf 33537050976269)) (node (lf 1035945575865442498) (lf 9932890132) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 9224444023324234301610) (lf 111062083518506) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3522875))) (node (node (node (lf 13745036271623) (lf 3277173) (lf 13745036271623) (lf 13745036271623)) (node (lf 1384489) (lf 113260972589096) (lf 1384489) (lf 1384489)) (node (lf 133605092909203) (lf 122609103093816) (lf 133605092909203) (lf 133605092909203)) (node (lf 1675403390463279188) (lf 1062952873400696888) (lf 1675403390463279188) (lf 1675403390463279188))) (node (node (lf 5301985295) (lf 107214866743354) (lf 5301985295) (lf 5301985295)) (node (lf 16308986035) (lf 105565330604086) (lf 16308986035) (lf 16308986035)) (node (lf 1549291054346960920) (lf 630578718380752904) (lf 1549291054346960920) (lf 1549291054346960920)) (lf 16980599021)) (node (node (lf 1677910035) (lf 10469212184) (lf 1677910035) (lf 1677910035)) (node (lf 16980123837) (lf 119861129461846) (lf 16980123837) (lf 16980123837)) (node (lf 15638241477) (lf 7969741118750436147220) (lf 15638241477) (lf 15638241477)) (lf 3457297)) (node (node (lf 270359) (lf 6715371533333206204444) (lf 270359) (lf 270359)) (node (lf 8634058124478159274122) (lf 1004396186532397094) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 132507057823917) (lf 115460666966066) (lf 132507057823917) (lf 132507057823917)) (lf 3211591)))) (node (node (node (node (lf 1204357) (lf 3293523) (lf 1204357) (lf 1204357)) (node (lf 1826959) (lf 864776896805077020) (lf 1826959) (lf 1826959)) (node (lf 1941645) (lf 14966734898) (lf 1941645) (lf 1941645)) (node (lf 16175194287) (lf 118759872987196) (lf 16175194287) (lf 16175194287))) (node (node (lf 1006739467) (lf 107214597963800) (lf 1006739467) (lf 1006739467)) (node (lf 129205167038635) (lf 7822203208151649861676) (lf 129205167038635) (lf 129205167038635)) (node (lf 119311307530389) (lf 1004421477313478724) (lf 119311307530389) (lf 119311307530389)) (node (lf 2023655) (lf 7969939303522319876164) (lf 2023655) (lf 2023655))) (node (node (lf 114908697059465) (lf 1135020368882270286) (lf 114908697059465) (lf 114908697059465)) (node (lf 855784546461073558) (lf 7600923351756606799930) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 1745053) (lf 127552476479496) (lf 1745053) (lf 1745053)) (lf 2105583)) (node (node (lf 84628054144109948558278664) (lf 963864884028997656) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 106115624304800) (lf 1135024762163822678) (lf 106115624304800) (lf 106115624304800)) (node (lf 9076870068535266164902) (lf 7969876226739257507860) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3211559))) (node (node (node (lf 9463472261) (lf 3490145) (lf 9463472261) (lf 9463472261)) (node (lf 319523) (lf 6715389554328785485864) (lf 319523) (lf 319523)) (node (lf 8781650092566125297806) (lf 13959422032) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 132507192107241) (lf 129755660517446) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 15944059559947) (lf 11274838056) (lf 15944059559947) (lf 15944059559947)) (node (lf 11611234445) (lf 7822284272944942678060) (lf 11611234445) (lf 11611234445)) (node (lf 9002984002601856041108) (lf 936859779543466058) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 140753999134952)) (node (node (lf 5570256915) (lf 7822122127965194256400) (lf 5570256915) (lf 5570256915)) (node (lf 103916399583387) (lf 117660629778496) (lf 103916399583387) (lf 103916399583387)) (node (lf 843877) (lf 9002983960264349253640) (lf 843877) (lf 843877)) (lf 8657969249)) (node (node (lf 14698127515) (lf 1135007169977434136) (lf 14698127515) (lf 14698127515)) (node (lf 1459221259480481796) (lf 1004410478438940684) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 7315742795) (lf 129753513033766) (lf 7315742795) (lf 7315742795)) (lf 3227955))) (node (node (node (lf 4765048839) (lf 3195245) (lf 4765048839) (lf 4765048839)) (node (lf 96218610196615) (lf 7084387486198430908456) (lf 96218610196615) (lf 96218610196615)) (node (lf 1728595) (lf 16375513183) (lf 1728595) (lf 1728595)) (node (lf 16443662515) (lf 134154512400466) (lf 16443662515) (lf 16443662515))) (node (node (lf 9731940485) (lf 107214061436974) (lf 9731940485) (lf 9731940485)) (node (lf 1071961176664260774) (lf 7084369475098456277038) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 8191327264458147414166) (lf 1004421478253002834) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 16846250171)) (node (node (lf 10182728842672787832836) (lf 116557896908816) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 68723570860061) (lf 9298239982621621616704) (lf 68723570860061) (lf 68723570860061)) (node (lf 1925315) (lf 115458116829196) (lf 1925315) (lf 1925315)) (lf 3326211)) (node (node (lf 10478020867438799962124) (lf 16107044888) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 8486466157489704943750) (lf 882786897200971796) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 68727060930605) (lf 129753781469226) (lf 68727060930605) (lf 68727060930605)) (lf 3440961))) (node (node (node (lf 22541666230281) (lf 3449251) (lf 22541666230281) (lf 22541666230281)) (node (lf 57728185999369) (lf 11275075624) (lf 57728185999369) (lf 57728185999369)) (node (lf 8929206032956583854226) (lf 134155384815672) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 16443662549) (lf 936857579513495608) (lf 16443662549) (lf 16443662549))) (node (node (lf 13892722831) (lf 13087801408) (lf 13892722831) (lf 13892722831)) (node (lf 12685041813) (lf 8855301946572114755638) (lf 12685041813) (lf 12685041813)) (node (lf 67626072694859) (lf 81372987424776) (lf 67626072694859) (lf 67626072694859)) (lf 17249050861)) (node (node (lf 3691175955) (lf 819747494782369816) (lf 3691175955) (lf 3691175955)) (node (lf 16980091037) (lf 131956025983066) (lf 16980091037) (lf 16980091037)) (node (lf 16443547845) (lf 103364025614356) (lf 16443547845) (lf 16443547845)) (lf 3195157)) (node (node (lf 221199) (lf 9297915703657241051164) (lf 221199) (lf 221199)) (node (lf 14027415693) (lf 1004410480183771174) (lf 14027415693) (lf 14027415693)) (node (lf 16980484325) (lf 134152364916786) (lf 16980484325) (lf 16980484325)) (lf 3162443)))) (node (node (node (node (lf 1597575) (lf 3211609) (lf 1597575) (lf 1597575)) (node (lf 4362346525) (lf 116558702215196) (lf 4362346525) (lf 4362346525)) (node (lf 44535523139599) (lf 14966816828) (lf 44535523139599) (lf 44535523139599)) (node (lf 16040911023) (lf 108864805060676) (lf 16040911023) (lf 16040911023))) (node (node (lf 5033287691) (lf 117660831105048) (lf 5033287691) (lf 5033287691)) (node (lf 837765199746654346) (lf 100067101294636) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 134704470319301) (lf 1062972120760156228) (lf 134704470319301) (lf 134704470319301)) (node (lf 16577880247) (lf 9003056050843736145988) (lf 16577880247) (lf 16577880247))) (node (node (lf 720655664502898824) (lf 119859854442586) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 35737953558569) (lf 9298023806540972556346) (lf 35737953558569) (lf 35737953558569)) (node (lf 794719) (lf 7748434226463977652232) (lf 794719) (lf 794719)) (lf 2056431)) (node (node (lf 84628054252200188107194376) (lf 819750793317302296) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 1597507) (lf 630578720997998600) (lf 1597507) (lf 1597507)) (node (lf 13282160193960349040680) (lf 8560262109091584475156) (lf 13282160193960349040680) (lf 13282160193960349040680)) (lf 3326247))) (node (node (node (lf 10000375941) (lf 3195235) (lf 10000375941) (lf 10000375941)) (node (lf 1384581) (lf 7822194198753371848744) (lf 1384581) (lf 1384581)) (node (lf 62128917192783) (lf 14496235583) (lf 62128917192783) (lf 62128917192783)) (node (lf 1153054011731837160) (lf 118760812511306) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 9887652990688889487364) (lf 878297596391964716) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 15906349229) (lf 113261241024556) (lf 15906349229) (lf 15906349229)) (node (lf 65426781003847) (lf 1004421477716131914) (lf 65426781003847) (lf 65426781003847)) (lf 140753864818904)) (node (node (lf 12013707411) (lf 7084306408210998558736) (lf 12013707411) (lf 12013707411)) (node (lf 138001260109979) (lf 138551351017536) (lf 138001260109979) (lf 138001260109979)) (node (lf 876647) (lf 7969660049559096819724) (lf 876647) (lf 876647)) (lf 17249050865)) (node (node (lf 14698111115) (lf 963872580610506776) (lf 14698111115) (lf 14698111115)) (node (lf 1630279) (lf 945832893937762316) (lf 1630279) (lf 1630279)) (node (lf 16846266603) (lf 972868784883171366) (lf 16846266603) (lf 16846266603)) (lf 3424567))) (node (node (node (lf 13355786375) (lf 3285391) (lf 13355786375) (lf 13355786375)) (node (lf 100617059360903) (lf 8855274917277769089064) (lf 100617059360903) (lf 100617059360903)) (node (lf 102158438002440724053245970) (lf 1004411580500721714) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16846315699) (lf 129757942218856) (lf 16846315699) (lf 16846315699))) (node (node (lf 95118293049477) (lf 13087719478) (lf 95118293049477) (lf 95118293049477)) (node (lf 1466419) (lf 9298023799943902789678) (lf 1466419) (lf 1466419)) (node (lf 1777753) (lf 1099000918718709842) (lf 1777753) (lf 1777753)) (lf 68727329366077)) (node (node (lf 10182981046451145187332) (lf 131951059927056) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 68723570745373) (lf 13825212494) (lf 68723570745373) (lf 68723570745373)) (node (lf 7315726437) (lf 134149814779916) (lf 7315726437) (lf 7315726437)) (lf 3260681)) (node (node (lf 10537361557) (lf 1080980466318344216) (lf 10537361557) (lf 10537361557)) (node (lf 12175328513094792527882) (lf 1004417076045676564) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 139104396091627) (lf 1062942977796014122) (lf 139104396091627) (lf 139104396091627)) (lf 3547567))) (node (node (node (lf 9740061028098481635332) (lf 3416479) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 15637749897) (lf 7896161319033439420456) (lf 15637749897) (lf 15637749897)) (node (lf 64327403610195) (lf 1004418178241675324) (lf 64327403610195) (lf 64327403610195)) (node (lf 16980549861) (lf 945870276460675128) (lf 16980549861) (lf 16980549861))) (node (node (lf 13892706439) (lf 14228676692) (lf 13892706439) (lf 13892706439)) (node (lf 16443138197) (lf 12214599734) (lf 16443138197) (lf 16443138197)) (node (lf 14698569931) (lf 7969741112153366380552) (lf 14698569931) (lf 14698569931)) (lf 16980549821)) (node (node (lf 12282159239) (lf 927833887449874456) (lf 12282159239) (lf 12282159239)) (node (lf 516151) (lf 138554572243056) (lf 516151) (lf 516151)) (node (lf 7047274567) (lf 115458653700116) (lf 7047274567) (lf 7047274567)) (lf 3424537)) (node (node (lf 1319067) (lf 7084333436405832597532) (lf 1319067) (lf 1319067)) (node (lf 1941707) (lf 12819185706) (lf 1941707) (lf 1941707)) (node (lf 9298240007368016167084) (lf 13556596792) (lf 9298240007368016167084) (lf 9298240007368016167084)) (lf 3293515))))))
set_option maxRecDepth 524288 in
private def p27146 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x14a426e44db8a52136a26cc52909b10c5e1c3831686370e1c18d43d787560f5a1e9c3ab07a50f3e1d583ce87a30eac1e84477875e11da26ac52909a9135e29484d687330e0c1cc439787060e5a284c5270a113ef61d58fbc9f3715d47cd4f91875e3e42785c5291e153c461c38f109fa7066443bc8330eff21dc3bf478d8f1a07f27e8c03507713f3e0ae8fcd8f320ee240dc83910351efe43b87be9f97185c31f4fc980ee341a7e3c0771a113f1633783b91f871e8c4384fc182623e9a7dfc77b10e117ae0308fbb04d1177e2ef85eb0ab53ef6034859507ad3eee07e80f9004d3ec67a28fa887730e841dc4f87803215341234e978aa6007c1344d9b8a3e1cec2984d978e76139c0aa8fa91e8a3ec26cacd9708fe12342448d949b2f366c24384831b2d366e6cd848f1d2d292e7dd8f8712fa0c845254f87864a3e1a7ddc9c315de0c8c5314475875e11d27dcc3591f3d3ede1c480f51df53ed62a382469f67162c7a9801304d53ec610f834f1f5f06940ea4fad834a148c6e08459104a209c442887f0f0220640ea81ef09851e263ef87889f3f08b47cf4dc1835e1b1c22c84fa9adf1b3c1a145358a3e14d21dec03d0779350e6b78dc1039e350a7d5c6130c22156a7d4c51f044214c23b7c57b0edd3e9e1d0803502b61e641dc44758cc211d27d2c3af075212da7d1c73f0be61c0a7d0ce2d1b0e121472b4475829611d27cfc51f0e7614c479b8ec09f3b0eb42e6855a9f37010416082469f33154c00f826a868b0e141a24f97828211da7cac019003e02227c9c05d04d53e46293852908e13e3e2c9858f0e590b8e11d82e29f1b0ebc0a084749f171b3c1a24f2f8e7e3cba7c4c3af08e93e1e4d5831f13853e162bf80530b4601fc7c1c8510ec320b43b04f81875616241e94ef78b16099a3d4cef70f513dfe07582cc868f0e141a34f7d870a1b3c1a34f7b8b9a02c41524f79845e036409242db87120b6a7bbc38304620e5a6a2cd451a9e0ab46ae4f758ac6168a7b9c2d71acb187c30d855a9a7f12ec27643b587420ed269ecd3f0326062c69e4d3f9aca062469f4f718ac60ee26eecd07021235326b9cd751a0e062c7024d039a0635cc0c58ddc9edf1c7438986bc9edb1cc43714ee7874a16ec77387e89d8700cc1dd47e98472028c14643bb8ace0eea3d1c82d0fd11dee416877a8f331fac3bec7d10ef91dbe02482468d1f16547614177888a08ac39b851f0c120e04075832b105e20d444288650f161ea4441876f10c63dac166810d021e18c431982830b02014404d802b0b72157c14687a50f4620b443a875310821e64008854504a605dc34781fd0e22068436083469ed718241c080eb05953da607a81249ecf1d041cd43918e660dec116835b07213d9630485d70c613d8e39a838e9ec3147c39b84450a653d7e119839a9ebb0e842b383b69ddf15947774f5b8c9a1234098815b05c63a9e09487749d2b3d0c39e872c8f67062c246815a825321e43d941238252080c0914e939d2a3a4c2b48ea69d2b15942b38e949eb3052c23c4f57805e0edc03d8f558eba1f8a7a9c571048d3cce1bd8f329ea300bc1db42f1804e3b1c178831a9e9f15c47a6c2b717030104123446788ce11b45c04f4b8fa63d2644287a89e8f147c29981d31e8b20c43c1c87f0f053d0e36586c90ab53d0607a8126873b0e0c3a2839c9e7f0e0c1ce4f3d834e13f279dc6090c6510de2958101086d3ce628f822d1e6614cc79bc7db106f20e441b4f3586fe0c7c799c22d07253cc61c286d71e5f18443964f2d8a4e0e1436c872c9e57123c098815c9e53160c02b83c89e4f02bc2a9854f054e06e4013475d90f61d7235fc6170c851aee35f87150d753c963a587e09e47151442a887910793c862db85da8ef316e415785da8ea31f9c3a8877902b93c7e19b82189e3b0edc78dc5dd1e331f9442cc87510b13c5e0f2811901c93c5636f86709e271d4443786709e231a940c1831a8fef1fdc43c87e09e1f15a401a848f07753c36243813302b93c2e352818309b13c2611081fd0a621e2c442882e9e0f217c3bc4f058d4e1ab43964f03889a3c0630a86429dff080c10082db0e460c7277ec5c30ab6008c1524efb8c2e0b6a049c0a901c9024604980130121191e35586b30e59190632087170c8d3be62db85dc9dc31b5c1a14007800e0014770413b827a04ec10c4ef38f6621e443547958b463bcc3ca44378c4210da16cc38905b13ba629586210875002600480031dd13b8632682e28f3f14ac21b47598eb21e7a3f9c82d0fe51e8677087a09def221443047ed90f21fda3a5c74b0fd93bd63f68ef390f22122778c8790f411fbe3f787f89ddf1b7c2ee48158ea22052776c00900023bae2bf83c69097168c3a6c74d10951ee63a887b88fdf1d343f74ee98b6e0f7a3cbc79710f61ed2773c3df0eaa1e92772c5dd1dc71fdc770c87910a93b7e39886328fff21ec3cb42d587120b523aac7550ffd3b762568ed69db721e43ca4ed98f2a21e43e04ed787520ef276ac7b71da721d43d14ed18b02168a767c1111d9b20d4765c8650edd3b260be8181004d3b1e0bf817b004d0e6e1c1839a9d8b03ac0874ec380d209aa760c37b07213afe0428087004d3af638d8713036a0d1275dce1b0c523862736ce6d0c5239ba75cc06100ca086275bc3a109160ed275ac2b1055a3512759c22d071d) (q (ReplayFast.packedGroup 6 0x3f6284ac29105b14246198909109f9424e1be87c70eae0cbc0b682df063542463e887cc89f7069c27d508f8e9a20fa845c25505ae0b54391908aa11b095416d908b84220c72844c4631e15421e2ca806907a906ce1b181b29fcf04047f35085817e420e3b587ea8f4b0a3402887530f49420638586e4a0ff168c83ec74d0fc541ee36b8297068d41e61058126a0ef0d6482450758efe1f5c1c950738b9a1e7a838c59107a941be3c181d6896b12d476b5005845a4012836c549054541ae4138830a09f01dc08750499d82075c3c387da8367413c147839b03fe080c82441b1836206cc75f5043834a410a834c1b10366009a833c2490501410e1ab90429ecf08cc7b3478f9d961e3a832c2490639416630480eb105e20d47a48ecb10c63dac82c810ca0c71774830c76b10b9417e34e872c884b183c212465b8cb61cb282ec2310e8e0e6a82dc60f0595416615786308f231f6c41b85348eab1d543c850578066030a82ac5cb054d414e1ae87351d8118361ab860ca0a31ccc299504f851e1c4c38b83470416409a826c83510c63b2c4178f4901d6182479d888304ea043a825c2831ed5412681390478e3e0d1a822c1a520871b1419850418b860a8281fc5771dad40f639a903b9d8240e6372903790be1f5281ac76b0f253fce7f98630a06714d443b819ca0630b5416d861b054940be7668534a0173d243b648439d8e0c72348c6d90a1117be110844501763d84805883503ee3b2c08640d58bde156a064c0d50192009a306c6c5034a0df439982210a3e20bc41887c70f06217c198832f03aa075c37286e31e3a026c2dc864d0262176c42a8ef1025220f414582e30d221834421502d888a4012815c0f3024d40a607a9027851e0b62812c7830f19408e3c48880a04306bc3638330a03f0a8c1a44fdd9fba14ca80ec58b04d1406e3b88ec0a03305d40ce500b8442402a7f8c3e3086d3ade3628eb70c120a144308f490f8e3fc4165501781b6049280acf4905951c1e0aa81d48c6b0374092462f8c6a1c1c3175013843e404639c8ec08ee31dc43ed500f81ea0b62806c73b1d81402e7b090099e8a075a803c0f51fd1401639d8ec120073cdc299500181da3f627ffc8630c653ff60d281d69ff73f0c3394ff98fba21a27fbc0571feb1d243f04ff39fd614d27f8c1f706613fbe361845909f53fb62998feb906e219a7f4c61705b13f9e31082d89fcb183c1664d959b2a3e823c2cecb0f093f8e40a87e69fc31b0c27d4fdf8a623f76372885f10613f6e7b08fd99d9a043a7ebc757105d3dfe02c805b04313dce3a987909d9f11147678f60908b07f442247738ee621a27b8c61508713d9601b80e51ec7006c0444f5b8ad23f1243dc6c310f53d5e076810e9ea31ccc2984f47890635e279ecced1a320abc6804f39806a3f1279ac61705ad1f3e3e7883a9e5f1f1c1974f2b9a32159c6854f1d8dc615943724177870a05da178c38705e13c2628f8f089e2f0e8478e4eff87123dca775c23b1eb53b9e1108f469d8b0e847ab47b3805a1eca75bc7311ec93ace1bd8f389b8314846e04889805e3dc2443c6cb1e5d22160518ee691070e047bf487f86f63d8a1ddc3a1077521f61d08f5090f7148479e4879840a3bfa43ac3a31dd521be39d8f3490cb00dc78b4839806a3caa170c23b05c10e4e1bd839285970e04165428d84720a32145c239051520b61148ec48a67147c29943c587460f121e4c3a307910c461bf831084a708dc129424f846e093a128c23704a10b361c082cc858f0e0416343df874a0f7a164c38105910b9611d82e490530dec759438f86f60e3a1c6c37b07190ede1d083b68fbf00d475b43b387420eca22fc3a708bd0f1e1d183c688b70e9c22d4461874e118222ec3a708b913f629084fc884b1494212478b8fbe1e2a3eec7df0fb91f3e3ef87ce8f631f7c3d847738fbe1dca0fec83903f91e1e41c8786900b20e440247d1907220a23b8c8390ee100463e880108ed71f443b547638fa21d8a3dec7d10f791d4e4168752901f20b44074817905a205a431c86510c51eb643287ac90bf21fc43e482790fe209a3e4c87f0f911e9e43f87a6908722144214757910a1d5a412c8851049200e44288028f8f22143e3484790be21ba411c85f10451f0e42f87c2901721d440547fb90ea1fea3b3c8750ecd207e43d881e901321ec404483d90f220f23a4c8790e91204643c88108e2322243884845910e1c42421c8830e2115164218544908321042a2483f907e151241ec83d0a891e4e42385448f2321142a241fd8f2207f23c7c78f03f91e2e3c981fc8eaf1e2c0fe40118eae00423a9c75300211d3e3a780108e931d24008433386fa0cca197c37d065d0cc61be833089f7148427d44c38a46130a213c525084d0f761d283dc87c30e941f043db874a0f6a298c51f0a6114b628f852c8a5f147c2974d9b845a366a7d9c27b1f6535be1c28d6e877b0ea41de4f8b870a3e2a7cbc3af1f2d3d861158f609e671cec79947e98b761fa27acc6611eb13c3e1d08f0e9e530e8c7944efb87123bea7eac56f1db93b861c28ee085af0e2416b42dd87120b7221dc52b08750fbe1d683ee886b14ac21a44338a5610ca21cc52b08710c661c38318863b0e1c18e4471875e11c21a4c38506910d0e1c2834286830e141a04479875e11e2239c3af08e50f561d583d489bb) (ReplayFast.packedGroup 6 0x4de1d3813701321d220dbc1b70a1145ae34c84f2a2d302748b151678afe014c1e351638b6e0f7a5d5cbab039e21c43bd8f0ca2bf160485851498afe168a8a3c77d02b5436e35290da9dcb02742db8ee507bd44ce14a81bd0681447e27f8f96a1ef414c3ab87d2a093087c8244f15831601fa776c00f05c93a9e2dc85dc986b21443d183b295630d745584c0b826200d40ad8ea705c530163ac87ea92ef06244bb4bcb8a820b8a5d1cc3510b61772143ceed05ea0a1c17d8f152262308c5e68c3b183a2eac61a8870933f06247d3428785fa31546118287189d1dd615b9128850f3c545d88be50cca44c438d87271f360bec1438bcb1816301401a848f0266267c0ad81890eea2e8a4cfcf070fce3c3a143cc1905823e6c1d086650e361c9c5e68c3b006a123c3258133050e1dd613f86b6850f2f340048237070e0e245d280510312056c8958775223e1d244c58287133d3c56776856918453bb617e8c549dbb16e42ed4c9987723c642ed4c858ec201fa641c485187530d63d18f0e985301440c4807897e316e42ee83570fd12eae243864b1e291fbe24283b8882b15fc31485a0881306340ad43fb813a0f7a004cbf121ee0fec5d583fb001200bc64c8bf08013458c2008bf1228e30b4614841507f6002461a84091845002620e80090fde3bb220ac3fb082a2fc487b8bab974a00ac5d8441597e210540178c9887f72eac1fd8c83082b308c20a8c4e99070fec641826f1756457c5f8914721ee311c6148c23174a10241fe8053190a30d46168849083a45221fdcc831756457c1fd8c47189e2fc487b826f226621443b0916718462e9460c80490af6014c03f818903262f3476e8c40a2cf2fc48a38c28a2672fc41379147185232162bf855f0b45101e2bf85a087f7320c5d5915f188e308c1fd840717e243dc1378c8517622fc48a38ba5226601f43ad874b185230d4616841d10e932165f890f7228e2e9402984111909320e5d58c82a2c31fbc1ef4c83a2c22fc46418389070e0e14133854f04ca006c153915f22ce104461151678e361c9c161916586061ada8b0c41318452eae5f890f7174a458c8b0916317e20ec48af8bab10fa1f8c3a69147221630a28b1d15f188d458613b8c18a2bf2fc41c3838904f63bda8aec6551f11450e2528ed6a11f3d541dc4fb5805e0ee47aa807c99cf09dc672c7e30e9a3dd2657c64d211d320e1c3838904ca004c6414c99a1ee2e92641c38707123ed41334c758026091a632c385070e0e24608c2a122860a7a5d5d15d1932159c6728bab18222f9615c91209757457464c856919ce451c65790f7175600bc29d8c7517560e141c3838305fa0c0c1828c6519062f941968189026226e44d482e5063e1eec3b09156a2bb158c61150f784f243da8adc64d108e19ba8acc4ff08e13f062478fc0a2af014c03f515580a6062403f5153813602fa8a8c5cd01620a9a8a7d08f0b4545362dd83dea267042461a4fbf826244cc7df87b2a2671584899514b8ac23e12899c64d226545263a58874a28f0e1c1c491458b2a01a413651438a9e006c1365141832601fa1e2c57f078944fe31485daa27b131489dc05f07a944e605185bb07c144de04e80c2a26b1e8c1dc5133891a19ba898c385070e44be0a5866105e53f560238fd4a25b21642ee512b870a0e241c189b913420a144c75129870a0e248885127809244962bd8ed6a247012476b5121870a0e24820511f8642446288dc64d0262446c1718129223b21ac337511b864644660ad8fbf0cdd445e7838156a22b026c0615103808e440a889c56f1dad4446054829ea21f15fc886c0530791442e2bf8f74a21313147c65107898a16241ea51058c9e04e422f45778aee12ac1de51038aee12d2880c0471dad43fe2bb83bca1fb193433750fb8ade0ef287cc6551f2d43de1c3838900ba09927b8c4511ee1255687b895516be110c4ae4955888a10fc4aa50f792be2d842208b7a88df15441e9846f09b943d63a185b10c7d196e32f865a8dcb1b143725095804e3eec84a50f384061e7a878c2090a1110960778424a1df1c54391863ea1db1cf434086b8a1d703c407980268ee31dc41c9432f834a1b14197437186e20e6a874c69302f20c42822c35f050a4112873c233072d264e21f8992a13f06941ab909f20894396763802705d20c6a6c7cd2b0316363a871c2330739438621f8a24a1bf08840d39009a01214c286ec5d70dd1436e0c184dca067089c8194f7786da3dda0a4c149028a086286cc03d011d435e1198f3ea1ab005400d808e965f1b143618b2ea1a708cc868c7471e7d433e1b78f66a19b139c7cf50cb8e6e175c85642dd84aa0b72839c2a30c3241ca864c0db0245431e31081010871431619890c11d814036142834d0d8e06bc80690c3866243063e487d4a0ff41fc1db50bf8b860a8a85ec22d20194276363909ca13f427c0eb50bb81da087422090b9a0a242de766810ca16b03f412f82da8f1f1e3c08650b388c613627ebc51f09ca05d47eb8534a163014412950a38c42428a857c5cb054942b636186e4a157427c0ea50a98072022a853c18309b53f763998fdca14b3eec16d50a382020b6a84ec2851ed6427419850a1886e3dec7f34785821e1e140ea508d9e7e1c5438b908ca047408c0eb509f8f0e1f3284ec7c90f55426e81186e2a13300fc072509780ee))) (q (q (ReplayFast.packedGroup 6 0x302905c02f2415483602f8f80a41701f47aacf5510f9482607a9207845e036c08f5205836a0d12901c0f505a9480642887a323b147fe00d808aa3fb07fc105811ea3f708bc0f551f9806a123c8fbc64d1eb547d602f83d2a3e72a441ad8a6aa3e318848e245a18b420eda8f7c429238947b660283b6a3d729b41af89f2a3d316dc78b51e7845e047a8f2c13118a5478e05782a2a0ff158c83f499f8ac6267a7ebc2271fad0bc62ac82f09e2f159c78b466f8ac219ba3f7c0350fdd30a61388c28a3c300cc1db4bab8aca2eaa86ec73121b93ade1aa8eb6a3bf12248eb51c98b0a472283bc22b20ed3f462b18fd0a27f160489f516f806245ba8eec033077110562af84149df3159c77c502d845640b212dc17f04b5464e01d919299c711ec671515f84ea457a197c357065d442624b9108a0a7087c82951cf84424142761c3a11d8522261d0888890531cec41450f98076473a251c4a321f13dc607b8f70a3b707fc1058124a3b3158c43e428b8b720a2a8ebc56907714756818829ea3a70f9c07d8434a14f1a9485343718b0a161c396423184620dc28e8c5710501473e13f8f52a39b1c8c38f86631f55472e03383d088df00740be846ea39316f42b5855aa38f145c2898476a38b16341e951c380c6086212dc25b0639470649584e712ad46fe5be91bd96da139c4ec4f4b9e96220a8ddc22f01e608628c9c27f06e63d4a8c0c52b01ee08628bfc2250331227e44f855aa2ab18642ad50b78e3e1e7a83bc0eb088a42dc7b04fc584421cec83b4eb38e763aca7c8c5d70e6218c2213c0ed0886181c2134f238e7a1ad277ec6cf05ce0da41a28209062d18d611986349d9f1a2435d4ce3890212342458ca11f22324a66bc1a7193d32b611081d4993f08840eb4c8f90761f747994c13998621146094c538c9a0b8a61cc4bb220930c62718b7098572d942728b68981f12bc76b4c09805a45525f9c5290a5630ac7de8bf2881304cc2408408980f121c3374c018eba1dda2ecc7e510b217625fecbfd0e4a166438c86bc97fb1c6439285990d6e2fae2948bd38d1213ca3fac0dd011919a605482a289f31d8c3fa44b597c63d645e944a184563b3a023c4f907fe011c5e843a789363e42023cc4b094213e402383a709be1c6439283050d690e9e8d98845074e12d45f58c0d0cd2335a5f5c8450c960c146718669182512d68d98c0119250e9e8d9855f108a12d46048cad192608e415785b9074e3c8c1f98c8e896b211425a83a12366157c11c85b90cd2335c1828ce309063b0c3f0883d0b0215fc5fe46698066157c25483b70b720abc04d8033232512d62af8c0f095212d48d98c0d0742149c2418ec30fce211c33486dd0dbe146c0f48c06896b0c146094047808e1c948818719095a1ad2250cc4b17d60114250855d0ac6158464f84b519d1128627c84a1006630c2250cc4b094213e2618c3f9193d12861fc8beb193e128466e830519d2192c2418fc4983f192c33744a1894245fc8c08c9f08f6128c324856300663f146744c018c9e192c62e82ff194113e65e884f9180200cc6134c01896200a489244f989f2314c61c866517a246cc61882a90e42083c3928045060215d412382fb068a198c77e8c1f0556300277ec729042e170c1508efd04b20b6a618cbd1082230e461391b31896158461851a7883a468a618cc31187a027424183b90fc21fac3f381290ed6211c0618301183e192c17d8c170ce204e41ab82e4987330e45e844f997a213e461cc30518b113e65e884f9187230c4625855f234e46ec023c047224946ee625855f076e309a8d3c5b7013a464e29387eb0fca1dac8dd4c39a3262f4227ccbd1187213e48c9c2b10602307a61cc5b718611e168d387e289f330c438c8bd1096211ec39485d10c7e312c8d980b5042e081c2958c2722e613e4314806d232630e227cc09d0abe0edc8b987e10fd61f9431487ed0ed6216461e916907c245b40618eef09f203b410e8784a377216406185dd237307148dbc6dd0a3512fe18283010e0512ce0f48527096612fa8dac30b17ed46ce24e917ea36308b439d83931e6e366a8d7c1030c4a11528d6c44101da08ac817d02f021d32b6294852b0b0215fc5fb8fbd19112ff6294852b17fa3ef465651818a52149c8c051ab8066030c3b587eb076d46a62e185fea34f1d342ce47518ea20ed28d2cb71087e2dca8d1c0570b060f1a3a7c74f0ff645a2896c5b9225a21b202ac0550e9146863258f5aa28f14a4295917a9e273c4c3f344a1894245fa422c5270a561bfe05885cd07dd12fe37f851a884700d48a38f0e8843130425f8423084221128cfc01b01c9467629484f2a33714a42938f58a3330c6c18e82eb232f09742ad51958fbe451e8a387eaa0b703bc82d5193823e11528c8d1870a65463e2f8863ea31b207c3f1518b8e72181c114844323133ffc1c951879fd618ca8c2c7670e9d3ffe7ff87d8a30701740475181828211e28bfc5290a4e45fa7c8c6551f2145fe0a08472a2fb2f045da8f59875e3d628bdc05f07a145e636c81c1068d45de1ae8357137145d62b4886b10e204a43d18007077140ee39a86c3207545ce2db8c998ace32628b8c3691f1543868708a1ca0fb1d0c35e45a1a0fa168289fc56304e6168a128c05704a11da60ae8f070ed13c8e791913ea2df073c7864097812e07f28b6c09d017d) (ReplayFast.packedGroup 6 0x35e46a88dcd0aca00b4831522b8ace00bc91592711a76418c6b85271805e062403c87630fd63c3c7d083b8a45737248318d4c981738ac7048db71cc639546c28df50616192c241818918153a4e97380cb25d21c7c38b8e9301ea1a0c970870304f64baa749d2e9097e103493a90790802104c06b80cb0e2e145413781030e3e1c8c91592e104f60c742d8868324e21c0c17a92fb25724aec978812b1d254bee391831d09e613140a6802700964bec97e92a51a3633dc68993038c964c0601a848f1eb54bf67168d791bd237ec6d58e25090e4bf297dcd191c56398c2b4920a9d273a4c9088ff725fe4bec95285651c593fde68d8d0519ee34046878d0b1a1a33f411d8f0f006a0e940518ff6a5f74bfc9058e211c3e35e46f48dfb25f636aa97fc05300a236b2908ce2b1c6e3464731856924214bf61858afca59f198496744bf8e3e1c5c25f50638b720abc04d9063017d4bee0c4830b083a26b297ad2f5142d4be62d892e0940f281c5088ab306a62c52954c4c509e5488e6e582af1c353ad61558eb51bad25c64b892a89d27388c6888e93244636c297bc737230d3ffe39c8fff20254bd658d83531571281e5038359069e2aa2503c9f9069a281a979c1a520914bc611f80268f970da41a347ad8f961eb482d52a9a5664aa2977c14908e54bb6116822513a94ba620592e8a5d70da48184cad834e32b2974c5fd25ce496a7f9cb3b1fe62cf2973d0f925c14b9639c83929e8f1ce43184afb960210fc57d4d7f9e8e35fa296c52d1fd73fac31752e396220c844f54ff3887e2cca79bc7371fe52ab61168a0b8e7614d479b90bc93fb2ab4505834d13f918b639c862c9b13062c6c452e18e2e1c8c96fc6830d6d4b7634186b8a5b70f8c21a52778e7218b4918cff920212ab61ac834f1559465e06592309f17060c8569251232d35be6b792771f150486100821102414b661ac834f131925c69598225043e25c227dc6c309f51f3e8e787cf20854b5e2208b32a5ab015c1295093a12620ba499c35106ba24ca969c365068d4b4611685348bf317e42ad46e190be1b82917d22f004d4b3e0a58476a59b0dac1cc52cb8e3e1c8c1b2929785ce4a5c1a252c9806e022a963c3cd00d511e62858479096d4b1679f820106394b0e1b9816103d5491638f872324894a2694489d4a2670d941739132a45f1cac3948143245d489e0de9226a58309e418e5271875649c295fc14102d54af61a88a06a4e30eb493892bb81ee10d295cc0f300d54ade2b39222a56b159c90852b3845a0884113896ca563096c87252af8b8e0a9a956c22f01b2047a2c6c58d079d485e1009216a55703cc0bf806a963b2d5c50c83571639492e92e924aa4eb080493a52a99392086c50b52a781ba048a952c567241511a638f87230ab2198c2348026a4e3154c93852a3814e029410c43378e561ca416882d3066d3c7e3958729251a492478f52a180c60f4a94fc5c705454a760578218a5370bd41a4507983fe41e294cc2e722e24a5e104831aa52b00840b55293894e12448e6419982aa1ccc2738198a4e70804939529180360f4a91fc4e7247d4a3e0d38f08a51b171c15048738eb221ca945c01b01fa40c2944c43f139d4a1e0208092a50b0d9c1779204a507139c4c852818a2a13ca93fc5850b6549f62a885550c4549ee5c082470076048a93cc31b063205fc13451e38686478c1a25277837a0a8a93ac211024d49ce108812488cb119426c52718aae188a937c7610f7549b62de85fea4d706d41b382e7068948ae2e386688333086c298883310621dfc3c1922b033142ae1978357034a42aa934c6890d7145561758f109b3b18748aa487785de0d12297c1550a5e21dc0cb4d999b3a11f46cc526384aa498a933c2552159499612a8280a4c70bac18c4fd38e2e1c8c7e9526189b213540c083d2a4bf2acc1908a9ea4bb0ebc1d584d4a4b7105c0915259875e19842ad4ac389ca2b0a846d08d24af095443c5255958a10fc55f525386de0e62928c2eb0635493e01b808e9fa719e435b4fa989ce089c0aa8fd31f51493633084b6a4973b2426d52478bda491a0bec4db02fa1352924c0ad0545491e2298640a48b142410484dca4870d744fe524182aa067a8c2d185018548fe7e9852ea0bb0b9c788436d86da417291ec179098548ee90c90309f5b05547d65239844e088c4a15017845e405a801c7230e2e1ada773c35d242905f60be847683eb07d47734ffd86a63ff2414c73b200620a291bc7370a6914b639b852c866f0cdc10c4b8d89ca2e3291ac0532426101a919cb3d06422c02918c0d71d8d48be0a38218a45b07040dc8476a15b060c18e487f803a022a128c58304a107be10f835d10fd076e41387d483b3069c81190ac833f07640f681da8337067c0f7819aa45707d40ea51f187a603f416a4f75a44a01a48f84c35986a3dd2914cb3d16020c844eb522783723afa90ec06504d5294e4c38a6b0642294a546c0a724392a0e4c38a8309ce2a32912c06904d1486607c9218a4470144905433784160cdc16a522180ce13341ea519f8026467a90fcc051fa148760f080e48f2308b43c851ff802a47fa90dc7170e461a1c2d786b6866f0cdc0579030a43302a416a52178422047a90acd9b1e6e20a23c8c73b0f2220a2909cf8300f94846029920aa41f008407240c584aa0c72060c0c50006)) (q (ReplayFast.packedGroup 6 0xcc9b68fe3076e1f843f1874b0fda20241e2935d088e18a42ba8cdb1962330467084ff098a12442384bc798ae15745e3848308b620543f383b2978f315c6248bc7082e33529b9c7f10e961fec3f083dd00060eda66acc5718922f1c2ae85250a46147c9b983c526da33542478f0f0fc62024223862919b633846589375898a12445c5536d8a46147c24483b3231a13a266ac54b0aba149428f8cd507661f8c404936ca6e7157429285210a3e1fc43a5880b0ff61f8422383b70c52000c1ee936299ab152c292851f19aa4db6223862919b62fa46709109196133562a5855d0a4a148440388090fda1f8c1db800307ba4db466a8401197244246514bc78a961574292851f0aea2f1c3148447100e20243a587e3078a3c3c1d9848909064da29b8c41717654dbe1ff8c2ea6bb1494290935ca6db10045ed536b83ce42629b4cbbf175a2ee48848bc2a6cf123c0024c498ae231229b2c49d1f2d335623d848919aa447c65e4fe389060ee47f1845aa6c72f1c2008cc088b71484291864b08b54d8629085230906192c1dd8fe308b52076408881c814b0294055879ea6bf149429085b707b50f16292852307894d7604e83dc88bb1484291813308b94d6e3148446a6b31d2c887484d8a3e14945af41a990162132050cef101420a340d48748a6af193c17147418e820e629aac5b707c1339e2c08ce6905308b44145353a51a45443cf5351870e1a6c39643118d1a1c8c188824905b503562f180d4a69701a49a5534f8b5a16a42ad534d8d321ada75cceb904d94d2e2ca83d2a6931a8426d4339867242ba32ec01b01f209ac77d46598cba196439653478b1609aa225c44b0ca7202c3f246518ca619443965345843a0d7c05d81d6a68708a41ad8ec0a68305840b28fbaa67f1d0c35f4fe581de3f9299ec35d195917e634b86950ab5179e2f385f88bbf1d0c2ef86950cea1ada99cc22926714cee114807726731dc408753378e6e08ac2228534a227134403383d481071a6426d40818106000404040438086444a99ac54f0aaa11dc00e83d295c3181c3048ae0a667421c16d86210b194cc60138fbb00ba0b6a997c2291d814bce46388cd11d23adc48652dda5ba4bec979501b8c0e4a22088d01b02214cb64638026a657154495053298d8a07b2993c5470a9e17fa961c08d00b2017c21c50c5879e0f54031879e81b3080c10580d923f64b0c0b290ea900b1c7c389863e8f933aec70947ab8e3e1c4c32143318b5a16a47a141ed869a0a1439c860903da0b2c0f881f7218907b63d58f490f921f4c19881ed2021109682d8425100a1eba992cbfd1895057e2d881598e861912002c15f000a0562991c5890b6527c61a889f093670c9418f89b2a5ef27cc536835714ad28d61a88a3496af1cdc3998b56a5d72df459d835d144530a60168c28a5cf159c8f04bab80622eaa806c22d20194a160f392ea8f971b3c3e544658d3a1192929c74124a5494634f9250a4c71a7c93152678d36499a237c69d08dd477e01791dea44b1b4c94250ad8d4a42b27fbc59524491086292842097e30ab45f844bf897e3fdc1ba92e124571c7c38b906324553fde9738ff69eeb4bdc91b458f8b1e3dd2831c63720c54c8678c83b2a63f005c00e808ea63b00ec988531b80be023a565c995159a139456552dda5e647de244848b1b0d265e27084e7132d2e3e2418e50971b2e345c74ffb8ad200d42478ffa9f4300cc8fb4d7fa5ba35fc7d053118aea091a7fbcff726224b8431c8122a63303d408f53178b1e099a969c28f25a518b631692e4971b2e344ef89e589c227925c6c4e717194c5657a832313912bde57b832313953fb639b8fed0c6127be523834f13dd3d1e7a392e4950f138c54353139a0e381c13a8da6a62312fc970930f8b0a49c2986cac5200a2aca92ad255158d48fe1108155247d4bd65378a77087e29e24fec9fd25e918b67fc862ca617298c51e835913e94a267a39010a2e74a244eb4f479ff23d1a8a6c0a322992aae55b89fb069e2aaa7fdcffb076d3dce02b8f729b2300bc8b94d8b9b1636442418d8ca61304cc2428fa6a60f120c7ad53058b1e09a297ece63091e3612742c02f1eb539d624b92be9ce339c424784851d0939c673a84871ce14bee72e848f1b014bce7168e27091a35e2975c03f093a4afa974c7e10fda0f8296ecfa1090e123c71252a58c9619c27fbd2a5097e3e8c5c085711fed3e8e38f83750d063e8a952cff70b0a12fc938c5710b6545965b58b59087e2da27fbcff70e2e1c8c8b2871f0e2e48ae3418702a423292c70250638b0a15ac2d94ff7897e3e6a749c9c309ce2cd2743cb7109c627526dfc34f25e5365e39b91909a5336fc74382751a51302e3418f2290e723a444d890511fe23dc6cb88a6897f08f425f8872980b0b4494f48738e2e1c8c96e44bfa5ce3a4c38b92e904de1b74081871f0246113c341921b25c21c0c1b4840518160b1407a84bf04f640c400d80231f023594324921110e63fdc6868d1b19ee33f41288c051e1d21ce70f8e2d1b5609442b288730cd53fde97f92a498173a4c09187170e3e4ba428a8683080a0fcc288870306d24b842278453242e09bc36e81030e464a3493e84f3097e09ec17a8c0b09ba11dc0958ff725fe4844952927098174714262804b181633b468c8f2b1a02342c01990629817302c91592719c5a) (ReplayFast.packedGroup 6 0xedc5dcd08301792e7e2b385630ad23ac25cdc5630ad23ab25ccd0a71fee42b25c9c5b120f92e2e34d831a970b0ba418b4b83a0d207aa5b7cfab0c7d2cb601881cf018528be01d827f011d12062408da11d36121475544819b32122c2408e989263089411489308bcf179c38143dd8d060f724f1c31f0496369a42bc3b31f8619ba171c581061609cc2d188491db604a4129800d05c5213610b82070a56209e0928954904301147a9481d85724c4240cc23901361d22407c2a921f1203611b8f72901714a42958446900f107425d8b5a8ff3421443e470f8976443a386c48323ba3f0c95247099fee04049a546d9904e206233bc6850cee156a36acfab0c89157606c8f78899f0be478844478b120f3a0dfc511170d06ee0df81ba88631d1435e442f86060bf41a241b7a0461b8a001c84d036e111c001851f0a261bd4285874516d22df428f8a2313aa000c332870d03f207cc384851f25d6133a14bc3fd024106de22381b7100d07060e086d9068906de29181b70a3e0a5c4f143ed91021f747604297836e000c291851f052e28bc290851317250a5e291851f123614845c986650e1a07e40f987090d0e1a0c33c8b971b3a133c1a5835706be2cb45689179052e17e479641b7888e0fb421e83e3086606dc10a851d0006194434c872d0daa0f2c1d5842e87db06dc10880030e46187430c843109ba0ebc32a842e836f111c21e87f9088e1c7c1f6870f098a10b434881b70a22147c38481f303f21c34001866516fa2754511855d16451fc69718b528e1f10f496d455d86ae133e84d870688d7077c0b5442f8d0e156a1f6c447087a1fe42178003087a0fb432a872324ba3672217c57900050fb639187f109b210b440441bb8376009a1eec73d0d71000e292851f16be111c1ee80030aba1c3c28e81f30e12147c21e842f075e2ee42358d9d1016133c1e586d10ab60fb421b879f15ca085407b872d12ba1d0c5bd8cd50a221d1459d92eb24ee4cbc2e887d30b9e3d24825480b9b3a10cc21c83ed04224d242ad442f888e0f8c22383dd087a10bc284820b0f3e13a639187170d7110be21e84470a46147c217891b0006157462b871f0da210cc2c484e90a162e2a404c209042242dc284442f888e0f7421e87f1085e1c8c38f842d21e21362217c43d088e10bc10887f8885f10f41ee87f1088e136438e842f0ff30f8c3cf442f841610bc28447f189ae1354108872308710e3e81c838e87bb148428f83dd16e913a623d8cd90906121c27443dd87ba147c2888b7c87bb148c28f8b7107ba202c21e855d109a1fc41d587f9087a0f74426880b0fe2132c1d58691101215740f9851f0e3e06dc5118b231b3a198c4ea82df02aa42aa405c43d0aba0f7442683af177213142358d9d08651a460e086909013148428f8b75100f142c28f8b688ff310cc3cf84c50796082c36885088fe3491421946d18da21b542ad469d8806048a2cec0f7087113a664d910117cd0f76290852307ba2dbc29285230a3e0f8c5c243dd87ba111e290851f16e90f761ee80030aba315c274850509fe0eb4292851d0a3e0ffc28883e30a162e0c5c4848f0906336466d8b9b17c2111c36f86b318fa0dc417b86630ab513a628284ff07ba0eb4001855d18ae149428e851f07f20ffc28883e30a16326c5cc8c91193a2e0c5c484870dbe111c5eb8c7905ee1acc33183710ab5116e00a9294888f161c34e855a87bb0fa429285210a3e0f945c34003888e315c00183dd1849111e223855d094a448a223cc5700060f7431485250a3e116c3fc84e9078a111c3f844e9990e0fe4651445b98ae000c1ee845b0b3a148c28f8c95192211fc40e84e88b3b116c00186290ff216741fc8cbc8b3b000c31487f918ae167423f83f91971167600186290a4a147c88f8821088f202c223445b98ae158400186291886149428f84471012215c40788510b3a14fc2ed82a90b4e09bc1ee87f9101a208c2c0876f223e123423d8c8b17ae2fd462484ff02821a3c8aa847287bb18a42b08bc70ff24db440388090e961f8c1e28f0f07663d7443e848300662e7c200913c8007315c2b09379000632749b68ce108b6120c66d8bb9098a32c41e2874b07ba1f8466083b700664d8a5dcc5230a3e2dc222dc561193a4db467085230a3e0ecc3f0874b10220f1422d8cb126ea336a001c41700052eb602080e487bb1494290937280074dfc9bc8c570ac2149429083ff26f630945d68bb9078a1fc43a587fb0fc20edc001803307ba2ef25d6cc570ac2120c5df848f09be149428f83bf098a2eb4312844710121f8c1db887d00662e7a5d6cc570ac2120c5df848f08f61574617937726be2eb49b481410aaa11cc28885fe977f2efc9af8cb8a6f74de461283ff26fe315c2b083b30fc21d2c40883c508b62ee45d9852326be32e4248937a97732ee49af8ca2a6ff310c9bc8c570ac24db4612537da6be32f29bdc4c516c94de62088c50903b207422d536387b24d8a9bbc2c10ac22ecc9afc03326ba2f0e3fb83b6973f2efc9b48bb9173e15445e1513d977a32e49428bda978744f45e147f98a4a147c9af844710121fe29adc01d02d5447e291851f09d13f8e21792a08abb15ec2ae4cd58a42147c2898b749893148c28f84e908f6123423f8bd7223e32422aec55d18492f1e292851f26b515766248c570a961574292851f178e)))) (q (q (q (ReplayFast.packedGroup 6 0xebc17e83050a7a364c7468e8b1cca04cc24287ef04761f843f581290e921df45e3805702ba0c246a182791f3114f618283c10fea02742a6876b0fd614f48ee454d8fea2cb46c0453d860a32721e0c8bd0ac60f0413f8e588a7304e419682e51daa1fa21e0c7f5006602741e0842109023e1a1e0c5630a7a14e41cf83ab075e2e6c7548ea3060a0bf46cf8e67090a0f02240c54d0aa617d42d944218fea0274019839f07520eac1d784210a7214f42b485671d5e3a94755830505fa12041e08e688843396c2db87f5013a00cc45e83b71e2e1f843f587e50e961fb43b5885907be4d5405f80c31e421b0c0d38103043a1cc47ca88bd07560ebc13c8e351ca230fc6d984211e51248620e91e10fee45a23fac921003e22f46ac8f8700321fd264ec3af1b02246c5c9c4851ca1249617e8df0924308f4463409f875a38fa02ac09f00a92476399928e82ef05dc222904c878304e41da87e10fda20443a483df0782441248dc3a91c4d24463999008921f09ec13548f185ce0c6418b871d198123b647e92bb112123ae34d8b9291cf4d643f048bd9a2a22f472e83051b0223ac70248bd917a08f447348eb8312226a473c023004a007c00c932d117a09bc1d58e3500a60ebc72883a91c4e19942b484831f6a23fc0818fa502ce4dac45380bb1ab122f645c8e0504e236cc74b8179064a226a459cf5500fd229638e87130d71228e2c192d491431c74381489f889a0eac1d6932e913b08ac2228fec9133113c95d489789e645ac26e488b897e403a0bcc1791103438c47b46e58446413a0bcc17911ee3ddc45341a18046155c30b8747253a43441b0820326ed05e647b889127024e140bc81a103664d5c1d583af0dca245c47888e7124603b41be81a521b64a74220891d124a1cdc7eb46e586d64d5c3728357110223848468f951f8e22ea440c6e5034a0df41b5821d0a4a03b444088e51236423494e8757117a24843b680770886043a440c3570d8a08742208fdd239e1f3c2e8883105061e0c16180b503ad1b960d9821d26ae23ac46e88ef01da423422088b3212e473a0d0c179270a06cc448821d26ae0eb41d7837f02e60dac44b86e511d623bc29280ed0882473c41787570342069c47685090e264b32372c17306fe0aa410e9357073e06941ab86e51116244c39988811e1214c4804860d020e189422a8e129103139c272890f26f62442372c357034a05cc1bf8309043a007c2a9852501da33643ab81fd11021e043e681d7208602d414182c3047a174413586e51e6a1cc43998920912f0dac10e891711e2248c29280ed034a336441d8f610e8e24920bcc89126ae05e4076889c82f34d5c44f93850366224410e8179114a225c44c86c506ae06941b5929d07322284451871521263d820bcd357113e06cc0bc81a51131227e292889c82f34d5c0bc883b113a229464e88a082f30dfc10e878b02da05e42ac854d0aae154c1d583af113e137438a92cca70b4e14463503382ea13948195387804a007c011801926594e164489357120a23f410e890d06be02ec22091cf10621e0c0eb8cd727070eb41d788e90d22240a9c0d25311ed246e1d583af02e605d447290db12354dfe0ff839aa6f713c492e53798e8a4b3285dc0bb21754dde15282d8a6eb181c79b53738c1a473a9b6c75b00fd4da614782c2a4bb1a6492e48499092168a9b1c3570dc94d5e31083ab075a040421d535387560eb430a843aa65f185421953118e3e10ea774c1011dd11c362b4870ca5c71a6c18d820107394b6e2a385510b522dba94ec36b0e8d4a5634790a28e131c2416c41efa18207ba8e2d0a3238a0b6a93bc6f70dde1cb258ec5731639461e1738b8a8ca7194c22451558d0e1aea8a0c5910d4a44ea89ec44f24193f761108fdc8d031cf435b86bd0d0213ca891c5910d3244ea598c303058517ee2de85bf0e5917a62fd85e90ab52c766b2855b0b860b6251ac4ff0a35283658e8a35141a0d745984a35869e28d288fc2030e2e0b625cac4e71729446632a8476a1e31c8c38b86bc8ceb19d433f855a990f1d1464350c385460a7c2e58344a10b3b0c0199084a16f1b7c7fd509b839e0302841c69909b11b563a186d4a0eb00d41db4089807608f4044506b8c9a0b9282fc0dd17013a3e066845a9b470adc3344d939b26368c1808e8e9b270c141818d92a0b300d4098848b031a4652825c7150e461912776c32d1dda0a3281ccff70d1e3f9c7888fbca047393c72484891c45405607a82da85c719341714fcd9f9a001275ac34b1d6a35127f5ca3d128e01dc4c84ce599ca47627e1c4ff259d3de67318d5f055e37627b9c6d706913cb617e8f109d63064c8ab4ead80a209c48a047a189361e8274dc579048d3a662d685f89ce309ac77b806105b11e8632a84ff08ed04461148359017604422eec2ad0bba1e843f441d7834a0d5c0eb4d99853e03ec9a94d8b8a52417a670c65b05e5336e3258133223133661bf81730f1533061048344997b1cd40d3904889fb14cc83584fc99630d3c80981a52185328e3a283988e8f1d1c1cc4c9d8882473a43bc6d310ed21862228feb1ec107c60f8901510c1326e14f80ad2539324634186ba990f1a6c35e4c7d8c121cdc99b8445230d312639b9337088a4162621ce711b152fd696790da97cf066c5f0c22520e92f1e09c9356977f16ac2d7855a977b) (ReplayFast.packedGroup 6 0x4d344808023004a007c00c932d0aae039408181a111ee1cd49a187d701161efc83390e884db1a2424088fe83430b2407783ad003e154c00c81a104da022c140455781de243448592f90e86463c164c2c901dd120607283a9075e37ec7018485090635d41828e0a81df242c24088b9003e0eb42a9826b0aae0eac46f88911ee23edc47e88cd01de183c12582cd1e921f4c43789048aaf23dc86988908903006400f8103011a12040728d068a9b039429e850e89030eb4240890b0e86435c47b801f0aa609ac7db88b911be278c466450f8e762e6a240c891117201dc44d43ad875a0eac02b83af21b6007c00c808f17a603941d483af1c0637ec6838e0b005e192c98343ad8a1e015a164c5b1121507b634d837c831f10ec22a40e5913614f407282c9090207b41d682270fea063c87188f706422374340823d1181063e072818f110107b607290e311ee0c9445c848101ca07b434d82c9120a1fd42a6837d24ca08f4979454d81ca120416490e311ee08944828599047a14f43fa9237106a218c39c80230aae0a948459387141618cc1a686091195120607290e3090207b447b8325117214f445e850f87560ebc86d84f30d121a6c485850d8e8616c435b44818a1a120447b450da1c603921d6c0e511ca0c8444041ed803e0064047823d0032007c04780e521c623dc19082c90046155c152850f0a1a09f49c3890b2406233487188f7075a0ebc3b688ef11ca07b46c986c10d8e08242a6476d844a14f447487f50d030d34505450d8046006400f808f004a015c3b6850d265a1ffc485450da6f6008c2ab82a521c623dc28686810e46403a3ffc0230aae0a9487188f711be422c47688ef11ae4ca4491476d87560ebc64784f28a1b4dec28686810d36237446088c911ca4034471450f81ca114c00c801f011e16c407282c90e86438c0af872321e21adc28780db0d1221ca287c3ab075e49cc26e8bd286fb1cf496f418f86420c9445841758e8a0e6417a92e281cb03947c380e526f223dc19288b881cb0b2401180e502f20c8446f82551b26084411e903081cb14f400f8019011622f416483ab075e0df407290db031e23a444888cd1202143c11180eb0a4605d43ab876d120a247c08747ef8b0604cc40647e98fda45322acc82d2016220a0c7c8cd0ab209240c3818f07560ebc07290db05920df429e801f0032022c45e88e91122240407585230fd2242c28781fd0f5e3f9444f450f835e069448188a70a1e13ca3f4c0eb0a7a182416687af106e4cdc48245598a7a007c00c808b1122233414085990b62242c63e890481cb224446682c9090223dc46f8745003e154c13680250ab20bcc0118557054e00644748f77259a229c07288c7050a02ec6a3830b1a810b26660832111be330419282c911720cac9c1869b25320b9c04f8255230e08240b683af075a1a441d590db11a608943f789230ffe1fa445447ff8046155c1b387fe8fdf1a6c94c87ef044a14f429882e7013e09548c3820910761f7411e80230aae0a8c1a0834b21791ffe1a0823d05451fa61bd81a721ed0b261648cc109030c8446f42c999820c8419282c905ce027c12a88b88593223c34d848125320b22240c0e70046155c1d583ad01d603b4467918705ce2252164c88f0d360eac1d790db03ee039c1d6869109020b243a193530fd21ffc07788bb11d616c45e986b68fff1d0c29e88d5115e1ffc2d88d9b0d6e20bc34488251fde23423f4c8d701ce4d4c07788fc8593223c07380230aae0eac1d682c9112622348c382e70fd22256104843b0e3e4b2c80f4893913223343f4c0ef1225120601188db112a03bc8c382e7122e08243f4809e8593223c0118481059223648c382e701de082404f89150fd31fa438f92cb180a0d22240c69b01ce14f41d583ad111a3e7c077834b11264c4494b42c9911e0b2445788990902233c21f853d1b3620d44318f91047a22fa164c6090a7a461c1738209013e09246cd8f9f105e0d2c7a4834105060b22447c8c901d603bc447889911c1364e34d831c9a8703ac8129344998323dc1b08ca2916700bc4594c8fa1b6237a44fc89f11f91b6625f86428903323c24088ce88b3116436c8dc0993b0894972445988b248f2647c6070c1e2362624cef5229130fe25f90149737323c968491f9122110422288fd113e242a3f4c3ab075a1fa21bec37d0702232a48dc22b189124661158fd891db1fd497948d38a46148448c489987560eb444c485786ae3eba3ffc3ab075e232486d88d280af14f402b46e18dc220c23fac3ab075a10f421f92bb11f91fbe39d8735124514e632785388fd303dc21d4545a31a0ed229ec9050a7a15123dac3ab075a10f421f844511d91b8e39c86328a9b142448f45459202137c92e453d89ca226a240c6091229108636187350dc50f06860832e873f02ec8244289841e1cb204fc69b0631015e45e8057055243e435d8e0500ae0aa47c3826f117a43e41d58289124a0e7c185809f178e3a8c3da87ff11450e7e45e805705523e1c13c8db2813f246c2b185810616027a144c3af1ca1027e11b805705523e1c13780230aae0e7c1d5864f178e1ed43dc87ff0a8a228c1278289058a0a8c6f140579236027c21088bd00ae43e413f848080af0f0402b83af1cb2394472e84830c96215a02bc3030cca0f043fa809d006602d445e839f0756)) (q (ReplayFast.packedGroup 6 0x12ec23f8721189643ec2588bdf026631dc22f472189be011c38c87250b321ad237ec06b093243ec992439b89524672109c5510a9616ca023ccc10a52011c40584f3192d011e26f8cc1008e2edc03587190e4a149c34486bd0d06146c07190f8808f1a241d38cc1192601ac10987250a562fac64b8c6b17b2011c9068c8905fe317418d87bb09021fcc37e8bf6841f1c6410384b307361c84294820f13b62c144e382ff0d060d144f38351137d2c1629484e716e1276e38c820709660e6c10985290e4a2d1c4ed82ff06420c6c5824c6b99822fac64b83a7192601ac294852b19c6337c9068c89097631ac0c689da99bf1c6439286bc998333040354ccf82123b12650c3a7195531de325847b1022447225ac5290a4e12d262dcc7f2336316a5fecce317fa32845f6847d2366337a5fecce3091211fc5ec91b319252f767438bd589c2139c4e94ba7966e13944e14ba18a52149c62c8ccf0c9a192c5ee406b80d62ff45d08c77174e12442548c7317aa1294325930118d52e9e38c87250d712e865fe847b00d62e9c6b284a5092212a45d08c591b3a2f648d08be29b3b309c2b48a0b18793596392871900d61ae26a3c64d06164794779866e97fb01ac3928719233a1ae2035c68917fa312c2bc83a70426081c10787250a4e0c1418182fd0d060c6c0a6851b03d6038c0678b811f6601ac46a4d4190ee156a66ec5691f81336e2f086429267253c4998960999f309c7ad8c58999b466c6014cc9894a449a662d21f1145330625790fe857715cc15d480b894e12bc64b406b901601aa62ecc6b04261c9418d8c5d090246d45e34ba98312108a480c64d12012e865d48035005e2e825d4cbd9005a2ea265ec27f01ba0242487c58b121d32ee0c68035232932de0c68fa6994f1c949344c8f9eb232aa646c58b0b6531c601a8fcc8ea300d43a846fd89763ca215dc5c30dfa0aec2ff4c6782121fe2630c5290a4e31847ac8cba989314a42938c671eb233725eecbdd182d25b64b68a26986f3184631841d18bd2f9e67391d89783011c5e04bdd9eb230f25e9c22d25112efe39187170c3a18645cdcb570d7125b695e8a1092d745dc4b5835112d92e1612a9263047e0904440860f917a23da2a6c54d252e0c6c389860e970717842f6855a96df17942fb85f896af1a1c33c855a963b1cfc58e453f86e614fa58ec5f31f46190a568c64d0aca1b7c2dc867110d63bc40948eec9597443c13b8c489417062466d49978266121422f4931817642e2491c76522292486115810c923f1cdc31949178f064d123d6c2850f5a4112035c213042e01aa48ac56b0bfd244e56589971332138c568491180ce470a2e6c0b10b9a0a8a486c0ff004d242e0fd819c920b0d6480240d381a647ea481c1a7044213f242dc44504563f6a000c001001a056a40bc81710b524062b48f388d5b12747c645a78caa127c7c445a58b1615b43568f050ca2172c2ad45378b4e14dc2d246d5805a3c5200cc0190da923fe00c8b1c8ceb006433a45e9803217a247ec01925b523de00c90a491df006474c48ed80322efa33bc0190ced179e00c85e68da3006436848eb80322dba0ddc019037523a600c8b8291cb006499848e3803241a206cc01901b10cc600c83308bbf00642ef45f9803217e2470c0192681210e00c884291bf00649a740d58032035246ec019245d236e00c919691b300648cc48d780323e2a46ac01925e1234e00c9226836300640d848d180324ac2467c0191b39233600c9292919700648e648c980324722463c0192129230600c90ea917f006487248bd80323592064c019019117ae00c85ea917700647d548b980323bfa458c0191d2922be00c8f429153006476348a780323b2244fc0191d7d009e00c80268ab700642ad4557a06e155a3d4c7a91e75226e27886b891330e848f080331fe91aa6354841885130834144489584422442297c4e70a5d1b8e30486e29127159c490489180660ed2360c35d19790cde19b86c0911f08b4498488d84524b92440c17b170921ce39d8b5690df000c5ee4853800630da416c003191920360018ccc8fff000c63847f58006333a3dac003196d1db60018cc48e0f000c653470580063322374c0191f7514be10d852e8dcf086c38346c18b8e3c7a178c69f05e11aa628983ee8d0306bc84e466981ee1e7a307c201073517666f6832d1ba11576192933a88b31a4c22c45578dd21c14373455384360cbc3e690ab106e06347a8454d8e3a1c541b0937f068914fe00c855c8a7b15a4017830b23da228a240c58b04fa3e4a1d7c4c5210d0eb601a856922350eae1a283410b9619a21d4c22d087e181c01142c989e2020a136c6a90d5e1cb20d0c0dd0edd05e629f85d882bf1a5c2cb40ef80321b4c36b934e81cb17d432140578442087c10e8952804b06240c68d1480471ce48c44019920a0064463802526f223da00cc01905523e1a00cc05702f2008c00c853d1122233448d890480af2414012c0190f6a1532011c0570032438c47b8739020609bc072853d07520eac6fd8dfd004601b413f8e072216226c428848117ce1e8c7e8402381ca0eac6fe83a91bf60ebc7018d07005e014c03e87630fd6214c8858e070d62382c24191d6803303bc11e8018803f1d0c7e5401984da03bc485850d0e460064448845302bd00661d688df01de09b4164890b0e86) (ReplayFast.packedGroup 6 0x436402d88b100b243e420290fb0a2e1de45378a7713ea29ec5398441128218d44438ee714c5276e90690fb04fe0fe425789db1cf239f420e8a6e84fb017413e90d893b712bc2028e8291f709fc47d49c78e4e1c6c35c49bf8d3249824cbc67700a9201e6fe8e03100e37fa47dc09111f643e248ec4bf06f124463088cda91f7101486c80590c6a43ec02d805d0962364c5258d7491630b2487d489994e629dc443c4e512f920668a988190ec91da609981cf00621da406045078a0e17241f745dd8b721772426d2d7129d21164b08b6308822df241cc031104f0c2c775480f8d9a070a077c38501de03923f7c3a30c96159404e80310b6e1fba1f5c1bb07d602ca405c1bd07e306e4013408d8ade1f3401e872507e2113c21d80ff01191f3630a927e8ef3145487d44d389a641c2228c4511e011d461a68aac8e5b03ec07884548e5345e496747258b3a4b0a2a6c2e706c21532390c299037a411c16c471981ca011c8f7470980ca018404b465b805e319a323c05304ee191a32cc4ab224d19462b08ed08c8f0624016807e85c7158417145fb80763a6a2c7c58f0e123fda2d2cf112289150e30a844d0f3e10dc9244047808e2442295c0470b4909b6023826c8a53011c2fd4527808e49da28ec047193513060238ce088ff011c9774409808e4a8a1e3c0470cb10ed60238650874f011c75c439b808e4d421bfc04723750dc60238370861f011c32d4149808e0522172c0471efd093602388868433011c7c74217808e22c2107c0471e09081e0238f30838f011c323413b808e04ea072c0470e59025e02382188113272427089c680d701ac0448a8109ca29fa044c4e7150d01ae4c0898309c2261202ac5f90d71011e0238725060a1c641cd86b8808f2f440448beb008e071c242803500aa0ed43f0881102661d44200852b00d64c9490682fd012e073c5da8bc518722eea04bc08906062fac0e38133008e12146408cbb18d102260238035038e04cc2428055076a1fac3b587e108020f6404b9325074201ac60989bf17920abc40c809b017e012c081808921f101560e38133008e121404b852b00d64c949068035041e0e842948527040e330c5ce8cb5083a03941da87510fc22d745ad8b5916be23ec260851500aa24745b1420797d6011c0e38485006a0ed43f5877d040e32fc2048c6e840f011c01a81c7090a0ed43f5877d0a5601ac992920d0e42102463680e5808e071c2428035076a1f8440887ed0e96083c25d841d01ca265a0e3c09718b20e9c61e40e58a8615040e34097842e025c0238569006a123c1dc87e101ca081c60b40e58fda1d2c295806b264a483410785290a4e0b7c7ac8c4919560ffc2b58c61049a469c4ed8bfb0b8612042c582eb0ab5025e0238569006a123c1dc87e10fda14ac0359325241a14a42938097042e0394103824d080245f2126c20f087a14a42938c61229a30dc20e8c8e840f47e402340e5812e011c2b48035091e0ee43f388470fd61df43f0812901ca193466e813110720b94338821b213d039602380e51ff5071e1ef800b078d039610b86df18b6174499280e504de083c21e80470762071c4228f4f0831025e3bc8207012e0c3c10b824c861f011c2b48035091e0ee43f38847264a01ac3388543101e3c5a126c0b50ba2083c21e804707621b7c62d81c7108a10620e3c2f51805025e11b80470ad200d424783b90fce211c3f5877d0fc204a4072851d0c9a33740988c5310720c3c172867104360dfc12681c72086226404b87cc840f081c10bd303008d081e023848f0ef211fc10380b50ba2083c21e87290e32190c107843d008e0ec45b58491083221146064207816a083c21e8217040e14ac312882688ff011c2b48035091e0ee43f388470fd61df43f081290cca14ac0359325241a083c23f880b11262134240830923ca318442289db999a30323bcc0470ad200d424783b90fca21643f5876b0a56083c04d8779055e189405f810312a926fe67483ff1985039603580e5264921365fc884517dd039687c827f01c9202e02385690cca1f9c42387eb0efa11fc655919b23f2317a072c20f087a1ca438c852b14ee29bc21f80e514f11fce13f8f9a88ff011c2478035029e0ec429384571e1a4a9425b91b8841f11fc107872197d6311223fc0470e3214a439286b909e611ec254849108fe2f7c5f18bed081a192c5d784b580663d6a23fc047006a011c1d88ba0841f011c1d8847f041e12ec3908c3d074e2ff425a8035174112d602383b1187a0e9c5fe91b3081a2ebc5f68fa109691c8623f820f0976331c02383a72366466c6698c6323f22f7a23fc47f0e4232a42068bba8e43451c035447f8e4201ac8a38c4b17e6011c2b18033016a11fc1dc87e30e9a44fc6364721808e01ac295920d19521fcc2068bbb07e6102c6528cb3013a1c8476147f3808e0ec45fe847d19411c860238567006601ac29587eb0fca1dac42c90f9055202fc8d78f208dfb017413e901c89670d74414447f808e0ec45fe847d19c60e9c5e0420f89be14a423f8b65008e0ec45fe847d19c60e9c5f184b318fe083c639447f8e32329a023cc270822309c20287290e32190c6138047082610144264047984e1c84202804719a63344665856508fe1bf46634721984e011c03587190e4a129487d86b688ff011c613840519a6192c03591471952))) (q (q (ReplayFast.packedGroup 6 0x7bc511904316453a8e4b6835d164f0d3c5934e99810e227c453814909b93a5e5318add04962bba669c33119a523f622988fc9d2b17d447d4bf7869e25ca370c7330dc214ca47ed2a711f5177e2d885df0e7e2fdc87788fd17b2093433a4e8da696162485683ce9d173e04906902a9d0f0bac45d4e83823a045c04b48fb91f63a06229864491f716c447d46458e86184c3224c5998b2039273fc74311f926764ce898e95ab2b5455c4c7584ce31d41324e7d958a143c5594e7b8c2e4c5a54bcaa3156e278c54b4e799f36048a73bc4df214e2b0a4c5c325063e262a735cac125062b12734c357154d2ac61a78ab09ccf0c94287499d933a0d444c64ad5a4862b52732c16102ca009a728cac906ba27e271fcab3064a2642561c99115862b126f1c6571175358646d831c946f10042e748e391c6358201cc039263e05aa4baca3b12ea0c8451b4a7395662ab456245df8bbe1a5c1be46138c22184c5394ddf8492099c10cc0090431376e55991b1158936ee58c83531429349e6dd82751a4d35166e58e131b52383c6a28e109b9f082405988a8977300cc5dc889095f30cfc0a382f294db29b41918af89b83236c8c34dbd8e663f7a6d6cd6d1b564c046dc40198e86412c00c85730d6d29464c28a6906422942527ca670642293a09dc13b02d5368e1258fe491b7236c09047858ac61e141d94da1807a4c6a0dec0b311c606f41bc4d9f9b9238046d38dff1a8a37f26cec6750e05362e009801b20da091a225c44b23c1362635b85770d79359654081b519a1358640583789a9335241568d60941700b45054d638802373a6a2c5bb014610748b091a699bf3e041e7801309e23b5a507c5cb0541281666f8a0f140a0d5450d4d41870e156c613830f24f134f65318aad14ed34d6531850f14ed33ee5318a770ea2296253fc74311fa43bc31f86b70c222d5a023c04714fe025a63ac54718e933ce67982b10556377a679ce6f055e376a677c2a1053e152400a824699d7372470482ad1bf133a617a831a99c7353470482b11bf1338675a92231a89283e1a6835b141d25ce4b5897299bf0d641af8353163d336e150829f0a9e4a42668ccd1167e0d5458a4cd38e7e1c0a668c35b069a2c9a666cbff055a313a665cd5b0562397a663c4131c191b6639f86d8998739746f892dd120133066e68d51055e38aa65fc5630abe38aa65ec57d0b0215fc1e98dac996b372470482af1a9932ce2e0879e99570c3c46f4c49984e0c6a61bcc49186d32a694d8378994f1d147a98f3f06c205d400a82031f6640c2249c493224d32961c482db05ae071c07c83388847123c2114ca1a22e1d7a64dc56b1911312e2b88b8086930d243698c4a992f1a641ee4c938da61b5c476416382c6009a640c71d1901323e39f918e837306e41bc4c898a5217fa640c5cf184d31fe06588a687d310641f4851a83730bd41a481bd0372235263bc5f70bca309a639c3e70f3d31be3a2839a98db1c2413246f98de21be2632cc65040649242a783a698d7309c0724c6996ae1ada633c06104d5318e2a88f8898c31cf41cd458d898a163249dc93b124d317e30b83890e8617e4072493b864224ea52ac32114a9317610c826a98b716fc369855a98b3362c350855a968f4d342794089811227445a384e51691022604484e709c62d3a494c2271251312e36b855a97932f2467d818d1a69312669e8ceb031a33ca622c4190a261bfa61ec4ff0dfd30e60a48f888df31be40724c379a7a33ba5a5d0c70dfd28d651a841896132d2c4ef83211611309e351869f0ab5305e34483bc8b9317240724c1386fa14548b5446f88d211bc2794ba7974e2cea606cda30a922e02601c65f0db52ff64578bba89a71304183406780ce134a543c5290bfe12fc5434bfb8b9a10625fcc3d123ea1334793809697ef1c6c395863e91a7234c1a34bf3805e158c91a4bef8bf21ada5f6d1fd23f52fae1a386d7175d2f8e5dd871d06f92f7e05483ab053d2f6680190f491c3082c10188e103d52f462ba91a8950f2a1c2ff4bc9832606246d04bc59a4a36247354bc18492002418783150a52156a5ddc683176f1cf43814bb585362ebe1208d40974309ac47188a9012d194e2b3865310f92e76278908696e31c7438986b695032dc45408a1096e30d6c1ac8a2696cb2d941ad835914592d965a6835f14292d7602f934b23892c168f5835906b627da543c5f9042d2a061af8b3e94ff13341e845a18ac61682092c233024929ce5ab900294df41f435d85730bf1279e09f802691f7114c93d8571248d221e2b393210bb506de0d386c3036d0bb61c282ed0812009a40cc27d21f11fbe25f8216842b081410a81248ef31de44a346359b26292a13ec27f21f612942578819087a18d413e803d21b21fbc00d858710861ae441cc74514952066208863504fa23ec87d8405197a20644f384a5110e392417a883893cf126487d4839831a36c46aa8e4f107237b24edc7150e46190a4cbc01d2591209e0c6882691630dac87348879c9a393c6aa8e131756391a3bcc779157d1fbe87d856f0b661d0c48889968c6b43ec252863504de101490690d900b622c487d8e0507f212643f74819895e43ea403c13110311fbe4038e008ef31104562463587f2276c13e88fb21f6483420884990826101431a8dbd1cf6358c73b8e810fde39fa31ad20d04fe) (ReplayFast.packedGroup 6 0x2962047c9f714c100e601c8cc9011d0a265e691f91829023e01d8289230618d404742618526098215fcfe71ef63ba2144c09102064c7c86a803909be0afc6068e09183235346fd856700660e8401d808f2306230402f805b1b26369c6fe82370b060fbc21e8e83089e112c15482450a0a1ac435986ab261e382c144865f0a0e37946ff864d0b6e40d48b645059b4e37ec019856711f60edc74b87eb0a1e1dac5af8ae522a645b4212444b80763d4c2fd90031cfa40546c58cb487df00ec60c810309be112c44986b3042a1aac987872501ca14141f749b186ea2f8a4c5c69b117d260604b82cf1b2525d64c5897491f700ec4728fd31d01112e7048d4d1bf6380470385670c522cf48d8844a811b3c447e190da807300e46d0808d0d76455460b46ff9c12380470389811bf11bf64d8845086ff0dac3b7403980720cee8718090824b36946d58d6d075a36e201ccc0d0072049487842158a9e15242d9403980720afc606931f06fe0cec37e86ff1ab2396c713803b145e15c48c1805b0b66020c6c9855111f61a2418284511f12085247dce271cba23ec2288f89171d23ee72e8e270ace11ec23c8ec305f61f9c8ad8df08c6b016c31a46ff981a0afc01c809106fe166419d86fd0dfd22a692684788dff292c85386ff0d12138237fca4b0d3610f435c8899174e1cbc9768325089e27544eb89cf0c0e464237ec039227a024219dc091023a040c98f90d5181a382460c8d4d1bf600cc37e8dfd25ce1f843f5803b145e43e42b8874b0ed6460c47282e5055216cc8b691531b4e153c6ff8dc923460a9c15a841b06761bfa37ec05f145d0dfe048810321aa0afc35d837f14961a6c01d82fd08a5138644c8089064a27544e884e113a50dfe7048d4d1bf600cc2b383b7060a0c0c2fd87eb1aea37e4154876b213508565c98d80824b49fc34384e8807300e40928585181a13a42b685b2824b43c401cc03901224c7c01d81248073024493991db042a4c7c86a82bf181a278c01d8a2f0ae2460c472805f06fe16cc6c9859d0dfa153c2a88a4b11f610648ac80391d7e22a24f1c09123b64c7c86a82bf0d763dbc01d85fb060610bc47289e3058528365c58a4a9363022403589b3064a0c7c27089b09317262c54e8323131d140e39583f30a36140c92249e5941a27944f54a0d89c62e524c0c6291419140e26485031d0521b602f91ee8dfb1a64041924b24e61bf235ac71d0e261ad237fc6ff22a104964608124900f3e246bf476991f628d237fc1c10dfd1d9e61e84188a7f25fc526832114c90cfe1a88a5c857f0244081931d05524de401d82b9011e460c025805f00b6364c15f8689060a0bf48938a4b1a9a37f46e48d751bf6379401983a3100d0afe208803b2306023c02d8d93263a02449bc82bf067e00e429f8a4b1832077c741433f857e0bec01d9183011e016c6c9931d057202449bc8103055211ec5258d4d1b92382c6fd8de5013615a401990fd017e1d9c43642bf8076460c047805b1b264c7415c82bf0aea4de40488103263e0aa46068307067e3b442d9855105e645e49678d7f0ed211464c0845115e60c8c4e847699a9a35d46fc87691c0522a64548a709da34c7401d9183011e016c6c9805f26f2400c0af8a4b1da22c2e7058d75091e37ea19fd31d057e0c1c01d9183011e016c6c9805f057215d49bc8091263e30341648b0b1daa16cc93f855105e60e140e3833f1d060ffc5258d9e9dab11ec801815f1da3292c6a68e0b1aea37ec2f480310c923d6a764c32513a13b1e8708a229d8b0d7458a4ebf9bf635d42428e029d7335347058dfb1f423792516ca09145a0d4450a4eaf840a07aa47fc67911fd3aae1be93269d4b152c2ff4e519ca22aca74ac8cf08713a0645e82da9b1b35440188d789a8742d4463426184c2156a6a0c44f0cd131966138842981b09f40484bd9840207aa077c74301dd282e2d88bd8890f121c50548d7859e31921d6c48f07591a9635288d6905320a460c46d38da63a925e8c2b7250d2be61108f5090330adc606408d811a2062390c2b917a103e607c87208cbf197c57c4219849208623fcc21d1a8508e601787f8814308e4050439f86b20e7a655cf1104c249621f4ca350cc60fa42ad4b0b896e0c1c89791791eb1224e6a68e011bf637f470488931bfd295623e848b1b19278e8a8841891f7106428583ee91532b8c59a89e315f91bf600a8f6288a722a418d427d91f603742298e9504fa23ec939812313b6190418e86fd00ba401c148803b117d293e3a18637195523f631b863b0b16350213ec8fd04fa09fc74049e186422c1a36ccb4d13c20c8458545f395fe27541908b3a84fb114c47d827d0be61b6233ac6750d71051e0a3809684fb09f406e88fa935f0c944b58a54905300241388ba4890329dc4148a6284fb23f413e8e951d0215c42408fb708a626ba4c0ca4f13012fde8b690611e412e6e2d4874311de2e6a4d7c74311f60b0c8ed8643117621dc86a92ae88a30c9418f89ae84fb114c74a8e8104fa276c17a83030ae2464c3a186b90c86232c4668a3484fb23ec13e874308a129b64fa8a7b06ba298a06cc37301b24ab24f9cda904e638624f8c9f313e1298653689cc94ab0c945fb89c093ef29544c449f3a5ee0d741a78a6093e327dc4f889f29d5341e41a34ea585de0d0a1c7c735071d07be5be8a231676)) (q (ReplayFast.packedGroup 6 0x1dbc0148c4b10420bfa18ed0ad079e472c2c8831c840f339c43e41c39a52081c0e18cfe86871dbc0148d151c0a189471383431cb209dc9008536868700a42d48b9b0aaa312c4108b8305ff36046ac8e271cb60ac470b830305ea330a103c27304e234ca0e1c27704e237120b4c985124e25a44c490bb12fd01ae2c58e70805300a403581690d120c0c0e1907d0d321a6c3a386fc838705a41818687170219e401487430d4e2e6c10381c319c2155c1c48cee838716a45c14169838600a2035c0290e8630643b781c30d1219e434383031d3605a418288bb0026005c17f907d1ede1a644db806b22ba2bcc52a8d271ce50bfe3a186a7173614a42ab84e283871dbc3a186bb0d723d4c41086950d32005c1f78f891b2a2bca044c97d14ee139c5384029930e22a401480890386321c79684e0838702240e18f771495070e17f8829011200a48788f6f11523a6c009883905fa05a4181868314be1a6435e874503861c844f98ccb04ee09cc67e41c38686070a52fc089130e22a41818ca30df920e641c89b694a70d6c1a689c0930f1a24454c0290d75070e50289f2824b006c0e187088053312c3168089024a1dbc7a98821002a005c014866d0ce6328c45482fd013e292a454cca313ca338418392dd130e0b9c22888a9097215162a284ec93cb38ac70682b11aa1261e8ea82a5042215546c982f2824b022417f876f06020c0c17a92dd0ce6049413886979a16346c67b89011a0919ce2b88c8c8cdb064c0c68cf68c6b155c5ab44319e7a09c409242f7a4f23bda03dc02f00f505a62bc8b80811318d40b482f70112275c33286890d0627444ec8bd5169e1a6421889c28c6b1aec0b4c1691896338c316c571042a18d448a416982d20bdc3b7830305ea35d46fd8e0b19ba37922abc5c70b96083a271ccf31a92359a267cbbb0e3a0f721c7c9d70bae276217bcd7302d30c140228f530d7502264ea80890d761a0c34482ff02d20bdc27185d70d321af43a28b53064a0c146b942f781121aec17b86bb0d0645548d48f9b060a0c0c61b838f0326063467a82ab19f10e3e5ca8d0285ef0c145e48d8e8323008423b416981121aec3418689237d02264ea862d05fe05a410a91bf122a2dec2eb819117920c940c9832301120c1417b419182d218b48df8b7b0bae085448a8599099e1a646c7830516f6175c35c87451a5606445bd8b3b06b60e3a267cc3116d10bde34c88a509d21ae4267874516a62bd42eb8f1105ce2f2417b8b1b06aa34b2044c323064a138c5e48305114a13a404487450736155a271c9e50bae2e442718b968c5b0f7434b92708aaf2c1c2718b0c82d30bfc34488a509d214540b483250646155c34488a509d205a41928323099e064c10a89150bae34620b4cb7b042a24540b4862d1b1d05a60b48f528c5b175c5be455796a631bc588453b8ce614ec33644cf96aa31bc58943ef88f2005c7a943919802001217fc62d14ee133c1f786bb0cca1a24341806b150a1a642eb86bd0e8a0bfc4bd839106b6155a17fc6830d122a142738193031a114417f8a6687df25f43168a77099e0854273889914e21a6434483dd0d7229ec48a87450bae2f24525816720ba3c4416f83ee899f2a0c4c3868909ca229427489c715121a641ee80e515221d145298a6b23e641748448f110722297c5978a8b05be1f4c0d78f2e85ff3c44267835b05fe33e2316c62d0d761994344868300d62a0c34c86bd0e8a29dc5428b4f12f6139c533462d8b3229dc4be822709ce226453c8a710d321cdc34483dd0d7229ec3a28a6306b618b25cac2ab1789058e0b4816296cb414442d882f03ee20947f04b518b023392567c697159d18b679987d510be175c840862c935b10fc4d64b4f9e661f5442f835b21b9020e347921d0105135e26b9086871f18b4385838e89af3c2c34784d509ae164c90e4b2b973209947fb826703024d2258cc6091e6d2b3e34a8b82945b175c8df446b895211aa4fdc8cf086523967518e9687e344cc1f883408f0b155475247258e4a28b45a6835716311da635487688e4b28b41ae834f1655116657a8b51169e116458d46ff887e4dd22c1cb65159e2adc1ae89fa83bb08245ec403980720e1c1c181a19496306201cc0390122068406e8c4a8343024413e80390236493c08c82e50342077402d80371f360c0418282fb072e460c18b931f21aa400c5b88be311ca206452583430dfd068604880390342160a2fdcb951c0d160e01c809101ba00e40488119073a00e4625809104fa00e4927805b00be046c01b918301b63e6c2fd8d932006292c3928dfb1b4e37f46ba8e011c0e38248b98ec70b06055431487848a7f2944529843f0a7d07963148d8483c307940f08096981b1c8c6404147806a3f3a0a1c143028d2e563148e0897271c9c38d86b6971b15cc29486eb0bfd27964f28b8c950b2a142738988971f1cf435b49cb938a272c21f89c8945738146fd848b1ae917262e285c8945328ac49b844514512bce61589d094bb233c2ce4a4d89fe35fa517c4ff08e527de6c68035006634ea33bc6772005278e65590da93a745ec89d861d0cd126de1cd8c5c8cff19fc10b42318e8a08c247dc3870d3614a2449c70b2079197e39e8bee8c6b17e41ee4507870e31aa282c325063e26da225d295218d0cee25f852680730cec01c43ef92fa29dc4fa8a7b0aa6) (ReplayFast.packedGroup 6 0xfd40c745b580264d6a238c47124fa16d2407c71d0e461c9c62c47298e5244ba2edc8870bb51da613382190d9e0924004826704ca31b410c801b003a203a3a8ccfb14791d1e3688508890329b4240469795aa1a5c5aa835f142d1a5e1ad835914651a1611589308caf16e42db8de08c1b2c845b487511669178e6d588a31c3d14a645787028a0b353c70981091a11138e00b920e890f158424344e199a22acc55483511591134e5408e5081ab0354269809f0e861a6c35b86571b26084435e8201041242b41c384e111f615cc00c88bb0ab6057c226804689c31d0c34d86b70cae1af4475868509e5134e26980d50502292c7038dfb1a0e369c9898b5089a71d0c06a8a7f0e8e0c0c56786b688630f6477443cb879613ca1dacb0514790eb659f89d906422c0a0b4c16913310cf619e832506462ba219ec9b9063e26a2126c945127e0d4449e41a1867a13820bec999155a263a0b4cab906422a92070d25f132103560b48d93070e42b43a180d50d361ae427992c5013e16b417382eb11be22ec12685c90736172c070817d0a2e0de2070c17f13120344070417d82d20e1c06a90ad0e861a6c35c84f308f6027c17588df11f617242d688bb0c860e6c2e5817d049a0b9c96285b10bc618940d08b810a2e338430641a188622e0475a850482fb189446a840d196903562d485b10e861ac40be80290c6e0ed406a416982d20e0c2d881a082d316c40b48a4b07590fbe49d893e875b0fbc2d6827d0b520eb431c85b10c7a05f40e386d10d56085c07786b102d2189426984e305520dcc28d83f3092214a2271cca5141e32d441c44d387de16b42d483ad0c7216c431e817d038e1b44355821701de1ac43a1862519c6134c12182c30b96237c1e386a709c6058449391510a5337ec7058e0309062352271c5b102fa12a428d44319b5209c468443ef881a0eb20c0c18112d10eb61d685f502d20eb41f486370b621d0c27186ab0d6214a446f8a4f078e292c6fd8e0b1d72120c70143e98b623e6a1d6c1690b620eb4525827d0b621d0c99f8431163a05f435887ab13b616b42d483ef06e60bd446683e887df09f42d887430c863c0499f8431163a05f41618243188a16b445d86b10b620fbc17788cb1cea0c1a218c83914962fec65a43ad8b5a1d0c32188bb0b624cfc0b48c4b163a0af41d68c4b01c6292c1f7cda711ca37e21d6cc4b06ca206436941698b621d0c2f1827d0c4a1d1c9bc8f3f1eee494c1b084e304061aac3588efb0d2e18e431e80e5141e103441082f507de05a47f5860d11de346c68283ad19ed05a613e8f3d086225cc0c4844d02d10fbe2d8827d196a0fba34bc7430b624de427186b10d561d1c92985ad04fa1da431b852911be293c32483c7082e20844c98d7f0d2e36b41388941130225f24c9cc431d711da63218f010c22312c7a982f5002a1da24c4c2110486373a269cf531042005c26940e181c222fa466c8cd0c8524066be8ded1202393a4c3cd51055e37324c0c18912ff34ec0848d7c92e736146b882af1a751da63b488ca92d735346e482ab1bf125a607f92c691ab37ec6838e091b2237fa463c5b9193121364268b3a910f3c641db46a7861e0ed4183462d860e050c46a45a194762ab45204179876e05e42d045e389be1a9c2f18281110d178e26f85b10c5a178c5cd48878c5a178c53746a789be05f42d8828086ab294c4e68355137105f60be90ef20f916d61e38470879f185c6a1417d805239fc0be8249110e002431c85b50c6a1a9c035824305fa231c93c417d879e05f2477cd0b04e236aa1e7c74300524de41e78a4a910f16b473f8743267e276c3218ef724f2378c35c45b58e86229435c839b11de25a4133417d9c0a1d0c0be88990d321ae4344808882fb1d0c5cd86110c8610140be43cf8d36027c17e86b882fb37ec70488290e862e6c3088643005215542da85ad1cfe189415483cf110e1a9c344820f115a1b440be43cf973616d43a1862500520aa41e788878d721a64456847b110d0f3e4148b9b0c2216b4344820f0da211341e748c78c2e42d4463406980d2210a4b4c29300d5231e45f8021118d249e30b88f69227255c5b4844116b122b65ee8af2915715bc88043cf879e4cd44df48a992d625cc4e6834f138120e67f589751a0d049600e81248dfb264418280248a0b38fc51e408f94c2141404740259ae619b401246db9ae625f2270c5cb0db50c762eb8b6c840f29e42eb8a7a83874d2c18e406780ce10ea014c029147a081c8aa8f6f21e218b462080290386091c00989b70e8a13844c8462d840e00a435d86891cd5138e271862c8c1b22ac52088ad13da290c51c860d15f1138e10380290d7641f434486991225081e10386fd09c6438c6258571242e16cc2c58d932421138e103802909c51bf6103862d805209f4271cfeb1a29009670280251b01138655983251bb50a964cc89931335081e0148ac31cd61a6434486b90e860a941038c4b0ae216cc2c49349242e0fbe7f58d06854b00a4735868915861a6435c8743042a1d144e3858b1656020c73b8e8d20ba060c7f390a1054a02bc4c0844f0a2e08d21a1c0ff20390bfe6ee8e00840f1a6485686b90e8a25d2014c02906860fbc35d91550d060bfc8d4876f1a2a381472c82771c4e158c67282070afe36cc17e90391c690bfe3b78b81060a0bfa1f7c3430c5a))))) (q (q (q (ReplayFast.packedGroup 6 0x2824465454f807e0af415b824505f614e41f880e3073200e418282c10a9e19c450488a913e2221c1928d051a020cb458f4a09857a0b0418282fb0a7200fc45080d108a519c607182a90ce200fc74785b5131519c670e8e1b0aca379c3268dcb08f644b4338454f807e0af415b824505f614e41f880e307320c2418282c10dba1a6c229845b08f6153c23d8de71c363874209856521fa45d4706454f807228221f8cee107e223c21ccc399072e153c1008c488a734de417d82b7057a0aa42009285149614e2504c9f1110e2a1a1ccc39914120bec38a927898d31d0c35c4c61881a1902524c41301a912b625691268b9f13a445286bb0b9e17e433188ec8bbb02d4209840106021dd41438c23060a105c60e8c55182a2ffc6278c2d0ad20cb436f85dc93df00241c283870706305460e830b13de29220d7c1af21211e5613a879522bd1cae39587170e4618dc64d4c5b84fa0eb407085d724652fb613e838f871e264254bcbed242e2a5a354c0e30d51311607e90c697a710cc169843492f71acc3558c9a8dff09f437f897a94d706ec23b421f8436087c4c74a698b72176a405c80b1ef92996303843f17a5272e13e89ca8dff29ac5348a65044e1bfa621c2eb0d3d085e2e59221042e1b440d08c48980f192c6034c418d06334a61ec52917c530e661c8411172d30e62fa827d173530de2fa876e947728ec3f3481b88160b0a261c27b191911260e789f885e3450418c41a98352112209bc81b03fa04dc2614261848a090c14882f104c1274e4e9808a986b036c5f54c318d8a0d5c7ee49df813a3be48309056934b08f401c45298e7a16ac2d78528925f277c49789a520ee2772450c715114130ae1068eae900b0cc44024c178386436a033c21100cd176e31485da8cff0924004867e8e1b388c727870d1aa9297e6498a5e9803318436486cb11da07b25fdc32507252fe601c802897eb2dec8d88b3c97d700e40914bbf977e10e2146c5b905190f061e0905297bb48c43714bd98dc63fe485e46758e7a2dbc2f2867497ab09f459e47f184fa1fc25e4c27d16f52bee13e91731fe60c8457d827d22e60c8457f4bb5880219a2232c46507a92e8e13f8038973f036c1bc4b9b812200a25cbc27b04fe03525cacac7128e1114562411fa42e047c07a851c97234bf4715407d80fa3e0c8a44b5ba34a2d6a5c6c2a3053e172c9024a9782c2059454b4b8392de0d744e146b59e461ad45b78bb6938f4c9c8d489c696ab2b1490a8ab296a72cf45128b770d822dfa152c27d05492d462648c3883430c3c0d080e4957b39a455e4b4f8aca157c7304b2f8b02094a2d1d2130b452a5e46089308e071c5c38f8702947f2a5c51f4b27966a3acc5b44b1d8a8e2e02144c28918a92c6e30d8b56962709dc6fd47918f222da2588cbf51e212c36008880107bd2c1e7e9921b119d2ad63038ab4960b2cf45568b7a96072df45568b3e95eb2b045718b2116d63adc5b64acd959a2ab455b4af394462ab450844dd901e1372543ca871a312b565cf8ad51d3e159474e4ad58abe158475049299dc224a2568c565174501ee03d802f211d28e651c91a8959f15a47894aa98e3a1c4c5c649c994462dec5ba8b3b16461b1c65849298da6156a064c0c9242d223e447892892a7223c4e4822312a52726447892913912a463998534950f34046848d1b150e3412544ce2315123922547c255214524a61158928951738542418e1c85af3fa463382d69513122c6be477184c622fa085c2290ee2042a2cbc0e50b2e1b423a3c7470a35221e44388a8936726cc98a446b84e6194209ec13d08d52a1e1568ad091af082c46b42d38b8e0b4a0dec01b03792a1613e8a869507017c5fc41778e6e05da3fcc3810ff1299e2c48cde803300643204a618e8a2fba52fc69b18d129565da8bea94a7122c65d4a4f891632da521c73d1b3928ee423853a94130e6488f8396928b0e641cb871721e5125e24b894491f7082410888fa85bb0d3450440c5818a084416e49158b822452386c70d1c8d24064808e2291df37ec6a68dc91a0e382c4778e009473170c6b790409467052c6bf42d385a6492234fc5510d3e49e2510c8bd05b127ce24192a493db42d412f8723108517662ec8e128a73380c6fc8dc91bfe14e46f2480f8e2a203a29ec2710a79271e62d834691b3309c46c445988b22d221eac79f086a18741ea49c194462884272896e92671a3c774893287e31b4c1f882630ab503fe21b8ff701fd21fe07d88cf0f3d0e460c58390802f005c43f49b98ac630d24dbc0fb08711d1e0dd87469353009c07d8c7287a30f448a248b9824a09a21e8cfe7117103f699980fd02020f4245cc8b92696151c8f84993a29a34021c8c39100fd26263858fec9303123c711496d91723fda4b4c9310b69258e2fe88d481ff10d421980ff260925162628474927f13147de48b99fce4d2c45c932b05a924f604d856304711e463c88b348dd31ba416c48d592da2354762832b06ae25b249dcb3d16fe0d74512493796fe2df421f8b6292673fdc132931700c210ea486c94114f2111453b48ef8ad223ba07dc0fb121924c60f181df012d249e4a8896306ba24da47dc0b3114d23be04d865a91d70f1c7c648e5935601dc4a648d5964e2cfa466c2111d29232e45489f1110f01dc499483993a229c403b8956867f2a3c19f8a68831f) (q (ReplayFast.packedGroup 6 0x37e2143c0090226083415490e30b3203dc07a834b06020a1c35587ef173d0a1e13e8025138645cc4eb89d517b2268a106c00904fa0aa40208247022603dc07a81150422080c10583ab22e20d2464983370602071c012917317da3932102c1130552010412385ab0501051e154811301ee045410181471d164a841408b1c828f104c07a82a901e2084410180f300820bf4176829f05ea0e5c460814b13ce04ac08a8d7f028e100428a80db150235120a3cae305520a7c59082851b9637346eb8d7106a6159c0a341eb97c245fa061c3a5013a1d3a004cc190012030c38d872719921ae2004c009188e030c2b78049181d00260048c1505fa002460a82fb179a44c461d80c318aa158460388710ef60bd460e916f08262ec2004c0c30012440c146400980120c2c0f58bcd040a00220f5c59901861c6c3938d88818700241c283870706308c0618c1903d60a1c5d88c150bba1dd41858bcd17fe08345b28c55060630741968ae9047a2a6c666835b0df62bb2106c03903d62ec42ee8bcd001230641438c150616030c102c2730b3209241c3828112ee2e920f5c2ab18aa0c140048c190556315417e82a1016a030c1398205041a0c0c0f583f105110aae61180331832030c2b1800905c611ac60a885122620bec3d1839907710a8615080b5183200241c28205041a0e1c1c182fd06060c1460a81eb183a1edc1858a03069a2802150c0c3051b16645c94289816a08141068a3881870a341448c2300120e141c38389188e30745ff9151185a030c820912905420a7c6278bb10aaa00841798c1505560c2c60c42ab85620e141c3838315362a741a7835113bd030e1c4838522a230b460e8c2300120aa415585dd176200cc04e8829038a030c3b2876b02521fb442e82fb17ca305460c8c4f061616dc9aa8eef178e13d462a84a3187520a61558c19174620a417d83f1847a27ba155c2ab174630645e68ba5105206240048ba500a230746118385070622a42fe83f1189d0aae0718c2a851b0a241c28205041a0e0c14689cf188e307462782ab058207ac4b142ab983a2f3460c8385070643e45d28189225614e496c82ab0a3227e2155cc4f183a0aac20b8bb0939f0a2417d8009070a0e1c60e8c15065a30641858aea851b0a0c14485d1051a1774670830505f6307462a89cf182928e60f589f90f6f28e45e6428d85122f3460e8c19051a3054898828705fa30ec5d58c54851b0a0c2e88c1d199a00241c28387065a0c2c0988a9b05c20b0c3db8ed308020a34616428986020bd4611830305112d962478d468b47014401785630b02168a5a5c13102ad0e46016839085ef162c17b469f9176185c34f8e7a965b13148ae4b1f84ee452221ac0fb08692bc66ae81091c99299e01a848f14cd2b3e15885b7013a3bbc8308b2c9587393c0848d5e851b0ab419680a3051929be0188a6e950f37b46e88e4d139e393a537c02d006a33c2533cacf23ad28e60e78c1c80fb014c03e44b5891212d2507cf7b0b9a07045a549cf8dbe15942dc8ea710aa3bc4094864d1dd91eb64c889a3139e27644b787ad13751476580854d1649019e2e6851d141e4a3403380e493c71a6456142cd8c120b32473cd071bf637f470388e723b126be1388d6c8d8f30e453741af8d8e06ba203c563080d254e1128bfa911f15bc53340678e46019a436c88f12a5060e13e81828a0721b428141bd802a06f20bbc22b02ed05e62af8178915f11145b243eb80360faa405c38b135d1d9e4f190ac8e430f8c6a046f3905e3d2441d83810f160b340b690648dd7070c85341b1836247f2350c69b11a119d62d8861288b7089c2738f5084330dc433a41838306086422d85c397461aea22dc40b24b50cee21f8af0857712a422d41838e4217f4940912106761bdc2e187230d42060a10cc7210ae6170c10c867b0ab508662fe85730aa21bcc3758219033a0aec17e8a3885930a04014419d81ea3a020cdc8cf0cd10656540880b140d060e2fb88af18b101765c089a5150e09f48b9843d174601b434c805d0072438c13780871fe62bec6248183032a136c26f8e071bf62c7c6fe85630fae442c3bf885103361e8c83a4195807202145d1827d1d560f4a0c1cafb04fa3fcc8b982251c0e37ec7048b1f0c521f5c58085370efe05cc428819d032a1e8c3ef405d80722a1c0e1818305922c44856805d182e1a6418d814b1702269421e808724ce227c46080cb07d61d9c82e90409703449c01e8a87174613c45c04c4998fe49ca543ca8721c62bec34d843d0072021c46880cb24e64b025c0d1551d9e3b5a5adc26f00712a1e13e90e31fe62e8c036827d22e608945ad8a8720321dfc3eb8b1f993a3ccc5bd4a8789be3b3c456491f9a2e04247254773821e1dcc48f4a0993aa24ac22289d693e32cec2228b3c933b428c2ca90c6898715c426148cb915e071a453c27703263e12443c1c700511fa620d87e88ce309e401c45cf87e63ba21cccc831799079e3618dbc82d7084418d8c668157229c26e403f807e0e640f384e3015612a40b540ab8732079c18282fb0b9e090484c9285082e02aa2e7cf65005102ae0558bd10b9e2e022a7c45b2131151e2a3824104d114e61aa899c873308f41cc447d9c2a385c7068da91c3211f42c089b887e3159c45943998a9e00fc15e82b7048a0bec29c83f101c60e6401c8df91a0e) (ReplayFast.packedGroup 6 0x471491d921900ba2374195889f1b62393c6f68e31025641ac3cb825084af031c1c5843d053e1e4426f86bb09d2405412a8257121d0a7e21e8b85200a1a8214dcaa306422652069c0d3045e031c07a829b24763da421e900516d10a6e07a8279240d03e626f8f9e81a703d40da829b04ae0d9c07c80d285370d9c80a861b0c3e0a7a063c38b0696031c80a86a70c3e186c2c1829b053f06d45d7429b970a0e2c2c1822f01ea48ec7b4843d053d031e1a580f504b2095c14d8359018e09e48f34359845e39942a140d3845e399406983070286009a14dc38b0b060b74367834b1116060c14d8a4285bb0e2c555835905b91a9e07a901505aa060c38146a393a20c8457e46a193c227721b2c36526d119062eb8fec8433438c59a400980120862033c00900cd085e00482168277002409d4635801225ea316c009119518960048a96823f002408f45dd80122d42238c00908e1068600481a08b2f00242cb45c9801222e22b7c00911d5155e00489688a8f00244984543801218b2295c0090d4d049600481248a53002431a41438012050a293c009191113060048aa883c300240f044a38012172223fc0091d3111ae0048e82808f0024023441580121be2204c00918b90fc6004870887af002438c43c780122e821d9c00915090eae0048a8284db002413643a78012149a0e3c009038d0e6600484c0872f002423f4389801210221c3c009078d0dc60048370861f0024187414980120522172c00905c9083e004820e81cb002407240978012025a151c44515590a7e6688e6b01c239f2054c1b5085d024e0048387056e0bf405483030502328c60282a30b9609b40498b8d0536095c20980a90082009c09583050606009429c8d771c2e37e45298e0c81270adc054830305fa024c14f81c10a35024e0048387056e010404980a90502301415185cb04da060c1818ca30d420c1414d834f1c362fb462d8bc485470a8c12c8b56870f00241c3856d1e990b4600482d10a550e1e2ab867911d90e1611091cf1e8a075a1c1c05311650d5656380bb14490d3e50289f915622af21a6c1891aed0d2645e900e8683164c3b8432d935e33da18bcd1903123612179c009110d0bb62788b10854313c434c90b2851b3e744ce85cc85130a2468c82a105190a26176827d12ae0a2468885f50bc2105c20883ff19da342c68788910fc21fb45b489130882150c4c942ed851234445b584170246255c174c44516d10a8614482a116da344468c82ed16d60ba45b442ed9a320a2431286410086342c79583b3172e1f946258f4f10b20aa476e8d0085d311142eb895701ba2b02146c5d105123444091895716d2244c2228b6b0e863c02144c289051a102c0e28d19080a10341f9851b1a1633b468784f5112202742db92e885132da4144840d19d90a262058d19051a1b7421e840507e60a246858d0f12ae00cc2db8f17056240148678b34854334441748a1f01b60a82174cd110557002405a8b69054209f406e907924ea4594560851123022d9c11981a71f8a2cd2150cb6912ae244c2228b6b0be21cfc780428d8816346450f843d16d2101420683f30a32342c7958ced1a1e2db41d9809d0fc22ee43f6822b22d240048284289880a10341f9840b1a1633b46878d19006602ec8f4420d96b6083210fc491259d0836106931304ee09c46da420d99fa345c139931284170ac477741d1a18e17345e941959746048a09fc40d103504562c087948007104c101839d0005039e13e92548007084417a82bd0006312c13d8317028e044c13d826f0206038403ecda71a0e382495b8dfa80070c0c15e8003028e044c07a811515aa039c03e82811032438c4ba8e011aea341c7048dc91c0e37ec0168a6880fb039c15e80411182044c07a8115020601f2073c04101e603c44c540038602037402088c1028e0c1409f80f5022a03c410590c300062a1c70940038406051c1cb80411182058407a820b027e0eac503800313f2087c0a7811301ce09f405a8df91a12306c0ca81a503a21e043c187570faa061c4cd9011131d06561018147072e0104460816101ea082c09f83ab140e084413e8aaf131a2a9c75d8321189609ec18b8a9a828f0844081811501ea044c15480411182051c0ca807d05d22e2a102ce4b0afe38c203ec00906060a1c0958203041631d446b83a7228a09bc2be830105ea01f468c8d171a22343468d8d051a022d3c2dc83a3082a08ec657407d88262b54102820d00fa35e46c292b51af508367318e39256a38b203ec02d00fa123c8fc8ba91bc901f603e8e1e840b39846c18df323f238a20cac2a9028e0a1c02088c101e6044c07b80f5022a03c4101827d020608141cb81951c2634246fc8ebb041a48a2143c27b1895083670c8ebb1bf209dc020854705d222fc7888c0d0d460f5c1fe8e0f17e638320cac2030552051c1cb80f50082230410280f301b60652102c20b17be0ba446b4147855203d4078820b028e081418190c319d60aa402082051d36044c140820306060e5c4608881028e082c18280f501e2430c1a0820d0d62133c0128354841b36a46848d771bce062418589aa840b0104460888101e6044c07b82050af609042b890e31496341c7038dfb262632f46724205855201044608881028e044c07b80f5048e0a0410290e3041a0a1c183852902c228143d68e1b18b6))) (q (q (ReplayFast.packedGroup 6 0xcdc460834b060204ac4fb82d512e63cf465a818925fe328403c42d581c22d5214cc7230e2e161413e857105f21ae426f930f047a435c25f8527174647f418d8405087a1c7c30085990532188c2e38ca919c20d1c27f834f0a3d0a6611e826f0e2e435c25f872304fa149c11f921723fa040c30d80f505aa22f414c8baf25160d3c8f78e0f1c36342495a8e0c85331c7c39182f5123a198c14c858d257211bc013450992f20c84523431b84fa130a17cc52517461ac420686890d0618642e385bd0b8a1c5c86b871f0e4647f490b85430a36142418d82f91ee60c0c21e813f19c20d3c98642f985f21ca218dc31b0dd611d22a1c3030c4914962c28b568a472ae45ee8a988a432f7455c451f95a62ab455d44ff93f225c46cb8ab913323ffc4fe802306421a5c77e8aa480d3006c03444f9a44203e2275c16b1fd1136e12f898a8033006463044958d6e2dc434d8dde87330e64183447380b210ea172c4b1115500de01b91ff151a21941728997004d119e766933688bb42846cc41bf837e1bca09bc1bf026d10960df87f887d306fc66c43c7837e1e3a1e2c1bf0f1907f60df81fc875306fc3ab4359837e1e2a1a4c1bf0e210cd67008d7d040a3444718910d09f2302218ec67b0d16233a167cdfb1c16299c6ba41798c5200bc0bc42b3859e0f1a155c80507350a7e41c8288841f35fc96e84c908e507a60f482ba83eb109443a41598e6e07d491f40e781ce1de200cc15900321ac461c4019881e083c00c4257892a4572107c67902b3103c0ac41e183c20de20acc3e920060562105c589137e111a0dfc1bf10a507e624a8b2c83e723242b681f90ab506fe20685210a3e2dd466a82b30a16147c5b481f308160fcc28f81bf02aa27520dfc1bf04162ecc5ed8be90ace4d7a0dfc305037d07ce0df81f3060a21ba0f9c20b05561fd42b381bf041e1db45d985210936095c382848b053e07cc3da425785561fd418e880d04ae1c1c0df820f0eda126c1058655076213148ac841884af2ecc105803304ad0c760df820b063a122c3588704863b06fc2b6820f0eda126c5d9820b05561fd42b386550a4a148414f87b50f4245640a2846707ca203c2ad86b10b12136a155c1bf04162ecc291851f063a20341ff87b50d624d7438287ff0ffa122c155431d8416158c5d983ff26be1ed2107cbb30416121422e8813102a1fec3f38ec30fea4d741ff87b48417335428f81bf041e082c5eb8bb31446073c1818c78841f1014107882c8567147c511420f837e12bc893420b984a440c0df41f98b7e083a0dfc853037e10345d941f389fe2d9a0dfc85318ae0acc0df81f30aca0a7c1f98c2e83e7101461241bf837e0acc62b81f303f2101410583f31915082e29285b722d21fb442a8301041631e20fcc1f303f212342028bd683f3101464a41f38aca12241f9937c837f101461281f318ae0acc2b2803326c2123c0df81f9179d06fe0df831d0a321494290851f07e6113c2888cb912ca28c405d8ee4863b147c5be41f988f613cc26481f9008a39d20dfc5250a42147c0df8b8883f305042a381f902ca03ea0fcc5250a42147c2898b8683e7149428f8b5f18ae0acc20283f3089e113466a851f03e6288c56285d70176259a0f9c6df0aca07cc1b58c7926be31ea0f9c2a90dbe309424781f317b60c0463d41f38a4a07e40f9851f013a45a4400876b20ae07543c187d520a62cea159c2b318a1095e12b8f5c862312a41c3856f26ca131c28080e485671044159840b10590ace9b78c570ad24d7c9b842ab831a208c275429fa6ba1fdc8ee42598ad2475c7ad87e30a82212a12bcf25078909562e581c681f3145c28980f8845b27641928b3e843309bc7cd8e4c828f09f457b827d064a0c7c4da40d388ae13ea049cddf041901f6571809301a601f207cc2ed09e5034e4458183187e09f426189b080fb024c03e80d304322da44e8873b01ea00e495689530fb620dc5b68a1f239e10f406e8bea81a701f4538409380fa024c53840c7828e049a049c27d16d608640638ec90125031e116822513b9024e13e821925ca1f644318ac115c62da4049916516b2143c30383a909be22b47c885990d32302c5b6409396d24b943ea885f0c42024c5b686211a823f9c0c18f7b0d9e0da45dd409386b6432c3908b6680fb0864571823d00fa024c07a827d16d6274464e87d70f7e2e1457e817306222b04063861f1635031e13e8b6b201e40540c182591c1219fc18e40938716024c5c2829b06b61a0c36c409381a6024c0639318812719e4343868301260d22069c0f50cf21a1c13c8e80818f09f492b866507160a6c3508b09217a1a0c3ed87d5106e217c6cd90dd237d01f611e8ae30432031c12b807d032a034c5c286a101f21aea069c12301a6428c02e8e0081a709e4091407d84322b8c11e829f018e034c12b807d04aa096483c82b31fce4284155833514a90ace13e86a322ca3802155d079016a0e2c4b8827d02063f9c850828303060aac3508b09053642f48b887db0faa20dc3d38d9b145a0aca155c43707fa106c05a838d1c02341c7048dfb0fb6194c3c38a1f16d22b047f882ab0bae335c5bc407d9e820e2c07a826f2146405416a923b0502474443c87230e3e060c740804105de198c95f81030086240457d807c853f0864571823d04ae03d41378085010e046413c90a3202a) (ReplayFast.packedGroup 6 0x4c4711829d0ac6267c66e84851c9211ec7278e470caa013c184815d070638c20aec93f098a45148ac8436809f37b40988e230312337472783031c2600b4619804d02ae3c1c3f391d8809b062401681cd0392073c026875f0f860c9a026c07f0102013402783c6800337b4098826f06160004688802d0312014426d936c800337b401d827f1c9600040ae83031c9d05765b28d471c4611ec8924001829e0c1c2cc8249050237b4185826f059e0574724818d064e1f043e28edb0ef60004597415d8b32092414082cf1c2616046f6830b026209bc2bb84a71c46158c01a8cc51c620bc411e8aa302ba093c16282d30f760b8419585d91b32336a169c03522690576098879d0f361dec3dc815d06a60b82167c57904f236c4700827f04de00ec16785771c46121472383031c46392c2b18ded061604c42c088491bda160476d812911462cbc12782e11c62012c162832b0bb213148a889d2859f11ec0a783bd1511063e0c78438857728cc183414392ae2da459a902d16d500262fb85e50dde1bdc00485070df6050c831865e828717dc2f280090d4a1b7437d81950bfa17c4288851507fe105c208840b001217dc2f286ef0dee141c0a18c7704b60aec1ea821111b10aee4aa84710e19050e54792672116495c4aa82d3072e1c32004c7010e8200242fb85e50df6197a004c6f70dde00243778599032a17c40a185d109be071c15d85f30a5a48a215dc6010a3217c42fe85d1172a17cc914889d126a3ee44a741958dee1bec15d8515082e102c0ca8b4685771bdc37786fb00121aea130c6091525050e37d86f7028617942fb8bee80af4acc02b8a168287102c36e86fb0dee1bbc1b8856b0822050c2f2855b0c920b3a0a1cb6f0be2105c1d381430c4238040ca895482871bdc377870116de0e9c0048519082e1bec2fe8515082216d415d90bf097e42a44b588ee8227227c089814284bf097c130426b893e449a0bdc31300ca162c13d826b02f6162c135901d0ae2090c1e78c8c86270cb403282110b16130c2d8901d04d60c4c21985b11ea6005430b8fe90d620c1c19c81c68867019426185b105ae4072196c0650422162c13d901d04d6130c7f4826110410c6623a90ad225d0bfe80289a717ba27aa16ecd7d1c02392c6888e4f090e391a093c003024d0a2616e8dba83d74aac0bd80c881a300e4068857101aa147c024912713b61a248a18c6881a315c4068905f032903462b885b30b1210cc10a85f9093207ac1448f4f18964de406884011b3d03460208a4b01a2210a144c03924fe0bfc18c8a09004a1ac40128289038d0c6667b897f065a2502144c1891a36342c247930123f20a243258d0509e20c6468942ff85fe35d46fd892b004a1ac40e38e0b091e4c048fc89570c9637942788e03063314047ac41eb8072053c01f830105f60c14651831914960bfc6a68e0b1bf63794495895f129e2534326873902e612d40f544998072388c7008d111c6236c4138897d128206246be803f05f60c14561853d1bd910ce01c85710b66162410a85f9224e104c0ca8cc909320fe426a843312aa38046888db11c9209c444c451f986e035227fc4e900d510ce3e6843289f31d6c26dcedb02522f2c8584479880a0352092c12504d50d267f58d0885af0d242d485b105ae1a6c63485291fd23cd417e816a85af0d242d685a90b62185c13e82d70a52229462f829317350d263a18fcb05e717843634083a14e020a175c22b0ee50b6623c8f8885670d74802429d8ac6293a0eec6270f620d220d0d111023d05660aa815882ff123c7144167881619120b2c5b1007213fc06a858b04fa05945cd86ab02ce16b42d8803909fe03540bf88bb05d61a7a0bfc5b102ca00e427f80d50b1605fc13480131ea505fe13e85b1007213fc06a858b0b5a1d0c1cd86d102ca2e6c355851902fe2f040d087ab05b2103417a88e082ff16c413e8165173600e427f80d50b1613e45c5416582ca16b43a181610b6200e427f80d50b1614640bf869b09b60e6c36882f304be0a7414882b30342037c5c582b503b90a763a1839b0d3616b42c585b105b205ac5e0829d0f550bce34d85b105e60bda26dc5b1007213fc06a86170c2a184431b93050c72006c35441658b5a16c401c84ff01aa1464100816502fe2e2c74382f38d3616b43a1858b07362f0436887ab03420a76206821786e60b0a0bfc5ad0e8605842d8803909fe03542c582671cf601ac14983730a56156a0b2c5b1007213fc06a858b04fa2e6c355816502cf099c73d806b0cba0bcc07790ae82cb16c413e8b9b040200e427f80d51716059428b84f282cb0bac2d687430b1616c445d88df07361b442e5896d05d905862d8803909fe03542c5816702c205942f5817f268e48742ab417f82ca16c401c84ff01aa162c0b081670e8616b413e869b0a3e2e6c0bf861709b61ba4072829d042e1d9c279417f8b6200e427f80d502ca162c0b085eb02ce09a40bf85568a3f05940b085b1079e0bec17b44ff8a2e449a237c9b314a10f5e37686f501c90f1683783c4866f324c7b743318662071a18dc183201d0be672582771a21016e02c805b0aad0b568fb92fa8533173c22a425584aa23b203cc40d089e1c8c38b827d0ae20be435c84df261e08f413790d7097e149c18d8ba3242e364c11f91fd080a1c7c0818299038a08bc8f3862507ae)) (q (ReplayFast.packedGroup 6 0xde4d2803721f21aea01bcca30ce243e401d8e631b7208dc1ce8233072a022c8ff803705e22d1c180804b1abe106c8518d87006201347bc8b9500020fcc2488e451cae04cc061404d8b9a4a7c0264097812e05245354195832a228212ec36711e20b9c935825d1d7a1b5c52f44738d321a243a2889a88e317e435e41dba0a6076c43d446591061e941654449888a14bc0fd885a886707ec297442f88d6132427944219a76357c2478d5082ff39840bf8d8285472cfc4b08b7d05462dfa20fc9e906422c3a1f6c2b108910fae217834e87ab30a4098830b09f10f3e098830b09b50f1e9678306877b00bc1dc429d887a0a72009c01313d90bb617690a6874709d42d1432d802a0faa0a2c145065901a60098068872f1ce44a94201842208021c8c20d08f90e0e47e8ef686e312247ad43538ac6176a19ec22b115d080610085dc866b3c3c3cc9366865b134463191128653224c94442f98d0a473c0fb89171061086e41b8af9239e1f443c3821b195a069c43d8185083e07f2110c35f0442175c320870b1fb9031e063812285e311544aa800085c7388471e84831c890b8658a89bb06422baa16ec33d0a12295a02dc05b21510b4e39e8b6f01c90b3e20c80090a350a762ce805c84b315fc83f425796fa46c459f41eb83d6364a127c3dd0e7a1a0c1ba871d0b0e179a10cc69b108508162058cb4839b0df48b58c9082c31a0c61e415d8e6a0fb421041199fee4c5c21c41138232032c089403da24e12bc01e857b2286170a0adc05d12a9013e232819a809b017c239400788aa0f9c21d40018002449c00340018002393c25780078002393c00382fd1bd9001e7008e23009a001c6be90591c910006000815d1c4500060038d7d009e344401680011b6201347248e01031a19940b08e1305ea37b40ad8fbf1dd600a47258309056a13fa0b0c0071afa104416e8e4c82bb001c6be804f1a2200b40268e491c020634246856923be33746388ffb17521fac6f6800d0ec60bd403f8e130dbe073c10c8d54809f0d4c000c0071afa000401a803105c2388a000c04f1a222d6c0268e49000e35f4700818d104e37b417a8e13009e3444246815d000a073c6aa84131c46000472587f3216e39320aec04f1a221ddc3a686511746392a027c0071afa01347248e01031a1234016805104e2209c6f682f51c26013c3e28871065214ec1ae8390809f001c6be802d009a3924700818d1909001e02784b1000d013e8938007800e39341828e4f0aca0b8c688804d1c92388c811839723bd001e0278ba3009a39240278e011a2230e42618db1060a393c178827103260c2c19387c10f8a04a43b080071d59013e18286bb009b013c1278305053a013403182590659018e24891090aa2488488380630aad013614e8e23009e0c147278e01009a0b3c6888e3102ba09ec6d8853d05e1057614e8e23059e3444026826f1c960814672404f849e12446be804d059e38040ad8475098a38c425c8d11031200b413781cd0eb60cd43a5827b1e5236c2026c24f09260b4c02686b11c9e388c2478d7d008a0b4c711824f009a1ac4727848f1afa1acc1888e7502c24c3a026c2d308f6093c02684c508ea37b41b88d7d1c960b3c68884931c020ebc17c804e809b0dc472582cf1a22057402682771c0105766be82d31c9e0a744c0404d85a60dc41678d111c9638c46be802d08f6093c6198e01066a062432384b90ebe095c23a8f07025637b40ab83031c26073c6aa804d08260c2c0ae8db086e3392c1828e4f0ac20b4c23d824f059e344470082591c620e0c56583711bd909660228e4b08f609641274383860a393c326823b1c960b3c17c8561008a093c0a082d308f63444718820507462b2c58f914f0972213c423866b0602384c36f8a2f1c9a38ec40e85bb1ba10b4e12782d309260cb2169c3831afa0b3c6888fd51c4600bc3588e4f0ad20b4c1cbc2fb0fce456c6f64383859e34441c181891c010e0e4e88491049d0dc625c847485c3104c6aa42d3a3ae388a14ec493049f0b3c14e847b049e393c25582e10d62392a127c665053a11ec16782d305c2392c12784a91af90b4e252829c85130a24555429d853a393c16791271c8e388c2418d110c963a1214ece47053a0c141698d7c853b0a741828d7c865b0b3c1708e4a853b391c09982cf1a2238043588e4b133e0a720e6c1cd1a210b3e6648e0105c635f47118ba31c960cb46f682cf1c9e2d941a9c6711b610b3e1718d7d065a2e8c72580391c4600d413782cf00010cb619682fd1c9d0cb671182e31afa2e8c7258035091e2d6c00042e397460c147278e4b0ce236c470082e305e1016e254805a8627162491042f185f637b2170ce231a2216640178e0105f2000212cc4c5028228bc24b8ded1c9e166470082e31b6224fc07d90030f3d013e027830b1b61000671182e11afa380412c8e4f05fa37b4098899f1a2200e433880011b610b86711856307721f9c42382fb060a37b4727864d0cdd0b761fc84131c762b3c6aa42d3890a0a768938e22849f2e8c7278e231c8e12140998d11175238020e6d1571c61056e13780011b6209ec0ae8e4b1a2206240168ded0262053c893847b02b61ddc3ae86471c62073472484ab075e0b720e6c0011b6200b46f68131031211ec0ad87770eba191c718881f09da072625c908682bb392c68881891bda) (ReplayFast.packedGroup 6 0xf62bd80010ede09f404291271992056c01e927307f203dc027403d84fa15ec000876f224e056c1fe803d0cfa066a01ed1270af6021402483fd0196044c3348469033500de01b84df017900de01c823d0816113c0238ba300722dc435d90e3006e0214043811b022e040c08e80af017e262c0e18095065a0bb4279847b0276234c28b834f1c36353c01e90851c1904ee1f981bc815f2e8c01c811d008e2dc435d90e3006e0214043811b19c2238c0dc80af08d5047628a81cc817f438c070803721c6046c04b40af87e6145c47d84f2812f10f41028e7c806f101422781830506011c01c8085010e09bc08b811d17462b541f98097006e38b47158e291c4219c46fd8cbd017a051405f8e25092202ba05fce1f1b5608dc04e85b7074a30843258793108220fc3ac87fb0e9a178c12883e122d2167c186860920b613dc0ee40bd9746011c35d40379746011c35d80970066011c0c18ba315aa04ec1dc87e30e9a1fac3b589a5023a045c01c808707e6113c137843d04fa040c26f80bd0a2a145c2548145017e361c7318e391c8a39841f6840722da175c01b8b02828b2d741d540bf974600e402380bd0922025c019818315aa04ec1dc87e30e9a1f9c423826f183e0c6472940bd812e00cc023818317462b5409d83b90fc61d343f388470fd61dac08e81170072021c227826f087a09f4081807d16d613cc8b582c50c12438c1d5847f012a02fc05e81c512e2051429d86410bae0d7c1948b48828b38e48858e608277025c5d1811d022e00e40438085008e060c56a847b028a02bc6bf813b1cca07a40a4819d05622a2a0a4ce6309063952057c039022e04740a4842f015e227a0cec03908f60fcc0238087022e04746bf82e3027602740e291aa828b11ec04b80331746047408b8039010e0214023818315aa040c96e813b1cca071404a8bbc812f046c04b8d5108f6011c01c80870236045c08e84211abe04ec0ef8489090635642178d56812f19c401c844f010a09bc08d8ba31aa2356c65e89b8808f102c3418303012e06742278039010a045c08e83d3028a011a0cec689012e1a1c357916b09e600e40428087023604745d18671060a23a428d85030b2d025e01c811b047a439c3448405010a021c08e843d04fa1a1c33c809713ca19c417e8305033a23a428d81c1069e385c6bb848b15e9025e202803904de046c5d18e6b1c0a39647138d590066025c12c8e34812f113c8fa81c3012e0a6a0a2c591089e45ec1048039023606c402f80870376146c24d84a709b1025e01c80870236047402f847b060a0c0c47480970376146a04bc039010e11ec5d18595060a047408d805f060623a4871823d022e025c81f844f008e3dbc1f58390812f15440a2809688e34c8c279821509b90c9e19389d883e31cdc304863303e23dd2130cf75155a0982175c44505d5112e0c58d748873103400043f78d720f2634d8ef6855718f431c873f0b620aac19882d717463bdc23c43c189be2e6a1d8c6cf06d200245dd427984f208320eac2f926e5054e3618735044a069c1ae81db0d8240ec0a981d48737486c45e438f95ba143c572432793860f044dd4319a21638ca179ca95158a26444a38ac901d6089c7ec8a9085ab3fcc763835d126d0ab636586c911da2dc2058cef70e86310c45d839a815b02b4058843a84f3112c08cc26500c204620fcc2ad0e8a102c79f820321ae15d40fc85c10b7a178416a41f984f20c9c0fc42ad855a4de401442ad934a002420583ff21c61d1479f820305e61e1415682d58f3e0bc2156c8c921e109e63a2847083f31d1402a41578efa001401a8b4b03f212146f7877d000a00d40ab812b091e2d2c0fc8df70caa471c4b741f985fa1df400281f9029e0b520fcc77d000a053c1d88d7f055a07e401a877d02ae003c002847b0ed61d8c23a92cf098a09e47cd8319056e0e3c2b384f5091e00d40a783b1149a37647228bc322710e3e0a792fc863311ec23a84b9091e0ec4625814f1a3638e40bf864711cd09e60a783b10842123c01a80bd0632398c17a82788633346c2058ac2855b07e401c42799c3a357c158905683f300d43be8005091e2d2c0a783b108720f241fb81f91bee35fc247847b08ea131c33082790632090411e82f5245a2e3c28689c7071e398a0fcc3f7079210e401a877d02ae04ac002848508f62d2c17e8def0606446417e81c103f2379c88c81c11b8e124c28c823d13f20ab437d8df48927328c11e853883f345742638579007609e432a860f03f2446411e928d0d5e165a1fbc77d000a122c01a8b4b0762053c1fb43c984de00d43be8157001a0014245848f16961d8c1e4849300fe34da249c26f00fe124a1e4c7630efa001401a8b4b02ae00341378439092e04ac242847b05fa12648ae81f9097201fc69183c91a39126603f8d1e892f1214247847b006a37dc24b807f1a61125e01a84750972131403f8d391a5e0f262b1857f07921d2c3f09074887309fc01a87630efa2d2c002848f02ae0034137843900fe1ac468d4439891e122c21c8d3709270bf4690443984de00d403f43f7924a4b72193c5ab0cf207ca129c30b04a63b6419340df88720fdc21d40cd81be03344c5448d817649020a9c1531e3a2fda243c54b0aa20dd40048bfc88fb1a5433143958a9215542e089fa85370a6c55b434980720d22099c7452699)))) (q (q (q (ReplayFast.packedGroup 6 0x25a05ec04b017e325c70280978a2a22b204ac04b0dba101401b80bd012a1a0c7058d071bf6477c2448a3a812b012c1d8804b017a025c03c8005140e012c25f8c01009612fc80780950b32013a04ac4df0096325c002807912e22e9c04a89c0817b012c25f900f000a01e44b8843d04fa02fc6008683009e0f741d88e050b3206541a580bd158e09840b440bd887a374c2f982e1155a0a1456e409789be278c1ee4095887a09f448282ff0fe20c845ee8ad880f3494c025404f809602fc648404b809e08f403c800513ea01e453d804b087a0acc03c80bd14c501e604a804f012e012c0028037087a03748fe8079200a3acc40590290e3e4b4a03cc04f01ba113c025827d012e438c439800512e210f4299883510c603246cb862f0c02181c2e89029168a284c03c8b168193013c06e809721c600142cc8b3f1422046c1b28b1500f3013c025843d0f9e0a0c03c82c2817b22c40274097812e02f4192800521c6012c21e9005170608b205ec097000a438c4b88095009610f405e844f0c121cdc2998d97105e09cc7a48fe5166502f604b800521c625c404a804b009e101401b843d13fe2b7c4d0832315ae1a6c05e8adb22660b9c1218452817b473c418885f0f060d5c61883850d8a06942a988571eda175405a86e714de446a04bc04b087a025439b800521c625c429980971d66284405e8b3f15ba2c9c064860902b23ea40cc869b039607ec0df4097800a438c0258095012e032621e873712e214cc4178f491d662bbc56e8da3089e2cca04bc43d000a438c05e804b087a025439b800521c625c4299883b0fba4b9441a8863105e3d241848add0c123cec7f685990abe3b3c22784f116662cdc7f281152065025602590e3000a10f413e8b7f144a275c59e83250965012e02788b11676025453b8bc9000a25c40258097064a275204bc43d1e8e18043048ae506363822025c44f13aa17445e483970fa63d241928b5f179200144b88037087a181c01192eb0b32012c5728da31fca2bfc1248275013e0bd4692404b809e03740028365009607bc14190f1201d025611e804fa1c602545e4844f000a025434b804f12e22cec21e92890c0e2d7a04ac04f000a25c421e8095012e113c06c80c913f20d6c5328a1c81b3134c5328b6281930d741944097887a28445598221167d025613e8bd516fe09f4563843d012d013e13e804f012a175c5bd843d04fa2cf404bc35b200902560278b7d000a10f45138905167d013e5648ab3000a27e421e90530fb620dc8e78ac4800b036c01b91e701e603c40278095081600147328625069603dc07a827d158e3ddc21e85171cd6025c012804b0b323e0408980f9044e05a204bc43d02f9001604a804f045e0714202803701b618941b3811f1e7a0c0418189731ef2062404b8e2b1722001204bc335130d00160ab87eb04fa040c00288890eee397c3ae8c29098636da04ac095012e036c102409781b6013c7bb80950a2e39ac04b4095809e08bc01b809503420d9c06d8624812b00dc904408f811e0d4416e406996f6139c5fa404f806e0362025c0690096013c01b81eb00960834027823d21c6137c21e8a4b1a6901a601b804f047a012c10680d921c602fc04a8a4b0d3622046c980690191025621e84808097013c11e804b1fee163c12f868e8097013c05f84df009600dc0a4823d01b2438c21e80dd06ca235469e807900cb342470c82771bf1012e01b804f047a036487180bf09be10f4025826904ce019434d9279230e0b7c46a8af3064e33a417d8d09069a37e2025c4df017e013c2c98037080a052406c82a921c610f413e81030096113c06e92170322461c04a88d5160a2c0c09d8ae10e623b7c3188ce90abe34246a782391c19012e01b8405087a0994525804b1a0e38247038dfb1bfa0e3c2af82a9020603748ec8d4d0fc208e43a5809d013607d20a4d0e3006e0aa4202827d0206060c08d823d0292103c1fa91fd016606445258d071c0e37ec6a6893d1b910646131819081671cb405941918486262a0a4c267028b310c2f4411b81ea0c6c801861f11fd01e618182b500f2403a027c11b09be02fc871804f081608bc2028037087a09f406d91fd23ce18941f880f106960d9c28b8e6514e62c0c582860d0bae0c0c5c8411ba1c602fc26f8971087a09f42698af316062c1408d8a7304423e44303844f16bd04ee4b8811b15e5013e87180bf09be101401b8103041a0a040a2813b081e113c027834b0c4a0ed20a2ca3d04fa081a09dce5f1a3236dc1d18e2a817f304c25f81c70d9e1b340a28683187e0ab405f83750a2a15c409d40bf897e071c3678683055a433c05f843d09be1d420a2c4bf1826162c2b8862c817f145405f411b90ce21a441b87dd246e404c59d40bf8e7a12fc341811b032a039436786cd04fa09bc1be90cf0a3202fc12284c3187e04ee13e8215042600dc206813f242e0a9c0c88470817f25c42cc84df087a09f409d807d16d60a2405f413b880a04ec18883c6827720846bf411b84de1cf425f8683080a046c0f6837d16e24d3410683010d2a125420482c5003a201c03e411b8de2071a05fc60917ba02fa03cc0792005045e13e92290bae0eb2089c523155a2ad47ba40bf9eea2d2205ec9d912de270c25989d4815f3b3c893404f887a09f453c86ff155a261453e82252035011e95f85b50e8d) (ReplayFast.packedGroup 6 0x6647d4835702e61472034c01101722dac03489d681732dec0088b6b13ae139c05c8a2501762cf41928fb914f208f456340bb96f602ec061d25316fd02ee3a289d700222dac05c8a2502aa089c22d88310f06215c59283611ebe257c9bc8ac706be123205ccf7700222dac28c8b7f13ae139c59e9229064a3e7c53c835104ba2c92027c03d009d004628a8b7f13ae004459e8517017500468718b7b12be08ac28a8b7f0e66142c5bb8517144a069c0088b3d16a624ec1cf81db016e40ec0ae90050b6e15942208f211dc60f7a008c50b16ee145c51281a701a62dec4af851516fe00044aa8011158e0d541af9345112a1e0426f882510f613ec1ec8457086e2b9c212816d097a420c5b940118a2a2dfc4af80d30a2e289400089550a162ddc0d38b7b04561ccc23d82a901722b9c008838101d6041c43d84fb018606dc1e2889503b215943258135097a3c8440b845e8187142c5bb8a25034e2dec28a8b7f0e660d5c592854d1602275c0b980c31e11041e115882b104a1e241ac882f03a62be40c289d6817306cc21b8fe7164a0f641418357035d004628a8b7f12be034c28b8a250002041c05c80b705522dec220822b15ce004457c89d701872dec272847316e500461c0850b16ee145c51281a716f614545bf8733120e242441788311e9220941d4885f10f613ec09a801102e2275a008c0c300224d8c400888507be182c16540d396f6257c115850b16ee14545bf86c30e66241c484843d08aa414428b841b105e20c441a883b144a3d2441287831d961f740d393451206075427d9053158e2c944428b3d03662b9c1c080eb058e0d64086810f0596014409a80b70172182c58640bb8176089439a86dd071624ec76087db144a20dc8e78b7a8177089439a86dd071624ec76087db0f0e20dc512843d01762d4c9208b6b16f62be464f84df09ca067c0eb81f716e6053c0c6818b164a1a241508463096e042c348895f007a0a5a05dc0b5044a1cd436e838b12763b043ea885f0fb620dc5128b7b219a2be45b584e516e602ec0988b770542034c21e815b0242255205dc2250e6a1b741c5893b1d821f6c41b8a2515f213945b990cd16d602d421e837b0176257c01e80d302422d84150821b16ed034e21e82250e6a1b741c5893b1d821f6c3e88837144a05a405a81530176257c01e812116f6433457c8b6b09be13945b982a12106034c5bb41698dba0e2c49d8b5316f643342858b6a82a72dec21e82250e6a1b741c5893b1d821f5442f87db106e28948668af916d6137c2728b730d3204c45bb83e32166118c4044131906e2be43c3822506f6069c99e8153030a041c0fe4127800a431c08c8b070b39045e0028a5c81ef37ec7038e0902f2341a001c0f7000a00f40918003057a433c181807904fa0c0417a8131022e35d46f28e071c12382c6838fbf0c522fd208bc1170006433c52580f7022e001401e812306060af400190cf06020bd425f813106d201e41208127050104c6002803d0246312c143841304de05a40c881311b0a37d418b8cdd1c5504c60c8803d0aca04c46bc8d6d033a33da098c03d020604c46858dab07aa37a2098c1910aca00f40d0819d0361049e09390a115f5049e60882ad146e197a08bc03d000a49d417a8b8a800700f4002800302450206237807904fa14fc4e5814706460cea001c0f7024e05bc18182bd000600f4002927503c20cac18082f5020606e413780811716045a040cd851a3237d47318317026241ac9378080822f045c07041b9807a001493a8a0c836347e468241a19ada47e46d2419d820601440c18b911f69064601e8e631a3636e4716818382064ada0b7c16f02fb104c025416f85ea0c0c18081699aea382c6f291f91bf5049e07b803d000a08cc093804a829b2a9421f8aa081ef001401e925a81b3001401e90c8817b09f40c185751efa271a043c3e5033502163418195171d012e01e804a80bb0fe4721403d807208f4002800100ba00e45d18b07000a017407b901702d249cc8ed8ba300720214043827d0cd226a41f280bd007a0c1417e80d9060605340b08689146902f602e80050cd20a748918ba316e22e3c02e83e707ca001407b901702d2476c8718ba304fa02f406c9073195233841a38ac7140e1f220b4c03917460014000805d160e2ed20b3cadd14220d9c1bb8b151d6e2cfa0acc6cb0dae0de20a4c189084504ee53b8a6314da401208fc27d0122046e2d88115802a29fa089c0150d7d03d600a864281e7428c17840158bea059c2d88039082216c431d86370bc217b406a83830b16005446f40f18816000200ac30f0b623d4c4108fb3002a14ac6138507067213aa06ec20d0502035448640d98aea17e41be85fe819324d44a7896103b6256a05fd0c702310086010801511ed02f600281230ce2428c02e409782de05c43a94095929e2504192892a80fb42b423a809e80f30014000404f81ba012e0028122806f26243704005809e00140258037017e00a2027c04b017e121c127804e800b08f404a80bd012e060c02581610696013c05f83dd0d1a16641d88c97097e3004141800500f225c421e827d0192036422785150a222cf46cb81f10c0e01f458b8b41138a284c7d68b4281b312fc60085150a221162064c283000a25c4025843d155a1fc459190110fa614443e39021083d025e02580bf192e)) (q (ReplayFast.packedGroup 6 0x15ac0c682110e5643148418173031e10440fc82cf08da03ec0a1804525b9050e2c18142831f127487c802481bb00ec07f8009002a03742b9926d098209b48d4818b0592421c79683d081bb03c401d843d0d76104400a81690316037484383af173a022c6bf83ff086e0bec2d2408b80d20ba4045418d802a17fc9368cb280af015c53d418b802a05a407f800908160e542ba85fe830b013c5728b7516461a04562414595662b74043891b167504664f8808681ff102c00a823d02d200e400084110572090c7f3818301ba03fc08c83e7068205120c1c4c301a105f601d82808187030c6c1416b917a2884035869b02d505e600a8e7f0a522cc20bac9d914f601dc04240c383ca0002001c0030185032600180c882e7000c50441438006050a079c00301e5037600180dc812b000c04a417180060bca0b7c003054505b6001834880b7000c02d416980060bc2003c003000d059e001829882cb000c2a7416180060a7a0afc00317290576001884c807f000c01f415b800624ba0aac00310d9005e0018016829b000c47241478006243209ac003124d049e00184e28247000c1f7411780060932085c003233d040e0018a2881ef000c5d640df80062f4206dc0031fd50366001923881af000c8e040cb80062552063c00308a902fe0018234817b000c4a44091800624b2045c00312ad021e001894e810b000c4b040818006250203cc0031255017e001894680b3000c4a5404f80062572026c00312b1012e0018950807b000c4a140059272000e00180d9000a0214026804f0d06058439e85af0b5606541d94005810e017c20d8081009a09bc002803d1c32022c0258b0706361f22025c079000a3864314804d160e012c2ce8669080645141fe8058807b00f4684804d04de013c00280bd04f6048c70d8da90306331a043c05f009a02442d7804d007a001446d9251010e2362048c08100be02fc20d804d04de024403c40bf809a013c01e8005017a2c1c34e8668817b001413e89150e5619a2048ce191d76022e03c8103035214da02fc05f009a00f400281230d36096c06b80cb1315017e873805f15f601e2040d0e700f209f416a8081009a439c027834f01161c7438986d7066e324c35b8b570d120f2a045c04d0482013c873834f01220014040808b0cd200f4754804f000a0a32048c04f007a00142aa887705de07fc7a091e28117013402780050e3e10b430c86212436478c177819a81030134873804f069e0014040859d03a21b4c90d81168103439c03c827d05a9017e0be805f0006439c027803d000a048c83c80db1bf202f4503405f809a017c13d8dfb009a09bc01e8da71c12060c683405f8006017c027827d158e0134873807904de00f400280f7018e37e41af835b045e286202fc5fb00f10136045827d00f201348b98081064a438c7f9404d800a013407f803d0802048a026c08b009e00f4014805f0d5601348718a4a8117000c048808b21ce013c01e80052192134a048c08b04fa439c048804f007a00a426f8e6f00d22d542eb82568117017c13e808b0ae24c8a045c04f007a00a402f86b1012209f45db86cf0d9a1c0c87384df00f200142ce85191d8e49547f9808b12e20e347cf8e6f0fb62c8c3c38ffd055e2722045c34b21ce013c503408180f209f497a405f800a00f4091805f12fa017c53b805f04fa29e404089f5016a013c01e802909be1cdc05f808b21be29c42858a74817f017c0278a3d010227d41a5835f26163d9c53d408b8e6e3ec49204081800a30d202fc0d9009e01e4002827d0116083402f8ac701021a3c05f82a506460532040c04f011600f400290e303da000c0408dc1069d017e045803d00be000c040ce1904ee342202fc20d01160d2c873805f007a00140f68dc11409017e237868f024e017c040408b8116024601e80051cf1022e02780790116000c04290e709a639b2045c27d00d1017e192831f00f226b40a34059800600f40818e191a12370c1d18e88809b00f40028d60807700f401d91ff0ce208640488241047a042c09a843d023e022c02c805f04fe01b417880f3160e01340af818f01be10ec08e83e516ae1aec53084df05e632d475a8ce10be60eb4556822102cd054e30c861d0ced04d601e809104fe00ec045805f023e005c1788b07136d04c604e9137038a04862db87e10fca1fb442c83e11df213d48db410b823601a2083c3c905ed033e0d38b288187033c11a8388803f007c061405780f225044fa8a7705f228f200fd29d02361a6c083801500f2298c4a78b3b00ae270c43681650a3201dc00f907d167e2b7426f873301d640ba061c0c3020e046c00080790216298c4a78b3b138601dc28c8b3f0e66113459983c12359042e1b680c382ea015e03c810700ae253c08d8a630002270c03b810b1eae030a085c10714222cec0008ecb106a473c0858b3e820f041c03c895d020e046c08f8a7713aa04361928fc8820f041c000810b855607b2083c10b00f21cec083811b0e861a6c759816520fa1adc26f8689155a13cc1a8905d13760c9452c410b80f21cec08382b30716046c09d896f064a3aca083c961020e00043a1801504fa3c0c4224107887a046c53d844d16c603b42ae89d881a7088c4e140c3889a2cca05dce2b0dbe38b205cc015141501a603480c3017200445bd89d700d23ddc5128b6b0e66) (ReplayFast.packedGroup 6 0xbec6fa401f8092398c014801f1cbe38ac8ec87e30e9a382413b910b1c6e007401f8d5d005641fc2a08be71b6e1f9c4238cbf21fa0dc42418e5b075e3952024c305003900a600f80af095a007200fc01d05f6005401485991c12130c6db8271003e38dc2b885890b6601246fa809f061608f454f4049803a0bec1808e1b194601546b28cd1005b324c1a2402985ca007600a803b1a32382400e826f04ee09c472f86731b6d007600e8e5b1b0a00ec68c8e09031200b46648e2b00da1fac3b1915700fe38dc0068051029236dc73186b11cbe32fc1d793091ca9007601d8d191b0a382400e8db704e2014426f81890052397c2c086bb04a60bf46fa4029802a00ec68c8d851c1200b400e8db71d5a1d8c3f5806b0ebe208c0c4859900d201e4014847b10c213ba00ec01d1c6e38240248d851c56122c01d8d19031200b40e485448093137c0578043802a130a014c07900763464021840515e100761df803b09be361468c8e090312024c72f801d1c5601ac245802920b21f9c13782711bea208c6db858b010634fc72a866102960bf416c401d880a024c72f83bf0076137c6c28d191c12062400e826f04e236dc02480530122104c5784053a18e0d0c5df40498002107402e401d8126397c01d8d1900a60efc26f8d851c12062436a875b0e9600748868f290afa36dc13d80831305007600a803b1a32014c6c286d50ebe3c1c3ad80010092024c72f83bf1c12062425c84bb1caa007473187b3025645cc1fc8434803b15c4704803b1a32361432a849f0b4e11d400e8df5079e36dc13d858b203a0b440b540939b0a00ec68c8e09031200b4453827722ae452c65f875b1cc61d2c387826b1ca901b67158d85006a3c3c73186b11cbe32fc1db406b8fbe38aa00fc0151cbe014c715802f189a01b400f8e630ad222cc90583b704461f843a58edb0052382418b8187007e3574084810500d2130c3178db710ce08dc79488a30d2604da014ce2b005e007c7318569076e1fac3b18eb11c11007e01786b11c12396c75887630fd61f7c1828d848033090c12283410ab5005600a811f003e006406a401f8236045400a801f0052328c17a81068053046c0a1401fa6f2005200cc11b06fe328a00ac743002a062c3098015802a046c31c86170e3e16b40c24015802a00a42028092802b2e8c3a180150032035200ac743002a006620280f4802b028404d801502f6225a00ac5a90b5a071c368811b0d560cc407780151806041c3a18113087a145c05f801f024900562d485ad038e1b4435580ef0662026c3a18019023600542aa84a30b96106403582ed09e6145c05f85c902d602c40ac834f19c205b2058c2f5027d02865d185ad0b521d0c08d838711be02c405081c701aa1b442e58491043e01ac1008b8a814302c4014cba301aa2e8c3a1811b00520b5c05083f681631d0c1c388df080a2442050c01902f1026e2d685a901361d0c7c084472696007434c80e50da202841c384c508ee02c424f86b881632e8c06a40a1a6962e8c0ca80d481371d0c0c6409781d2043a00cc11f0031024e3a180f4803310343a180f5003216b408d871f0c2e02c4524408b8072341a039c23d01a101be30480eb070208ac91b80f112362c6463e80fb105e20ec03780731e923dac44185b90136024c050808b1245024e1f483a922be025c3ce408b81d606940d1846480370dd402a40118022137c02a836f06ea0d2c0a284df00360cc4647401b80aa0dbc1ba834b0e7a1c7c00d8a3d028a185c30a80e700020aac0f68092803701541ba86010e4614644fc836f12e20d2c33a837d158e057c2cc8f751ffe2ae2008c01100aa0dd41b485190d06006c2ef808b25c2005c664830104f605a46bf90a3251a02e4085840d01ee441c8e940b9998225cc2478f788117004423d801b0d060ab40e381cc80371cf400d851900aa0dbc05f837506d2137c39e808b03da02e43b4820d028e33ea05cc16901e61a3c15f408b80aa11ec8b5930f0829006e045801a802302e400881830037006c08a85ad0556061605880d08307004439e808b8c2e0cc40c740118a3201541b7837506d2137c1a585110022022a0a2c15f14e500460b484f101fa137c1a58183002206145568144830705a407e84df00d206147cf811881172dac5b481830096022c556404b942a17bc025418382be2b3205cc4df017201541ba85df02be0dbc1a58515159902e634180b900aa0dbc28c834b0a2a287c5b58b690bde01541a58b691f3e012a02ac0550d06002461e405580aa1a0c5b8900305a62f8a02ac5710d0606440cd851524561cf402a86ab01ca1b3c6518c8d264605a4079818300021034202800707e6415421d8ce1058608446c98a3f10420aec1cc4183887a060a0cdd22b00aa1aac1d340558d061cf40cd8191042a0154267419b8d061ad202ac56b00a906668278a7882c300e40b04195911e082a0c8c0151881034e11480d28037005440240138036004a0c7c0151f95063600a8f028317005431f4143994e328a07fc48f18e103f607e82be800f1cb400340fb888a119c49040f1888a246499b40dd809611145a4401781fe0054004932701ba18d448a878502d2062c078843d0ad60634108872b218a420c0b9818f082e03ec28991c71f2e005c01240fb81fe0054004932701ba18d448a878503e605a40c580f1087a))) (q (q (ReplayFast.packedGroup 6 0x111400a8eb3205a11441a8905d14b60c944de4015804200547498b3a804300545d38b3b010e08ac018805d14c600840ae8533106a3b2c11580c31eae2cca010c08714c6030c04380b1167608ac018805d0a6620d4765810f01d620bc412841b0a2e142c00a84df010a2ce40348add067a024c310800108ae0f3426b840500421a240b184b6802b0054018c01b00062aca00ac07100d2021c0588b3b00ba00dc4b88531106a3b2c417882514c641340188015077e01dc049ca1115ba02d4599407781da1b944e14015806e25c459d805d14c602c42988087209a20bc4018427002a2ccc56e80758106431a00aca63167600dc4b8808700ba14c44178803084e02c4826801500ea2e7459990a315b901d65318b3b006e25c4043805d0a6220bc4018427006202c482688251666284456e84fb08ae135c8514031810a2cea00ac08701622cec02e803712e214c441a8ecb14c600c450d8b4d002a2732018c03100e3031c59c4031806e284459d805d006e25c4298882f104a21ec1d28087016220d476588330efe298c03880a113a223e403b86e5094207ec0cb81cf0062079a038cb3b00ba00dc4b88531010e02c441a8ecb14c6270c00ac077089210cc00a4037816207140638b3b00ba298c001808700d223cc47a80d31566021459c93370d8620bc41a904d0f8e20947658add00e2000401a841b0c42040404c80370ba6027403a84fd1fc2028c049902707b20fec4998283162a200418483330f7a2f1a04ec087013a01a203ac1f7035a06ac0788075230900de53180b100d2021c59d9337106a218c06480350836000c55980e301a6005c79b80370c06181406588f511e6145c1f98405166a3a44333875507f5032e2028d688193166c2ea862e8133021c0349337106a218c04c85630ace18ba04cc08700d21b0c06981c50132027606184a0813346ac04c809d09f9031e53180c70192144c50840c9810e2cec064850b1669032603484491385031e04380c380ee270a05cd1cf1062217c3c1882f0f8e1b141ab832f10ae3db416f814f0cca0dac18340b7802e029a04bc6090f5e219c44180b90c6500c62e985d51ec220c442f8783105e20944018cad19ae1b0c27d887b0062054405b8f6d180e192c43587ed102220f43a4916308be0f0c213407180e2025a05fc7390c12156444182770f5102d6218887a814f001416140a5a59e35fa031c0391a11012e67b82771b05002632c802a8007005c00e80030166175c03440038a2a14640019253087a1a0c00480a100aa0d2c5b490050095002602a83010006101400892dc800702fc20982a90a3214540b28127016a14440008009003a037c07b80a724a61f2c0018053014a0c74381834b041e018c05080dd0c5636fc0679048817f01540048301018600041548369017e32d44b9818900763cf2061c02f000102fe22e805281672df4042c0851eee4de451380bf1591024e7f3800c810b021406591bc810b030c56480690e6e02142228b3f0192044451389d90166399c04983ad018e29ea065c0c3159201a439b8085088a2cfc06481110a2e289a064c08500d2111459f8eb302ea030c56489d9075a064c0498a81018f097427040c3818608b411e8a7a8187021403484451d662cfa05fc085038a01a42f7834b19462a02009c013019a085c149829104be09141218c6481731664124817c816708941c987d70efe242c99c4015802a0662058c015023101a600a8068815f005405940a3802a03ca050c01516d5026e00a8a78812700540b74091802a2b1a003c015000d020e00a816680ff0054991407b802a057a039c015028d01b600a821280d7005410a4063802a040a02ec01510e5014e00a80ca80a300542d940499cc21b7c70c40418c520072015ccc90d7500160028515005500d600a80c6805f00540b9400d802a05a2002c41300820034160801d005611ec15b803f055200146c386df1ae216e46bc8049005e00ec67b400580820034160801d005611ec15b82a900a237647168567006a231c1dd87e10fca3bc43f6885901c6103420080011c8a453421f844317e20012024c5670091014600a82a905820adc020800d003a1b7c0288dcd0b7210342008eef0002388442a87e9126d0146160801d0082003436f82a9056e2b442dc85b71ac5012678d83ba801b0b0400e802b056e0af41548e1d082637e46e5803f1aee11ec01d8e0d183602d468481890aca0ef40a480ff0fc2003c006812d025e3bc4145807b01d608741e240418d1200ae15e8055056e0af401580e30a3645e49bc88d4805700ac209840100820b0400e82b7057a00fc1548d771c1a195c24580351c2e1ac470c835308710106200840d002a449c5b582c1003a00ac15b803f055202d400091650c523f9c0718041018637547208e29014600d409083ba808300543588ba3004a056a015c0e305820af415b802b00aa0aa405a840d080200545b5801d000218ac28d916522f2251400a91650836040c5b580dd0e4a36fc70888851b9500ae893803f057a35fc18382bb0cc23f0c00a82450082103443f816880533f5400b803f0ae2007c18082fb0d62328c0228f5300aa16ac01483130d561acc20c806307b2128c7f188ed0a8e11f426986d10a0a0322014c419141e3384494805f09c2141200fc015098601ca00ec01d0076346200ec01d003e) (ReplayFast.packedGroup 6 0x381401d827b1a0e017c55980d313224b948c5801f0fb22afc01f8863006e37743714007800200242cc800300160014003400b800a01ec0aa80910c12002c73589e321da145c6cb86970a410026002800109be1664001800b00123ecc022400b800a01ec0aa80910c123dd4562400180021aec002800300761bf2000c00509be000c03d8e7d000a0004003c03900610006002817d0492000c048860900022acc02f89911e963272000c0050006000434484f31e5a0382000c11d0016137c015800f06960c1c0008b470e5e001c00985130149004e002800301222da401480bc800f00142694001800a002c0be800d160e003c1a58307047e000c03d8001173a03840038020801f001426f801a801300d4013400580120c1400480050d6208f4011800f26f21a2417e8161013e292c5154005847a0044002803b00121a0c0599379060600540328f6f004a0d445c180a91375001601d823d0022006411e803b0012196400880130d0602cc9bc8303002a01941ae8017000900660258d74802738a45898d0a800b002434180b300d208f400e85d526f20054002803b055241d43f5876b02ae043419280c11a990026004800b047a4de400a80190d75002611e93790026449c0b08b0b25ba35fc525807d008600242794013847a4de400a80130033010c01780190089004e11e9379002a1aec00984f1005e00345ce8019008200f2009c17d0025009e016802680330b1400c404781fa009a022c0a3004d01060418026807b31140134039970a009a01bd0a3004d00d6931802680670b6c013401b8006006a011c58b004500c600180e0805b0e6c34d82550189008e2b6805080430c54468401b80f629ca00cc069002a004400c8079072e1f6443183250116009c39b802d003609241258275041a3cec035806d0ae210f40a6800d0ab6364c2c488cc803700541cb87db106e0c9400b8da7003648dc02185fa8037137c2728b2b0099006601380690c1200b4008844501d6006401192e5011609d43e98f490599006607584450c1202fc138827305d5004e106801180e60064008805712fa036400c8013002201cc001809b14ee020405989f5116a22dc8e780b90062296200cc003147a08c4009c011002629dc04d8081088a04ea009c017002a000c008809b006e0d2c009803d14820cfc00c888d0fa63d2401a4019836a41ec912803908dd004e4be801309ce0082009c97d006e005403980330696089404d87390a1e14d4009882f036a48947a4907b016e0a5400d80190245004e0088037022e00544be834b002e089404d87390a1e14d4047882f1e92029c1418f6b0026009a01cd13300330064478403780e600dc69a8517011100de001897d006e16845fc8039001619b201bc97d06e634f40c98062806b029c00dc283051e3dac0134011803600445fc4033800628f2018c1b306c605dc013402f80722754027810d14ed002627891270012003400581611afe131403a40098d3200cc5c780310012002c278801700d205846bf817f161613140208a4b005e03e409d40338062002400584f1097200ec17e8f1102c2292c75f84c511cd00c601d86bb16562e64182820d14961b6a017c02f08f613cc01884b922d6449c01d8001006a0fcc01b81331eee00ca01bc027002a0834473824900d202fc04a40338d0615e417e86af0a363c444998597119e19549224031a24e005c001843d00f6014c0028419011a09e2017c003006200bc03d40319826137c001803101b605c2018c2430002083400681610d12054c24a80070e2a0fcc21d893300c222fa017c03b04de4de400a801b005e00c428b8160805f10f4002803b05520c0c15a802b11de0c940174031802e007403280310d1202cc0348041009100c65b480a1088a04d2014c445266e20dc04b40278052009c11e8a44804f09bc0138028805b08ac1138078804f4de4013402980062a52013c059002a29144d180390219007e0c9844a801f33245d1801f00060b94007401f880a007a007c0251321002e0148001001600c4034400b802e00fc01480010076009c25482fb003a356c6f98e07123e002c8938e28801700fc6ad803b1a2e000c2b3865b0066002c00787e1199e482c094832318a60c1473040298952101401f803b002e00740138003005a38a46ad8567006600a41f98e40805b12a4202803f0076005c00e8cbf001a0fcc20d8045074200cc3f0874b008e00b401b4047802e007401d803f0952101465f83f3008a00cc3f288590fce211c3f083a1001a106c17d8003085210ac023805500b6132c26685470a361b741eb8ef91c8a27cc71e405b895213ca02ac8110fda01a427a85110166174c1ed8deb1c7a08ec3278139107a11842c084b9210e36ba023c4a925510116006841b002e32fc01f801d000638846a88ee506020c1405d8e0c806f343c8b38e2e80674b9c43e8cec805b005c00e85b705f600fc01d80030fc21d2c0148ced1a96354c11d857f221e20f425c86490c9a193c18286ad1ad500a63f5876b006604c2013c043014612a417d8571008a016c01483f3081a00342798301027a06043598055004e091c2d5804703c63994057802d00cd009e2b880450086016c014813f047a01ac03f87cd015a06040558141004d00c600b80408043008428b80a08043008428b80d68043145c4568519237e)) (q (ReplayFast.packedGroup 2 0x1d149a680050019001e001801d0036001c007801300de0022008c0430089000600080110076005400180171a0e0c940044005800a011a00ec0050121006e002807a803300144f14017800a036a009c0051189003e00288c28017001402f4009800a2642003c005158900060028001001216640018091000e) (ReplayFast.packedGroup 1 0x6002c0008003073a080c65183030e8a001435d86b909d2010c00c80070065001626f800700220004651830306c2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27146 : (runProg 6 (evenMask 217) (s27146,get4 s27146 0) p27146).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1.H2 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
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
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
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
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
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
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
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
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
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
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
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
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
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
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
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
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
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
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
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
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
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
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2513 := (m.upC 48 0 [49, 16] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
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
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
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
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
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
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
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
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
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
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3942 := (m.poolC true [38] [16, 32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4189 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4191 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4213 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4215 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4273 := (m.poolC true [21, 35] [16] 0 0 (by decide))
  have Z4275 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4557 := (m.poolC true [35, 38] [16] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4577 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4579 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5931 := (m.poolC false [40] [30, 46] 1 0 (by decide))
  have Z5950 := (m.poolC false [57] [30, 46] 0 1 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6296 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6357 := (m.poolC false [23, 29] [30] 0 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6360 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6361 := (m.poolC false [23, 33] [30] 0 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6373 := (m.poolC false [23, 39] [30] 0 0 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6376 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6381 := (m.poolC false [23, 43] [30] 0 0 (by decide))
  have Z6382 := (m.poolC false [23, 43] [30] 1 0 (by decide))
  have Z6383 := (m.poolC false [23, 43] [46] 0 0 (by decide))
  have Z6384 := (m.poolC false [23, 43] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6392 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6393 := (m.poolC false [23, 53] [30] 0 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6511 := (m.poolC false [29, 40] [46] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [23, 24, 36] [] 0 0 (by decide))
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
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [23, 34, 40] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [23, 36, 40] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [23, 40, 43] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h24 h36 h76 h82 h88 h90 h92 h100 h102 h110 h112 h124
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u26 := (R u90 Z1288 90)
  have u38 := (R u102 Z1924 102)
  have u46 := (R u110 Z2348 110)
  have u49 := Z2507
  have u113 := Z2508
  have u60 := (R u124 Z3071 124)
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have good : Claims4 f s27146 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3670,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u79 Z743 79),Z5115,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u110 (R u102 Z1959 102) 110),(R (R Z6296 u24 24) u88 88),(R u110 (R u102 Z1959 102) 110),(R u110 (R u102 Z1959 102) 110)⟩,⟨Z2806,(R (R (R Z7505 u24 24) u88 88) u92 92),Z2806,Z2806⟩⟩,⟨⟨(R Z166 u36 36),Z3879,(R Z166 u36 36),(R Z166 u36 36)⟩,⟨(R (R Z1021 u88 88) u92 92),(R Z5294 u112 112),(R (R Z1021 u88 88) u92 92),(R (R Z1021 u88 88) u92 92)⟩,⟨Z2140,Z6516,Z2140,Z2140⟩,⟨(R u124 Z3003 124),(R Z7671 u92 92),(R u124 Z3003 124),(R u124 Z3003 124)⟩⟩,⟨⟨(R u79 Z346 79),(R (R Z4568 u36 36) u100 100),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u90 (R u82 Z1331 82) 90),(R (R Z5614 u36 36) u100 100),(R u90 (R u82 Z1331 82) 90),(R u90 (R u82 Z1331 82) 90)⟩,⟨(R u110 Z2327 110),(R (R Z6779 u24 24) u88 88),(R u110 Z2327 110),(R u110 Z2327 110)⟩,(R u110 Z3223 110)⟩,⟨⟨(R u79 Z556 79),(R Z4930 u76 76),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5818,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2598 49),(R (R Z7090 u24 24) u88 88),(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3451⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3727,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u15 Z762 15),(R (R Z5151 u36 36) u100 100),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1989,(R (R Z6361 u24 24) u88 88),Z1989,Z1989⟩,⟨(R u127 Z2852 127),(R (R Z7523 u24 24) u88 88),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u1 Z211 1),(R (R Z4108 u76 76) u112 112),(R u1 Z211 1),(R u1 Z211 1)⟩,⟨(R Z1071 u81 81),Z5344,(R Z1071 u81 81),(R Z1071 u81 81)⟩,⟨Z2171,Z6568,Z2171,Z2171⟩,⟨(R u127 Z3061 127),Z7768,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z401,(R Z4712 u112 112),Z401,Z401⟩,⟨Z1400,(R (R Z5665 u36 36) u100 100),Z1400,Z1400⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6813,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,(R u127 Z3255 127)⟩,⟨⟨Z618,(R Z4955 u76 76),Z618,Z618⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5960,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R Z2670 u36 36),Z7165,(R Z2670 u36 36),(R Z2670 u36 36)⟩,Z3517⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),Z3769,(R u82 (R u65 Z67 65) 82),(R u82 (R u65 Z67 65) 82)⟩,⟨(R u90 (R u82 Z905 82) 90),(R Z5204 u112 112),(R u90 (R u82 Z905 82) 90),(R u90 (R u82 Z905 82) 90)⟩,⟨Z2039,(R (R Z6382 u24 24) u88 88),Z2039,Z2039⟩,⟨(R Z2908 u88 88),(R (R Z7543 u24 24) u88 88),(R Z2908 u88 88),(R Z2908 u88 88)⟩⟩,⟨⟨(R Z271 u38 38),Z4264,(R Z271 u38 38),(R Z271 u38 38)⟩,⟨(R u82 Z1121 82),(R (R Z5375 u36 36) u100 100),(R u82 Z1121 82),(R u82 Z1121 82)⟩,⟨Z2204,Z6623,Z2204,Z2204⟩,Z3124⟩,⟨⟨(R u65 Z441 65),(R (R Z4774 u36 36) u100 100),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1494,Z5726,Z1494,Z1494⟩,⟨(R u49 Z2515 49),Z6917,(R u49 Z2515 49),(R u49 Z2515 49)⟩,(R u127 Z3294 127)⟩,⟨⟨(R u79 Z660 79),(R Z5001 u76 76),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1783,Z6080,Z1783,Z1783⟩,⟨(R u113 Z2732 113),Z7348,(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3581⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3826,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z961,Z5257,Z961,Z961⟩,⟨Z2109,Z6420,Z2109,Z2109⟩,⟨(R u113 Z2958 113),(R (R Z7565 u24 24) u88 88),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u102 Z292 102),Z4440,(R u102 Z292 102),(R u102 Z292 102)⟩,⟨(R Z1256 u26 26),(R (R Z5465 u36 36) u100 100),(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨Z2243,Z6683,Z2243,Z2243⟩,(R Z3198 u46 46)⟩,⟨⟨(R u90 Z491 90),(R (R Z4867 u36 36) u100 100),(R u90 Z491 90),(R u90 Z491 90)⟩,⟨(R u90 Z1527 90),(R (R Z5765 u36 36) u100 100),(R u90 Z1527 90),(R u90 Z1527 90)⟩,⟨(R u49 Z2543 49),(R Z6971 u92 92),(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3357⟩,⟨⟨Z705,(R Z5041 u76 76),Z705,Z705⟩,⟨(R Z1896 u38 38),Z6147,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u102 Z2782 102),Z7436,(R u102 Z2782 102),(R u102 Z2782 102)⟩,Z3632⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3690,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u79 Z747 79),Z5131,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u102 Z1963 102),Z6312,(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨(R u63 Z2815 63),(R (R (R Z7510 u24 24) u88 88) u92 92),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R Z188 u76 76),Z3886,(R Z188 u76 76),(R Z188 u76 76)⟩,⟨Z1027,Z5300,Z1027,Z1027⟩,⟨Z2150,Z6536,Z2150,Z2150⟩,⟨(R u124 (R u90 Z3007 90) 124),Z7695,(R u124 (R u90 Z3007 90) 124),(R u124 (R u90 Z3007 90) 124)⟩⟩,⟨⟨Z366,(R (R Z4579 u36 36) u100 100),Z366,Z366⟩,⟨Z1341,Z5635,Z1341,Z1341⟩,⟨Z2347,(R (R Z6795 u24 24) u88 88),Z2347,Z2347⟩,(R u63 Z3235 63)⟩,⟨⟨Z579,(R Z4936 u76 76),Z579,Z579⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5834 u112 112),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2623 113),(R Z7107 u92 92),(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3458⟩⟩,⟨⟨⟨Z35,Z3739,Z35,Z35⟩,⟨(R u15 Z766 15),(R Z5174 u112 112),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z2009,(R (R Z6366 u24 24) u88 88),Z2009,Z2009⟩,⟨Z2871,(R (R Z7528 u24 24) u88 88),Z2871,Z2871⟩⟩,⟨⟨(R u65 Z226 65),(R Z4176 u112 112),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1076,(R (R Z5353 u36 36) u100 100),Z1076,Z1076⟩,⟨(R u110 Z2175 110),Z6576,(R u110 Z2175 110),(R u110 Z2175 110)⟩,⟨(R u124 Z3100 124),Z7834,(R u124 Z3100 124),(R u124 Z3100 124)⟩⟩,⟨⟨(R Z405 u88 88),(R Z4740 u76 76),(R Z405 u88 88),(R Z405 u88 88)⟩,⟨(R (R Z1420 u26 26) u60 60),Z5688,(R (R Z1420 u26 26) u60 60),(R (R Z1420 u26 26) u60 60)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6824 u92 92),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,(R u127 Z3260 127)⟩,⟨⟨(R u15 Z630 15),(R Z4979 u76 76),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5992,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u124 Z2678 124),(R (R Z7309 u24 24) u88 88),(R u124 Z2678 124),(R u124 Z2678 124)⟩,Z3536⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z3793,(R u82 (R u65 Z71 65) 82),(R u82 (R u65 Z71 65) 82)⟩,⟨Z917,Z5236,Z917,Z917⟩,⟨(R (R Z2053 u36 36) u38 38),(R (R Z6391 u24 24) u88 88),(R (R Z2053 u36 36) u38 38),(R (R Z2053 u36 36) u38 38)⟩,⟨Z2912,(R (R Z7547 u24 24) u88 88),Z2912,Z2912⟩⟩,⟨⟨Z276,Z4320,Z276,Z276⟩,⟨(R Z1151 u24 24),(R (R Z5381 u36 36) u100 100),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨Z2219,Z6635,Z2219,Z2219⟩,(R u127 Z3151 127)⟩,⟨⟨(R u65 Z450 65),Z4792,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1499,(R Z5734 u112 112),Z1499,Z1499⟩,⟨(R u113 Z2526 113),(R Z6934 u92 92),(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3317⟩,⟨⟨Z677,(R (R Z5008 u76 76) u112 112),Z677,Z677⟩,⟨(R Z1789 u36 36),Z6100,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u113 Z2743 113),(R (R (R Z7399 u24 24) u88 88) u92 92),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3591⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3832,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z966 u81 81),(R Z5264 u112 112),(R Z966 u81 81),(R Z966 u81 81)⟩,⟨Z2119,(R Z6452 u92 92),Z2119,Z2119⟩,⟨(R Z2986 u60 60),Z7625,(R Z2986 u60 60),(R Z2986 u60 60)⟩⟩,⟨⟨(R u15 Z305 15),(R (R Z4476 u36 36) u100 100),(R u15 Z305 15),(R u15 Z305 15)⟩,⟨(R u90 Z1264 90),Z5587,(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨(R (R Z2263 u36 36) u60 60),Z6712,(R (R Z2263 u36 36) u60 60),(R (R Z2263 u36 36) u60 60)⟩,(R Z3203 u46 46)⟩,⟨⟨(R u90 Z505 90),(R Z4904 u76 76),(R u90 Z505 90),(R u90 Z505 90)⟩,⟨(R u90 Z1533 90),(R (R (R Z5770 u36 36) u100 100) u112 112),(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨(R u49 Z2549 49),Z6999,(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3376⟩,⟨⟨(R u110 Z716 110),(R (R Z5047 u76 76) u112 112),(R u110 Z716 110),(R u110 Z716 110)⟩,⟨(R u102 Z1905 102),Z6163,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u102 Z2789 102),(R (R Z7491 u24 24) u88 88),(R u102 Z2789 102),(R u102 Z2789 102)⟩,Z3639⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3697,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u79 Z751 79),(R (R Z5138 u36 36) u100 100),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u110 (R u102 Z1967 102) 110),Z6338,(R u110 (R u102 Z1967 102) 110),(R u110 (R u102 Z1967 102) 110)⟩,⟨(R u127 Z2834 127),(R (R Z7514 u24 24) u88 88),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R (R Z192 u76 76) u100 100),(R (R Z4012 u36 36) u100 100),(R (R Z192 u76 76) u100 100),(R (R Z192 u76 76) u100 100)⟩,⟨Z1052,Z5311,Z1052,Z1052⟩,⟨(R u110 Z2163 110),Z6547,(R u110 Z2163 110),(R u110 Z2163 110)⟩,⟨(R u63 Z3036 63),Z7746,(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R Z379 u24 24),Z4628,(R Z379 u24 24),(R Z379 u24 24)⟩,⟨Z1366,(R Z5647 u112 112),Z1366,Z1366⟩,⟨(R u110 (R u102 Z2382 102) 110),(R (R Z6799 u24 24) u88 88),(R u110 (R u102 Z2382 102) 110),(R u110 (R u102 Z2382 102) 110)⟩,(R u63 Z3247 63)⟩,⟨⟨Z583,(R (R (R Z4942 u36 36) u76 76) u100 100),Z583,Z583⟩,⟨(R Z1630 u24 24),(R Z5849 u112 112),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u113 Z2634 113),(R Z7117 u92 92),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3465⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3759,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u79 Z787 79),(R Z5183 u112 112),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z2022,(R (R Z6372 u24 24) u88 88),Z2022,Z2022⟩,⟨(R Z2883 u24 24),(R (R Z7532 u24 24) u88 88),(R Z2883 u24 24),(R Z2883 u24 24)⟩⟩,⟨⟨(R u65 Z239 65),Z4204,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1096,Z5362,Z1096,Z1096⟩,⟨(R u110 Z2180 110),Z6595,(R u110 Z2180 110),(R u110 Z2180 110)⟩,⟨(R u124 Z3111 124),Z7852,(R u124 Z3111 124),(R u124 Z3111 124)⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4747 u76 76) u112 112),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1471,Z5706,Z1471,Z1471⟩,⟨(R Z2477 u46 46),Z6873,(R Z2477 u46 46),(R Z2477 u46 46)⟩,(R u63 Z3266 63)⟩,⟨⟨(R u79 Z645 79),(R Z4985 u76 76),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1712,(R (R Z6046 u24 24) u88 88),Z1712,Z1712⟩,⟨(R u124 Z2691 124),(R (R Z7313 u24 24) u88 88),(R u124 Z2691 124),(R u124 Z2691 124)⟩,Z3543⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3799,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z940,(R Z5243 u112 112),Z940,Z940⟩,⟨Z2066,(R (R Z6395 u24 24) u88 88),Z2066,Z2066⟩,⟨(R u113 Z2940 113),(R (R Z7552 u24 24) u88 88),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u102 Z283 102),Z4344,(R u102 Z283 102),(R u102 Z283 102)⟩,⟨Z1168,(R Z5404 u112 112),Z1168,Z1168⟩,⟨Z2230,Z6648,Z2230,Z2230⟩,(R u127 Z3162 127)⟩,⟨⟨Z460,Z4852,Z460,Z460⟩,⟨Z1504,(R Z5743 u112 112),Z1504,Z1504⟩,⟨(R u113 Z2531 113),(R (R Z6949 u24 24) u88 88),(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3324⟩,⟨⟨Z692,(R (R (R Z5014 u36 36) u76 76) u100 100),Z692,Z692⟩,⟨(R Z1813 u100 100),(R (R Z6116 u24 24) u88 88),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2753,(R (R Z7404 u24 24) u88 88),Z2753,Z2753⟩,Z3613⟩⟩,⟨⟨⟨Z147,Z3848,Z147,Z147⟩,⟨Z978,(R (R Z5270 u36 36) u100 100),Z978,Z978⟩,⟨Z2130,(R Z6467 u92 92),Z2130,Z2130⟩,⟨(R Z2990 u26 26),(R Z7646 u92 92),(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨(R u79 Z328 79),Z4512,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1277,Z5600,Z1277,Z1277⟩,⟨(R u124 Z2271 124),Z6721,(R u124 Z2271 124),(R u124 Z2271 124)⟩,(R u110 Z3213 110)⟩,⟨⟨(R u15 Z517 15),(R (R Z4917 u76 76) u112 112),(R u15 Z517 15),(R u15 Z517 15)⟩,⟨Z1540,(R (R (R Z5775 u36 36) u100 100) u112 112),Z1540,Z1540⟩,⟨(R u113 (R u82 Z2571 82) 113),(R (R Z7068 u24 24) u88 88),(R u113 (R u82 Z2571 82) 113),(R u113 (R u82 Z2571 82) 113)⟩,Z3397⟩,⟨⟨(R u15 Z728 15),Z5061,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u102 Z1951 102),(R (R Z6238 u24 24) u88 88),(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨(R u102 Z2793 102),(R (R Z7496 u24 24) u88 88),(R u102 Z2793 102),(R u102 Z2793 102)⟩,Z3645⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3718,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u79 Z757 79),Z5145,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u102 Z1973 102),(R (R (R Z6354 u24 24) u88 88) u92 92),(R u102 Z1973 102),(R u102 Z1973 102)⟩,⟨(R u127 Z2846 127),(R (R Z7519 u24 24) u88 88),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u1 Z199 1),(R Z4076 u76 76),(R u1 Z199 1),(R u1 Z199 1)⟩,⟨Z1063,(R Z5323 u112 112),Z1063,Z1063⟩,⟨(R u110 Z2167 110),Z6558,(R u110 Z2167 110),(R u110 Z2167 110)⟩,⟨(R u127 (R u124 Z3050 124) 127),Z7757,(R u127 (R u124 Z3050 124) 127),(R u127 (R u124 Z3050 124) 127)⟩⟩,⟨⟨Z390,Z4676,Z390,Z390⟩,⟨(R Z1389 u92 92),Z5656,(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R u110 (R u102 Z2394 102) 110),(R (R Z6804 u24 24) u88 88),(R u110 (R u102 Z2394 102) 110),(R u110 (R u102 Z2394 102) 110)⟩,(R u127 Z3251 127)⟩,⟨⟨Z588,(R (R Z4948 u76 76) u112 112),Z588,Z588⟩,⟨(R (R Z1654 u88 88) u92 92),Z5915,(R (R Z1654 u88 88) u92 92),(R (R Z1654 u88 88) u92 92)⟩,⟨Z2647,Z7135,Z2647,Z2647⟩,Z3501⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3763,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u49 (R u1 Z830 1) 49),Z5196,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2028,(R (R Z6376 u24 24) u88 88),Z2028,Z2028⟩,⟨Z2891,(R (R Z7538 u24 24) u88 88),Z2891,Z2891⟩⟩,⟨⟨Z258,(R (R Z4216 u36 36) u100 100),Z258,Z258⟩,⟨(R u82 Z1109 82),(R Z5369 u112 112),(R u82 Z1109 82),(R u82 Z1109 82)⟩,⟨Z2189,Z6607,Z2189,Z2189⟩,(R u124 (R Z3120 u92 92) 124)⟩,⟨⟨(R u1 Z426 1),(R Z4764 u112 112),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1482,(R (R Z5712 u36 36) u100 100),Z1482,Z1482⟩,⟨(R u49 Z2510 49),Z6882,(R u49 Z2510 49),(R u49 Z2510 49)⟩,(R u63 Z3273 63)⟩,⟨⟨(R u79 Z656 79),(R Z4991 u76 76),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R Z1736 u36 36),Z6067,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u49 Z2707 49),(R (R Z7319 u24 24) u88 88),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3559⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3813,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z950,(R (R Z5248 u36 36) u100 100),Z950,Z950⟩,⟨Z2084,(R (R Z6400 u24 24) u88 88),Z2084,Z2084⟩,⟨(R u113 Z2952 113),(R (R Z7558 u24 24) u88 88),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z287,Z4360,Z287,Z287⟩,⟨(R Z1179 u88 88),(R Z5439 u112 112),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2238,Z6663,Z2238,Z2238⟩,(R u127 Z3166 127)⟩,⟨⟨(R Z482 u26 26),(R (R Z4862 u36 36) u100 100),(R Z482 u26 26),(R Z482 u26 26)⟩,⟨Z1514,(R (R Z5761 u36 36) u100 100),Z1514,Z1514⟩,⟨(R u113 Z2537 113),(R (R Z6954 u24 24) u88 88),(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3328⟩,⟨⟨(R Z696 u46 46),(R (R (R Z5020 u36 36) u76 76) u100 100),(R Z696 u46 46),(R Z696 u46 46)⟩,⟨Z1871,Z6132,Z1871,Z1871⟩,⟨(R Z2774 u38 38),(R (R Z7410 u24 24) u88 88),(R Z2774 u38 38),(R Z2774 u38 38)⟩,Z3617⟩⟩,⟨⟨⟨Z162,Z3866,Z162,Z162⟩,⟨(R u82 Z999 82),(R (R Z5274 u36 36) u100 100),(R u82 Z999 82),(R u82 Z999 82)⟩,⟨Z2135,Z6495,Z2135,Z2135⟩,⟨(R u124 (R u90 Z2995 90) 124),(R Z7659 u92 92),(R u124 (R u90 Z2995 90) 124),(R u124 (R u90 Z2995 90) 124)⟩⟩,⟨⟨(R u79 Z340 79),Z4525,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u90 Z1321 90),Z5607,(R u90 Z1321 90),(R u90 Z1321 90)⟩,⟨Z2313,Z6737,Z2313,Z2313⟩,(R u110 Z3219 110)⟩,⟨⟨(R u15 Z531 15),(R Z4925 u76 76),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1550,(R (R Z5782 u36 36) u100 100),Z1550,Z1550⟩,⟨(R u113 (R u82 Z2576 82) 113),(R (R Z7085 u24 24) u88 88),(R u113 (R u82 Z2576 82) 113),(R u113 (R u82 Z2576 82) 113)⟩,Z3417⟩,⟨⟨(R u15 Z734 15),(R (R Z5078 u36 36) u100 100),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R u110 (R u102 Z1955 102) 110),Z6264,(R u110 (R u102 Z1955 102) 110),(R u110 (R u102 Z1955 102) 110)⟩,⟨Z2797,(R (R (R Z7501 u24 24) u88 88) u92 92),Z2797,Z2797⟩,Z3663⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3680,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u79 Z744 79),Z5116,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u102 Z1960 102),Z6300,(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R u63 Z2808 63),(R (R (R Z7506 u24 24) u88 88) u92 92),(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨(R Z167 u36 36),Z3880,(R Z167 u36 36),(R Z167 u36 36)⟩,⟨Z1023,Z5295,Z1023,Z1023⟩,⟨Z2144,Z6522,Z2144,Z2144⟩,⟨(R u124 (R u90 Z3004 90) 124),(R Z7672 u92 92),(R u124 (R u90 Z3004 90) 124),(R u124 (R u90 Z3004 90) 124)⟩⟩,⟨⟨Z353,(R (R Z4572 u36 36) u100 100),Z353,Z353⟩,⟨(R u90 (R u82 Z1332 82) 90),(R (R Z5616 u36 36) u100 100),(R u90 (R u82 Z1332 82) 90),(R u90 (R u82 Z1332 82) 90)⟩,⟨(R u110 Z2328 110),(R Z6781 u92 92),(R u110 Z2328 110),(R u110 Z2328 110)⟩,Z3225⟩,⟨⟨(R u79 Z557 79),(R Z4931 u76 76),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5819 u112 112),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u49 Z2610 49),(R (R Z7092 u24 24) u88 88),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3452⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3729,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u15 Z763 15),(R (R (R Z5153 u36 36) u100 100) u112 112),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1990,(R (R Z6362 u24 24) u88 88),Z1990,Z1990⟩,⟨Z2855,(R (R Z7524 u24 24) u88 88),Z2855,Z2855⟩⟩,⟨⟨(R u1 Z213 1),(R Z4112 u76 76),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R Z1072 u81 81),Z5345,(R Z1072 u81 81),(R Z1072 u81 81)⟩,⟨Z2172,Z6571,Z2172,Z2172⟩,⟨(R u127 Z3062 127),Z7788,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R Z402 u88 88),(R Z4720 u112 112),(R Z402 u88 88),(R Z402 u88 88)⟩,⟨Z1402,(R (R (R Z5668 u36 36) u100 100) u112 112),Z1402,Z1402⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6815,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,(R u127 Z3257 127)⟩,⟨⟨(R u15 Z619 15),(R (R (R Z4956 u36 36) u76 76) u100 100),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5970,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R (R Z2671 u36 36) u60 60),Z7166,(R (R Z2671 u36 36) u60 60),(R (R Z2671 u36 36) u60 60)⟩,Z3521⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3771,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u90 (R u82 Z907 82) 90),Z5207,(R u90 (R u82 Z907 82) 90),(R u90 (R u82 Z907 82) 90)⟩,⟨Z2040,(R (R Z6383 u24 24) u88 88),Z2040,Z2040⟩,⟨(R Z2909 u88 88),(R (R Z7544 u24 24) u88 88),(R Z2909 u88 88),(R Z2909 u88 88)⟩⟩,⟨⟨(R Z272 u38 38),(R (R Z4273 u36 36) u100 100),(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R Z1126 u88 88),(R (R Z5376 u36 36) u100 100),(R Z1126 u88 88),(R Z1126 u88 88)⟩,⟨Z2212,Z6628,Z2212,Z2212⟩,(R u63 Z3127 63)⟩,⟨⟨(R u65 Z446 65),(R Z4780 u112 112),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1495,Z5727,Z1495,Z1495⟩,⟨(R u49 Z2518 49),Z6927,(R u49 Z2518 49),(R u49 Z2518 49)⟩,(R u127 (R u124 Z3295 124) 127)⟩,⟨⟨Z669,(R (R (R Z5002 u36 36) u76 76) u100 100),Z669,Z669⟩,⟨Z1785,Z6083,Z1785,Z1785⟩,⟨(R u113 Z2733 113),Z7351,(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3585⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3829,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z963,(R (R Z5258 u36 36) u100 100),Z963,Z963⟩,⟨Z2110,Z6424,Z2110,Z2110⟩,⟨Z2961,(R (R Z7566 u24 24) u88 88),Z2961,Z2961⟩⟩,⟨⟨(R u102 Z293 102),Z4452,(R u102 Z293 102),(R u102 Z293 102)⟩,⟨(R Z1259 u26 26),(R (R Z5466 u36 36) u100 100),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2246,Z6688,Z2246,Z2246⟩,(R Z3200 u46 46)⟩,⟨⟨(R u90 Z495 90),Z4888,(R u90 Z495 90),(R u90 Z495 90)⟩,⟨Z1528,(R (R Z5767 u36 36) u100 100),Z1528,Z1528⟩,⟨(R u49 Z2544 49),(R Z6975 u92 92),(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3359⟩,⟨⟨(R u110 Z710 110),(R (R Z5043 u76 76) u112 112),(R u110 Z710 110),(R u110 Z710 110)⟩,⟨(R u102 Z1899 102),Z6148,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨Z2783,Z7456,Z2783,Z2783⟩,Z3633⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3691,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u79 Z748 79),(R Z5134 u112 112),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u110 (R u102 Z1964 102) 110),Z6326,(R u110 (R u102 Z1964 102) 110),(R u110 (R u102 Z1964 102) 110)⟩,⟨(R u63 Z2821 63),(R (R (R Z7511 u24 24) u88 88) u92 92),(R u63 Z2821 63),(R u63 Z2821 63)⟩⟩,⟨⟨(R (R Z189 u76 76) u100 100),Z3942,(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨Z1046,Z5304,Z1046,Z1046⟩,⟨Z2151,Z6539,Z2151,Z2151⟩,⟨(R u90 Z3009 90),Z7700,(R u90 Z3009 90),(R u90 Z3009 90)⟩⟩,⟨⟨(R Z374 u24 24),(R (R Z4580 u36 36) u100 100),(R Z374 u24 24),(R Z374 u24 24)⟩,⟨Z1343,Z5637,Z1343,Z1343⟩,⟨(R u110 (R u102 Z2379 102) 110),(R (R Z6796 u24 24) u88 88),(R u110 (R u102 Z2379 102) 110),(R u110 (R u102 Z2379 102) 110)⟩,(R u63 Z3238 63)⟩,⟨⟨Z580,(R Z4939 u76 76),Z580,Z580⟩,⟨Z1606,(R Z5839 u112 112),Z1606,Z1606⟩,⟨(R u113 Z2624 113),(R Z7108 u92 92),(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3460⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3741,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u15 Z767 15),Z5175,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z2010,(R (R Z6368 u24 24) u88 88),Z2010,Z2010⟩,⟨Z2873,(R (R Z7529 u24 24) u88 88),Z2873,Z2873⟩⟩,⟨⟨(R u65 Z227 65),Z4189,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1084,Z5356,Z1084,Z1084⟩,⟨Z2176,Z6580,Z2176,Z2176⟩,⟨(R u124 Z3105 124),Z7835,(R u124 Z3105 124),(R u124 Z3105 124)⟩⟩,⟨⟨Z406,(R (R (R Z4741 u36 36) u76 76) u100 100),Z406,Z406⟩,⟨Z1447,Z5692,Z1447,Z1447⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6827 u92 92),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,(R u127 Z3261 127)⟩,⟨⟨(R u15 Z631 15),(R (R (R Z4981 u36 36) u76 76) u100 100),(R u15 Z631 15),(R u15 Z631 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6018,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u124 Z2682 124),(R (R Z7310 u24 24) u88 88),(R u124 Z2682 124),(R u124 Z2682 124)⟩,Z3538⟩⟩,⟨⟨⟨Z88,Z3794,Z88,Z88⟩,⟨Z922,(R (R Z5237 u36 36) u100 100),Z922,Z922⟩,⟨(R (R Z2056 u36 36) u38 38),(R (R Z6392 u24 24) u88 88),(R (R Z2056 u36 36) u38 38),(R (R Z2056 u36 36) u38 38)⟩,⟨(R u49 Z2920 49),(R (R Z7549 u24 24) u88 88),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u102 Z277 102),Z4324,(R u102 Z277 102),(R u102 Z277 102)⟩,⟨(R Z1153 u24 24),Z5397,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2223,Z6636,Z2223,Z2223⟩,(R u127 Z3152 127)⟩,⟨⟨(R u65 Z452 65),(R (R Z4803 u36 36) u100 100),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1500,Z5735,Z1500,Z1500⟩,⟨(R u113 Z2527 113),(R (R Z6946 u24 24) u88 88),(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3318⟩,⟨⟨Z679,(R Z5009 u76 76),Z679,Z679⟩,⟨Z1808,Z6110,Z1808,Z1808⟩,⟨(R u113 Z2744 113),(R (R Z7400 u24 24) u88 88),(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3594⟩⟩,⟨⟨⟨Z139,Z3842,Z139,Z139⟩,⟨(R Z967 u81 81),Z5265,(R Z967 u81 81),(R Z967 u81 81)⟩,⟨Z2121,(R Z6456 u92 92),Z2121,Z2121⟩,⟨(R (R Z2987 u26 26) u60 60),(R Z7638 u92 92),(R (R Z2987 u26 26) u60 60),(R (R Z2987 u26 26) u60 60)⟩⟩,⟨⟨(R u15 Z308 15),Z4484,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u90 Z1265 90),(R (R Z5588 u36 36) u100 100),(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨(R Z2265 u60 60),Z6713,(R Z2265 u60 60),(R Z2265 u60 60)⟩,Z3208⟩,⟨⟨(R Z507 u76 76),(R Z4909 u76 76),(R Z507 u76 76),(R Z507 u76 76)⟩,⟨(R u90 Z1537 90),(R (R Z5771 u36 36) u100 100),(R u90 Z1537 90),(R u90 Z1537 90)⟩,⟨(R u113 Z2568 113),Z7026,(R u113 Z2568 113),(R u113 Z2568 113)⟩,Z3380⟩,⟨⟨Z718,(R (R Z5051 u76 76) u112 112),Z718,Z718⟩,⟨(R u102 Z1906 102),Z6164,(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨Z2790,(R (R Z7493 u24 24) u88 88),Z2790,Z2790⟩,Z3641⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3701,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u79 Z753 79),Z5140,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u110 (R u102 Z1968 102) 110),Z6348,(R u110 (R u102 Z1968 102) 110),(R u110 (R u102 Z1968 102) 110)⟩,⟨(R u127 Z2837 127),(R (R Z7515 u24 24) u88 88),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R (R Z193 u76 76) u100 100),Z4020,(R (R Z193 u76 76) u100 100),(R (R Z193 u76 76) u100 100)⟩,⟨Z1053,Z5316,Z1053,Z1053⟩,⟨Z2164,Z6548,Z2164,Z2164⟩,⟨(R u63 Z3037 63),Z7752,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z380,(R Z4636 u112 112),Z380,Z380⟩,⟨Z1381,(R Z5649 u112 112),Z1381,Z1381⟩,⟨(R u110 (R u102 Z2383 102) 110),(R (R Z6800 u24 24) u88 88),(R u110 (R u102 Z2383 102) 110),(R u110 (R u102 Z2383 102) 110)⟩,(R u127 Z3248 127)⟩,⟨⟨Z585,(R Z4944 u76 76),Z585,Z585⟩,⟨(R Z1631 u24 24),(R Z5853 u112 112),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u113 Z2635 113),Z7123,(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3467⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3760,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u79 Z792 79),(R Z5189 u112 112),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z2024,(R (R Z6373 u24 24) u88 88),Z2024,Z2024⟩,⟨(R Z2884 u24 24),(R (R Z7533 u24 24) u88 88),(R Z2884 u24 24),(R Z2884 u24 24)⟩⟩,⟨⟨Z244,Z4208,Z244,Z244⟩,⟨(R Z1100 u24 24),(R (R Z5363 u36 36) u100 100),(R Z1100 u24 24),(R Z1100 u24 24)⟩,⟨(R u110 Z2181 110),Z6596,(R u110 Z2181 110),(R u110 Z2181 110)⟩,(R u124 Z3114 124)⟩,⟨⟨(R u1 Z415 1),Z4756,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1473,(R (R Z5709 u36 36) u100 100),Z1473,Z1473⟩,⟨(R Z2478 u46 46),Z6875,(R Z2478 u46 46),(R Z2478 u46 46)⟩,(R u63 Z3267 63)⟩,⟨⟨(R u79 Z646 79),(R (R Z4987 u76 76) u112 112),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R (R Z1733 u36 36) u38 38),(R (R Z6047 u24 24) u88 88),(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨(R Z2696 u100 100),(R (R Z7315 u24 24) u88 88),(R Z2696 u100 100),(R Z2696 u100 100)⟩,Z3553⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3800,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z941,Z5244,Z941,Z941⟩,⟨(R u102 Z2072 102),(R (R Z6396 u24 24) u88 88),(R u102 Z2072 102),(R u102 Z2072 102)⟩,⟨(R u113 Z2943 113),(R (R Z7554 u24 24) u88 88),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z284,Z4348,Z284,Z284⟩,⟨Z1171,(R Z5412 u112 112),Z1171,Z1171⟩,⟨Z2235,Z6652,Z2235,Z2235⟩,(R u127 Z3163 127)⟩,⟨⟨Z470,(R Z4855 u112 112),Z470,Z470⟩,⟨Z1508,(R Z5747 u112 112),Z1508,Z1508⟩,⟨(R u113 Z2532 113),(R (R Z6950 u24 24) u88 88),(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3325⟩,⟨⟨(R Z693 u46 46),(R (R (R Z5015 u36 36) u76 76) u100 100),(R Z693 u46 46),(R Z693 u46 46)⟩,⟨(R Z1814 u100 100),Z6120,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2755,(R (R Z7406 u24 24) u88 88),Z2755,Z2755⟩,Z3614⟩⟩,⟨⟨⟨Z152,Z3849,Z152,Z152⟩,⟨Z979,(R (R Z5271 u36 36) u100 100),Z979,Z979⟩,⟨Z2131,(R Z6472 u92 92),Z2131,Z2131⟩,⟨(R (R Z2991 u26 26) u60 60),(R Z7649 u92 92),(R (R Z2991 u26 26) u60 60),(R (R Z2991 u26 26) u60 60)⟩⟩,⟨⟨(R u79 Z331 79),(R (R Z4513 u36 36) u100 100),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R Z1287 u81 81),Z5601,(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨(R (R (R Z2290 u76 76) u100 100) u112 112),Z6726,(R (R (R Z2290 u76 76) u100 100) u112 112),(R (R (R Z2290 u76 76) u100 100) u112 112)⟩,Z3214⟩,⟨⟨(R u15 Z518 15),(R Z4920 u76 76),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u90 Z1543 90),(R (R Z5776 u36 36) u100 100),(R u90 Z1543 90),(R u90 Z1543 90)⟩,⟨(R u113 Z2572 113),(R Z7070 u92 92),(R u113 Z2572 113),(R u113 Z2572 113)⟩,Z3399⟩,⟨⟨(R u15 Z730 15),Z5062,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u110 (R u102 Z1952 102) 110),(R (R Z6240 u24 24) u88 88),(R u110 (R u102 Z1952 102) 110),(R u110 (R u102 Z1952 102) 110)⟩,⟨Z2794,(R (R Z7498 u24 24) u88 88),Z2794,Z2794⟩,Z3649⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3722,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u15 Z759 15),Z5147,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1977,(R (R Z6357 u24 24) u88 88),Z1977,Z1977⟩,⟨(R u127 Z2847 127),(R (R Z7520 u24 24) u88 88),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u1 Z200 1),(R (R (R Z4084 u36 36) u76 76) u100 100),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1064,Z5340,Z1064,Z1064⟩,⟨(R u110 Z2168 110),Z6559,(R u110 Z2168 110),(R u110 Z2168 110)⟩,⟨(R u127 (R u124 Z3051 124) 127),Z7761,(R u127 (R u124 Z3051 124) 127),(R u127 (R u124 Z3051 124) 127)⟩⟩,⟨⟨Z392,(R Z4680 u112 112),Z392,Z392⟩,⟨(R Z1390 u92 92),(R Z5659 u112 112),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R (R u110 Z2397 110) u112 112),(R (R Z6805 u24 24) u88 88),(R (R u110 Z2397 110) u112 112),(R (R u110 Z2397 110) u112 112)⟩,(R u127 Z3252 127)⟩,⟨⟨Z589,(R Z4949 u76 76),Z589,Z589⟩,⟨(R Z1656 u88 88),Z5931,(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨Z2660,Z7158,Z2660,Z2660⟩,Z3503⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z3764,(R u82 (R u65 Z64 65) 82),(R u82 (R u65 Z64 65) 82)⟩,⟨(R u49 (R u1 Z831 1) 49),Z5197,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2029,(R (R Z6378 u24 24) u88 88),Z2029,Z2029⟩,⟨Z2896,(R (R Z7539 u24 24) u88 88),Z2896,Z2896⟩⟩,⟨⟨Z261,Z4224,Z261,Z261⟩,⟨Z1111,Z5370,Z1111,Z1111⟩,⟨Z2191,Z6608,Z2191,Z2191⟩,(R u124 (R Z3121 u92 92) 124)⟩,⟨⟨(R u65 Z434 65),Z4771,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1490,(R (R (R Z5713 u36 36) u100 100) u112 112),Z1490,Z1490⟩,⟨(R u49 Z2511 49),(R (R Z6887 u24 24) u88 88),(R u49 Z2511 49),(R u49 Z2511 49)⟩,(R u63 Z3274 63)⟩,⟨⟨(R u79 Z657 79),(R (R (R Z4992 u36 36) u76 76) u100 100),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R Z1737 u38 38),Z6068,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u49 Z2719 49),(R Z7333 u92 92),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3560⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3816,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z951,Z5251,Z951,Z951⟩,⟨Z2104,Z6408,Z2104,Z2104⟩,⟨(R u113 Z2953 113),(R (R Z7559 u24 24) u88 88),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u102 Z288 102),Z4368,(R u102 Z288 102),(R u102 Z288 102)⟩,⟨(R Z1180 u88 88),Z5443,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2240,Z6667,Z2240,Z2240⟩,Z3175⟩,⟨⟨(R Z483 u26 26),(R (R Z4863 u36 36) u100 100),(R Z483 u26 26),(R Z483 u26 26)⟩,⟨Z1515,(R (R Z5762 u36 36) u100 100),Z1515,Z1515⟩,⟨(R u113 (R Z2540 u81 81) 113),(R (R Z6956 u24 24) u88 88),(R u113 (R Z2540 u81 81) 113),(R u113 (R Z2540 u81 81) 113)⟩,Z3351⟩,⟨⟨(R Z697 u46 46),(R Z5036 u76 76),(R Z697 u46 46),(R Z697 u46 46)⟩,⟨(R Z1892 u38 38),Z6139,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R Z2776 u38 38),(R Z7423 u92 92),(R Z2776 u38 38),(R Z2776 u38 38)⟩,Z3618⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3868,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R u82 Z1000 82),(R (R Z5276 u36 36) u100 100),(R u82 Z1000 82),(R u82 Z1000 82)⟩,⟨Z2136,Z6503,Z2136,Z2136⟩,⟨(R u90 Z2998 90),(R Z7660 u92 92),(R u90 Z2998 90),(R u90 Z2998 90)⟩⟩,⟨⟨(R u79 Z341 79),(R (R Z4557 u36 36) u100 100),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R u90 (R u82 Z1322 82) 90),(R (R Z5609 u36 36) u100 100),(R u90 (R u82 Z1322 82) 90),(R u90 (R u82 Z1322 82) 90)⟩,⟨(R Z2318 u46 46),Z6746,(R Z2318 u46 46),(R Z2318 u46 46)⟩,(R u110 Z3220 110)⟩,⟨⟨(R u79 Z550 79),(R Z4926 u76 76),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R (R Z5783 u36 36) u100 100) u112 112),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 (R u82 Z2577 82) 113),(R (R Z7086 u24 24) u88 88),(R u113 (R u82 Z2577 82) 113),(R u113 (R u82 Z2577 82) 113)⟩,Z3418⟩,⟨⟨(R u15 Z735 15),Z5081,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u102 Z1956 102),Z6272,(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R u102 Z2798 102),(R (R (R Z7502 u24 24) u88 88) u92 92),(R u102 Z2798 102),(R u102 Z2798 102)⟩,Z3665⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3686,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u79 Z745 79),Z5127,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u110 (R u102 Z1961 102) 110),(R Z6302 u92 92),(R u110 (R u102 Z1961 102) 110),(R u110 (R u102 Z1961 102) 110)⟩,⟨(R u63 Z2811 63),(R (R (R Z7507 u24 24) u88 88) u92 92),(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨Z173,Z3881,Z173,Z173⟩,⟨Z1025,Z5297,Z1025,Z1025⟩,⟨Z2145,Z6534,Z2145,Z2145⟩,⟨(R u124 Z3005 124),(R Z7677 u92 92),(R u124 Z3005 124),(R u124 Z3005 124)⟩⟩,⟨⟨Z354,(R (R (R Z4576 u36 36) u100 100) u112 112),Z354,Z354⟩,⟨(R u90 (R u82 Z1334 82) 90),Z5632,(R u90 (R u82 Z1334 82) 90),(R u90 (R u82 Z1334 82) 90)⟩,⟨(R u110 Z2329 110),(R (R Z6793 u24 24) u88 88),(R u110 Z2329 110),(R u110 Z2329 110)⟩,(R u63 Z3232 63)⟩,⟨⟨Z569,(R (R Z4933 u76 76) u112 112),Z569,Z569⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5824 u112 112),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2621 113),(R (R Z7093 u24 24) u88 88),(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3455⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3733,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u15 Z764 15),(R (R Z5154 u36 36) u100 100),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z2001,(R (R Z6363 u24 24) u88 88),Z2001,Z2001⟩,⟨Z2859,(R (R Z7525 u24 24) u88 88),Z2859,Z2859⟩⟩,⟨⟨(R u65 Z221 65),(R Z4120 u76 76),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1074 u81 81),(R Z5348 u112 112),(R Z1074 u81 81),(R Z1074 u81 81)⟩,⟨(R u110 Z2173 110),Z6572,(R u110 Z2173 110),(R u110 Z2173 110)⟩,⟨(R u127 Z3063 127),Z7789,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R Z403 u88 88),Z4728,(R Z403 u88 88),(R Z403 u88 88)⟩,⟨Z1411,(R (R Z5669 u36 36) u100 100),Z1411,Z1411⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6818 u92 92),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,(R u127 Z3258 127)⟩,⟨⟨(R u15 Z621 15),(R Z4959 u76 76),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5974 u24 24) u88 88),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R (R Z2672 u36 36) u60 60),(R (R Z7307 u24 24) u88 88),(R (R Z2672 u36 36) u60 60),(R (R Z2672 u36 36) u60 60)⟩,Z3524⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z3773,(R u82 (R u65 Z69 65) 82),(R u82 (R u65 Z69 65) 82)⟩,⟨(R u90 (R u82 Z908 82) 90),(R (R Z5212 u36 36) u100 100),(R u90 (R u82 Z908 82) 90),(R u90 (R u82 Z908 82) 90)⟩,⟨Z2050,(R (R Z6384 u24 24) u88 88),Z2050,Z2050⟩,⟨(R Z2910 u88 88),(R (R Z7545 u24 24) u88 88),(R Z2910 u88 88),(R Z2910 u88 88)⟩⟩,⟨⟨(R Z273 u38 38),(R (R Z4275 u36 36) u100 100),(R Z273 u38 38),(R Z273 u38 38)⟩,⟨Z1129,(R (R (R Z5378 u36 36) u100 100) u112 112),Z1129,Z1129⟩,⟨Z2217,Z6631,Z2217,Z2217⟩,(R u63 Z3128 63)⟩,⟨⟨(R u65 Z447 65),Z4783,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1496,Z5731,Z1496,Z1496⟩,⟨(R u49 Z2524 49),(R (R Z6932 u24 24) u88 88),(R u49 Z2524 49),(R u49 Z2524 49)⟩,(R u127 (R u124 Z3297 124) 127)⟩,⟨⟨Z671,(R Z5004 u76 76),Z671,Z671⟩,⟨(R Z1786 u36 36),Z6084,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u113 Z2738 113),Z7389,(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3586⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3830,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z964 u81 81),Z5260,(R Z964 u81 81),(R Z964 u81 81)⟩,⟨Z2112,Z6438,Z2112,Z2112⟩,⟨Z2965,Z7583,Z2965,Z2965⟩⟩,⟨⟨Z294,(R Z4456 u112 112),Z294,Z294⟩,⟨(R Z1260 u26 26),(R (R (R Z5469 u36 36) u100 100) u112 112),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2249,Z6702,Z2249,Z2249⟩,(R Z3201 u46 46)⟩,⟨⟨(R u90 Z502 90),(R Z4894 u112 112),(R u90 Z502 90),(R u90 Z502 90)⟩,⟨(R u90 Z1531 90),(R (R Z5768 u36 36) u100 100),(R u90 Z1531 90),(R u90 Z1531 90)⟩,⟨(R u49 Z2546 49),(R Z6977 u92 92),(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3372⟩,⟨⟨Z711,(R Z5044 u76 76),Z711,Z711⟩,⟨(R u102 Z1900 102),Z6158,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u102 Z2787 102),(R (R (R Z7489 u24 24) u88 88) u92 92),(R u102 Z2787 102),(R u102 Z2787 102)⟩,Z3635⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3692,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u79 Z749 79),Z5135,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u110 (R u102 Z1965 102) 110),Z6328,(R u110 (R u102 Z1965 102) 110),(R u110 (R u102 Z1965 102) 110)⟩,⟨(R u63 Z2824 63),(R (R Z7512 u24 24) u88 88),(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨(R Z190 u100 100),Z3992,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z1048,(R Z5307 u112 112),Z1048,Z1048⟩,⟨Z2152,Z6543,Z2152,Z2152⟩,⟨Z3018,Z7718,Z3018,Z3018⟩⟩,⟨⟨(R Z377 u24 24),(R (R Z4588 u36 36) u100 100),(R Z377 u24 24),(R Z377 u24 24)⟩,⟨Z1350,(R Z5639 u112 112),Z1350,Z1350⟩,⟨(R u110 Z2380 110),(R (R Z6797 u24 24) u88 88),(R u110 Z2380 110),(R u110 Z2380 110)⟩,(R u63 Z3239 63)⟩,⟨⟨Z581,(R Z4940 u76 76),Z581,Z581⟩,⟨(R Z1627 u24 24),Z5840,(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u113 Z2632 113),(R Z7112 u92 92),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3462⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3756,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u15 Z768 15),Z5177,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z2015,(R (R Z6370 u24 24) u88 88),Z2015,Z2015⟩,⟨(R Z2881 u24 24),(R (R Z7530 u24 24) u88 88),(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨(R u65 Z232 65),Z4191,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1085,(R Z5359 u112 112),Z1085,Z1085⟩,⟨Z2177,Z6584,Z2177,Z2177⟩,⟨(R u124 Z3108 124),Z7847,(R u124 Z3108 124),(R u124 Z3108 124)⟩⟩,⟨⟨(R u1 Z408 1),(R Z4743 u76 76),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1452,(R Z5694 u112 112),Z1452,Z1452⟩,⟨(R Z2475 u46 46),Z6837,(R Z2475 u46 46),(R Z2475 u46 46)⟩,(R u127 Z3263 127)⟩,⟨⟨(R u15 Z633 15),(R Z4983 u76 76),(R u15 Z633 15),(R u15 Z633 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6031,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u124 Z2684 124),(R (R Z7311 u24 24) u88 88),(R u124 Z2684 124),(R u124 Z2684 124)⟩,Z3540⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3795,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z925,Z5239,Z925,Z925⟩,⟨(R u102 Z2059 102),(R (R Z6393 u24 24) u88 88),(R u102 Z2059 102),(R u102 Z2059 102)⟩,⟨(R u49 Z2921 49),(R (R Z7550 u24 24) u88 88),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z281,(R (R Z4332 u36 36) u100 100),Z281,Z281⟩,⟨(R Z1154 u24 24),(R Z5399 u112 112),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2224,Z6643,Z2224,Z2224⟩,(R u127 Z3153 127)⟩,⟨⟨Z455,(R (R Z4828 u36 36) u100 100),Z455,Z455⟩,⟨Z1502,Z5737,Z1502,Z1502⟩,⟨(R u113 Z2528 113),(R (R (R Z6947 u24 24) u88 88) u92 92),(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3320⟩,⟨⟨Z683,(R Z5011 u76 76),Z683,Z683⟩,⟨Z1809,(R (R Z6114 u24 24) u88 88),Z1809,Z1809⟩,⟨(R u113 Z2745 113),(R (R Z7401 u24 24) u88 88),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3595⟩⟩,⟨⟨⟨Z141,Z3845,Z141,Z141⟩,⟨(R Z969 u81 81),Z5267,(R Z969 u81 81),(R Z969 u81 81)⟩,⟨Z2122,(R Z6460 u92 92),Z2122,Z2122⟩,⟨(R (R Z2988 u26 26) u60 60),(R Z7640 u92 92),(R (R Z2988 u26 26) u60 60),(R (R Z2988 u26 26) u60 60)⟩⟩,⟨⟨(R u15 Z309 15),Z4496,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u90 Z1267 90),Z5597,(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨(R (R Z2266 u36 36) u60 60),(R (R Z6717 u24 24) u88 88),(R (R Z2266 u36 36) u60 60),(R (R Z2266 u36 36) u60 60)⟩,(R u110 Z3209 110)⟩,⟨⟨Z512,(R Z4910 u76 76),Z512,Z512⟩,⟨(R u90 Z1538 90),(R (R Z5773 u36 36) u100 100),(R u90 Z1538 90),(R u90 Z1538 90)⟩,⟨(R u113 Z2569 113),(R (R Z7054 u24 24) u88 88),(R u113 Z2569 113),(R u113 Z2569 113)⟩,Z3392⟩,⟨⟨(R u15 Z726 15),Z5057,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1911,Z6168,Z1911,Z1911⟩,⟨(R u102 Z2791 102),(R (R Z7494 u24 24) u88 88),(R u102 Z2791 102),(R u102 Z2791 102)⟩,Z3642⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3703,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u79 Z754 79),Z5141,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u102 Z1969 102),(R (R Z6350 u24 24) u88 88),(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R u127 Z2840 127),(R (R Z7516 u24 24) u88 88),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨Z194,Z4048,Z194,Z194⟩,⟨Z1057,(R (R Z5317 u36 36) u100 100),Z1057,Z1057⟩,⟨Z2165,Z6551,Z2165,Z2165⟩,⟨(R u127 (R u124 Z3045 124) 127),Z7753,(R u127 (R u124 Z3045 124) 127),(R u127 (R u124 Z3045 124) 127)⟩⟩,⟨⟨Z383,Z4640,Z383,Z383⟩,⟨Z1382,(R (R Z5653 u36 36) u100 100),Z1382,Z1382⟩,⟨(R u110 (R u102 Z2391 102) 110),(R (R Z6801 u24 24) u88 88),(R u110 (R u102 Z2391 102) 110),(R u110 (R u102 Z2391 102) 110)⟩,(R u127 Z3249 127)⟩,⟨⟨Z586,(R Z4945 u76 76),Z586,Z586⟩,⟨Z1648,(R Z5857 u112 112),Z1648,Z1648⟩,⟨(R u113 Z2636 113),Z7131,(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3498⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3761,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R Z810 u76 76) u112 112),Z5191,(R (R Z810 u76 76) u112 112),(R (R Z810 u76 76) u112 112)⟩,⟨Z2025,(R (R Z6374 u24 24) u88 88),Z2025,Z2025⟩,⟨(R Z2885 u24 24),(R (R Z7534 u24 24) u88 88),(R Z2885 u24 24),(R Z2885 u24 24)⟩⟩,⟨⟨Z247,(R (R Z4213 u36 36) u100 100),Z247,Z247⟩,⟨(R u82 Z1107 82),Z5365,(R u82 Z1107 82),(R u82 Z1107 82)⟩,⟨Z2182,Z6600,Z2182,Z2182⟩,(R u124 Z3118 124)⟩,⟨⟨(R u1 Z421 1),(R (R Z4758 u36 36) u100 100),(R u1 Z421 1),(R u1 Z421 1)⟩,⟨Z1478,(R (R Z5710 u36 36) u100 100),Z1478,Z1478⟩,⟨Z2479,Z6876,Z2479,Z2479⟩,(R u63 Z3268 63)⟩,⟨⟨(R u79 Z647 79),(R Z4988 u76 76),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R (R Z1734 u36 36) u38 38),Z6052,(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨Z2700,(R (R Z7317 u24 24) u88 88),Z2700,Z2700⟩,Z3555⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3810,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z948,Z5246,Z948,Z948⟩,⟨(R (R Z2081 u100 100) u112 112),(R (R Z6398 u24 24) u88 88),(R (R Z2081 u100 100) u112 112),(R (R Z2081 u100 100) u112 112)⟩,⟨(R u113 Z2946 113),(R (R Z7555 u24 24) u88 88),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z285,Z4352,Z285,Z285⟩,⟨(R Z1176 u88 88),(R Z5414 u112 112),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2236,Z6655,Z2236,Z2236⟩,(R u127 Z3164 127)⟩,⟨⟨Z472,(R (R Z4860 u36 36) u100 100),Z472,Z472⟩,⟨Z1509,(R Z5749 u112 112),Z1509,Z1509⟩,⟨(R u113 Z2534 113),(R (R Z6952 u24 24) u88 88),(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3326⟩,⟨⟨(R Z694 u46 46),(R (R (R (R Z5017 u36 36) u76 76) u100 100) u112 112),(R Z694 u46 46),(R Z694 u46 46)⟩,⟨(R Z1815 u100 100),(R Z6124 u92 92),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2764,(R (R Z7408 u24 24) u88 88),Z2764,Z2764⟩,Z3615⟩⟩,⟨⟨⟨Z153,Z3854,Z153,Z153⟩,⟨Z980,(R (R Z5272 u36 36) u100 100),Z980,Z980⟩,⟨Z2133,(R Z6482 u92 92),Z2133,Z2133⟩,⟨(R u124 Z2992 124),(R Z7651 u92 92),(R u124 Z2992 124),(R u124 Z2992 124)⟩⟩,⟨⟨(R u79 Z334 79),(R (R Z4515 u36 36) u100 100),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R u90 (R u82 Z1319 82) 90),(R Z5604 u112 112),(R u90 (R u82 Z1319 82) 90),(R u90 (R u82 Z1319 82) 90)⟩,⟨Z2295,Z6733,Z2295,Z2295⟩,(R u110 Z3215 110)⟩,⟨⟨(R u15 Z519 15),(R Z4921 u76 76),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u90 Z1544 90),(R (R (R Z5779 u36 36) u100 100) u112 112),(R u90 Z1544 90),(R u90 Z1544 90)⟩,⟨(R u113 (R u82 Z2574 82) 113),(R (R (R Z7083 u24 24) u88 88) u92 92),(R u113 (R u82 Z2574 82) 113),(R u113 (R u82 Z2574 82) 113)⟩,Z3412⟩,⟨⟨(R u15 Z731 15),(R (R Z5063 u36 36) u100 100),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u102 Z1953 102),Z6255,(R u102 Z1953 102),(R u102 Z1953 102)⟩,⟨(R u102 Z2795 102),(R (R Z7499 u24 24) u88 88),(R u102 Z2795 102),(R u102 Z2795 102)⟩,Z3651⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3725,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u15 Z760 15),(R (R Z5149 u36 36) u100 100),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1978,(R (R Z6358 u24 24) u88 88),Z1978,Z1978⟩,⟨(R u127 Z2849 127),(R (R Z7521 u24 24) u88 88),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u1 Z201 1),(R Z4092 u76 76),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1065,Z5341,Z1065,Z1065⟩,⟨(R u110 Z2169 110),Z6563,(R u110 Z2169 110),(R u110 Z2169 110)⟩,⟨(R u127 Z3056 127),Z7766,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z397,Z4692,Z397,Z397⟩,⟨(R Z1392 u92 92),Z5660,(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨Z2401,Z6809,Z2401,Z2401⟩,(R u127 Z3253 127)⟩,⟨⟨Z590,(R Z4951 u76 76),Z590,Z590⟩,⟨(R (R Z1657 u88 88) u92 92),Z5950,(R (R Z1657 u88 88) u92 92),(R (R Z1657 u88 88) u92 92)⟩,⟨(R (R Z2668 u36 36) u60 60),Z7161,(R (R Z2668 u36 36) u60 60),(R (R Z2668 u36 36) u60 60)⟩,Z3505⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3765,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u90 (R u82 Z901 82) 90),(R (R Z5198 u36 36) u100 100),(R u90 (R u82 Z901 82) 90),(R u90 (R u82 Z901 82) 90)⟩,⟨Z2030,(R (R Z6380 u24 24) u88 88),Z2030,Z2030⟩,⟨Z2897,(R (R Z7540 u24 24) u88 88),Z2897,Z2897⟩⟩,⟨⟨(R Z269 u38 38),(R Z4240 u112 112),(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R u82 Z1119 82),Z5372,(R u82 Z1119 82),(R u82 Z1119 82)⟩,⟨Z2193,Z6611,Z2193,Z2193⟩,(R u124 (R Z3122 u92 92) 124)⟩,⟨⟨(R u65 Z437 65),Z4772,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1491,(R (R Z5714 u36 36) u100 100),Z1491,Z1491⟩,⟨(R u49 Z2513 49),(R Z6889 u92 92),(R u49 Z2513 49),(R u49 Z2513 49)⟩,(R u127 (R u124 Z3291 124) 127)⟩,⟨⟨(R u79 Z658 79),(R Z4995 u76 76),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R Z1762 u100 100),Z6071,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u113 Z2727 113),(R Z7336 u92 92),(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3561⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3817,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z952,(R Z5254 u112 112),Z952,Z952⟩,⟨Z2105,Z6412,Z2105,Z2105⟩,⟨(R u113 Z2955 113),(R (R Z7560 u24 24) u88 88),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u102 Z289 102),Z4424,(R u102 Z289 102),(R u102 Z289 102)⟩,⟨Z1181,(R (R Z5454 u36 36) u100 100),Z1181,Z1181⟩,⟨Z2241,Z6668,Z2241,Z2241⟩,Z3177⟩,⟨⟨(R Z484 u26 26),(R (R (R Z4864 u36 36) u100 100) u112 112),(R Z484 u26 26),(R Z484 u26 26)⟩,⟨Z1516,(R (R Z5763 u36 36) u100 100),Z1516,Z1516⟩,⟨Z2541,(R (R Z6957 u24 24) u88 88),Z2541,Z2541⟩,Z3352⟩,⟨⟨Z702,(R (R Z5038 u76 76) u112 112),Z702,Z702⟩,⟨(R Z1893 u38 38),Z6143,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R Z2778 u38 38),(R Z7429 u92 92),(R Z2778 u38 38),(R Z2778 u38 38)⟩,Z3619⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3874,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z1006,(R Z5288 u112 112),Z1006,Z1006⟩,⟨Z2138,Z6511,Z2138,Z2138⟩,⟨(R u90 Z3001 90),(R Z7666 u92 92),(R u90 Z3001 90),(R u90 Z3001 90)⟩⟩,⟨⟨(R u79 Z343 79),(R (R Z4560 u36 36) u100 100),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u90 (R u82 Z1323 82) 90),(R (R Z5610 u36 36) u100 100),(R u90 (R u82 Z1323 82) 90),(R u90 (R u82 Z1323 82) 90)⟩,⟨(R Z2319 u46 46),(R (R Z6765 u24 24) u88 88),(R Z2319 u46 46),(R Z2319 u46 46)⟩,Z3221⟩,⟨⟨(R u79 Z551 79),(R (R (R Z4927 u36 36) u76 76) u100 100),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R (R Z5785 u36 36) u100 100) u112 112),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2594,(R (R Z7088 u24 24) u88 88),Z2594,Z2594⟩,Z3420⟩,⟨⟨(R u15 Z741 15),(R Z5084 u112 112),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u102 Z1957 102),Z6276,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u102 Z2799 102),(R (R (R Z7503 u24 24) u88 88) u92 92),(R u102 Z2799 102),(R u102 Z2799 102)⟩,Z3666⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3689,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u79 Z746 79),(R (R Z5128 u36 36) u100 100),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u102 Z1962 102),Z6308,(R u102 Z1962 102),(R u102 Z1962 102)⟩,⟨(R u63 Z2814 63),(R (R (R Z7509 u24 24) u88 88) u92 92),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨Z179,Z3885,Z179,Z179⟩,⟨Z1026,(R Z5299 u112 112),Z1026,Z1026⟩,⟨Z2146,Z6535,Z2146,Z2146⟩,⟨(R u124 (R u90 Z3006 90) 124),(R Z7679 u92 92),(R u124 (R u90 Z3006 90) 124),(R u124 (R u90 Z3006 90) 124)⟩⟩,⟨⟨Z357,(R (R Z4577 u36 36) u100 100),Z357,Z357⟩,⟨(R (R u90 Z1337 90) u92 92),(R Z5634 u112 112),(R (R u90 Z1337 90) u92 92),(R (R u90 Z1337 90) u92 92)⟩,⟨Z2341,(R (R (R Z6794 u24 24) u88 88) u92 92),Z2341,Z2341⟩,(R u63 Z3234 63)⟩,⟨⟨Z573,(R Z4934 u76 76),Z573,Z573⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5828 u112 112),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2622 113),(R (R Z7094 u24 24) u88 88),(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3456⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u81 81),Z3735,(R (R u65 Z34 65) u81 81),(R (R u65 Z34 65) u81 81)⟩,⟨(R u15 Z765 15),(R (R Z5156 u36 36) u100 100),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z2002,(R (R Z6364 u24 24) u88 88),Z2002,Z2002⟩,⟨Z2870,(R (R Z7526 u24 24) u88 88),Z2870,Z2870⟩⟩,⟨⟨(R u65 Z225 65),(R (R Z4152 u36 36) u100 100),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R Z1075 u81 81),Z5352,(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨(R u110 Z2174 110),Z6575,(R u110 Z2174 110),(R u110 Z2174 110)⟩,⟨(R u124 Z3099 124),Z7832,(R u124 Z3099 124),(R u124 Z3099 124)⟩⟩,⟨⟨(R Z404 u88 88),(R Z4734 u76 76),(R Z404 u88 88),(R Z404 u88 88)⟩,⟨(R (R Z1418 u26 26) u60 60),(R (R Z5671 u36 36) u100 100),(R (R Z1418 u26 26) u60 60),(R (R Z1418 u26 26) u60 60)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6819 u92 92),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,(R u127 Z3259 127)⟩,⟨⟨(R u15 Z622 15),(R (R Z4962 u76 76) u112 112),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5976 u24 24) u88 88),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R (R Z2673 u36 36) u60 60),(R (R (R Z7308 u24 24) u88 88) u92 92),(R (R Z2673 u36 36) u60 60),(R (R Z2673 u36 36) u60 60)⟩,Z3528⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3774,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u82 (R Z913 u81 81) 82),Z5235,(R u82 (R Z913 u81 81) 82),(R u82 (R Z913 u81 81) 82)⟩,⟨(R (R Z2051 u36 36) u38 38),(R (R Z6390 u24 24) u88 88),(R (R Z2051 u36 36) u38 38),(R (R Z2051 u36 36) u38 38)⟩,⟨(R Z2911 u88 88),(R (R Z7546 u24 24) u88 88),(R Z2911 u88 88),(R Z2911 u88 88)⟩⟩,⟨⟨Z275,(R (R Z4276 u36 36) u100 100),Z275,Z275⟩,⟨(R Z1150 u24 24),(R (R Z5379 u36 36) u100 100),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨Z2218,Z6632,Z2218,Z2218⟩,(R u63 Z3140 63)⟩,⟨⟨(R u65 Z449 65),(R (R Z4789 u36 36) u100 100),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1497,Z5732,Z1497,Z1497⟩,⟨(R u113 Z2525 113),Z6933,(R u113 Z2525 113),(R u113 Z2525 113)⟩,(R u127 Z3299 127)⟩,⟨⟨Z676,(R Z5006 u76 76),Z676,Z676⟩,⟨(R Z1788 u36 36),Z6095,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u113 Z2739 113),(R (R Z7398 u24 24) u88 88),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3589⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3831,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z965 u81 81),Z5261,(R Z965 u81 81),(R Z965 u81 81)⟩,⟨Z2113,Z6444,Z2113,Z2113⟩,⟨Z2971,Z7624,Z2971,Z2971⟩⟩,⟨⟨Z300,Z4468,Z300,Z300⟩,⟨(R u90 Z1262 90),(R (R Z5470 u36 36) u100 100),(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨Z2255,Z6706,Z2255,Z2255⟩,(R Z3202 u46 46)⟩,⟨⟨(R u90 Z504 90),(R Z4898 u112 112),(R u90 Z504 90),(R u90 Z504 90)⟩,⟨(R u90 Z1532 90),(R (R Z5769 u36 36) u100 100),(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨(R u49 Z2547 49),(R Z6980 u92 92),(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3375⟩,⟨⟨(R u110 Z715 110),(R Z5046 u76 76),(R u110 Z715 110),(R u110 Z715 110)⟩,⟨(R u102 Z1901 102),Z6159,(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨Z2788,(R (R Z7490 u24 24) u88 88),Z2788,Z2788⟩,Z3637⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3694,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u79 Z750 79),Z5137,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u102 Z1966 102),Z6332,(R u102 Z1966 102),(R u102 Z1966 102)⟩,⟨(R u63 Z2826 63),(R (R Z7513 u24 24) u88 88),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R (R Z191 u76 76) u100 100),Z4000,(R (R Z191 u76 76) u100 100),(R (R Z191 u76 76) u100 100)⟩,⟨Z1051,(R Z5309 u112 112),Z1051,Z1051⟩,⟨Z2156,Z6544,Z2156,Z2156⟩,⟨(R u63 Z3031 63),Z7726,(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R Z378 u24 24),Z4624,(R Z378 u24 24),(R Z378 u24 24)⟩,⟨Z1355,(R Z5643 u112 112),Z1355,Z1355⟩,⟨(R u110 Z2381 110),(R (R Z6798 u24 24) u88 88),(R u110 Z2381 110),(R u110 Z2381 110)⟩,(R u63 Z3244 63)⟩,⟨⟨Z582,(R Z4941 u76 76),Z582,Z582⟩,⟨Z1629,(R Z5847 u112 112),Z1629,Z1629⟩,⟨(R u113 Z2633 113),(R Z7116 u92 92),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3464⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3758,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u79 Z786 79),(R Z5179 u112 112),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z2016,(R (R Z6371 u24 24) u88 88),Z2016,Z2016⟩,⟨(R Z2882 u24 24),(R (R Z7531 u24 24) u88 88),(R Z2882 u24 24),(R Z2882 u24 24)⟩⟩,⟨⟨(R u65 Z237 65),Z4196,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1086,Z5360,Z1086,Z1086⟩,⟨(R u110 Z2179 110),Z6590,(R u110 Z2179 110),(R u110 Z2179 110)⟩,⟨(R u124 Z3109 124),Z7848,(R u124 Z3109 124),(R u124 Z3109 124)⟩⟩,⟨⟨(R u1 Z411 1),(R Z4744 u76 76),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1470,Z5699,Z1470,Z1470⟩,⟨(R Z2476 u46 46),Z6855,(R Z2476 u46 46),(R Z2476 u46 46)⟩,Z3264⟩,⟨⟨(R u15 Z634 15),(R Z4984 u76 76),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6032,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u124 Z2688 124),(R (R Z7312 u24 24) u88 88),(R u124 Z2688 124),(R u124 Z2688 124)⟩,Z3542⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3797,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z939,Z5240,Z939,Z939⟩,⟨(R u102 Z2060 102),(R (R Z6394 u24 24) u88 88),(R u102 Z2060 102),(R u102 Z2060 102)⟩,⟨(R u49 Z2932 49),(R (R Z7551 u24 24) u88 88),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u102 Z282 102),Z4340,(R u102 Z282 102),(R u102 Z282 102)⟩,⟨Z1167,Z5402,Z1167,Z1167⟩,⟨Z2229,Z6647,Z2229,Z2229⟩,(R u127 Z3154 127)⟩,⟨⟨Z459,(R (R Z4849 u36 36) u100 100),Z459,Z459⟩,⟨Z1503,(R Z5739 u112 112),Z1503,Z1503⟩,⟨(R u113 Z2530 113),(R (R Z6948 u24 24) u88 88),(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3321⟩,⟨⟨Z688,(R (R (R Z5013 u36 36) u76 76) u100 100),Z688,Z688⟩,⟨(R Z1812 u100 100),(R (R Z6115 u24 24) u88 88),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨Z2750,(R (R Z7403 u24 24) u88 88),Z2750,Z2750⟩,Z3596⟩⟩,⟨⟨⟨Z146,Z3847,Z146,Z146⟩,⟨Z970,(R (R Z5269 u36 36) u100 100),Z970,Z970⟩,⟨Z2125,(R Z6464 u92 92),Z2125,Z2125⟩,⟨(R (R Z2989 u26 26) u60 60),(R Z7641 u92 92),(R (R Z2989 u26 26) u60 60),(R (R Z2989 u26 26) u60 60)⟩⟩,⟨⟨(R u15 Z320 15),(R Z4500 u112 112),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u90 Z1268 90),(R (R Z5598 u36 36) u100 100),(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨(R (R Z2268 u36 36) u60 60),(R Z6719 u92 92),(R (R Z2268 u36 36) u60 60),(R (R Z2268 u36 36) u60 60)⟩,(R u110 Z3211 110)⟩,⟨⟨(R u15 Z513 15),(R (R (R Z4911 u36 36) u76 76) u100 100),(R u15 Z513 15),(R u15 Z513 15)⟩,⟨(R u90 Z1539 90),(R (R Z5774 u36 36) u100 100),(R u90 Z1539 90),(R u90 Z1539 90)⟩,⟨(R u113 Z2570 113),Z7063,(R u113 Z2570 113),(R u113 Z2570 113)⟩,Z3395⟩,⟨⟨(R u15 Z727 15),Z5060,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1923,Z6236,Z1923,Z1923⟩,⟨Z2792,(R (R Z7495 u24 24) u88 88),Z2792,Z2792⟩,Z3644⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3704,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u79 Z755 79),(R Z5144 u112 112),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u110 (R u102 Z1970 102) 110),(R (R Z6352 u24 24) u88 88),(R u110 (R u102 Z1970 102) 110),(R u110 (R u102 Z1970 102) 110)⟩,⟨(R u127 Z2841 127),(R (R Z7517 u24 24) u88 88),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u1 Z195 1),(R Z4072 u76 76),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1058,Z5320,Z1058,Z1058⟩,⟨Z2166,Z6552,Z2166,Z2166⟩,⟨(R u127 (R u124 Z3049 124) 127),Z7754,(R u127 (R u124 Z3049 124) 127),(R u127 (R u124 Z3049 124) 127)⟩⟩,⟨⟨Z386,Z4648,Z386,Z386⟩,⟨(R Z1388 u92 92),Z5655,(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R u110 (R u102 Z2392 102) 110),(R (R Z6803 u24 24) u88 88),(R u110 (R u102 Z2392 102) 110),(R u110 (R u102 Z2392 102) 110)⟩,(R u127 Z3250 127)⟩,⟨⟨Z587,(R Z4946 u76 76),Z587,Z587⟩,⟨(R (R Z1653 u88 88) u92 92),(R Z5859 u112 112),(R (R Z1653 u88 88) u92 92),(R (R Z1653 u88 88) u92 92)⟩,⟨Z2645,Z7132,Z2645,Z2645⟩,Z3500⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3762,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u49 (R u1 Z827 1) 49),Z5195,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z2027,(R (R Z6375 u24 24) u88 88),Z2027,Z2027⟩,⟨Z2886,(R (R Z7537 u24 24) u88 88),Z2886,Z2886⟩⟩,⟨⟨Z249,(R (R Z4215 u36 36) u100 100),Z249,Z249⟩,⟨(R u82 Z1108 82),Z5366,(R u82 Z1108 82),(R u82 Z1108 82)⟩,⟨Z2186,Z6603,Z2186,Z2186⟩,(R u124 (R Z3119 u92 92) 124)⟩,⟨⟨(R u1 Z424 1),Z4761,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1481,(R (R Z5711 u36 36) u100 100),Z1481,Z1481⟩,⟨(R u49 Z2509 49),Z6877,(R u49 Z2509 49),(R u49 Z2509 49)⟩,(R u63 Z3272 63)⟩,⟨⟨(R u79 Z648 79),(R Z4990 u76 76),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R (R Z1735 u36 36) u38 38),Z6064,(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R u49 Z2706 49),(R (R Z7318 u24 24) u88 88),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3557⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3811,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z949,Z5247,Z949,Z949⟩,⟨Z2083,(R (R Z6399 u24 24) u88 88),Z2083,Z2083⟩,⟨(R u113 Z2947 113),(R (R Z7556 u24 24) u88 88),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u102 Z286 102),(R Z4356 u112 112),(R u102 Z286 102),(R u102 Z286 102)⟩,⟨(R Z1177 u88 88),Z5432,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2237,Z6656,Z2237,Z2237⟩,(R u127 Z3165 127)⟩,⟨⟨(R Z480 u26 26),(R (R Z4861 u36 36) u100 100),(R Z480 u26 26),(R Z480 u26 26)⟩,⟨Z1510,Z5751,Z1510,Z1510⟩,⟨(R u113 Z2535 113),(R (R Z6953 u24 24) u88 88),(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3327⟩,⟨⟨(R Z695 u46 46),(R (R (R Z5018 u36 36) u76 76) u100 100),(R Z695 u46 46),(R Z695 u46 46)⟩,⟨Z1817,Z6131,Z1817,Z1817⟩,⟨Z2768,(R (R Z7409 u24 24) u88 88),Z2768,Z2768⟩,Z3616⟩⟩,⟨⟨⟨Z158,Z3861,Z158,Z158⟩,⟨Z990,(R (R (R Z5273 u36 36) u100 100) u112 112),Z990,Z990⟩,⟨Z2134,(R Z6492 u92 92),Z2134,Z2134⟩,⟨(R u124 Z2994 124),(R Z7653 u92 92),(R u124 Z2994 124),(R u124 Z2994 124)⟩⟩,⟨⟨(R u79 Z335 79),(R (R Z4516 u36 36) u100 100),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R u90 Z1320 90),Z5605,(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨Z2312,(R (R Z6734 u24 24) u88 88),Z2312,Z2312⟩,(R u110 Z3217 110)⟩,⟨⟨(R u15 Z524 15),(R Z4924 u76 76),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨(R u90 Z1545 90),(R (R Z5780 u36 36) u100 100),(R u90 Z1545 90),(R u90 Z1545 90)⟩,⟨(R u113 Z2575 113),(R (R Z7084 u24 24) u88 88),(R u113 Z2575 113),(R u113 Z2575 113)⟩,Z3413⟩,⟨⟨(R u15 Z732 15),Z5072,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u102 Z1954 102),Z6256,(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨(R u102 Z2796 102),(R (R Z7500 u24 24) u88 88),(R u102 Z2796 102),(R u102 Z2796 102)⟩,Z3661⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3726,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u15 Z761 15),(R (R Z5150 u36 36) u100 100),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1981,(R (R Z6360 u24 24) u88 88),Z1981,Z1981⟩,⟨(R u127 Z2850 127),(R (R Z7522 u24 24) u88 88),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u1 Z207 1),(R Z4100 u76 76),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R Z1070 u81 81),(R (R Z5342 u36 36) u100 100),(R Z1070 u81 81),(R Z1070 u81 81)⟩,⟨Z2170,Z6564,Z2170,Z2170⟩,⟨(R u127 Z3057 127),Z7767,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R Z400 u88 88),(R Z4696 u112 112),(R Z400 u88 88),(R Z400 u88 88)⟩,⟨Z1399,Z5662,Z1399,Z1399⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6812,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,(R u127 Z3254 127)⟩,⟨⟨Z591,(R Z4953 u76 76),Z591,Z591⟩,⟨Z1659,Z5955,Z1659,Z1659⟩,⟨(R Z2669 u60 60),Z7164,(R Z2669 u60 60),(R Z2669 u60 60)⟩,Z3506⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3767,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u90 (R u82 Z904 82) 90),Z5201,(R u90 (R u82 Z904 82) 90),(R u90 (R u82 Z904 82) 90)⟩,⟨Z2038,(R (R Z6381 u24 24) u88 88),Z2038,Z2038⟩,⟨(R Z2907 u88 88),(R (R Z7541 u24 24) u88 88),(R Z2907 u88 88),(R Z2907 u88 88)⟩⟩,⟨⟨(R Z270 u38 38),Z4256,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R u82 Z1120 82),(R (R Z5374 u36 36) u100 100),(R u82 Z1120 82),(R u82 Z1120 82)⟩,⟨Z2203,Z6612,Z2203,Z2203⟩,(R u124 (R Z3123 u92 92) 124)⟩,⟨⟨(R u65 Z440 65),Z4773,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1492,(R (R Z5716 u36 36) u100 100),Z1492,Z1492⟩,⟨(R u49 Z2514 49),Z6896,(R u49 Z2514 49),(R u49 Z2514 49)⟩,(R u127 Z3292 127)⟩,⟨⟨(R u79 Z659 79),(R Z4996 u76 76),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1765,Z6079,Z1765,Z1765⟩,⟨(R u113 Z2731 113),(R Z7338 u92 92),(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3575⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3823,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z960,Z5255,Z960,Z960⟩,⟨Z2107,Z6416,Z2107,Z2107⟩,⟨(R u113 Z2956 113),(R (R Z7564 u24 24) u88 88),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z290,(R (R Z4432 u36 36) u100 100),Z290,Z290⟩,⟨Z1235,Z5463,Z1235,Z1235⟩,⟨Z2242,Z6672,Z2242,Z2242⟩,Z3195⟩,⟨⟨(R Z485 u26 26),(R (R Z4865 u36 36) u100 100),(R Z485 u26 26),(R Z485 u26 26)⟩,⟨Z1520,(R (R (R Z5764 u36 36) u100 100) u112 112),Z1520,Z1520⟩,⟨(R u49 Z2542 49),(R (R Z6958 u24 24) u88 88),(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3355⟩,⟨⟨(R u110 Z704 110),(R Z5039 u76 76),(R u110 Z704 110),(R u110 Z704 110)⟩,⟨(R Z1894 u38 38),Z6144,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨Z2781,(R Z7432 u92 92),Z2781,Z2781⟩,Z3620⟩⟩,⟨⟨⟨(R Z165 u36 36),Z3875,(R Z165 u36 36),(R Z165 u36 36)⟩,⟨(R u82 Z1012 82),Z5292,(R u82 Z1012 82),(R u82 Z1012 82)⟩,⟨Z2139,Z6512,Z2139,Z2139⟩,⟨(R u124 Z3002 124),(R Z7667 u92 92),(R u124 Z3002 124),(R u124 Z3002 124)⟩⟩,⟨⟨(R u79 Z344 79),(R (R Z4564 u36 36) u100 100),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u90 Z1324 90),(R (R (R Z5613 u36 36) u100 100) u112 112),(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨(R u110 Z2326 110),Z6774,(R u110 Z2326 110),(R u110 Z2326 110)⟩,(R u110 Z3222 110)⟩,⟨⟨(R u79 Z555 79),(R Z4929 u76 76),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5787 u36 36) u100 100),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2597 49),(R (R Z7089 u24 24) u88 88),(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3434⟩,⟨⟨(R u79 Z742 79),Z5091,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u110 (R u102 Z1958 102) 110),(R (R Z6294 u24 24) u88 88),(R u110 (R u102 Z1958 102) 110),(R u110 (R u102 Z1958 102) 110)⟩,⟨Z2801,(R (R (R Z7504 u24 24) u88 88) u92 92),Z2801,Z2801⟩,Z3668⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27146 ok27146)
