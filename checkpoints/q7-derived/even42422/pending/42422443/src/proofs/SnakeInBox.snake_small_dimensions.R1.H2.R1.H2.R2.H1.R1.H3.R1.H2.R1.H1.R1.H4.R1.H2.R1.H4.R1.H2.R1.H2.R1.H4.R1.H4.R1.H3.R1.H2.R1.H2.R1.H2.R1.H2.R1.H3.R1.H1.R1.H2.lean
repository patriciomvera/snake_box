import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1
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
private def s22943 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3506559) (lf 57349) (lf 57349)) (node (lf 15100813457) (lf 6862945485923151052828) (lf 15100813457) (lf 15100813457)) (node (lf 131405532717255) (lf 81372987424776) (lf 131405532717255) (lf 131405532717255)) (lf 13429788193594314358828)) (node (node (lf 756688309476966532) (lf 13087653934) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 7315365933) (lf 8043618178033072422952) (lf 7315365933) (lf 7315365933)) (node (lf 972894631594852500) (lf 8560136003903971360780) (lf 972894631594852500) (lf 972894631594852500)) (lf 113643749955258445145505848)) (node (node (lf 1220629) (lf 7895891089861657165840) (lf 1220629) (lf 1220629)) (node (lf 66524279136297) (lf 1117024657037197356) (lf 66524279136297) (lf 66524279136297)) (node (lf 68725718605909) (lf 127554489745446) (lf 68725718605909) (lf 68725718605909)) (lf 3178765)) (node (node (lf 10537361547) (lf 123154966773776) (lf 10537361547) (lf 10537361547)) (node (lf 1613893) (lf 131956428636256) (lf 1613893) (lf 1613893)) (node (lf 1876069) (lf 114362363281476) (lf 1876069) (lf 1876069)) (lf 3244363))) (node (node (node (lf 1597579) (lf 878287699444989976) (lf 1597579) (lf 1597579)) (node (lf 127005875314855) (lf 1116978477548273692) (lf 127005875314855) (lf 127005875314855)) (node (lf 15101206735) (lf 8707691939896383438856) (lf 15101206735) (lf 15101206735)) (lf 16040943823)) (node (node (lf 7453250302387237781643) (lf 1135014320695902262) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 3154485265) (lf 837765192095219756) (lf 3154485265) (lf 3154485265)) (node (lf 66526426882133) (lf 8707908114877520871436) (lf 66526426882133) (lf 66526426882133)) (lf 16980598971)) (node (node (lf 10268876933) (lf 9297861653864642740240) (lf 10268876933) (lf 10268876933)) (node (lf 12416524441) (lf 131953073193006) (lf 12416524441) (lf 12416524441)) (node (lf 139103322218709) (lf 127554758180906) (lf 139103322218709) (lf 139103322218709)) (lf 3490073)) (node (node (lf 85837127663780156267462668) (lf 9150666003643397701648) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1035941177349128326) (lf 8855419057754612645974) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 15638257863) (lf 8117540281008563880010) (lf 15638257863) (lf 15638257863)) (lf 3359063))) (node (node (node (lf 1220741) (lf 878297595318222876) (lf 1220741) (lf 1220741)) (node (lf 7046766601) (lf 102265050841116) (lf 7046766601) (lf 7046766601)) (node (lf 133605092925651) (lf 8560262102494514708488) (lf 133605092925651) (lf 133605092925651)) (lf 132507057856721)) (node (node (lf 11745239183) (lf 954876383787122766) (lf 11745239183) (lf 11745239183)) (node (lf 11289920815357025861650) (lf 1135007169977434156) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 136904298930389) (lf 7748515297854340235284) (lf 136904298930389) (lf 136904298930389)) (lf 139104127525053)) (node (node (lf 14429659287) (lf 954842291477250064) (lf 14429659287) (lf 14429659287)) (node (lf 1548349) (lf 9298167915131978907694) (lf 1548349) (lf 1548349)) (node (lf 1827031) (lf 107764488110136) (lf 1827031) (lf 1827031)) (lf 3309867)) (node (node (lf 8117414155484147122316) (lf 10200907800) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 14832722117) (lf 14966882372) (lf 14832722117) (lf 14832722117)) (node (lf 136905372803301) (lf 120960775323736) (lf 136905372803301) (lf 136905372803301)) (lf 3490145))) (node (node (node (lf 13356032135) (lf 1080971124227833896) (lf 13356032135) (lf 13356032135)) (node (lf 90068884532266470469812234) (lf 1116985074618040360) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 51132995624981) (lf 91268860657676) (lf 51132995624981) (lf 51132995624981)) (lf 8121147479)) (node (node (lf 936828446616682632) (lf 1080983770423492698) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 103366442500244) (lf 1008919572671741996) (lf 103366442500244) (lf 103366442500244)) (node (lf 104576584825608357357961242) (lf 129752305074196) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 8658034801)) (node (node (lf 84628054252200188107194376) (lf 6863008529720864587792) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 516151) (lf 117661569302606) (lf 516151) (lf 516151)) (node (lf 827427) (lf 8560199080687033729084) (lf 827427) (lf 827427)) (lf 3326269)) (node (node (lf 1826959) (lf 113259898847256) (lf 1826959) (lf 1826959)) (node (lf 1062970472298791108) (lf 5460866824533992112136) (lf 1062970472298791108) (lf 1062970472298791108)) (lf 16040960235) (lf 3375481)))) (node (node (node (node (lf 90119) (lf 878294295977984016) (lf 90119) (lf 90119)) (node (lf 417827) (lf 8264898035527627112476) (lf 417827) (lf 417827)) (node (lf 8781650092566125265038) (lf 8707610875103090622472) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 16175177957)) (node (node (lf 2885787659) (lf 981891932828155950) (lf 2885787659) (lf 2885787659)) (node (lf 3154468903) (lf 131952670539816) (lf 3154468903) (lf 3154468903)) (node (lf 103367511432038939215151126) (lf 8560172032700990390284) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 136904835801273)) (node (node (lf 10182728842672787832836) (lf 9150269686876188377104) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 12416639145) (lf 100067235512366) (lf 12416639145) (lf 12416639145)) (node (lf 53332555767837) (lf 8707691958588081111082) (lf 53332555767837) (lf 53332555767837)) (lf 3293453)) (node (node (lf 14698111123) (lf 8265069165716397735952) (lf 14698111123) (lf 14698111123)) (node (lf 14295801989) (lf 8855392031758801862734) (lf 14295801989) (lf 14295801989)) (node (lf 15906709733) (lf 127556503011396) (lf 15906709733) (lf 15906709733)) (lf 3359055))) (node (node (node (lf 872488965) (lf 878304192119652376) (lf 872488965) (lf 872488965)) (node (lf 1035927981531660455) (lf 7600842270470639566876) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 16175079633) (lf 8117414143935113560072) (lf 16175079633) (lf 16175079633)) (lf 16040714415)) (node (node (lf 9887652990688889487364) (lf 981891933633462330) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 7583686673) (lf 1080959575597105196) (lf 7583686673) (lf 7583686673)) (node (lf 66526426882073) (lf 91269397528596) (lf 66526426882073) (lf 66526426882073)) (lf 16846250171)) (node (node (lf 14295408773) (lf 6862945479326081286160) (lf 14295408773) (lf 14295408773)) (node (lf 33539064487979) (lf 9298086850338686091310) (lf 33539064487979) (lf 33539064487979)) (node (lf 139103322218653) (lf 103366038880306) (lf 139103322218653) (lf 139103322218653)) (lf 3522845)) (node (node (lf 121506572230805) (lf 6420169582758764707864) (lf 121506572230805) (lf 121506572230805)) (node (lf 12175328519692063694914) (lf 9150666047623862812768) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 16577781927) (lf 129755928952906) (lf 16577781927) (lf 16577781927)) (lf 3277145))) (node (node (node (lf 2617319431) (lf 927848736091652124) (lf 2617319431) (lf 2617319431)) (node (lf 15637749927) (lf 136349911810076) (lf 15637749927) (lf 15637749927)) (node (lf 133605361377491) (lf 8707908112678497615880) (lf 133605361377491) (lf 133605361377491)) (lf 132507124957392)) (node (node (lf 11745222791) (lf 1080977173353726030) (lf 11745222791) (lf 11745222791)) (node (lf 16308986035) (lf 1080966172666970156) (lf 16308986035) (lf 16308986035)) (node (lf 1117015867454570708) (lf 111060607123476) (lf 1117015867454570708) (lf 1117015867454570708)) (lf 1139548160517701820)) (node (node (lf 14429642887) (lf 1080943082922672144) (lf 14429642887) (lf 14429642887)) (node (lf 68723570745373) (lf 8855274924974350483510) (lf 68723570745373) (lf 68723570745373)) (node (lf 106390194929471084095537232) (lf 7969930289725995352120) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (lf 3326257)) (node (node (lf 221207) (lf 981868287690637336) (lf 221207) (lf 221207)) (node (lf 14832722061) (lf 13556768842) (lf 14832722061) (lf 14832722061)) (node (lf 1117024664621465828) (lf 129757136912476) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 3342691))) (node (node (node (lf 22541666230281) (lf 107214866432044) (lf 22541666230281) (lf 22541666230281)) (node (lf 102266259726474) (lf 95668786282536) (lf 102266259726474) (lf 102266259726474)) (node (lf 48933972254741) (lf 8560054939110678544396) (lf 48933972254741) (lf 48933972254741)) (lf 16712130803)) (node (node (lf 1543675923) (lf 1117015865977405536) (lf 1543675923) (lf 1543675923)) (node (lf 93696104730989123407855638) (lf 1008922871206674476) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 138003542139083) (lf 7969822193439333613606) (lf 138003542139083) (lf 138003542139083)) (lf 3187075)) (node (node (lf 101715631349897) (lf 8043600150440423374864) (lf 101715631349897) (lf 101715631349897)) (node (lf 1540280) (lf 136353267253326) (lf 1540280) (lf 1540280)) (node (lf 106994141370981130044981282) (lf 8707800054874742849596) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3195205)) (node (node (lf 2214830097) (lf 131951596797976) (lf 2214830097) (lf 2214830097)) (node (lf 1062970471896088716) (lf 7453115184498247565320) (lf 1062970471896088716) (lf 1062970471896088716)) (lf 16040943819) (lf 3187075)))) (node (node (node (node (lf 1106053) (lf 878304191582781456) (lf 1106053) (lf 1106053)) (node (lf 1368103) (lf 819740897712635932) (lf 1368103) (lf 1368103)) (node (lf 53331750412305) (lf 7674611221371986198536) (lf 53331750412305) (lf 53331750412305)) (lf 7584211023)) (node (node (lf 9597722763) (lf 878304194132918326) (lf 9597722763) (lf 9597722763)) (node (lf 131403384971407) (lf 9298113868637915480104) (lf 131403384971407) (lf 131403384971407)) (node (lf 119311441649815) (lf 8117504218126684389388) (lf 119311441649815) (lf 119311441649815)) (lf 136904768684216)) (node (node (lf 10182981046450943836164) (lf 6420169578360718196752) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 12416639129) (lf 8855256906177794457646) (lf 12416639129) (lf 12416639129)) (node (lf 12839366271999406669852) (lf 103365502009386) (lf 12839366271999406669852) (lf 12839366271999406669852)) (lf 3178773)) (node (node (lf 1286173) (lf 9298113855443775946768) (lf 1286173) (lf 1286173)) (node (lf 47834057990151) (lf 8855446074954330406990) (lf 47834057990151) (lf 47834057990151)) (node (lf 1941733) (lf 115462009143366) (lf 1941733) (lf 1941733)) (lf 3244369))) (node (node (node (lf 4630618117) (lf 963877532842246168) (lf 4630618117) (lf 4630618117)) (node (lf 1384489) (lf 9150368772665060474908) (lf 1384489) (lf 1384489)) (node (lf 1080987069898670224) (lf 111059801817096) (lf 1080987069898670224) (lf 1080987069898670224)) (lf 70926084186217)) (node (node (lf 10537246859) (lf 13826023502) (lf 10537246859) (lf 10537246859)) (node (lf 7583637521) (lf 12214255660) (lf 7583637521) (lf 7583637521)) (node (lf 66526963769369) (lf 93468420816916) (lf 66526963769369) (lf 66526963769369)) (lf 70926889492541)) (node (node (lf 1677910023) (lf 8855193839290336739344) (lf 1677910023) (lf 1677910023)) (node (lf 103916399583387) (lf 9298113871936450363438) (lf 103916399583387) (lf 103916399583387)) (node (lf 16980353181) (lf 114361155321906) (lf 16980353181) (lf 16980353181)) (lf 3490079)) (node (node (lf 103914654638221) (lf 9297861658262689251352) (lf 103914654638221) (lf 103914654638221)) (node (lf 14698537163) (lf 9932627988) (lf 14698537163) (lf 14698537163)) (node (lf 66528037642281) (lf 120960238452816) (lf 66528037642281) (lf 66528037642281)) (lf 3178845))) (node (node (node (lf 9597689991) (lf 1008913529384468508) (lf 9597689991) (lf 9597689991)) (node (lf 12416524425) (lf 8855446047466539712540) (lf 12416524425) (lf 12416524425)) (node (lf 8929188018558074372242) (lf 6789068428839538032652) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 7718199347)) (node (node (lf 1140957193) (lf 1008922877850550356) (lf 1140957193) (lf 1140957193)) (node (lf 1515699) (lf 14227767340) (lf 1515699) (lf 1515699)) (node (lf 1117015867454570648) (lf 114359142055956) (lf 1117015867454570648) (lf 1117015867454570648)) (lf 2056439)) (node (node (lf 31337759285257) (lf 6862972500923845558288) (lf 31337759285257) (lf 31337759285257)) (node (lf 16980091067) (lf 8855446061760190873654) (lf 16980091067) (lf 16980091067)) (node (lf 106390194929471083827036192) (lf 8560262128882793775160) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (lf 3359031)) (node (node (lf 1319067) (lf 1134990677302935576) (lf 1319067) (lf 1319067)) (node (lf 14027366541) (lf 14093639762) (lf 14027366541) (lf 14027366541)) (lf 1117024664621465768) (lf 3309929))) (node (node (node (lf 9740061028098481635332) (lf 117660831105068) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 1053944579064422538) (lf 8855220874082240544808) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 121510330785989) (lf 7231952416195958210572) (lf 121510330785989) (lf 121510330785989)) (lf 16577880279)) (node (node (lf 82814444134824463330082835) (lf 5756068777307456864272) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 135802102669479) (lf 1008923970718318636) (lf 135802102669479) (lf 135802102669479)) (node (lf 8191345281055680184474) (lf 103365233573926) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 3318163)) (node (node (lf 7969822186296669536392) (lf 102264245534736) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 565315) (lf 136353669906516) (lf 565315) (lf 565315)) (node (lf 1876163) (lf 8560262131081817030716) (lf 1876163) (lf 1876163)) (lf 3342661)) (node (node (lf 6509830161) (lf 8265123213309972791320) (lf 6509830161) (lf 6509830161)) (node (lf 61028331806795) (lf 8117197971152999383048) (lf 61028331806795) (lf 61028331806795)) (lf 15772246187) (lf 3416479)))) (node (node (node (node (lf 1138823) (lf 963877532305375248) (lf 1138823) (lf 1138823)) (node (lf 100617059377319) (lf 954848888547016732) (lf 100617059377319) (lf 100617059377319)) (node (lf 1513262256791076880) (lf 7231952413996934955016) (lf 1513262256791076880) (lf 1513262256791076880)) (lf 16175194347)) (node (node (lf 11476787339) (lf 963877534855512118) (lf 11476787339) (lf 11476787339)) (node (lf 130853629149326) (lf 9298167911833444024360) (lf 130853629149326) (lf 130853629149326)) (node (lf 9076798002144061472918) (lf 8117540246923703418892) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 8255135803)) (node (node (lf 117108525670547) (lf 8043483056850111528976) (lf 117108525670547) (lf 117108525670547)) (node (lf 2039993) (lf 8855274920576303972398) (lf 2039993) (lf 2039993)) (node (lf 139103053766869) (lf 8117540263416377835562) (lf 139103053766869) (lf 139103053766869)) (lf 3293461)) (node (node (lf 51131384569869) (lf 9298140877041540218896) (lf 51131384569869) (lf 51131384569869)) (node (lf 12027736550504384708614) (lf 8855446078252865290324) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 7047274535) (lf 127556637229126) (lf 7047274535) (lf 7047274535)) (lf 3162451))) (node (node (node (lf 13221568645) (lf 1116999920173121560) (lf 13221568645) (lf 13221568645)) (node (lf 31338833174537) (lf 7822239228152575868956) (lf 31338833174537) (lf 31338833174537)) (node (lf 102158438002440724053245970) (lf 8707800026287440527368) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (lf 7584194641)) (node (node (lf 3154255887) (lf 15033983072) (lf 3154255887) (lf 3154255887)) (node (lf 1369155862459154448) (lf 981884780365135916) (lf 1369155862459154448) (lf 1369155862459154448)) (node (lf 136903762043093) (lf 101165002326036) (lf 136903762043093) (lf 136903762043093)) (lf 114852675792889672121417788)) (node (node (lf 5838921751) (lf 819734300642869264) (lf 5838921751) (lf 5838921751)) (node (lf 1126003273486450858) (lf 9150566940944269787182) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 778327) (lf 127555295051826) (lf 778327) (lf 778327)) (lf 3309863)) (node (node (lf 121508719730829) (lf 8855193843688383250456) (lf 121508719730829) (lf 121508719730829)) (node (lf 14027415749) (lf 11946156082) (lf 14027415749) (lf 14027415749)) (node (lf 13282196226605860028456) (lf 120960372670546) (lf 13282196226605860028456) (lf 13282196226605860028456)) (lf 3375457))) (node (node (node (lf 11208351879) (lf 878297596123529256) (lf 11208351879) (lf 11208351879)) (node (lf 1044936279962468488) (lf 11274649640) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 51133264076883) (lf 81373255860236) (lf 51133264076883) (lf 51133264076883)) (lf 16846315699)) (node (node (lf 82209907356971112272592904) (lf 1008923977362178134) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 1466517) (lf 16107044908) (lf 1466517) (lf 1466517)) (node (lf 67626206978123) (lf 8707836061681529323540) (lf 67626206978123) (lf 67626206978123)) (lf 137455464202462)) (node (node (lf 48932092846089) (lf 8264925050528321617936) (lf 48932092846089) (lf 48932092846089)) (node (lf 2072765) (lf 123157785346106) (lf 2072765) (lf 2072765)) (node (lf 1013431976714698912) (lf 127555697705016) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 3359035)) (node (node (lf 1269911) (lf 8264925054926368129048) (lf 1269911) (lf 1269911)) (node (lf 15906611397) (lf 14764703807) (lf 15906611397) (lf 15906611397)) (lf 8255283307) (lf 3342701))) (node (node (node (lf 92919001391241) (lf 136352529055788) (lf 92919001391241) (lf 92919001391241)) (node (lf 33538124898317) (lf 8264961092519480180776) (lf 33538124898317) (lf 33538124898317)) (node (lf 119311307415701) (lf 8707691942095406694412) (lf 119311307415701) (lf 119311307415701)) (lf 16577650871)) (node (node (lf 14161191059) (lf 6715299469142098378768) (lf 14161191059) (lf 14161191059)) (node (lf 1107986675685277846) (lf 1135026961187029036) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 1810525) (lf 8707800042780114944038) (lf 1810525) (lf 1810525)) (lf 3211529)) (node (node (lf 3959660571) (lf 9297996761853464100880) (lf 3959660571) (lf 3959660571)) (node (lf 1614019) (lf 136353804124246) (lf 1614019) (lf 1614019)) (node (lf 1990891) (lf 129754989428796) (lf 1990891) (lf 1990891)) (lf 3293511)) (node (node (lf 10805780625) (lf 9150666008041444212760) (lf 10805780625) (lf 10805780625)) (node (lf 100949364644900102929465358) (lf 7969660047360073564168) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 13429788193594314408036) (lf 3359103))))) (node (node (node (node (node (lf 90117) (lf 3539327) (lf 90117) (lf 90117)) (node (lf 1843361) (lf 92369446043676) (lf 1843361) (lf 1843361)) (node (lf 8781650092566125297862) (lf 6272640657369000624136) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 139104396091627)) (node (node (lf 756688309946753158) (lf 927848737299611694) (lf 756688309946753158) (lf 756688309946753158)) (node (lf 7315234829) (lf 8264979106917989695528) (lf 7315234829) (lf 7315234829)) (node (lf 990909030104334484) (lf 8707709956493916209164) (lf 990909030104334484) (lf 990909030104334484)) (lf 136905775456473)) (node (node (lf 15944596496403) (lf 8043465042451602014224) (lf 15944596496403) (lf 15944596496403)) (node (lf 66524279136281) (lf 1135039055815114796) (lf 66524279136281) (lf 66524279136281)) (node (lf 51133398294557) (lf 129753513033766) (lf 51133398294557) (lf 51133398294557)) (lf 3195149)) (node (node (lf 12550643867) (lf 131951059927056) (lf 12550643867) (lf 12550643867)) (node (lf 1459212463387459588) (lf 136354475212896) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 7315726437) (lf 115461874925636) (lf 7315726437) (lf 7315726437)) (lf 3260747))) (node (node (node (lf 1597587) (lf 107212584615960) (lf 1597587) (lf 1597587)) (node (lf 127004935774343) (lf 1134992876326191132) (lf 127004935774343) (lf 127004935774343)) (node (lf 16174948559) (lf 101164197019656) (lf 16174948559) (lf 16174948559)) (lf 16040943791)) (node (node (lf 1155085) (lf 13087752250) (lf 1155085) (lf 1155085)) (node (lf 7583686701) (lf 11677319212) (lf 7583686701) (lf 7583686701)) (node (lf 48934106603545) (lf 127552744914956) (lf 48934106603545) (lf 48934106603545)) (lf 16846315739)) (node (node (lf 14295441557) (lf 756683905188560912) (lf 14295441557) (lf 14295441557)) (node (lf 16711622825) (lf 136351119769646) (lf 16711622825) (lf 16711622825)) (node (lf 123709890928797) (lf 129753781469226) (lf 123709890928797) (lf 123709890928797)) (lf 3375389)) (node (node (lf 85837127663781805736230924) (lf 9298239956233342550032) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1035945575395639430) (lf 8855446079352376918102) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 15638257831) (lf 118760812511306) (lf 15638257831) (lf 15638257831)) (lf 3408215))) (node (node (node (lf 13221666949) (lf 878301993364799516) (lf 13221666949) (lf 13221666949)) (node (lf 57728185999369) (lf 116558702215196) (lf 57728185999369) (lf 57728185999369)) (node (lf 118211795902611) (lf 8707836055084459556872) (lf 118211795902611) (lf 118211795902611)) (lf 1085498367919587536)) (node (node (lf 13892722831) (lf 963883583041880142) (lf 13892722831) (lf 13892722831)) (node (lf 12550856883) (lf 12482723884) (lf 12550856883) (lf 12550856883)) (node (lf 123709622493337) (lf 8117450179329202356244) (lf 123709622493337) (lf 123709622493337)) (lf 139105000063196)) (node (node (lf 12282159251) (lf 963849490866208784) (lf 12282159251) (lf 12282159251)) (node (lf 33539064438813) (lf 9150666020136072118318) (lf 33539064438813) (lf 33539064438813)) (node (lf 1827023) (lf 7674755362948341383224) (lf 1827023) (lf 1827023)) (lf 3326251)) (node (node (lf 8117414157133615890572) (lf 927825091356885016) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 15906463941) (lf 13288128575) (lf 15906463941) (lf 15906463941)) (node (lf 132506789388457) (lf 127557845188696) (lf 132506789388457) (lf 132506789388457)) (lf 3514795))) (node (node (node (lf 7305658333200028598407) (lf 1135014319756378152) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 102816082649227) (lf 1134999473395957800) (lf 102816082649227) (lf 102816082649227)) (node (lf 46734814781461) (lf 6789167508031340363788) (lf 46734814781461) (lf 46734814781461)) (lf 8121147447)) (node (node (lf 936836693155233932) (lf 1117012567442522202) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 1499191) (lf 1080977167783411756) (lf 1499191) (lf 1499191)) (node (lf 104576584825608357357895706) (lf 6789167522324991524902) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 8658034785)) (node (node (lf 101715094462601) (lf 100065222246416) (lf 101715094462601) (lf 101715094462601)) (node (lf 516143) (lf 119860592590926) (lf 516143) (lf 516143)) (node (lf 876647) (lf 111063291478076) (lf 876647) (lf 876647)) (lf 3350935)) (node (node (lf 999887088542466190) (lf 116558433779736) (lf 999887088542466190) (lf 999887088542466190)) (node (lf 990906280788394124) (lf 6272523563778688778248) (lf 990906280788394124) (lf 990906280788394124)) (lf 16846266603) (lf 3424633)))) (node (node (node (node (lf 155655) (lf 107212047745040) (lf 155655) (lf 155655)) (node (lf 1384581) (lf 8855193845887406506012) (lf 1384581) (lf 1384581)) (node (lf 8781650092016033906830) (lf 91268592222216) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 16980517101)) (node (node (lf 5033271307) (lf 1008913530592428078) (lf 5033271307) (lf 5033271307)) (node (lf 7449468967) (lf 136350717116456) (lf 7449468967) (lf 7449468967)) (node (lf 103367511432038939215052822) (lf 107761535320076) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 136905708339416)) (node (node (lf 83418980732527781374738436) (lf 9297843639466133225488) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 12416639129) (lf 7822239238048180518958) (lf 12416639129) (lf 12416639129)) (node (lf 68725987057693) (lf 101166478721066) (lf 68725987057693) (lf 68725987057693)) (lf 3326221)) (node (node (lf 14698111115) (lf 9298086833846011674640) (lf 14698111115) (lf 14698111115)) (node (lf 1026937276495052932) (lf 8043744299713359953998) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 15638241477) (lf 129755526299716) (lf 15638241477) (lf 15638241477)) (lf 3457359))) (node (node (node (lf 1409359877) (lf 13087473688) (lf 1409359877) (lf 1409359877)) (node (lf 1035923583082487942) (lf 7822203199355556839452) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 15101206673) (lf 8560136001704948105224) (lf 15101206673) (lf 15101206673)) (lf 8855513644349823500462)) (node (node (lf 9887652997286160605194) (lf 1008913531397734458) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 3020234769) (lf 1116988373152940076) (lf 3020234769) (lf 3020234769)) (node (lf 66526963769429) (lf 6567806583544469602324) (lf 66526963769429) (lf 66526963769429)) (lf 16846119099)) (node (node (lf 7822122132367603810436) (lf 92368640737296) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 94905178124558541550665754) (lf 8043735274921919152174) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 16980353237) (lf 107764085456946) (lf 16980353237) (lf 16980353237)) (lf 3359007)) (node (node (lf 103914386186381) (lf 85772107743256) (lf 103914386186381) (lf 103914386186381)) (node (lf 12175256455500754599946) (lf 9298240000213807661152) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 15503777959) (lf 115462680232016) (lf 15503777959) (lf 15503777959)) (lf 3359067))) (node (node (node (lf 4764803079) (lf 954870333855924252) (lf 4764803079) (lf 4764803079)) (node (lf 101716168335497) (lf 138548935098396) (lf 101716168335497) (lf 101716168335497)) (node (lf 120410953375891) (lf 127552476479496) (lf 120410953375891) (lf 120410953375891)) (lf 132506990739664)) (node (node (lf 13892706439) (lf 1135020368882270286) (lf 13892706439) (lf 13892706439)) (node (lf 133603213598867) (lf 1116994970222805036) (lf 133603213598867) (lf 133603213598867)) (node (lf 1008925627905638552) (lf 7969930269934786052116) (lf 1008925627905638552) (lf 1008925627905638552)) (lf 139104060407996)) (node (node (lf 14429905047) (lf 1116971880478507024) (lf 14429905047) (lf 14429905047)) (node (lf 1423205656064114732) (lf 116560447045686) (lf 1423205656064114732) (lf 1423205656064114732)) (node (lf 106389051217826615441096736) (lf 8117504242315940200504) (lf 106389051217826615441096736) (lf 106389051217826615441096736)) (lf 3162419)) (node (node (lf 221199) (lf 1008889885857513496) (lf 221199) (lf 221199)) (node (lf 15906463885) (lf 13959299135) (lf 15906463885) (lf 15906463885)) (node (lf 9150666052579048063144) (lf 129757942218856) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3178857))) (node (node (node (lf 79790579942186610048679940) (lf 1597484) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 128655344124075) (lf 7600842277067709333544) (lf 128655344124075) (lf 128655344124075)) (node (lf 51132995510293) (lf 8707628891700623392780) (lf 51132995510293) (lf 51132995510293)) (lf 16712130791)) (node (node (lf 3422724115) (lf 1135030264486920288) (lf 3422724115) (lf 3422724115)) (node (lf 93696104730989123407757334) (lf 1080980466318344236) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 138003407855819) (lf 8560118003799113007142) (lf 138003407855819) (lf 138003407855819)) (lf 3219847)) (node (node (lf 119309428007049) (lf 8264961079325340647440) (lf 119309428007049) (lf 119309428007049)) (node (lf 12617973920) (lf 117661971955796) (lf 12617973920) (lf 12617973920)) (node (lf 1892581) (lf 114361826410556) (lf 1892581) (lf 1892581)) (lf 3227973)) (node (node (lf 6509830173) (lf 136349643374616) (lf 6509830173) (lf 6509830173)) (node (lf 1062970472298741900) (lf 7674476113383164837896) (lf 1062970472298741900) (lf 1062970472298741900)) (lf 16040943787) (lf 3219847)))) (node (node (node (node (lf 1138821) (lf 13087408144) (lf 1138821) (lf 1138821)) (node (lf 30239724216359) (lf 837755296490553372) (lf 30239724216359) (lf 30239724216359)) (node (lf 62127843434513) (lf 8117333079141820743688) (lf 62127843434513) (lf 62127843434513)) (lf 7584210991)) (node (node (lf 10403029131) (lf 13087719478) (lf 10403029131) (lf 10403029131)) (node (lf 131403384938639) (lf 9298140890235679752232) (lf 131403384938639) (lf 131403384938639)) (node (lf 9076798002144061571270) (lf 8707800028486463782924) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 2056315)) (node (node (lf 10182981046451145187332) (lf 6715317483540607893520) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 16711622839) (lf 9297978763947629002798) (lf 16711622839) (lf 16711622839)) (node (lf 15101305051) (lf 107763548586026) (lf 15101305051) (lf 15101305051)) (lf 3195157)) (node (node (lf 33537050976269) (lf 8265105194513416765456) (lf 33537050976269) (lf 33537050976269)) (node (lf 12027736550504854511682) (lf 9298239990318203011150) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 1876165) (lf 8117540278809540624454) (lf 1876165) (lf 1876165)) (lf 3260753))) (node (node (node (lf 4630683653) (lf 981891931351760920) (lf 4630683653) (lf 4630683653)) (node (lf 3825541159) (lf 9297942725255005323292) (lf 3825541159) (lf 3825541159)) (node (lf 1728595) (lf 7969930263337716285448) (lf 1728595) (lf 1728595)) (lf 62129722695761)) (node (node (lf 10537279629) (lf 14228676692) (lf 10537279629) (lf 10537279629)) (node (lf 1369119578441187344) (lf 927841584031383596) (lf 1369119578441187344) (lf 1369119578441187344)) (node (lf 12691792317210438565912) (lf 97866467393556) (lf 12691792317210438565912) (lf 12691792317210438565912)) (lf 68726792364093)) (node (node (lf 3691192343) (lf 9150341744470226436112) (lf 3691192343) (lf 3691192343)) (node (lf 138001394393259) (lf 8043744282121173909550) (lf 138001394393259) (lf 138001394393259)) (node (lf 9298167940976811344028) (lf 115460666966066) (lf 9298167940976811344028) (lf 9298167940976811344028)) (lf 3522847)) (node (node (lf 103914386137229) (lf 756688303235072024) (lf 103914386137229) (lf 103914386137229)) (node (lf 13893197963) (lf 9932890132) (lf 13893197963) (lf 13893197963)) (node (lf 13282196226605860044900) (lf 127557308317776) (lf 13282196226605860044900) (lf 13282196226605860044900)) (lf 3244381))) (node (node (node (lf 10134560903) (lf 1116999920441557020) (lf 10134560903) (lf 10134560903)) (node (lf 15637881001) (lf 783718697226567720) (lf 15637881001) (lf 15637881001)) (node (lf 8929206032956583854226) (lf 7231790286609372577804) (lf 8929206032956583854226) (lf 8929206032956583854226)) (lf 16577880275)) (node (node (lf 44531361882121) (lf 1080980471888609364) (lf 44531361882121) (lf 44531361882121)) (node (lf 12416606357) (lf 14362001452) (lf 12416606357) (lf 12416606357)) (node (lf 1117015867454554264) (lf 8117513229723985657876) (lf 1117015867454554264) (lf 1117015867454554264)) (lf 2056431)) (node (node (lf 48929945329673) (lf 95667175669776) (lf 48929945329673) (lf 48929945329673)) (node (lf 12685107357) (lf 9298239977124063477814) (lf 12685107357) (lf 12685107357)) (node (lf 123709890961617) (lf 8707836081472738623544) (lf 123709890961617) (lf 123709890961617)) (lf 3424567)) (node (node (lf 1319063) (lf 6862972505321892069400) (lf 1319063) (lf 1319063)) (node (lf 15906611409) (lf 14966997074) (lf 15906611409) (lf 15906611409)) (lf 1117024664621449384) (lf 3178861))) (node (node (node (lf 9740061028098951421958) (lf 119859854393388) (lf 9740061028098951421958) (lf 9740061028098951421958)) (node (lf 4094009387) (lf 9150368779262130241576) (lf 4094009387) (lf 4094009387)) (node (lf 117112149942421) (lf 7674674273965792755724) (lf 117112149942421) (lf 117112149942421)) (lf 16577880247)) (node (node (lf 10134659219) (lf 6198790635077291409424) (lf 10134659219) (lf 10134659219)) (node (lf 135801968418983) (lf 1117010363385823276) (lf 135801968418983) (lf 135801968418983)) (node (lf 9224371956933029675162) (lf 107763280150566) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3326211)) (node (node (lf 7969822190145161576584) (lf 8264979093723850162192) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 581699) (lf 138552693194836) (lf 581699) (lf 581699)) (node (lf 1925351) (lf 8560280145480326545468) (lf 1925351) (lf 1925351)) (lf 3162439)) (node (node (lf 10805813401) (lf 9298140881439586730008) (lf 10805813401) (lf 10805813401)) (node (lf 61028331806791) (lf 8559919828922833928200) (lf 61028331806791) (lf 61028331806791)) (lf 9224444023324234301610) (lf 3441021)))) (node (node (node (node (lf 1204359) (lf 981891930814890000) (lf 1204359) (lf 1204359)) (node (lf 96218610196615) (lf 981870486713892892) (lf 96218610196615) (lf 96218610196615)) (node (lf 1513271052884099088) (lf 7674674271766769500168) (lf 1513271052884099088) (lf 1513271052884099088)) (lf 16175194343)) (node (node (lf 11476885643) (lf 981891933365026870) (lf 11476885643) (lf 11476885643)) (node (lf 130853629116558) (lf 9150666016837537234984) (lf 130853629116558) (lf 130853629116558)) (node (lf 9076798001593970114710) (lf 118756651761676) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 16980599027)) (node (node (lf 14295408787) (lf 8264843985735028801552) (lf 14295408787) (lf 14295408787)) (node (lf 12416524441) (lf 9150422825756193669166) (lf 12416524441) (lf 12416524441)) (node (lf 16980353243) (lf 118758665027626) (lf 16980353243) (lf 16980353243)) (lf 3326229)) (node (node (lf 85837127537679366701088780) (lf 8855446040869469945872) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 118211393151111) (lf 9150593983432754987092) (lf 118211393151111) (lf 118211393151111)) (node (lf 6912794663) (lf 129755660517446) (lf 6912794663) (lf 6912794663)) (lf 3227987))) (node (node (node (lf 10000375941) (lf 1135014318682636312) (lf 10000375941) (lf 10000375941)) (node (lf 57727112241161) (lf 8264961085922410414108) (lf 57727112241161) (lf 57727112241161)) (node (lf 102158438020455122562727954) (lf 114358336749576) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (lf 7584161873)) (node (node (lf 5301739535) (lf 16107724912) (lf 5301739535) (lf 5301739535)) (node (lf 1369155862324903952) (lf 1008906378532012076) (lf 1369155862324903952) (lf 1369155862324903952)) (node (lf 119311441764505) (lf 7674692292762348781588) (lf 119311441764505) (lf 119311441764505)) (lf 139105067180253)) (node (node (lf 10268893331) (lf 837748699420786704) (lf 10268893331) (lf 10268893331)) (node (lf 1126003273486450842) (lf 9298140893534214635566) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 778319) (lf 129754318340146) (lf 778319) (lf 778319)) (lf 3326247)) (node (node (lf 6936696433977169445004) (lf 783709901133545496) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 14832771275) (lf 12348809272) (lf 14832771275) (lf 14832771275)) (node (lf 136905372803303) (lf 127557442535506) (lf 136905372803303) (lf 136905372803303)) (lf 3408225))) (node (node (node (lf 13355835527) (lf 878304193193394216) (lf 13355835527) (lf 13355835527)) (node (lf 1400875) (lf 954855485616783400) (lf 1400875) (lf 1400875)) (node (lf 48933972369477) (lf 6272640659568023879692) (lf 48933972369477) (lf 48933972369477)) (lf 16309182643)) (node (node (lf 88520417976457) (lf 1080981571400237142) (lf 88520417976457) (lf 88520417976457)) (node (lf 1548473) (lf 16643981356) (lf 1548473) (lf 1548473)) (node (lf 51133398212635) (lf 118757188632596) (lf 51133398212635) (lf 51133398212635)) (lf 8658067577)) (node (node (lf 84628054144109948558278664) (lf 8855220860888101011472) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 16980091037) (lf 138550948364346) (lf 16980091037) (lf 16980091037)) (node (lf 1013431976446263456) (lf 129754720993336) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 3391803)) (node (node (lf 1269903) (lf 8855220865286147522584) (lf 1269903) (lf 1269903)) (node (lf 14832672909) (lf 14764728412) (lf 14832672909) (lf 14832672909)) (lf 7315742795) (lf 3285391))) (node (node (node (lf 6198790635083801870468) (lf 138551552344108) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 59927477723179) (lf 8855256902879259574312) (lf 59927477723179) (lf 59927477723179)) (node (lf 121510330671253) (lf 101164465455116) (lf 121510330671253) (lf 121510330671253)) (lf 2039929)) (node (node (lf 14161207443) (lf 6862873421732043227152) (lf 14161207443) (lf 14161207443)) (node (lf 1107986675685179542) (lf 1080987063388209196) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 53332555817045) (lf 114360350015526) (lf 53332555817045) (lf 53332555817045)) (lf 3227913)) (node (node (lf 6107144219) (lf 113259361976336) (lf 6107144219) (lf 6107144219)) (node (lf 1630403) (lf 123159932829786) (lf 1630403) (lf 1630403)) (node (lf 1925315) (lf 108864805060676) (lf 1925315) (lf 1925315)) (lf 3342663)) (node (node (lf 1319065) (lf 756690502258327580) (lf 1319065) (lf 1319065)) (node (lf 100949364644900102929432590) (lf 8117233999950018412552) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 13429734148749317144620) (lf 3383707))))) (node (node (node (node (node (lf 155653) (lf 878285499884830736) (lf 155653) (lf 155653)) (node (lf 319523) (lf 7822176177757792567324) (lf 319523) (lf 319523)) (node (lf 8191291231262545068174) (lf 6789149491433807593480) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 16175177963)) (node (node (lf 756688309946753156) (lf 954870335063883822) (lf 756688309946753156) (lf 756688309946753156)) (node (lf 59927477723149) (lf 8855274917277769089064) (lf 59927477723149) (lf 59927477723149)) (node (lf 990910679573102740) (lf 103363488743436) (lf 990910679573102740) (lf 990910679573102740)) (lf 136905775456441)) (node (node (lf 15944596496389) (lf 8264825971336519286800) (lf 15944596496389) (lf 15944596496389)) (node (lf 66524279021593) (lf 1135043453861691436) (lf 66524279021593) (lf 66524279021593)) (node (lf 68725718605853) (lf 97867943788586) (lf 68725718605853) (lf 68725718605853)) (lf 3244301)) (node (node (lf 14698127515) (lf 136349106503696) (lf 14698127515) (lf 14698127515)) (node (lf 1459221259480481796) (lf 138553498501216) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 7047258181) (lf 118760409858116) (lf 7047258181) (lf 7047258181)) (lf 3293515))) (node (node (node (lf 873778601320824964) (lf 878297595049787416) (lf 873778601320824964) (lf 873778601320824964)) (node (lf 127005875364007) (lf 6715398554930970476572) (lf 127005875364007) (lf 127005875364007)) (node (lf 14027448465) (lf 7674692286165279014920) (lf 14027448465) (lf 14027448465)) (lf 16040911055)) (node (node (lf 24740957921293) (lf 927848738104918074) (lf 24740957921293) (lf 24740957921293)) (node (lf 3154452497) (lf 954858784151683116) (lf 3154452497) (lf 3154452497)) (node (lf 66526963769431) (lf 129751768203276) (lf 66526963769431) (lf 66526963769431)) (lf 16846315707)) (node (node (lf 117108525670533) (lf 6420223621556246741008) (lf 117108525670533) (lf 117108525670533)) (node (lf 16711622809) (lf 8265069182209072152622) (lf 16711622809) (lf 16711622809)) (node (lf 16980386013) (lf 101167015591986) (lf 16980386013) (lf 16980386013)) (lf 3391773)) (node (node (lf 86322065875085) (lf 9298275985030361579536) (lf 86322065875085) (lf 86322065875085)) (node (lf 8486466157489704943750) (lf 9150666042126304673878) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16040911047) (lf 120959835799626) (lf 16040911047) (lf 16040911047)) (lf 3424599))) (node (node (node (lf 1613957) (lf 878304192388087836) (lf 1613957) (lf 1613957)) (node (lf 12416524455) (lf 119857237147676) (lf 12416524455) (lf 12416524455)) (node (lf 133605361361107) (lf 118756383326216) (lf 133605361361107) (lf 133605361361107)) (lf 132507124990184)) (node (node (lf 11745222795) (lf 981897981551394894) (lf 11745222795) (lf 11745222795)) (node (lf 16308953267) (lf 954865381221548076) (lf 16308953267) (lf 16308953267)) (node (lf 136903762026649) (lf 107762072190996) (lf 136903762026649) (lf 136903762026649)) (lf 139105000063164)) (node (node (lf 14429642899) (lf 981863889644126224) (lf 14429642899) (lf 14429642899)) (node (lf 68723570860077) (lf 9298239972726016966702) (lf 68723570860077) (lf 68723570860077)) (node (lf 1843297) (lf 7969903268128231079992) (lf 1843297) (lf 1843297)) (lf 3211569)) (node (node (lf 270363) (lf 954846689523761176) (lf 270363) (lf 270363)) (node (lf 13624713357) (lf 13288333382) (lf 13624713357) (lf 13624713357)) (node (lf 136904835899561) (lf 129756868477016) (lf 136904835899561) (lf 136904835899561)) (lf 3539297))) (node (node (node (lf 1122313) (lf 107214061027372) (lf 1122313) (lf 1122313)) (node (lf 129205167055019) (lf 6715398561528040243240) (lf 129205167055019) (lf 129205167055019)) (node (lf 51133264076869) (lf 6936741460621285212172) (lf 51133264076869) (lf 51133264076869)) (lf 7986896951)) (node (node (lf 936836693155233928) (lf 1135026965952036954) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 31339772796967) (lf 1117005965339246636) (lf 31339772796967) (lf 31339772796967)) (node (lf 121510733439179) (lf 6936741474914936373286) (lf 121510733439179) (lf 121510733439179)) (lf 8657969249)) (node (node (lf 119307280490633) (lf 7600878292670588829712) (lf 119307280490633) (lf 119307280490633)) (node (lf 12685090977) (lf 123159127523406) (lf 12685090977) (lf 12685090977)) (node (lf 942183) (lf 8117504244514963456060) (lf 942183) (lf 942183)) (lf 3547567)) (node (node (lf 1318945) (lf 117657945423896) (lf 1318945) (lf 1318945)) (node (lf 1062963874826322060) (lf 6789032397843495747592) (lf 1062963874826322060) (lf 1062963874826322060)) (lf 15906726091) (lf 3449251)))) (node (node (node (node (lf 155659) (lf 878297594512916496) (lf 155659) (lf 155659)) (node (lf 1876137) (lf 9297915703657241051164) (lf 1876137) (lf 1876137)) (node (lf 1712209) (lf 6789167505832317108232) (lf 1712209) (lf 1712209)) (lf 1135039063399416036)) (node (node (lf 2885804043) (lf 1080971124630487086) (lf 2885804043) (lf 2885804043)) (node (lf 96218744414351) (lf 8265069178910537269288) (lf 96218744414351) (lf 96218744414351)) (node (lf 119311441748167) (lf 108861046964236) (lf 119311441748167) (lf 119311441748167)) (lf 136905708339384)) (node (node (lf 10182981046451145187346) (lf 6198808649475800924176) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 16711622839) (lf 8043600166933097791534) (lf 16711622839) (lf 16711622839)) (node (lf 68725718556701) (lf 7674692304856976687146) (lf 68725718556701) (lf 68725718556701)) (lf 3457297)) (node (node (lf 14698373275) (lf 8265096187314162008080) (lf 14698373275) (lf 14698373275)) (node (lf 1630279) (lf 8265105228598277226574) (lf 1630279) (lf 1630279)) (node (lf 1908965) (lf 111063962566726) (lf 1908965) (lf 1908965)) (lf 3178833))) (node (node (node (lf 4630585349) (lf 927848735823216664) (lf 4630585349) (lf 4630585349)) (node (lf 1035927981128999046) (lf 8264925057125391384604) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 16174948497) (lf 103363220307976) (lf 16174948497) (lf 16174948497)) (lf 1974385)) (node (node (lf 9887652997285959254020) (lf 1080971125435793466) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 7583670313) (lf 1135002771930857516) (lf 7583670313) (lf 7583670313)) (node (lf 53332287332377) (lf 6789167512429386874900) (lf 53332287332377) (lf 53332287332377)) (lf 9298289549712696230074)) (node (node (lf 1237015) (lf 7600815242275805528080) (lf 1237015) (lf 1237015)) (node (lf 94905178124558541550600218) (lf 8265096203806836424750) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 14832803997) (lf 108863597101106) (lf 14832803997) (lf 14832803997)) (lf 3408159)) (node (node (lf 88521223348365) (lf 8043483061248158040088) (lf 88521223348365) (lf 88521223348365)) (node (lf 12175328513094792527882) (lf 9127583752) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 9076870068535266164902) (lf 8117540284307098763344) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3391835))) (node (node (node (lf 2617368583) (lf 963877533110681628) (lf 2617368583) (lf 2617368583)) (node (lf 128105521160359) (lf 8855364982673246896156) (lf 128105521160359) (lf 128105521160359)) (node (lf 8929206034056162730178) (lf 129751499767816) (lf 8929206034056162730178) (lf 8929206034056162730178)) (lf 1990771)) (node (node (lf 13892968591) (lf 963886881576763476) (lf 13892968591) (lf 13892968591)) (node (lf 1089973376620322962) (lf 1135009369000722476) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 9150593986187843240088) (lf 8117504222524730900500) (lf 9150593986187843240088) (lf 9150593986187843240088)) (lf 1007735)) (node (node (lf 7896026202252887867526) (lf 1134986279256424464) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1548475) (lf 131953610063926) (lf 1548475) (lf 1548475)) (node (lf 106390194929471084095537184) (lf 114361557975096) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (lf 3277107)) (node (node (lf 188431) (lf 1080947480969183256) (lf 188431) (lf 188431)) (node (lf 14832771269) (lf 13959422032) (lf 14832771269) (lf 14832771269)) (lf 1080992019110461608) (lf 3211625))) (node (node (node (lf 9739988966106397196292) (lf 113262784528428) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 128654538793098) (lf 7822203205952626606120) (lf 128654538793098) (lf 128654538793098)) (node (lf 121510599237843) (lf 93467883945996) (lf 121510599237843) (lf 121510599237843)) (lf 16712130775)) (node (node (lf 5570207763) (lf 1117024662070427760) (lf 5570207763) (lf 5570207763)) (node (lf 101717107957927) (lf 1117009263874179116) (lf 101717107957927) (lf 101717107957927)) (node (lf 138003407855771) (lf 8707691956389057855526) (lf 138003407855771) (lf 138003407855771)) (lf 3260675)) (node (node (lf 6789122479188201341064) (lf 8855256889685120040976) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 1540256) (lf 119860995244116) (lf 1540256) (lf 1540256)) (node (lf 1925349) (lf 115461338054716) (lf 1925349) (lf 1925349)) (lf 3260741)) (node (node (lf 2214797329) (lf 8855392002071987912728) (lf 2214797329) (lf 2214797329)) (node (lf 1695823) (lf 7748263089678137262088) (lf 1695823) (lf 1695823)) (lf 16846250187) (lf 3375485)))) (node (node (node (node (lf 1204357) (lf 927848735286345744) (lf 1204357) (lf 1204357)) (node (lf 88859811084653856798556166) (lf 10469343260) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 62128917192721) (lf 7674647250169005228040) (lf 62128917192721) (lf 62128917192721)) (lf 7449960527)) (node (node (lf 11476770955) (lf 927848737836482614) (lf 11476770955) (lf 11476770955)) (node (lf 96218677297294) (lf 8855446054063609479208) (lf 96218677297294) (lf 96218677297294)) (node (lf 8191327264458147414166) (lf 114358605185036) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 8389615707)) (node (node (lf 10268876947) (lf 85771570872336) (lf 10268876947) (lf 10268876947)) (node (lf 1515689) (lf 7600896323561772761134) (lf 1515689) (lf 1515689)) (node (lf 123709890977949) (lf 8117504234619358806058) (lf 123709890977949) (lf 123709890977949)) (lf 3227925)) (node (node (lf 51129237020685) (lf 9150548910053085855760) (lf 51129237020685) (lf 51129237020685)) (node (lf 12027664488512300269574) (lf 8855401042256591503444) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 1892455) (lf 118760544075846) (lf 1892455) (lf 1892455)) (lf 3293521))) (node (node (node (lf 9463472261) (lf 1008913529116033048) (lf 9463472261) (lf 9463472261)) (node (lf 2751782921) (lf 6863008536317934354460) (lf 2751782921) (lf 2751782921)) (node (lf 50033618231379) (lf 8117504215927661133832) (lf 50033618231379) (lf 50033618231379)) (lf 7584194665)) (node (node (lf 702640716170477700) (lf 14362894422) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 1369155862459154472) (lf 954863182198259756) (lf 1369155862459154472) (lf 1369155862459154472)) (node (lf 12691900407449987498008) (lf 7674674278363839266836) (lf 12691900407449987498008) (lf 12691900407449987498008)) (lf 14020102025499227553884)) (node (node (lf 5838675991) (lf 9297915697060171284496) (lf 5838675991) (lf 5838675991)) (node (lf 138001260109995) (lf 8265105211006091182126) (lf 138001260109995) (lf 138001260109995)) (node (lf 794719) (lf 118759201898546) (lf 794719) (lf 794719)) (lf 3162407)) (node (node (lf 121506572181645) (lf 6420223625954293252120) (lf 121506572181645) (lf 121506572181645)) (node (lf 14698504331) (lf 14966489108) (lf 14698504331) (lf 14698504331)) (node (lf 13282160193960349040680) (lf 129756331606096) (lf 13282160193960349040680) (lf 13282160193960349040680)) (lf 3277149))) (node (node (node (lf 11208302727) (lf 1135014318951071772) (lf 11208302727) (lf 11208302727)) (node (lf 15637749897) (lf 819747494782402600) (lf 15637749897) (lf 15637749897)) (node (lf 8929206034056095482002) (lf 7674512144379207122956) (lf 8929206034056095482002) (lf 8929206034056095482002)) (lf 16577880243)) (node (node (lf 5435957261) (lf 1117009268907638868) (lf 5435957261) (lf 5435957261)) (node (lf 1548467) (lf 14630469676) (lf 1548467) (lf 1548467)) (node (lf 1794139) (lf 115458653700116) (lf 1794139) (lf 1794139)) (lf 2023663)) (node (node (lf 48932092846101) (lf 7822203192758487072784) (lf 48932092846101) (lf 48932092846101)) (node (lf 16980091067) (lf 113262180548666) (lf 16980091067) (lf 16980091067)) (node (lf 1013431976714764496) (lf 120958627840056) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 3506487)) (node (node (lf 1319055) (lf 95667712540696) (lf 1319055) (lf 1319055)) (node (lf 14832771213) (lf 14496235583) (lf 14832771213) (lf 14832771213)) (lf 1925227) (lf 3244397))) (node (node (node (lf 9740061028098951421956) (lf 123158389325868) (lf 9740061028098951421956) (lf 9740061028098951421956)) (node (lf 3020251149) (lf 9297942731852075089960) (lf 3020251149) (lf 3020251149)) (node (lf 121510599237829) (lf 7969822179145682452492) (lf 121510599237829) (lf 121510599237829)) (lf 16577781975)) (node (node (lf 10403094675) (lf 684626311150501904) (lf 10403094675) (lf 10403094675)) (node (lf 828762948696850582) (lf 1008926169741606956) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 9224371956933029609626) (lf 111061815083046) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3350935)) (node (node (lf 7969822190145161560200) (lf 8855274904083629555728) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 614467) (lf 119861129461846) (lf 614467) (lf 614467)) (node (lf 1990887) (lf 120958896275516) (lf 1990887) (lf 1990887)) (lf 3211591)) (node (node (lf 1319069) (lf 8855446045267516456984) (lf 1319069) (lf 1319069)) (node (lf 61028197556295) (lf 76974940848136) (lf 61028197556295) (lf 61028197556295)) (lf 1941613) (lf 3506557)))) (node (node (node (node (lf 1597575) (lf 1008913528579162128) (lf 1597575) (lf 1597575)) (node (lf 127005338443943) (lf 1008892084880769052) (lf 127005338443943) (lf 127005338443943)) (node (lf 12396716473473078771728) (lf 7969822176946659196936) (lf 12396716473473078771728) (lf 12396716473473078771728)) (lf 16175194319)) (node (node (lf 13624369291) (lf 1008913531129298998) (lf 13624369291) (lf 13624369291)) (node (lf 1071952929991475342) (lf 9298239969427482083368) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 1777753) (lf 8560280119092047478796) (lf 1777753) (lf 1777753)) (lf 16980599019)) (node (node (lf 10537345173) (lf 8855139796094808195088) (lf 10537345173) (lf 10537345173)) (node (lf 16711622825) (lf 116559910174766) (lf 16711622825) (lf 16711622825)) (node (lf 14832853149) (lf 120957688315946) (lf 14832853149) (lf 14832853149)) (lf 3375385)) (node (node (lf 85837127663781805736280084) (lf 9150593946049359642640) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1035945575865442498) (lf 9298167936022699835476) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 16040927463) (lf 114362765934666) (lf 16040927463) (lf 16040927463)) (lf 3277139))) (node (node (node (lf 1155205) (lf 878294296783290396) (lf 1155205) (lf 1155205)) (node (lf 3825541129) (lf 8855256896282189807644) (lf 3825541129) (lf 3825541129)) (node (lf 102158438020456222074355730) (lf 115457848393736) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (lf 132507192107241)) (node (node (lf 5301985295) (lf 16644595832) (lf 5301985295) (lf 5301985295)) (node (lf 1466419) (lf 1080963973643681836) (lf 1466419) (lf 1466419)) (node (lf 136904298930391) (lf 7969840197942238478356) (lf 136904298930391) (lf 136904298930391)) (lf 139105067180221)) (node (node (lf 10268893319) (lf 9664036880) (lf 10268893319) (lf 10268893319)) (node (lf 1126003273486385306) (lf 8855446057362144362542) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 1843423) (lf 7969876246530466807864) (lf 1843423) (lf 1843423)) (lf 3162411)) (node (node (lf 8117288054694580748428) (lf 819738698689380376) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 15906513099) (lf 12617244732) (lf 15906513099) (lf 15906513099)) (node (lf 132506789404841) (lf 129756465823826) (lf 132506789404841) (lf 132506789404841)) (lf 3440993))) (node (node (node (lf 11208417415) (lf 981891932425502760) (lf 11208417415) (lf 11208417415)) (node (lf 32438747504683) (lf 1008898681950535720) (lf 32438747504683) (lf 32438747504683)) (node (lf 48933972369429) (lf 6789149493632830849036) (lf 48933972369429) (lf 48933972369429)) (lf 1126035163082014898)) (node (node (lf 114908697043081) (lf 1117010368419266646) (lf 114908697043081) (lf 114908697043081)) (node (lf 1515669) (lf 16912449580) (lf 1515669) (lf 1515669)) (node (lf 67626072694859) (lf 120956211920916) (lf 67626072694859) (lf 67626072694859)) (lf 8658067569)) (node (node (lf 84628054252200188107210772) (lf 9150368766067990708240) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 16980091037) (lf 9150566947541339553850) (lf 16980091037) (lf 16980091037)) (node (lf 843877) (lf 107764756545596) (lf 843877) (lf 843877)) (lf 3506491)) (node (node (lf 1826971) (lf 9297942723055982067736) (lf 1826971) (lf 1826971)) (node (lf 15906414733) (lf 15570108511) (lf 15906414733) (lf 15906414733)) (lf 7315742763) (lf 3482023))) (node (node (node (lf 684626317392527492) (lf 878301994572759086) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 59926403964941) (lf 9297978760649094119464) (lf 59926403964941) (lf 59926403964941)) (node (lf 990910679573217476) (lf 7674692288364302270476) (lf 990910679573217476) (lf 990910679573217476)) (lf 66527500640313)) (node (node (lf 14161240211) (lf 83572547584016) (lf 14161240211) (lf 14161240211)) (node (lf 1515577) (lf 1117015860944044076) (lf 1515577) (lf 1515577)) (node (lf 68725987057755) (lf 8117540261217354580006) (lf 68725987057755) (lf 68725987057755)) (lf 3293449)) (node (node (lf 6107389979) (lf 116557896908816) (lf 6107389979) (lf 6107389979)) (node (lf 1663171) (lf 131956025983066) (lf 1663171) (lf 1663171)) (node (lf 1990851) (lf 111063828348996) (lf 1990851) (lf 1990851)) (lf 3162443)) (node (node (lf 15100813465) (lf 6420223628153316507676) (lf 15100813465) (lf 15100813465)) (node (lf 114912858300615) (lf 8559955857719852957704) (lf 114912858300615) (lf 114912858300615)) (lf 13429788193594314407980) (lf 3408255))))) (node (node (node (node (node (lf 548869) (lf 878287698908119056) (lf 548869) (lf 548869)) (node (lf 352291) (lf 7895963154052764991516) (lf 352291) (lf 352291)) (node (lf 8781650092566125297806) (lf 8560036922513145774088) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 139104396091621)) (node (node (lf 1138699) (lf 963877534318641198) (lf 1138699) (lf 1138699)) (node (lf 1433647) (lf 123156577386536) (lf 1433647) (lf 1433647)) (node (lf 1761367) (lf 8117450174931155845132) (lf 1761367) (lf 1761367)) (lf 136905775325369)) (node (node (lf 46731190542357) (lf 8855121781696298680336) (lf 46731190542357) (lf 46731190542357)) (node (lf 1515703) (lf 6863008546213539004462) (lf 1515703) (lf 1515703)) (node (lf 68725987057749) (lf 7969822195638356869162) (lf 68725987057749) (lf 68725987057749)) (lf 3260685)) (node (node (lf 12550627475) (lf 138548129792016) (lf 12550627475) (lf 12550627475)) (node (lf 11953940565910645915652) (lf 136355548954736) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 7315693637) (lf 120959433146436) (lf 7315693637) (lf 7315693637)) (lf 3342667))) (node (node (node (lf 1089541) (lf 878301993096364056) (lf 1089541) (lf 1089541)) (node (lf 819750800968704134) (lf 6862972507520915324956) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 123709085573265) (lf 7969840191345168711688) (lf 123709085573265) (lf 123709085573265)) (lf 16040911023)) (node (node (lf 9887580933094851559428) (lf 963877535123947578) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 7583686697) (lf 1008901980485435436) (lf 7583686697) (lf 7583686697)) (node (lf 53332287348761) (lf 6272640663966070390804) (lf 53332287348761) (lf 53332287348761)) (lf 16846250203)) (node (node (lf 14295474325) (lf 6715371526736136437776) (lf 14295474325) (lf 14295474325)) (node (lf 1531963) (lf 9150512897748741242926) (lf 1531963) (lf 1531963)) (node (lf 15101304989) (lf 8560136024794692288562) (lf 15101304989) (lf 15101304989)) (lf 3490077)) (node (node (lf 103914386186389) (lf 702645107706527768) (lf 103914386186389) (lf 103914386186389)) (node (lf 1663051) (lf 8855446081551400173658) (lf 1663051) (lf 1663051)) (node (lf 16040911015) (lf 127556905664586) (lf 16040911015) (lf 16040911015)) (lf 3227993))) (node (node (node (lf 1105927) (lf 13087506460) (lf 1105927) (lf 1105927)) (node (lf 11342766217) (lf 123155772080156) (lf 11342766217) (lf 11342766217)) (node (lf 120410819158163) (lf 120955406614536) (lf 120410819158163) (lf 120410819158163)) (lf 132507124990160)) (node (node (lf 13892706443) (lf 1008919579315667022) (lf 13892706443) (lf 13892706443)) (node (lf 12550824083) (lf 1008908577555300396) (lf 12550824083) (lf 12550824083)) (node (lf 136904298930329) (lf 108861583835156) (lf 136904298930329) (lf 136904298930329)) (lf 139104999932092)) (node (node (lf 12282159239) (lf 1008885487811002384) (lf 12282159239) (lf 12282159239)) (node (lf 68723570860061) (lf 9298276001523035996206) (lf 68723570860061) (lf 68723570860061)) (node (lf 53332555800657) (lf 7748569360841078079544) (lf 53332555800657) (lf 53332555800657)) (lf 3244337)) (node (node (lf 270359) (lf 963853888912719896) (lf 270359) (lf 270359)) (node (lf 15906611403) (lf 13556596799) (lf 15906611403) (lf 15906611403)) (node (lf 136905372803241) (lf 127558113624156) (lf 136905372803241) (lf 136905372803241)) (lf 3162467))) (node (node (node (lf 13745036271623) (lf 107214597963820) (lf 13745036271623) (lf 13745036271623)) (node (lf 129204361715851) (lf 6862972514117985091624) (lf 129204361715851) (lf 129204361715851)) (node (lf 51133264076821) (lf 7231889365801174908940) (lf 51133264076821) (lf 51133264076821)) (lf 7986667575)) (node (node (lf 936836693155217544) (lf 1080987068958376032) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 31339772698647) (lf 1135020364117164076) (lf 31339772698647) (lf 31339772698647)) (node (lf 138003542139091) (lf 97867675353126) (lf 138003542139091) (lf 138003542139091)) (lf 3162371)) (node (node (lf 119309428007061) (lf 7822239221555506102288) (lf 119309428007061) (lf 119309428007061)) (node (lf 12617973920) (lf 131955220676686) (lf 12617973920) (lf 12617973920)) (node (lf 942187) (lf 8560226102284798001212) (lf 942187) (lf 942187)) (lf 3178821)) (node (node (lf 2214830105) (lf 123155503644696) (lf 2214830105) (lf 2214830105)) (node (lf 1062970472298791052) (lf 6936606350433440595976) (lf 1062970472298791052) (lf 1062970472298791052)) (lf 15906726059) (lf 3506553)))) (node (node (node (node (lf 77978150488493595035746308) (lf 878301992559493136) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 15302197380) (lf 783712100156801052) (lf 15302197380) (lf 15302197380)) (node (lf 62128917192783) (lf 6936741458422261956616) (lf 62128917192783) (lf 62128917192783)) (lf 1957999)) (node (node (lf 5033517067) (lf 1135014320159031342) (lf 5033517067) (lf 5033517067)) (node (lf 131403384971431) (lf 9298086847040151207976) (lf 131403384971431) (lf 131403384971431)) (node (lf 135804250415315) (lf 7969930265536739541004) (lf 135804250415315) (lf 135804250415315)) (lf 136905708208312)) (node (node (lf 10182981044251920580612) (lf 702640709660016656) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 12416639145) (lf 8264961095818015064110) (lf 12416639145) (lf 12416639145)) (node (lf 12839492374438441861204) (lf 8707709972986590625834) (lf 12839492374438441861204) (lf 12839492374438441861204)) (lf 3391763)) (node (node (lf 8043618171440365453450) (lf 9150539902853831098384) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 56630687948871) (lf 8855419053356566134862) (lf 56630687948871) (lf 56630687948871)) (node (lf 15906676933) (lf 114362497499206) (lf 15906676933) (lf 15906676933)) (lf 3211601))) (node (node (node (lf 1409392645) (lf 954870333587488792) (lf 1409392645) (lf 1409392645)) (node (lf 1035927981531652230) (lf 8855220867485170778140) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 132506252353681) (lf 107761266884616) (lf 132506252353681) (lf 132506252353681)) (lf 7584211053)) (node (node (lf 9887652997286160605188) (lf 1135014320964337722) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 7583670289) (lf 837769590141796396) (lf 7583670289) (lf 7583670289)) (node (lf 66526426865689) (lf 7969759133148945661972) (lf 66526426865689) (lf 66526426865689)) (lf 2072701)) (node (node (lf 1677910035) (lf 8264898028930557345808) (lf 1677910035) (lf 1677910035)) (node (lf 103916399648939) (lf 9150539919346505515054) (lf 103916399648939) (lf 103916399648939)) (node (lf 139103053717661) (lf 111062620389426) (lf 139103053717661) (lf 139103053717661)) (lf 3440927)) (node (node (lf 121506840682645) (lf 8264843990133075312664) (lf 121506840682645) (lf 121506840682645)) (node (lf 12175328519691862294538) (lf 9396019212) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 1908841) (lf 118761215164496) (lf 1908841) (lf 1908841)) (lf 3490139))) (node (node (node (lf 4765048839) (lf 981891931620196380) (lf 4765048839) (lf 4765048839)) (node (lf 128104447402121) (lf 9150539909450900865052) (lf 128104447402121) (lf 128104447402121)) (node (lf 8043744303020015894674) (lf 6272559594774731063308) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 8255332435)) (node (node (lf 1187857) (lf 981901280086278228) (lf 1187857) (lf 1187857)) (node (lf 12685090995) (lf 13825065004) (lf 12685090995) (lf 12685090995)) (node (lf 1117012018962530456) (lf 8707800032884510294036) (lf 1117012018962530456) (lf 1117012018962530456)) (lf 115457138689183988937637950)) (node (node (lf 1253401) (lf 6715398548333900709904) (lf 1253401) (lf 1253401)) (node (lf 12685107357) (lf 8855364996966898057270) (lf 12685107357) (lf 12685107357)) (node (lf 106390194929471084095471648) (lf 115461069619256) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (lf 3326259)) (node (node (lf 86441664369572614215221262) (lf 1116976278525018136) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 15906513093) (lf 14093533247) (lf 15906513093) (lf 15906513093)) (lf 1117020816129425576) (lf 3228009))) (node (node (node (lf 9740061023700435124228) (lf 116561319460908) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 128655344099466) (lf 8264925063722461151272) (lf 128655344099466) (lf 128655344099466)) (node (lf 119311307530437) (lf 97865930522636) (lf 119311307530437) (lf 119311307530437)) (lf 16712130743)) (node (node (lf 5570453523) (lf 1135039060579942512) (lf 5570453523) (lf 5570453523)) (node (lf 101717107859607) (lf 1135023662652096556) (lf 101717107859607) (lf 101717107859607)) (node (lf 9224371956933029675210) (lf 101166210285606) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3285391)) (node (node (lf 7969822190145161576596) (lf 9297978747454954586128) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 1507488) (lf 123159530176596) (lf 1507488) (lf 1507488)) (node (lf 1990885) (lf 8117540273311982485564) (lf 1990885) (lf 1990885)) (lf 3293509)) (node (node (lf 6509830169) (lf 8855401009271242670104) (lf 6509830169) (lf 6509830169)) (node (lf 44535523139655) (lf 7969624018563054534664) (lf 44535523139655) (lf 44535523139655)) (lf 16846250155) (lf 3391869)))) (node (node (node (node (lf 1597573) (lf 954870333050617872) (lf 1597573) (lf 1597573)) (node (lf 88859811120682653817520134) (lf 927827290380140572) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1513271053890756686) (lf 97865662087176) (lf 1513271053890756686) (lf 1513271053890756686)) (lf 7449731119)) (node (node (lf 13624254603) (lf 954870335600754742) (lf 13624254603) (lf 13624254603)) (node (lf 130853629149350) (lf 9150593959243499175976) (lf 130853629149350) (lf 130853629149350)) (node (lf 9076798002144061571222) (lf 115458116829196) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 8389615675)) (node (node (lf 10537312403) (lf 7822122127965194256400) (lf 10537312403) (lf 10537312403)) (node (lf 1515673) (lf 8264979110216524578862) (lf 1515673) (lf 1515673)) (node (lf 14832853205) (lf 8707800044979138199594) (lf 14832853205) (lf 14832853205)) (lf 3277077)) (node (node (lf 51131384569877) (lf 8265123208911926280208) (lf 51131384569877) (lf 51131384569877)) (node (lf 12027736546106338197510) (lf 8265123246295321624660) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 7047274567) (lf 120959567364166) (lf 7047274567) (lf 7047274567)) (lf 3342673))) (node (node (node (lf 1122437) (lf 1080971123154092056) (lf 1122437) (lf 1122437)) (node (lf 7046766631) (lf 100066027552796) (lf 7046766631) (lf 7046766631)) (node (lf 102157552558725185994768402) (lf 8560226073697495678984) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (lf 8657969261)) (node (node (lf 1171471) (lf 14631329882) (lf 1171471) (lf 1171471)) (node (lf 11216124825265393434640) (lf 963870381587218476) (lf 11216124825265393434640) (lf 11216124825265393434640)) (node (lf 123709622509781) (lf 8707691946493453205524) (lf 123709622509781) (lf 123709622509781)) (lf 14020102025499227422780)) (node (node (lf 3691175955) (lf 783705503087034384) (lf 3691175955) (lf 3691175955)) (node (lf 846779546229620890) (lf 8855419035764380090414) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 778331) (lf 120958225186866) (lf 778331) (lf 778331)) (lf 3227943)) (node (node (lf 121508719730837) (lf 92369177608216) (lf 121508719730837) (lf 121508719730837)) (node (lf 8634058124478159274122) (lf 11140849702) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 13282196222757368004648) (lf 118761349382226) (lf 13282196222757368004648) (lf 13282196222757368004648)) (lf 3318163))) (node (node (node (lf 13355786375) (lf 107213658357800) (lf 13355786375) (lf 13355786375)) (node (lf 128105521160329) (lf 837761893560320040) (lf 128105521160329) (lf 128105521160329)) (node (lf 1744981) (lf 7969660049559096819724) (lf 1744981) (lf 1744981)) (lf 16846315731)) (node (node (lf 5435957257) (lf 981902379597906006) (lf 5435957257) (lf 5435957257)) (node (lf 12685041813) (lf 15033172012) (lf 12685041813) (lf 12685041813)) (node (lf 51133398278219) (lf 8117540251321749930004) (lf 51133398278219) (lf 51133398278219)) (lf 1958111)) (node (node (lf 31338296188937) (lf 8043564121643404345360) (lf 31338296188937) (lf 31338296188937)) (node (lf 1548445) (lf 116560715481146) (lf 1548445) (lf 1548445)) (node (lf 1013431976714764448) (lf 8707908139066776682552) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 3522871)) (node (node (lf 1826977) (lf 7600842268271616311320) (lf 1826977) (lf 1826977)) (node (lf 15906513037) (lf 14496292952) (lf 15906513037) (lf 15906513037)) (lf 7449976939) (lf 3309933))) (node (node (node (lf 92919001325703) (lf 131954482479148) (lf 92919001325703) (lf 92919001325703)) (node (lf 7315234859) (lf 100066832859176) (lf 7315234859) (lf 7315234859)) (node (lf 121510599237781) (lf 8560117989505461846028) (lf 121510599237781) (lf 121510599237781)) (lf 16577781943)) (node (node (lf 12013707411) (lf 6420151563962208682000) (lf 12013707411) (lf 12013707411)) (node (lf 1107986675685277862) (lf 1117012562409111596) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 9224371956382669815962) (lf 8117504232420335550502) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3178761)) (node (node (lf 1269787) (lf 9150422809263519252496) (lf 1269787) (lf 1269787)) (node (lf 680003) (lf 123159664394326) (lf 680003) (lf 680003)) (node (lf 1892547) (lf 127555966140476) (lf 1892547) (lf 1892547)) (lf 3227975)) (node (node (lf 15100813469) (lf 9298167903037351002136) (lf 15100813469) (lf 15100813469)) (node (lf 43435743043599) (lf 6936642379230459625480) (lf 43435743043599) (lf 43435743043599)) (lf 68727060930605) (lf 3539325)))) (node (node (node (node (lf 1204363) (lf 1135014318145765392) (lf 1204363) (lf 1204363)) (node (lf 100616656707719) (lf 1080949679992438812) (lf 100616656707719) (lf 100616656707719)) (node (lf 1513271053890756624) (lf 8560117987306438590472) (lf 1513271053890756624) (lf 1513271053890756624)) (lf 16175194287)) (node (node (lf 13624500363) (lf 1080971125167358006) (lf 13624500363) (lf 13624500363)) (node (lf 3154485289) (lf 819750793317302316) (lf 3154485289) (lf 3154485289)) (node (lf 53332287348821) (lf 120955675049996) (lf 53332287348821) (lf 53332287348821)) (lf 16980599003)) (node (node (lf 117108525703317) (lf 9150287701274697891856) (lf 117108525703317) (lf 117108525703317)) (node (lf 16711622809) (lf 123156980039726) (lf 16711622809) (lf 16711622809)) (node (lf 15101305045) (lf 8707908131370195288106) (lf 15101305045) (lf 15101305045)) (lf 3424537)) (node (node (lf 85837127663781805736280076) (lf 9298167898639304491024) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 963883583311200390) (lf 9298276022413756923988) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 16577798375) (lf 115462277578826) (lf 16577798375) (lf 16577798375)) (lf 3342675))) (node (node (node (lf 13221601413) (lf 107212853051420) (lf 13221601413) (lf 13221601413)) (node (lf 7046897705) (lf 9297978754052024352796) (lf 7046897705) (lf 7046897705)) (node (lf 120410953392339) (lf 8117540244724680163336) (lf 120410953392339) (lf 120410953392339)) (lf 132507192107217)) (node (node (lf 9731956875) (lf 16913031292) (lf 9731956875) (lf 9731956875)) (node (lf 11289920813158002606098) (lf 1116992771199516716) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 123709622509721) (lf 103364025614356) (lf 123709622509721) (lf 123709622509721)) (lf 139105067049149)) (node (node (lf 12282175639) (lf 927820693310373904) (lf 12282175639) (lf 12282175639)) (node (lf 1126002723126591642) (lf 9150593962542034059310) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1827035) (lf 8707746009480191049784) (lf 1827035) (lf 1827035)) (lf 3195179)) (node (node (lf 8117414157133615939732) (lf 837753097467297816) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 14027415693) (lf 13154115652) (lf 14027415693) (lf 14027415693)) (node (lf 136904835915945) (lf 8707854113463434182744) (lf 136904835915945) (lf 136904835915945)) (lf 3473761))) (node (node (node (lf 13355901063) (lf 1008913530189774888) (lf 13355901063) (lf 13355901063)) (node (lf 90068884478223274941366282) (lf 1080956277062205480) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 51132995625029) (lf 6936723446222775697420) (lf 51132995625029) (lf 51132995625029)) (lf 2023543)) (node (node (lf 720655664502898824) (lf 1008926176385433690) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 1548437) (lf 954876376337989676) (lf 1548437) (lf 1548437)) (node (lf 67626072629275) (lf 127553281785876) (lf 67626072629275) (lf 67626072629275)) (lf 8658067553)) (node (node (lf 84628054252200188107210760) (lf 9297942718657935556624) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 516155) (lf 8855446063959214129210) (lf 516155) (lf 516155)) (node (lf 876645) (lf 108864268189756) (lf 876645) (lf 876645)) (lf 3522875)) (node (node (lf 1237135) (lf 100065759117336) (lf 1237135) (lf 1237135)) (node (lf 15906611341) (lf 15838576735) (lf 15906611341) (lf 15906611341)) (lf 7181262891) (lf 3252619))) (node (node (node (lf 756683911430455428) (lf 878304193596047406) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 4094009357) (lf 7822257249148155150376) (lf 4094009357) (lf 4094009357)) (node (lf 990910679573217428) (lf 7969840193544191967244) (lf 990910679573217428) (lf 990910679573217428)) (lf 13872528070710259286072)) (node (node (lf 7748434236364146507923) (lf 7600743184681767469072) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 31339772715033) (lf 1135030259721961516) (lf 31339772715033) (lf 31339772715033)) (node (lf 53332555816989) (lf 120957419880486) (lf 53332555816989) (lf 53332555816989)) (lf 3326217)) (node (node (lf 10537361555) (lf 119856431841296) (lf 10537361555) (lf 10537361555)) (node (lf 1728707) (lf 138553095848026) (lf 1728707) (lf 1728707)) (node (lf 1089999768121016514) (lf 8707800059272789360708) (lf 1089999768121016514) (lf 1089999768121016514)) (lf 3195211)) (node (node (lf 1319057) (lf 6715371533333206204444) (lf 1319057) (lf 1319057)) (node (lf 131405666967751) (lf 8707529810309797806088) (lf 131405666967751) (lf 131405666967751)) (lf 13429788191944845590572) (lf 3441023))))))
set_option maxRecDepth 524288 in
private def p22943 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1d823a4c7630e911c2e3b1870a8dff1d8c37f474f8ec61d3a3cac7b70f291c263db87088f171f743c547a58fca1e92078c7f101e11f6e3f887ee8f5b1fc43d6475b8fe21d6a398c7fb0e611bce3fd86f28f571fec3d547a18ff61e823c4c7fb0f111d663fd87588ea31fec3a847b58fb61ed23d4c7db0f511ece3ef87b28f231f7c3c847818fbe1e023a3c7df0e8d1c163ef87048f1f1fac3c747458fd61d122b4c7e90ad11b9e3f486e68f331fa43cc46cf90061b3a3e4c7fd0d9d1f1e40086ce8e671ffc36747318ff21b3a2b4c7c70ad11cbe3e48568839f1cc40e7472b8e66073a387c72f039d1bce39581ce81e31c3c078400f8de6003a376c6ed001d1b9e373800e86570d7c195432d86be0cb2270c53709c1122629c8488891714e424543fb8a760fea1d5c37507550ebe1ba83ae87530dd41d4443b86ee10ea2a6c5350a99152629a85488a9714d42a54cd388d2334a6f4c2491cf10e2e1bc838a8a7f14fc6f44e5f848e3982727c37f1cbd390e18b8e4e9c4316ac7104e178bbe390a708c3731c21150e29f8e1688f3162c23c440b8a86102a277c53f09dd0ede1be83b6880b150c20244038a86100a204c543081111361bf844c88ab0dfc22a444f86fe113a1d1c37b0745126e2a0849a8933150424c44978a82125a1d2c37b07490e861bd83a0873b0dec1ce439f86f60e7a229c37f08a5124e2a08492892b150424a45578a7a155a6eac61d1ba913de29f84f689e714fc27944f18a7e13c227ac53f09e9155629e85548ab314f42ac4e8d8b223872719c1f51c653a2e30f86489d130574743c7bd0e3f1f9438f472d8e5a073a742c1111c8339041c347538fca1d4a741c61f0c89181e2d485a30d19180e30186070afd3a0636c829303c539fe06480c500490e1e1b883869cfb005c2b8820e9cf715dc00e822a9cf3168c712801104591e8e0bc819c838f1b8c29c8e71086a1eac3d687fb0fe21ee43d18e3b038e122273bc5890b9d39d637184ab0a122fec0f58e738f8a0674394c7650e5139c60be8699086a13820fcc1f902d939be35083388aa314d42a8438b80720e2a736c5a30b9d30ae30d86190afd2ff63de87e38fca1f8a5fdc53503d614242a64bf398562fcc0c98bfc97ef2fdc5fd819703322f825fdcbfb03262fc2614c5a30b952fde5fb8be7032a30a271fc5931c7d11766628d8508ba360a735ccdd1b0e118c6dc4e6986e200cc0878e41070d2f4e1bf837909012f066788ca9032631825dacbb517a6118c5e04e6793d601a44c24e658aee00741164e6383a207640b64e61806e015403d47438ec61d0a72fc0f908a5397672c8e5b80aa08b272cc5a90b4e1b6215fc209057d395e350833a88a30dfc22846fd8fa21edc37e4e5586f616841d04e539af635f41f78d809ca3168c1144e4f83f60dae1ac836a990717c404f826e98d707d41b34c6598d6319413b8c8298d70a041398c6a9a1f09fc68745b78b0a16da726c2971c97189c311857e87070dc41c14e498952129c5c14e479c8e05640a98c509c8f31d40a88c569c8b035406b8be49893303465681531a0d302660482371891390e103808f04c11dbe3db876e82e707440ec81728e331edc38c4e418ee21c6e3b1871a9c7f01141074e3d8ae615d43564dd78b56375a71dc4ab0a9938e6101836a9c6f10ac2ac4e3584060db2719c35b06d938c60ff836c9c5f0dc42c383849c1b02247064e2d8d361b62715c6850db11d2e047825e81cf1fa43a540e181ce0754070455b8a7a080c2ad41758b0e36020b8c17103a605d2174c36105d138a6016838500da389e37c87689c4b16341074e23805a0e12710c2ed1bad387e2c68e1d807a083a6f5c7bb0e4b1fc4392469d896237aa34dc69d0d3615fa70dc31306dd38660bd84e2880f150c06684069c2f1a8c22284f28f831f0c3e04e158d52186436c4e1384060dba0e1c0c103fe037a0e0c1c103a2070a708c59b009e0e6237cc7eb0df1383e2ed8d449c1b00a406980a89c1718cc704c5db0bf5381e2ee827d0bf538163b587d58fbe1f5206dc1b101b602d2701c2891a0d380631a85b49bff19e40a582f89bfb034460e4dfb8c6a17ea6fcc63d0db137de0f581cf0a9a1cac3fd87b88e2f1f6c38b477d8efa1fa43804df5826a19840af86810e431c843e187e69be7108c6f8c61d0c8d37be0ea81d305361b5417d4ded8c3e0a6a6f5c3610266198c17586810ea21fec3f04de98d3e13ca042c0950169020e04280110105376e29e855a8c0317240d6c6830db106962b881a5035a376a177c5a3049a0bbc02e822c8bfb18042af85fc9bcf32fc16d8cb88f9b0b5465940f381ea03cc0f147358f9a1cd2203c629080d37962a186290815376e0f1813d00ba03cc6ed8ddd02991cee2a184068deb1bd439d47798f6e1de23b9c7e90ef91ba637487728f9b1fa43e5473d8fd21cf23cec7750efd1bbe377879c800f001c0008597072d1bae37587cc8e9b1bbc3a647758dd61dd26f1c7810fbe1e6a378c6f10e811e163be87e90fa51bc6378878488f311e46ef4de18fd21cd26efc37907151c363ee870c9bbb05140a480249bb7051c0a18024827b04f409d80249bb3191c2c486489baf01841164dd58a7e108c1d88406869f0d3c6e9c1f506d937463ac87fb0fd9343e14182751a1d373e02c805d03c5334e22d846519a537361b884690705) (ReplayFast.packedGroup 6 0x3e4227472f8b6a1cbc0374fa58bb60e1e2c383869f4710a42714fa183f60c941b74f9f8a6a141c3ef8bfd0cfd26c61aa8e56935b26b44d889ae9f3b3b242da4995848238024c9c99313293e6e02782149f331a242e74f978ace10ea327c64f0ca20caa7cac1111f271c5c3834f918d3e13ba7c7c0d3015d3e3604580a89f17134c33684ca9f13022c7c445978b2e012c1cb4f898bb60eb27b8c5971ee13e1e176822c9e231a843624eef8b323bba04ec09d013e0cf23a3c6791e211cde3a387369f0b03bc328843a9f073d743e3472f85520852046c2c10e9e1cba026c205011a01340074f818512097a7bfc1511cd10e1e1c38e050bf53df6024815100d517fe2ee85ff068e385a7bdc28915450ad614482b49ef3022c26b83ae9ee3012c7b84f778c6616d27b9c5971ee53dd603786fd0b693dce31d85b49ee30fbc1cb4f6f81a202a27b1c08b01521c0c37c806e8faf1f5c3848f628f3b1e741d64f6d8d66292a7b5c45108aa11b427a4f698dfe01c27b3c011041d3d661358f5904d13d96390815c9ec702240544f618ede1f0a7afc5f1013e09c275ecebd0ea9264e25484b1132526564ca8909094e26727aec53b017a073a7adc5ab00c208ba7acc573003208ba7abc15900e13d562cb83729ea7015c1d14f51811e177c1d74f4f87ba06f223cc04308f13d360228f4b8b26377a7a4c15111e937ee2c18dfa8733165c02583989e8f12342d083a28873194407784389e8b010c6ef438b8b160e2a794c4a91e513d0e1af86970e6125ee7a1897b16ca104c4c0497b882a103c4bd4f4393062d9c2088b809e83171c3224ebf8cb23afa79fc6970d7110be100842f0ab11e2e0f880bb0f16154279ec1fb06cd3cee0c686ab09e53a7e36f8e9e9e7305e434b832a9e6f080c2ac41f783ee155a79ac66702720baa799c1ff1e630c8c1b74eb58692097475a4f2f86920d1c5644f2d83fe0db416d836e9e57142c0cf4f29826a19842444f278eb61f22792c31906dd3c8e3f7854c9e4315b470e47578eae1f1278fc30706dd3c761a68eaa9e3307fc78c4b9d8a0a140c5ce4f1b83d605ec27f8e959d2a153278cc31506dd03f618180fc8fe31a5c0bc87f09e2f0c0c099866305d53c566e5867d1ab539264f38e4916ed3c1678289ea9da31a547684af9832e066462b4a1b94362be427f8a22943713f42858a1a9e27320c27b809b031209bc2bd80249e23052c24d4ead83de3ab24d8c4fd13613c3e34a8e369e1b07bc0af4f0b9e162de425889e49e17129425389ea9e1304cc09a8ab681fb04cc78140fb81fa03ec0f14f07895a2dc2782c4ab13c53c0e37181ef09623ab2780c3591c613bfe18b816c9dfb0c3c7094efb83060cf2261c4c31bbd3be637285f70d2a13f435c4ef78c5203342044edd82723b7277ac0951de7179c13645d3930a10445b445d18ba215ac2e94ef18a6a129c09a8e0d0aa13bbe02482169dbf18a476f4eed8bde09ba775c6950d71050e0a182f48f170fe43c587be9dcf141c0f78ee69dd30ac41578a609dcf12b474fce9f0a993b963ab86ce9c6f1b7c71b4ee39cfe0a6a770c37f06fa13c276fc0cd05353b7633382e89db7101c6418e78876b0ed40c584f496bb1a5c34a8b5c9db30c3c1b74ed79d36067a76ac585070900ee01d80b49da70d7c3ac86f3065604b415e82f89da305ec2704ecf83b613d238cc7190e813b362d58061074539e60668e789d9702a438587709d931bac3b44ec780ca08442d782589d6707dc2ac474d9c5215320b0c1eb095a041c0b08bfa816f02dc37946ed8f5a1eea098c7a10f721542097c131025e0afc3a686ec9d0f05e41a38eb282c33a1c0b04ec58e161f62761c6710db13b06352833b1d7f195436c4ebd8f82154275dc1e91d6e3ae61a38ea09d6f142c36f83929d6b05e4759c69706593ac62f3826a9d5f09741964e99816e072c74c4ead8aa23a1c0af47cd8a4a1f32755c2950536188c1374ea983be05b2753c1fd0aad3a9605e83fa9d471aac27b432183f60c841b74ea18d2e142c36f8e9f8f761f6c35b4e9d827e0be2165c6a5030e0b2c19f4e9b8e521fda71bce370725388e2d1822a8a5307dc294855889c707dc71141f38d2a138a08fc1f3023e06f274cc32d04b60a6274bc0c105313a566f5819e9d2705e40cf47cd84021f32029c05300fd3a460bd8695086a1382747c61f053139e631482989ce31bbc3b64e618d2a138271dc7db0f9138de35c8e298fb61eea711c5270ab1386639887b89c1b1bcc3dc4df783ea0dba029c05100a6078a6fac5890b9537360fd836e9007073c3e348018c3a190a3ffc6df0ffb142c2a647fb810a02d406282948ff3187c14b47f1865a1fbe3af87c48fd714d46fb41a5807606920e3c661038d1fa61b88e288fcb12a46fa47df8dc638ea34ec3030d391f7629b8e708f9b14f471b47c386e2388a3a5c5df0e951ede13e8e0c8f5f14dc70c40db806a036a2a7c2df0f990986103826084bf081c12f43938a6a153a1b9c37307250e661b9839885d70d841754217840a085a10ac20504290eb61ba83ac85830824160438586e20e123b2c0331b9910e61bb8438872b0dcc1ca439786e60e5a21ec377087910de1bb843689c714dc27143f98a760fe2395c7650e551d7e3b2875e8eaf1d943ab41cf8f86073a393c7c30e4d1d8e3e187ae801f1d8c00747618ec6)) (q (ReplayFast.packedGroup 6 0x3bee07d807b19f20dbc0fd81d31c4e163436a868d041a0b543b782f91ab2295447a82b113652956181830514a9345e68b893c9dd3025414a4ec983aa06c40428294932b3a242a8476f9dd2252a07dc0fb132a1dba72ec3051b9a27324cac99519f2083452f823f1ab51bf637e806e932b33e44ca8e2783fe0dba4cac58d041a2652705cc2101a231e24cac6d50d1a26526bfc6991c31345e1548aa281cb10940724d11803e02d267cc2db00f5302629586c2932b296415885b1129502c61208c0880f701ec4ca80b106d133d60a5821905f502be3318680815702bc00180aa982300b46084ae388222b8a608c06f0503389c3e140b18da61b14106858d01620a046bb41a583060cea058c6d306da074460880b119f20692608c58d1aed265603d876f8b1a372a03dc07b06d11cbe00c807c852707440ed80de82d300b406ec0491f963f5c03740b18da6298c0588c1114ad02c61a38d1680f7083403d409d8c762b6203dc07b052618ec2b685810da6164c16e86c502d20a0452f80b1046e03746798ca900660e14168876b013a1f547058cf482d305a413b872f132a18ec16e859305fa160467885991aba16d43e8876f1c5e00cc6f3472f978234420b4c63b14be08dc120816919e10a4e31d840d0ada164c6bc872f04e60b4469182931fce340e64183e485271b4c149472f8da61b1452f80b1046e340c06ec56d0e5d01ee03d820d01b930567ce838487ff0ffc7f743778b320dda07dc63515b1037606e80fb182a0a0413f8ca4982b35e41418c84978315b42b58f2e81f700f407d82730502374c6918f2d010903ee2b68d7904ee1b2411b824119e20b4407d8efb1fce303a364c6351511037606e86c9182a1b4c36282dd14b208dc681863501622f0450f818319f30b4419d4c1599f21b26364856d0da603ec3628c150482313431a872f016130565318c151a2f374c4fd4c15868e1cbc52b46c99af218d452f824102d330b407dc6d30dae03ea06ec6d307aa1b2406e8cf9182a05a2686c1d106d933e66bc863514be265611b8cf081bb1b4c1ea86c90ada03740b4872f85a23bea0b4c1a51ba6298c52b834713f503766bc863514be090436986d7185a397406e830b1cbd01ee03d82450e5e164c1288d8119f630ec800859902d102c66e980b08e5f08c42c08cf90b32164c1288d7f18720dde016900100921d9c3b887691bc21bfc375872e82d33b244ca407b80f605a41bb828104fe324a1bbcc7d050635a20b4cd0d02d215b4369859307ca1b141bb82d1013b1b4c04e8339067609b40c686291fe534362b6856b1a2e3434797c28f045600641364d178ada1b4c1688efb0d8a345a77dc6d306720cec147809b04d9345e1bb8d6b034b0db46e980b1056207fc09dc90f12760d1c4a6407b827601ec09d81a5182b1b4c608c2d105270db40e8833a834b15b47f38d0d06ee05a611b8cfa82771b4c362407b8ada15ac369807b045208ac176801904da343419c837715460a9c56c407b8ad61b4c36b828f052601ec19c833d1df60bb47c381d10126397400880e5016901ee01e828f1a1a0ddc12086d30dae01ec6b580b10c6a30e407dc3071cb902c650f8f2f160501ee07d828f1a1a0a4c2b886d7016602c468b81a500f503ee2b7856b05da3e1c00d82cc80f701ec60a8c1080f71b5c02a807b004a05a409d80fb02fe03fa60acc39182a18d41948ac89a2f1b4c36b8c2500aa01ec1858e5c86ef374c1bb4d0d9a1a0a041398d169a1b35a413b8d0c86ef27ec52f8a6314ae18d41a38d68811b0ddc0464f7f8b0a3dfa778c1ef1de11bb627d86ec9efb08e47be4f778b063dda7cfc6db1f3d3e3e0148f8e932b160c4ca4f0f89fa3c3a3c5c4110f153cae0f58f2a9dcf1b7c77341c7894a071a418c1eb10613f9627f8fe4826312940984e0b8b06382a7aec3631eb92e7627f8b9c9dff07ec77f4f0789623c1a748c5031d211f7e29a87de8d3b1b8c34e4f3984fa3ffa777c23b1ddd3ade1a38f388e9707ac75b4207840e1d2a7fbc0371fed40062c287c29fff02242ee825e9ffb16742cf86d89f3f12ac7cf42e98cc60ba27fdc58d04b13fe604a809105312d8e5bd897f08222d8a7fbc2551c493fd636a86d30cba30aa0dec1d903a606f27f9c5e9076d3fc612b80829fdf16941d04c8f991e035c06a8bee991f30cc0688c8e9fdb0944041483189fe15323d9c8310afd1e6e3d9879a9fd718842bf43fb8176104c30883fa9fd3080c2ab4fe7812a09ba7f2c17b1fc11bb624f87dd0dda152a7f1c1eb03393f860f5819e82631b8c0f781311e513f7e1f783729e371b8c78d4fdd848e01fa7cbc4d71f2e3de201dc1b300753f6e01b820e9fb303ac15f47138df21c4a2fcc76b0faa17e27ebcde10ded3f5604a826c9fa71bfc3bd4fd183ae0dba046c0ef0ca202327e7c199015916de76485b69f9b0fbc7dd4fcb8b32012411d82149f93179c1374fc78e3a057a7e2c58f1bbd3f0e01880ad0e161dc41c24fc18bce18327dfc4d71f093ef63f187329f77013c2cd83969f7307bc7dbc6e30a9a2ff43404fb5826a07bc25386df1d1215327d9c5db09ae0ea27d8c56f1bbd3ebe04f85f1076d27de38b876d070527ce00c80b493e30be417d82c5044215fa4d6c9ad13ee27c428589f293ef13fc28289f69f5b182c3614fab885a19227d4c06d014e3e9e38286fa889f) (q (ReplayFast.packedGroup 6 0x10cc1c8838f0f16252c1598e2705fa3cd23c5c5350da6183c05d878b0de60e9c26f817709ee2bda098cf2d0dca03ec314903b07f608641908131027314d4369860f138626f447a89c706c204e433181f1017612942a8878b0f7a1ee41d387a50e621bcc24484df02ee10cc27b89c882631b9407d862920760fec10c832119d607bc2a887bd0fc62b541b4836f03a241ac0f785510f8214d4369860f15662adc49c81310cc21e2c21983a709ee2ae426e87c706be0d345574ad5862a40ea10cc30f1db208646f740fb8c5240ec1fd83210c46189c03d86d519ea03ec7998f31064607940e981d503ea0da478e8ad70dca2b5278ec3a10032086c78e4ad58a6a126424d849d06fe154456789c1156224f450a87b90afe0d8409980bb08921bcc0bd8ad481f72b6c31480fb07f72b5c2078ace81f72b5c07d86d5207633d4190862913823c6425886e103de15443de87b90fc61e241fd831520d70c0c763cebd01fa3b1c05743fb92720fec55940fb81f62b5a834c31520cf0d641b440fb890e0a1c81d823101f61b8436a8cf50642270475e8ab0a0cb416476b89c4a0c721e42bf486d90da15fa830c8750afd33d61878cf4a0bf0b1417c4edd8cce04e436986d50f4a1d4c76e505d83de12c482390290f793a2625681ef020e3a245fd503b9e5a40ea82dcddd09313b762448edd08660af432e5059895e12ac4e5503b8c3e397456c5035869a0da203dc07b207629ce304842d0b1a192a499c93305560a7c4ae493394e60a84499502fa06a2972816c40d0a913f4e81789fa94b725041528a5a9d3740b4531454b9fa6152a0a2c499028a124a60fc09904d92a5e216864a951b076424d4a838d6e3a6c0ce4a798eb61cb2504c363151a2a5c29d86db18e20c1c1a68a0914f2307c541474d8e9a3cfa82bc6970e6541560998307157d3b9610986971dc9414e34b90290e65307e05e81e7183d41460bc8f9ca09f29743668a5aa09b05e409987ea8d9b07bc7cf86cd1dcd3d967b2867ea097198c7a1503b841a40ea824d047160a1d2c5105047896240fe37185509ce72bb4565850902f239cc2a5503b80f6187c81d903f20814116709904385b638d2820c953053e24aa81fc07b2076187c150903d855629a281dca59127a01ec30f82a5154540e623683e8a06f40a40bc870ea06b251c1528aa6a06723d415289baa06329844a582a5155540be48782a5141d40b64a682a515593f867f08a94a0570c5c6e64ee99dd23aaa5e0c96d169e2d4c5a48bc1147940a6099871f0fc6057c12080aea04f2bf41818aba81bb03744ca476f882a1dba812c931160140868108afaa0470c4c3464fe193360aac57d476f881e24fa1bbc76f055a0dda6f5cdeb0a993f4e6f58fe09537012c1cc8fd300dd268654d82ab134140864cd82a11679407e48e82a1145d397672e901d855a2d0a806d00d14b20a9c551501b8daa0c8c346501985460abc4ae501785460abc4a74d179a2e405615182af12a5404e34a8fbc9dcb0d843338ee51e6940461578980a01f26141578ada9faf147c2aa4145828a114a7e5c1c114290ba609982e89d2707ac1a18e929f371b8c75e407b8b2201ea797c66109153af60f78b959e2e12c475e414d894e2e52079c0f302993c9e33183030d013b5e25684b115d910fe269843f09a13b2606b815e8297052c17d4e0b81ae24f26abc01b00f9342618a8e1299f3166c7cd4ceb9e5e3bea0d1c17b1dae3baa0d0c1a1038a068a63ccea10e9531de0e4819c98e30d5c6e94c5d8d2e3c9a60fc1790d2e3e725e0c411174b1a5c2858e3696873f2c52c473796421cdc52f8949054a2aa24fcc3a101920a523bccba913f2129c5d240fb8b36013c3bc82148163134c268846d093501ee106807b19f23f5a03dccf901f601ec60f820d016124c65a182a1134102c62c680b086ef24cc1578a9a8163389c590828706de07ec0e98e130b021b542c9868d1a1231e45e08def1aae103405883771262266c4d0890712da33ac07e43778556382c4dc8a95153629ec14180fd18ba31dc1bb8c7081630abc05882830c6a31da6abc6d51c4e0dbc0e981fb0d1a342463c834d1a0534266848d57055626e454d830319da29ea6abc93113420c144834d09855e0ab449988f30606249c676c2d505f131e66768c7904ea342269fcc7b0506356a676c28304ee318a60fccf901f601ec10686d50ad60dbc71381f51642074c01e80b51d920b5400c82f9045930166758c1f046e3012675c241046a33aa058cd57184234fc058816919d9401e5a282a1134506ae04981aa9643401c15782a3055a2492544d00d15120a7c590500d85460ab4534500b80c208aa7e5c2af12553ba60628ee88e6b16647e587350b6940263318f9ea00f401c498829f12b5401e15082ab14e1124648382a113b5017e02f8491074540164c182a11641400e54482ab13053c167838f0481bb00ac06e4fff8dee01ba7f9c4b11e353fbe1a6835915922c0c2858ea10a993f5e1b78e2703f6020a7cec6630266200a177c2ef03c53e1e37181ef096215424f9c01113e53cbe25884a915e13bee4e78afd094e2bca529c2b1128106ae0d580b48e6f294c15382b1126d0ace10a87370565294e49182a914a51cbe009872e9cbb2964158893c8ef31ce43bc8e1081f73bec07d807b0b1a1b5410682db14be1a345808e5d1ab1) (ReplayFast.packedGroup 6 0x198c1a7831502c20b3c24589b3137e3b944e3434f939e272c3718535154a27147cf865b03d61f841a789a6872704e41c984411e022c12220c39303962afc0998afd0a6a01ec43c8625160230ac07d8aab027207fc1b68e2705fa183c36f844115da0c540b082cf091629845658ee515e5110636f8e8918e228821c9c1390c4a03ec03d839315f6072c7808abb0c3a2b8429d887518562a9c0ff836d1c4e0bf43078aff0db6110418a8161059e122c5048ac71dca2bc2220c6db1576198c3078aa50cb61f847a1834d158d0e4e09c81ff06da0d0471382fd0c4a03ec03d860f0a6a07bc37184b103960e4c30e8c711e020c540b082cf0c3611045608a23155a2b9c5318acd06c204cc05e9036888312c437181ef0a6a03ec03d860f08821b342a688698a162852366c6630f7a1ee48148af6888318745088a9f15662abc220850b06c602f40bc848b1e121faa30dc6e3156a186c52d8a228c37198c1b084b10dc607bc29a904f0d9a40a482b8ac48883219c615439389621b8c0f782fd157a3c0418a83571606297c50f82c58a1640a43de854c83971e2c09c41a18c1630220adc1ef208e2ff450c41398c4a03ec03d813920622c044a589cf15fa18740f88ae508220c541b7836903ea0d04510816106b22b2c5828ea1209104e631280fb00f6183c36a813915f6251c5538875139640bc30e81ed06c630ac570853b062a0dbc1b481d303ea28740b08359158e2bfc0bc86db0d2e417c55d81330cc63e0a09cc15b0c4a03ec03d86d50dc604e41b7836903ca074c0fa83410342273447a8823134e1874615816106b2270c1c989bf13a210447508550834304e41b4834106de07d40f286e30a6a189407d807b0daa12c40d08949126e243c30e836302c20d6449f893b129a02f40bc86970a1615343f587b902663b4c49c41a1896204e41b4834106de07d40e981e50dc6189407d807b088218740d08303058a2844559816106b2104455781cb15810b1637184b10882186c30e861906821b5417c887b069a0b144368c2b082220fc43481cb9d42411a0d0c6250dc60da41b781e503ea12c4220861d03a601ec36a81a1039620fc50b8c2b0822411c3de87e31432417c50841cb8c4a1b8c1b4836f03ca07d425884410c3a074c29a80fb00f6072c43d834d06b22b345568ae715820d7c0bc80b9082204cc706904690f71b5417c8359058a21ec61541cb8c4a1b8c1b4836f03ca07d425884410682074c07d807b0a1615343de87b90e3e1f8c3ac81cb02c2284c0998a1901ae3c3250cc4b10dc63b1a509cea1155d072e36a82f9057a3adc1a68869058a30aa0d0c6250dc60da41b781e503ea12c422081d301f601ec36a8fd30342072c387d05f185511061a08fef143d0e4e24e84a5138e0e362208496827331c40ad80fb02720c547e984b103de0bf4371853501f601ec39b861d060e05840e58937127224ec49f838d06c604cc0bc80bd0e1d072e03d80fb0e6e058436981cb1d360d6430586c482c30d346868160871b248c8148938839712c437181ef0a1615343de838d14ae0d1c0e5438d854a40a454f41cb9d42295a0d0c865054a215a0b0c6190da60cec19e82c904da008461541398dc614d431280fb00f61b4c4e688f51376208c4d38d170c3a07c405c8c2b061e270c2088139088205843dc874b0726274427c8fac82c30d8c30786d50f123a940e5838d0de604b424d415b98e22a94312816106de0da40f2834102b62c044a589cf15da2bf4510861d020e2b94208834d1ce5056e0b0836906820dbc0f2815b13962ba450e8107069a0d645638aff02f21a5c36d850d1505056e0b0836906822a94371815b138a269c5fd834d06b226fc75089d082b70da41a0815b14320d641a68a2315a6284a0adc6e306d20d041b781d303ca189436a8adf0a12041c5fd8e75156e1ef43dd81c902f20c0c38f872502b60684068893912760b0c17c4adf86822bac4a0861d069a0d6456f8ac515de104463c4161862a0582552caa5139e3b5c57e4aa5a0b241945744a5b95822bbc0998e8882c30bf407d90311fa640bc371906503d6345c52d850917f6041c0b08e890f760724099872503360344183893894b7296c5524d17a06626ca67ac57b0c5533ae0f78f9e956b2aec55a86cd158118963128e2701f631de18a900c95ef3d0c52b4ad58bc21832569c6971dcd2ae629681c0956f079c2a687bd0f761c7c3928c7702b927267a18697068e1fb435b48718a723a4434a87ad8f5a1f22401c59d0b911e2e1838e268c4b03ec68b44df8c4a3faa1fcc4df07f1199e164833a8cb71b6c33f40fb81f6187c56c43a784063cc20c1c18313610d3e307834f1c6626fc7a189d081f703ec684903a83971b4c30781cb02ee05ec1fc89c9074e112427b448b8da61b54220865c87f70dfc1bd88710e8e219a0a4c497092605241d040dd86fe0dec24940af81ba02ba1c7c37f0cb615fa098c32106d20dbc0e981d51e3a126c24c837f09a611042bf40fb8c520fec07d813115ae40ec19086e513820e3c1c8c4a715a50e3e81d82190a6a3cc40f285510f722ac419183690c1e0d641a68ad315ba2b0c3338f42826304c456b42b38d2e05e4401413181f618a481d83fb04320c8411882870c1e14d4372813115e6273c5728efb157e04d40f783610cce15443de87b90f4a1d4c39884890916)))) (q (q (ReplayFast.packedGroup 6 0xda417e848b09621b8c0f7861d01f60a8414f807b02c20c544968927125205e4099843289170c1c83342cf833604c478082ce888b14d46bf88308867198c7ae87e70cfd0b3e8348736858b0c541b4419b81f6056c14f81310c1e066c162861d059e389c718831514122a62167c61d01f60a8414f836300f6183c36a899f103a262449786db185614ec638831502c2246c1b7897303a63ad434b905f0eb625ac33187c8858b066c07d815b053e0acc09890211e322a520cdc0fb02b60a8414f8363056604c403d860f0a6a07bc37184b1033631c416281610866389c71882fd060e0c5416789ff141a20f45008663201230ac34b8733140a122c76e8a06886731c448a42c598e2407c78c8a0a833712c437181ef01f6056c14f8363056604c403d860f086607fc713836d05fa0c1c18a82cf06820d340cd85430c3a0b144318a8f14fa2a446158ff5017a04cc222838f15250b16371829f0a1615343dc87bb0eb21f6c75a82c514fe216c5408c2b088a3fd22a1c6e30a6a0d8c54e8a7b150a198c62e8eb4886712c437181ef01f60a8403d843302c2150c17e830306de074c387896f12c2142c7918eb48e1f1b5482f82f918560af440f88111d6e142c791454380f6058430e84b10dc603ec150829f06c6066c3f8870f126a264440f898b12f225bc18a8c2b017a05e4099836f071e1fac0e8854313311c3e25886e303de142c2a687bd0f721f8c3ac8eb512c21426331867e886703ec15089a30e6e142c18a854d06d21ee41a687591d6a25d21c7c4ff02f61faa162c50b0dc63c6c1418eea83430dfc79d88e482b704c407d815b1c663c041ac836905fa0c5428488091642066c0d08955055629b20adc2b3026201ec307815b1c4e0bf4162838f18e205841838315144a28cc51689fd144e0d8433186db0a6a07bc2589052871f07fc1b68357145d0b160ad81ff06da389c17e82b3026203ec03d860f058a18743c58161062a0b3c1c7888b16822c945878b1718563fd436d853b06c2198c43a869708662cb4399848b0f4a3ca459a438f83ce1b8c258819b071e2c4c4478b3114ea30ac7fa9029088a1ef44188b3a871f12c437181e70c1e142c2a687bd0f721e943d5838f0e1e1b8c29a887f209621f2387cc2b1fea122c21984451e523b44599438f94da40a458542c583ce0bf459e8b450dc612c4285854d060e0c543de8b11205229c20adc2b3026203ec03d86d502b60bf4181836f03a607d41628a25203e210438742c586d20d041b781d303a2079407d807b058a0e3c587894f16261b8c25880a502c224940bc8b06871f18641a086d30dae1b5417c82fb1cb20e3c82f8c2b06fa203427b80a511123fcc44542c586822cf45a2895b0dc612c4052834d124a05e458c415b856604c407d87f1058a21e40ad8c711459056e30e8c71122228942848a29062a056a43ccc71145d0b163f880fb00f6183c0f388790c3a0584162895916822c945878b170db61a5c29d80bb06c24142162c1e70a6a1b8c25882c5062a0da41a0887b12be253c4a8850b0d2e0d843318e190a9921ee25886e303ce029443d8179124a2c4c0ad8b28924b142c6f58f2a90f72c1c58a815b8822056a162c4b10dc6079c43d892512be0b144a7487b855629d45358a6514ce142c05d8361209921e60f38b3d168a1cdc4ad8b110dc612c428581330a9a0c543de815b0e3e3b22404c959055629ba3f8c6d5060e0dbc1b481d319d9142648882ab13f9066e371819a86ef09dc63442b382620acc63b8e268567405407d419b896207bc28487f1020e2fec744827f0f760724392819a827300640648eaa82633cb409c81310c3e03ec40489f5120e384c1558315137104e630f813105660ddc5d48e1301f63cb418a813886ef3cb407d82af056604c430f899d1a120dda159cc711e5a0acc709861f10f203ec18a9002856721e4098861f1e5a0acc8348fe090eb1b6c43a42b38c3e18a43078fe114a22e445d5899b0432079c29d86db01760c545a8836906c2198c099834d05662d7a43ccf2d101121d60f384af020e0e4a404c0fb055a04c44048e13062a2d0a404d01101f5189e34a8e3a82633cb430f813113d204c407d82af11f904c630f8131170e3cb480781319e5a04c2220c03d010904c6314861f0a8a10c44bd84b10dc607bc03d86230c4e03ec36a880910ea086418a813106de0da426881f506820d341ac8d49060611044b648758c3e202480180fa901318a430f8545086225ec25881ef00f6188c31380fb0daa0abc43a8219062a04c41b7836909a207d41a0834d06b23524181880890eb407407d40af83de411c3de87e309621b8c0998b95015e03f22a1c4f90a8521b66878c64834b0d4c0d247f19d1207243f841a5859206923f8c1071ce911065a78a3d17822d245a9844104ee1fc2430c30302b520264b2891312c225bc20785f71749186e40482af10c104e61bb89a081f704e430d80fb0d9b171c80d40fb81f6389c18c813881f703ec3668aa290470c6c0b846cd927a0a9452c46258852376a30dc62515b111060f884110aa104e68158138872704cc3318f648273411409c434f83a6125a115ce1d041e00dc07041cb85f20bdc0a3822a827304e478081ca83431b4c0d041cb8726273c4e586e30a6a01ec4118625139a30ac07d89bb027207fc1b68e2705fa183c4e881cb137a) (q (ReplayFast.packedGroup 6 0x2ad45ee8585155e2eb431d84170f1a1e3c37487730f321da41c28003000a001c1d58bc517920dec02b8097004a03e407b8bd11772194421e4aaf956a2f741208aae956b01047128ff704622abc5d64ab3956a2eb401880410a7614d406a841915661e3c12a87691daa2f72559c0310a7614d45594ab58062010429d8535155e034c1188ab388321e3c3b48e2f13862f7a557c041005a14ec29a80d7155e01bc0248bb708321e3c3b4900117ba09247124aaf8a7614d437d879108312a9632882be875f176c1d74a9d805201ba02ac03700aa3f72542c66f0db101860308a8495330d743654a958b8216ec2bf4a938c3a15640ea8408952301ec6ec4a8f9b9e08ba514c61f14522982542c5ab0741126633a849895070ccc7764a718c3e37b45388296950315cc2b685ce945328a453fc4290ab529f65018069135528a630f8a7f0aa6191c3028e3514fe187c2a986470d82384c29e8315069a29f42898a2894ff10a479b42ef85de37b253ece351c26187c183834d14ea09bc53dc297053203241164a75803203141168dec8ca7195c32986d894df19c436c8657093502a653780a894e303141374a6f8e8a1c0a536c16b1fe11c3e72a85a10e1e01846f64a6b8b4608b2533c5a314be0c4c1164a659ba20cb2530c4290c91297e1268e6c94b707a41a480a5033d1ad634a85010d6929462c485c8947b19ac334857e94170c646fb46038c0619a43464201862e08041b7431f863e0c6c2e8477d9f1a1df47c444a9826a12a479740758dca07c420a855080e717f476280aa800301d40008072823b149c505811d06ae0702519c5e5076d28b67fe85c8944f289c1db856d0bca377c1f54a299c7a3ff2513c3e71f8a0f8a2d2cecd053618a42d24a2386fa0de41f4416d8a0210d46dc413f827e05b250cc37d06f215ec2b8860d07c1282e1908a0a938b27146c44a1790d60092509c5750e1d282e0598fa3141528362b585730c19014603f805100ae1022505ce5d0fce2b62504c5011cd5016e1d1805b0e75281e02b807e940b07a41a480a5034528062f1860c93ff14ac36549fd8da6191a4fac5c10b761a6a4f8c5bd0b861a6a263c1fd098e376a089c5c70c9104360898005021927be2d085cc93db16242b985e31c56172a4f2c36f03aa37b24eec02b1ef9071e27d81c6871b19c41c642e986060ba233cc6171d49069635281a4829719e40a549cd8b56402a2ffc27b0bfd04be099812e932727344c98b83093e2de24d9c63d1365275e371854c93a300dc4e14993939a12ac4c949cf8b3a162c2e649cd96de2dc42528b6a91b7236c470843511a5271e22e846908b633520a6c14d173127166dd846319bd270e2c8820e8b4f169c114414d829a27b424f89ee829b12b40a649bf8b3a16342e64741891a03fa384c7090e810dae0ff836a83f304f40fc49bd81da118c7344169847605a24dccd4108c6353a4dacc01185e118c61e406d801601b24d9c59d134316242e6499389422dda4c8c4d30992050424d498b95162a1c25889b68a9707ac2a5488f841600921c9c303072521ee43d888f16e2128c5bc497985b60962219cf050866279a4b7c49910e90c2618489f092cb2b5c25889c08887134c22184d08fdf1d2c3f78e86907b127441e495d9846034463d495583b2077c050813c927f12ac2838e9e842f31cc0688c1a809f013c10b4935824e2ae23fec6db09621ff2499c10102b920f641e8874925f34541448cf6925b18ec31c8dca925337146da85531b91202631e88088867053c7828433095e2dba493c14f132524361b781d305f521e661988791a91240e31d869c8e131c24054454b82f2152a47fc42d07c91d36285874c884f0804061842701c523e607c812a8ef31de447f88f913e923fe25884a9174523e625289ee91e7030c202488f895e12a45b5487b93c6279425089ea90f3054466545a58b4a0e7243acf0b1c9120f606e905a9013162440147f18b0e304236bc57719e9150e36986d70a851f9e72e90028eb7326c13a8d1a8e1f016c1d04131a05604c20cdc19b054241022e9c5eb04d9150e72c822e89170b6c1b644339e0e2e0a159c01f02550a7e181887482633cb4098416185b6389a0adc697068a3b9a098c0fb02b60acc150829f11e641a4159815b01f60a8415189070c3a23fc29d829f11e624241b1860f12161b6c63888f1026224147098efd05fa23e433184290ab63cdc24e85130cb6404c481413182b603ec15982a112121b6c151890700f604c4167816111f50b3e2858eb50a861d7414187271d250ace098815b01f623dc15589b5056634244ec42b380f603ec47b82af13b60aac4da906913ba0acc63889a8856718744eb8411014a142c3a587bb0e4a3a4c0b089d282b704c407d82cf1266342416780fb08660a840ad8c71123d056e0ad8131059e03ec21982a1134a0acc81280fb0542267430e85d30915150e1a48eb51ba23cfa245c0fb00f60a844ce874b0f721d6475a816112ed10ce09882b302b60b3c81280fb12662574684813100f62d1c07d8b3f086631c451844338c3a2c9c20880a50a161d2c3dd81610e4a3a4c58d415b826203ec0ad90691265056e0ad83591c690b3e822815a833740f44a9415b83363c040cd80fb02b60a8414f82cf20d224ba167c2cf0336056c09883591c6603ec150829f06d210cc18a890c8867) (ReplayFast.packedGroup 6 0x3f24135809905351cfe019846b1d090306060829a8e5b00dc03e46af8bce3f9a353c1f1207d1a8e720810c8d0303ec322467d94b224f403489c08b6f16dc800467b809208e47ab46678e7e1d1415b42b5846e18d4141858f0e7e1d1415a465187fa0182321c5c1147917561168e5100b20a622e5c0f10e5916e60bc8347033d068e28281a2881318741cd84088b27022c7e7458f85123ce22a0c5411d85157e2ba856f0b9d0e3643a838d0865111e1a682c48313062422384f08a7f093c404829a8a370d84099872a8a2308e411d86808a1f1a9433344f7941a37d2271c5311531131e183814a898326e465c40ef81de2a9225ac5bf0b8a15fa079c0f303c512ce1f18a3307d511ee2c385851b9511ce2b9856d0b9510f62b9856d0b9110de6158644884f010471244199f26043a20bcecb0f85101628581eb1d3d0ec60e9836e875730ac32443a983d63a521b9c5a10739062e0c58372871707fc1b3418d831a1aac19d4325864a3cf21b9c18900490d3e6ed866d069d0b8e20184050daa0b5e0ef849a8567076c27b424d880610143698ece8497063475141638a3613ba07bc6a30d4e15fa040c8030b921684204405180260aca021c59f0ce215fa01fc03d016900e601f8dde800f1e3c3bf4005803604aa001c53b0a6e0eaa000c005177600045ee823f00a100060218bbf00022eb401c80051776000c5d9853b0a7214d42c5838b01ee115c0038bd717be055425987a70f2218e420b405180862efc0008bad007200145dd8003176614ec29a800717be18cc2c184170f2a1f442dc867d0b2603dc5eb40018a7614d404080051776000c5d981510f2e1bfc06b823d000100160218bbf00a2001471f40f58a7614dc2ed83a880a301441d88bdc800b08c40028245176d00160288bdd0f2a1f443cb86ff00062ecc0028bad0056010c5df80490b3201bc7bb80d301e901460018bb3000a2eb4015853b0a6a0144118824d176e035c024841900de1bfc3cb4051800a2eb429d853500a21ddc3c8808181ae1062028c043177e162c0028bad00062ecc29d85390a6a014431684170f261ea40408a5f0b9e2edc2d08e111789020629c85350cf61a245eb8153096901461b985cd0b422f12002c043177e000c5d985390a6a00e4028878d0f261ba43d4800502c62f742c5838b04ae03dc22b808117ae053c259416380a21e3437480050f2a1f443c987a901ce010c5df803900062ecc29c853501f22f140038bdf0c66160c0b185b5046202040a7816b17ae12cc22b8f4a82c715942cc8bb70496375c71082e31fb22ee207cc53b0a723d52028c043177e00e429d85390a6a103420b84190c5a033c1d88bdd0b1629b412b8ff10b9a17444e789ef02c6131c24c80511719010e0018bb3006614ec29a82d717ae010c2c083850ed21e3c20b80f917ba162431c8bde81f314d429d8003176600cc16b8bd7008616041c287690f1e03e216bc003176614ec29c853508d21d943b687690f521e3c2598419029e05540a980cf17763fb45d6404380062ecc0218bd1006614ec29b853505ae2f6c23583830ece1db43b486e90ee61ed43c785110a1e105c0ca86af0c5a2ebc2138bdd0c662f7c1e5860d179217541d444278a7214d41b98bc50b4212342e48b7709822daa16bc0031766010c5e8853b0a6e14e429a82d70ece1da437487730f1e105c316842717be18cc5ee8373178a12345bb851316e90dce29d853906e60e54708859500962edc2e6824f1759109e29d8537078e0f7c5e48baf0757022c1d542d780062ecc0218bd1006614ec29b85390a6a38bc1c28bdf0abe15742c28bdd078e0f7c5e48baf07521dfc3ba878f06e610645e280d30b4212347a98bac808700cc23183831ce2010a07bc5370a6a377c16b845708de11d407b8bae85af001c5ef853b0a6e377c1e2845708de2f245e885db0752378c02140f797b62f440ca80430f361442021c5370a7203b421b40078a7614dc29a858f07ba377c5d783d90786115c5ed8bc9032a022c28883ab0ee61ec2001c04317be000c5df8007179203dc3c6853b0a6a10641ee80d5175d010e0018bbf084e2f742c580071792010c6ef853b0a6e176c1d487830dde03dc3d8853508ae11ec2398bdb17a2143c7df86b317720b5c5de442780062efc0038bc901ee1e341d8c53b0a6a03e631d841681ef14ec29b877307520eac2ed808b01eb2f7c1ee8bae800f000c5df83c101ee001c29d853501f20ec45b28bdf17b6000c5df80430a7614e4206855508f22f7431980f5097e2d8207ac53b09c623e409580f509e614fc3698643149a2e242868b9281f3103421e8555087a000c5df83c501ee001c5ef80430a7614dc29c840d08f22f7431980f917162e3c25f8fa30566289a07cc00717be000c5df847917ba18cc21e83c50a6e14e420680f910022e8207cc00717be000c5df847917ba18cc5d78043097e03e45d686510736109c03e46518a6e10345498b7c887b03dc0038bdf17b6000c5df85370a6a10345cb843d08f22f74319864b174d10f60218bd708b22f447d88e4e85b3074c24a40f98a6e14d40698b7b16fa10bc4bf40f780062efc2398bd108ae001c5ef853b0a6a0f145d780f70c72035420e40f78a6e1e343cc8f8505b22ee2003c00307862efa002c53b0a72011c02b83951789000e29d85370a7214d40208ab3175e))) (q (ReplayFast.packedGroup 6 0x12b4410449586f20dfc24a84ad10a512560f788bf0dbe151429a80dd06f20dec1be837f09561c7438f87a10f7a3e1c2a6840d09f2120c093849515be092c77084ef049a21140ec86d110923d0c24d83f309522132255c8bf06f60dfc2558747095f151406e84d115dd12ae25582fd060637dc42144ab83de1b7c06e837906fe12bc24184f90a9a1ef43f184aa895f0374080812702ba04cc42144ad824e14b424144ab81ba1b7c253c5091125128e12588ae893f0dec1bf887d0e8e221a24ac37b06fe19843318862864b23b419b41f791ae1d1c44d410795de03761bc837f093a0c940838ac503ee037423e88dc81bb07dc24e8107158a037425641f7893a0dec1bf8107092a074c1928557158a03741bc883511d212bc23e8b3a820f07dc24e8325020e3a9c45c41f7916a127c083849d0955041e192849d094e128c46c81f7064a12741bc837f08fa128c426857b0aee15c42be87b3064a008c1bc801706fe2334095810719a6330c22c8cc089470c9424e8a230945129e25388b489572c9c45944a186f60df4206840f11e622c2192c4a1064a12745938b41094f129c41544a1864a127425088d509562b1446e84ad895a20e246ecab3105d235624f84a511a912ae46684ab11b91286192849d01ba22d424f88b2864b0c9428f88b8864b22e44598b35094222f45af8b3516860c945944b5f86f20dfc16f88a2966b127459a8ac511692cd624e8b3501ba22d259ac8b316be2cd446e4b5f895e20aa192c34106492d4e1b18b5183c2222a5a7c8df049622aa5a4c8c70c52222a5a1c51f094720ac25188b2968322d459ac49d158a037459a882b117212c445e4b358a3e2cd44594b3b9566234241cc4ab10712cd624e80dd166a12bc45e4b35893a2b144154b3385522cca593c37906fe2c9a599c1e1110d2ca61bc8b291ab92cc6314888496530dfc22d8d6c9193184c4644ac586f60dfc56241dd83ba1b62593c123090121660f08858964b0d0479e4b158dbe2492577cb2510262bbc58a838a964b008c00e8021002e285c58bc2a1110307844404aef86f20dfc16f848115de22ca58ac2dd15de2f4c4594b0b8b0e1f0a580c5fb1c0a1f0a140c28100e12bc6368868e809f166c0274aef86f20dfc6c289c799b6118c6db48ef881a104442b88b091cf0d841b1887c91cb0c8442c44b382c600841bc8531016612ca16bc2d70815228e24e89c6913f108c42bc37b06fa187230dc1410c35109621288f290ab2b7c4728854906f0de41be80b30a620fa20f0cf2d03c231c4423474b8c3e00842bd8315088e0dbc0ea8aee85e30bc411645b983ea3cc20f0c85703c216e225fc37b06fe14d429c853b118e20b446184bf1589186e1bd837f097e12522dcc86b0c3628a44098629117222c40f488bf0692029427c84110e961eec39285b91fca1afa391c833049620a235fc37d06fe228c12588b68c37204c0c88021002e02d427c86291cfa086415785710af61834052837d06fe2324477889f0c360d2435f88e104962c0445688e70d2e28cc13b87ee8d7f0d8405d853b03d205ec0cf87230de604cc19088368c370de41be840d07c90ace1a68e3483c3215c409819103c2419c834801d0aee0d64183836d045a075430d829a83c300842bd81e106de0da40ea835104de3a3a0f0d069004215ec1be837f15e20db41a886bf04de07841598e8e95e3187c0ea81d715e237b436c82f11cc9227644e874711b12c066848e7c901f203c3a3881891db07441b34857902631c442b46e5960223a437288ec96031b8437188e686b707d41ad836695ef07b47ce4af384de0a5a30dc61b01f52b9e0fa831506ae0d9a42bc021002e02d442b48e591ca23aa511c37906fe11f2431c8430e8e213242bc84715e60df41bc83e3081a288c57381e915ee218c2fa85710af60df41bf860d10ae28a41a4885f1e1e28cc42e869309dd2bde155886a91cb13fc4724af386b22bca30dc2ab0c352bce511860b06fa0de41f186291c6a10c2578c0210af61b4c3508aef84de0a620f0c023003a00842bd857714e209bc0c7822d1d1e07540f081df06de0bc47404aed86fa0dfc7c84ae786f20df41f480210af62b9c223831504de0dbc574c1d51d1d2b9e2b8857b20d21832571c3511a1a395a56fcadf0a0a142c46f4adf90a213f44274ad395a6143428588d095a7212c2838850959b327c0688c46958b050424a40dd8cda0372560c1270905145628a8aba957b0d1c79f416386fa0dfc34f81628c5318a41bd837d019a102a30ec61d08052aee0c28ee095733e8c1eb8a18956712c42538ab311aa19b44664ab586f60dfc0998135086d2ace24e84a701ba233244bc0cd1bc910de44b8747119906fe189866f05f2074c70d417f8ad615d42dd8436822f05fc08b81be8eaf07d41ab81be85d307bc3fe875705d12abe6eb8ede862307ec188836e954b14ac2414a998db213ac2294a938d761b62229c65308a5293632386490b4239da519c50b03d638da513c4e70d5927be2758482939f17842f186d8937312c409983031e191e5e3cb836c91f314cc25948099c9615fc2f382989003139429947d18bc2179c74b47b592922b8c57d47b199c211a46e247a98ace0b023d3c0d5032602aa3cdc07b15a91d962f387648f2f075414d479583fa376a3c9c03307091e367018ce88edb16142cc8c148ecb) (q (ReplayFast.packedGroup 6 0x7dc28986ad1c260bf433f865f02621b620fbc57d0ae215ec2bb888b1d6a41820e3c2df1e79058e1bc837f1aea0b7c735407582c602bc4598075038e22dc0fb88bd06be1a643e682e9085205f428182d90d3214dc1af88bb116a1b8430886610f5a1f72174c07505d20e3c08e8846871f02bc06e84cf15dd0ba60e3807506be22dc34c81f7085205f416cc537117a0dec1bf87470c3620ac45d881311261b8430880bb15ed0b5e21088b083ef22c40e3842100e9071e05b807481e722f4057837b06fe0b6205bc37906fa149405b83e280eb22f403a80f311be21cc37180dd06f20df430581c7103610b447f883707c2028c42784f902f20d0c1d441c783c20a8444440f380ea03cc45c4177815e22ca079c0af1166182c271884703c222f40e3889f020e07ac45e86e302fa1a6429b835f01e63c040fb40f381ba22f407987c503d605f429b82d71106127c05d851b02ed0b5e45e86e306be02bc06e837b06fe02e41c7812d05ae14b430b84450cbe126c72184cc85af037407987c503d61b8c0be853706be198c28d84450c2e390c41641f7902a20342848e43017a185c7ce880480eb22ec37280af00ea233c46f81f7118a18a41fd88890552206a0fbc53506be03741bd837f081e38cc42781eb02f22fec3e281e11112390c05e88331de2146c0fb407591721b9403a881307f60b5c308861303c2220a16bc0af05ae22ca16cc6610cc610da16bc6e500ea204c16b840f0d3214dc1af88bd01ba0dec1bf81c709f615243dc87310cc6224c3a388b485af0fec34c853706be22f405780dd1182071c27d852d0cc61cc422287b91092152420684b280eb05f434c853706be22f405780dd03e2105403a87b905ae198437682d885af0b5c45e42d98e6218443098b3111810b5e29b8b3301ba01d43e287b903e20dec1bf82d705d21cc432f849b025a1cac05c80bb05b10ba6308861305b314b4314849e85af037403a87b90cc61cc4309888082ef390c412415f8c22185c446415d8cbe264209ac61b025502de01080170a521f3405a40af917a04d40bb88b902ba0b64057882b081a0dec1bf87470dc603741bc889302660c0c3d982e8815f02bc391815c815f0dec1bf82d90e8e05dc45c80b702ba14641be82d705c60fe40af80cf0dc6146406e80af1f0e152441984ff09662082057c7b90f121ef43f186e301ba20ac44988b102660c0c3318ebd1e4e03f41748511005602bc54d867887f31b8c29a897b094e204c3dc81f1105622ec45b8425112622c43c481330cc6184405d86f307f21cc216bc2d902ee05743d087a308620b5c257c3590d8d0b5e1bd837d06fe1b4436982d6894f03747c386a71009128606e84a685d307bc4ca42d982ee05741bc837f09a214ac23e4177816e057429088b506f60dfc25b82d90aad057e25088ba816f02dc09ac15d06f20dfc0918aa4816f02dc41540f38dc620c205bc15d016e146445b40b782ba14bc25780f30f461ae409a80dd06b202dc38e84a902bd02de1ac81e10d7204d429c84870a32008c00e802106f20dfc3a880b710a22d4c40e817b05d21bca079c4af0a5e0574405871d0f461ae43a881350a72121c28c8023003a00841bc837f03c20d6440380b78a7a14841018e3909061b1c18386a111ce063c0bb80f302fa02da405c4af02ba04d429780dd06f20dfc3d186b906b2201c2908e3909060bf4499480786b2207403482c510bd1ece0808aa48f473c040ae44af890e12ba28cc51915d914be0ae852f06f20dfc56047a18a560572391c37906fa182c29583e08d73079c0f688068a470df41bf87311e861a545a744ad8afa15c42bd857706f60dfc33086630f661d1c413415d82ba12ae1908e7c892b09743f7442f8cc6226215ec37b06fe1984331889c82bb057445c82bd108e0de41bf81270a46120a212c36311010af60ae82bd11710fee1bd837d08490ba605d80b916910af60c88021002e0af405a851f085610bc50c42bd8ae215ec1bc837d057a183428f842907c50af61bc837d0a3e0fa2109c37d06fe1c8a0bbc1e110fe0c1c18a889110b6084c78b415d905622fc24a83fb03c2037428586df03d615343dc875902ee238c444815d02020af44548eb510e50af606e850b0dbe07ac2a687bd0fc61d4c38f834d0956226c1748f1713723c9c15e823b05c20c5442e44ab869a0c1c16182e082bb037428586df03d615343dd87250f7a1c7c1bd837f033a22a4255815d1f6a04cc0fb44ab869a12a617e8368833b0d1c3d1417781ba142c36f81eb0a9a1eec392837906f60df41bf824b0a2e120c77084ef020205dc0e881d90da2067424d8341068e229c1b382fd1f690fee0bd80dd0a161b7c0f5854d0f761c940f084ab06820d342548a5b07f512a628586df01ba07ac2a687bb0fb61a5435c85f502f6249405181e10f8214d41bc837d0f4212b440584a911fe21da3d0c50b0dbe03740f5854d0f761f6c34a86b90bea05ec49280a30f721d641bc837d1df209f4743881111fe22b2255c17b0d2a037428586df03d615343dd87db09560d2449282830d7112ae0f0850b0dbe05ec255452d86f60dfc44a8747118514261bd837f101d12b62be85710af615dc83144ab89560fee06e81eb0a9a1f1429a886506c602e43f5851b026a0fea255ce31101512a643283630c261f1c330866307f512561bc837f092a) (ReplayFast.packedGroup 6 0x7541b3416582be05dc0598075117a03741be837f1196229446386db0496141c07988c50f7a1ee43dd86950f4a1f8c3d587db0d6e0d040b2852d0cc210d424481c91cc1059606e86630952196a0afc2d702ee22f4095819d1f46149c50c412b82ee02cc03a837f033e36aa059c0af1166103403a88bd02ce0684059816b02be04ac1f781f68257118c03a80af0046005c1bd812b198d057e0b280b3015e01d40af853282d705940598167081a02bc03a837b06fa0dfc6c883ef02d614cc12588ab114a215c479825c82d722f445f86db06f60dfc6c8816707de2f3c059840d00ea0df40ce86bf1162211c45a84030cc2183c4384165816610340d0816702ca0fbc0b581b506fe05b46dc41b580ea02bc1be837f10aa2b4c251416d881a0684059816702ca0fbc0b580dd08be3704057837b06fa0dfc0da84c882d701d445e837f033a22fc35f816d116905961bd837f02d502ce20681651d6602ca0b5cd9108be365a059c16501662aec0b3840d117a0de41bd837d06fe05ac5a988df07c60f842808a0902da06cc2fa8db911b2097c0dac2e3116105ae0b280b302ce10341bd85071b2e0fbc12688b0816710341bc837d07c60f84059820082cb149c0d08167081a02bc45e80dd06f60df41bf81b71b6e36441f7816502d6133424382e30a5a232c46381f3105905ae019837b06fe36441f780dd1b6e064420685710af60de41be814f036a30f40b581b9192e0f9404580d5014e1c0c3c7860d0c5a106a0dcc37f03722c946b641b586f60dfc6c8804b036a325c1ef8dbd0b0e035c3f441b58116034c7d4416583420dec1bf81b71b222f3c06e8db70322147429384f902ce10341bc837d19aa06d464b83e5011600c42fa81c5029e059461e80d300963ea20dbc51d0a4e06840b388bd08c606dc1668435053d06de293840d06f20dec1be83ef1786331c0da81b707ca17d412f88df082238c440d425f87e2137421a88bf00021b6c35a87ed0e62198c15e84111c6214220d0c1a104be14741bc837f1b06068412f837d081a0dec72982cd086a149c14fc29f113e22c214fc0af116210341bd837d06fe0fec1718819053e2362166c40d015e0dec1be837f118a149c1fd889f05c6237c40d829f882a236a12fc1a102ce10341bc837b06fa0dfc55d8d871ca6360c26b88c5049b227c50c42019572207c50c88ef11d506860b3840d0402093412f837906fe361c6c184d7109e14340d0425f80ea0de445788a90a02361a126c07506f20dec1be837f0496093472988a484030de41bf8d83081a02bc03a837906f60df41bf8e53040214cc12588a511560fec44f825d90221054456420186f20df4206837b1ca601d445e81f7833e06761bd837d06fe121c171861b0a5a232c424829f1059059e1bc837d1afa0df41bf819d1b3e117c08e851d06fe0df46cf845f023a0674293837d033a0dfc6cf845f023a118c66481b71ac606d41bd8d8d178e03746d1840d06f20f942fa81c502ce2c920e2c001081a22f4057837b06fa0dfc266874705c6071436d8201057a237c0fb88c6840322f436d8201104e226c0f786b51c521f7a100c8bd0db6000403a866303e620b410981f787e6189c35a41f38cc607ca0e2c0dd11d620ec45086e303de0e4a0cec19d015e01d4011801706fa0dfc6cf845f08c604746648533025704ac30d819f916a10d435f419d80ea057e26a86be823b0df46d240f38dc61522074c0dd06fa36746d285531b4501d603a819d01d2149c1bd837f023a1d1c7d1857d0af60c9c28a86ad0a7a22f407986db0d2e0d7c0f08f370842057c36b86d90cbe067c17e8e12833f12843f087310a6e22da074c0e9108d06760ce80e9117a03cc42880af10962b4c36d8697033e20fc1a2893f0d6e0714532419f81d20784420825d107d067645c819f015e22cc45e80f30db61a5c2be832701ba008c010857b06f20df41bf85071cd606740f082cd04e234dc68e83291aea1adc0d987f507c61f0481641f3860633aa0cfc0af1166058c0ce88bd01e60dec1bf88b9033e197c331849b028212b40ad8866833f078428e84f903e6067c44486170c26231444f88e083e714d436d869706be037439987310fc61fb40f9419f83c213e436d869701ba0dec1be837f033e057c171840d0a921ef43dd87e30fb607ce32d86b705fa0d04635415f82be2324441419f82fa07d427c8697113e067c1a0836c833f1b6c06e893f0d6e07c43f987f50fc61f043b1865b0a9207cc17e83f11c4e20520cec37b06fe1d1c0b1c0af01ba1324577411d823a0e3a079c075117d03a603a88bf015e03a428688b281d3058c05781f7105e03a40f581e911a2080440b40e983ee0b6425f8163015e23040798347117a1b6c34b817906be0ba444283a90c1e18540ce875f01d23a64395419d868e22f436d86970fee1ada074c34702f21ca43af819f033a3a1c044802f01d209d412f8719021d0ea636d89c885d30d1c34b817906be03741bc837d0c2e1b3c3e387c90e521f043ed819f0a9a2af40518aef11a217d41f4855307c90b660b180af0c520fec44f8885102e0aa446941f782c602bc43781f703c222120fbcab503ce05e475a875d0e4e3d7452d88c107f6205a0b1c347117a1b6c34b81910afa02bc03a832701ba008c2bd8379002e0dfc35b84050fe61fb43f1875902c612ac0958bb503c2))))) (q (q (q (ReplayFast.packedGroup 6 0x12ce27681dc895b25c45aa841116b110e607b84f48047008c20443f181da065401783f10e22044220cc02f08323e32195c50b09fa2912161c187004905ee0148f6e824307547544115822a04840ce412f93aa0a8c4e0412b96120a8c558410588461922081c3230b8e02bc80d866b0cd20dec7a040ef85860d34095404d8d3207ac25889d70f721eac3d7837502f613843dd87250eb21ef43a9835f0dc63f947f1832d0656193c0458105020604bc21c87eb0f3e01343a78f1701dd017602e805903c50ea601683a88957337466a845f198912a625886e31e4e1c844dc42d78cde408a0dfc1bf08ba111416b41d783ae273a253c1d71531114e0eb8452894b075c54941ad83ae06b2251c1d714dd12860eb8a2c85df075c177449f83ae194a244c1d7151d014e0eb805288cb075c4f6445d83ae2a1222cc1d71ff911160eb8ebe886f075c760443583ae3962217c1d71c5507ce0eb81f2884b075c6fc442183ae3852207c1d70c0110260eb86d883c7075c0f143ad8ac60eb2202c303009d0fee28781c887f3181432343f588ea3d32171c24105c50fce4828901094a24221f8c7730f323e5a087c9f7021d075e0eb8fd087c3168c2e643b18a8e2602085c1950e7d01c6038871302150eae01986a28753034c20b438f9242246427e891a83af075c245438394f23aba1bfc1270ead0df600c807e82c713a44f7412b860e04ac0b182f886f7181430481c886f31b3408941b1836202121b3c03307050d8e1298e3e86c31624306434f8a0a2812185c09f0be209b2184ce6d1bd90c0606685a48197032c01242e9939a101c03042e38096035c37e8f7285b309d43338f3885af17bc0e44017802e20220bfc01702fd0b4e00b8ee2859f005c32142cd802e12d207bc01701ed010e00b80428317005c0c542bd802e0eaa156c01713e10a7e00b89f48517005c3014281802e28f212fc0171529097600b8954849f005c184424d802e223a125c01709bd084e00b8ff48403005c72541f9802e30aa0fbc0171c9907ce00b8e2c83c3005c34d413d802e04f20e7c0171bb9009600b80248393005c2bf41c5a03224c20dcc65709ce11520bbc1eb02ed06de0f58b1482eb1b8c0ba41b5819610220d0c4bd069d067e04a8a82800300045e6419d802e39fa0bbc6df0e9905d6181905c825f0824097416d8dbe0b3a0b5c1e70ff9059e0fe855882cb198c09983630a6e05f40e78f9d0eaa0a2c175416383a60d9a0afc1d506dd05761d882f4826b343419b412b8da20d34476833a80f3005c03c81f8823b168c1278e5a820f2e14523850516f503a636a868a80fb117445189c68047005c35286a91529008623284591b05007663e8d65032a32ea00bc86b0042005c7998022802f005c15182ad10b1005e0108e7d002e3ccc40940179176033c08380211cfa0c74074801d0aee005c3a5822f064201f412c41078042041c73e40e980420c3401081e101d239ec1d8808c820f171c45d40f3881610c2074c0210cde02bc45d40dd8daa1a3205bc36901670b540df40af8b8e1a32046c66f05f501d6016828080472c5c409402180ea390c01080af01ba134c577402180421f3403a402180ea008c00e8021002e204c05b842911760abc50b4075917e057445e815f0a761b6c34a80dd016605dc03a850102da023435a87ed02ce03a41fa87310cc603cc6e0812b112503ce45e815f0a761b6c34a80dd015e02cc0bb80750a0205b404686b50fda059c07483f50e62198c330892900460de400b837f07a6149c6c08dab1b5e118c0958cd1026a226203ac08d02ee22f436d80f302be14ec059807506f60df41bf88ab16a60af412588df0a021ad40b287ed0a460fd408e8d9d07a636a2046c08d02ee14040ae408d811a058c0b580dd016622f4083816d01d2057c0b383f50db614ec1bd837f0d6e1fb43988663071e1d1c449416b81ba02cc45e810702da03a40af816707ea1b6c29d861b02ba1a5435b816b0fda1cc4330842e82d7041c06e80b3117a05b4074815f02ce0fd436d853b0d6e1fb4398830b02d505b65ea8bd90aa62f2a0b5c61b00ea22f432f86611d3a0b0c453416781ba0dec6ca8d970aa6363a083c8bd0db603cc0af853b00ea0df41bf88ab16a60af412588df0d2a1adc3f685230c2e2d42046c0f31172041c0958341003a15dc0f0822f1c7202cc07485db02ee01d41bc837b06fe059c2a98d811b1e36ac0ba8cfb08c608142cd8cd105a60234698416782ee01d41bc837b06fe361c6cb8db91cd633fc2c382d3040a166c0468d3682570dec1bf874702ce05ac2a9812a82d705dc03a837f033e36e20b3c37b06fe1d1c05784c882cb365c6c783d31b35058e34a815d80ea1afa079c37b06fe03cc3a3854502c503ce06e88bd016605dc45f850701e61ef43f1807502ba224433181f30cb620a4180832110b5057606e88bd016605dc45f850701e61ef43f187c10dc6057c29d807502ba0d8433181f30cb60bf418081e102ca1f1c34a8213069a3cf20b2c61711ca20920aec37f06fa092c44d81e1015e22f437188bf02ee0374059850701e61a5408387c10a8a057c29d837b06fe239c43e861702ba1f1a0afc15f117222fc03a86bf01ba22f405981770a0e03cc3dd87db0f7a1f8c371816502be1a5435b8341020e22f405780dd06f60df41bf89910cbe1b5432d840b05fa) (ReplayFast.packedGroup 6 0x156e2ad83d31fd1199e30f82810811198621a822c8cbf009c07f89c3002619661a68fc88ca703fc3f3464f893e0dea321c5e30c471a940e445378a8219d40e4453396ba38da290c48f090503fe07f80270c3e1924206864505be1644514821906420f3c1e9842305b60dbc4f281d303aa084410e8061002e127c25184830206132403e8b7116962dbc7cd89e28a2b115c7c5845300f9141e3578353010913061e98484897f290c4c98b7116de3c6c5b643e5893e120a09ccd0b04ee356a07fc13907ca2b9c07f43e5848e148414b40ff8272145401382df05aa082c29082db1d2e0a640ed81d503be0314090819d016a03fc7098f31088634fc260828304ee31b209cc02706ae04e2133cc8307d104e61908027069a0c54796826704b204e43964267804e0d3464183151c263cb4105808506b2083416a82df0a2a091c10e821b07ca34fc133845709820a0c2838d3f09820a0c25f83cd1db625ec64a44bf9a7e130414183e709ea103425f44c18d2213044f585298a522ffc0aa8c428a0f34fc2838c6f01d63162133cf4d04cd130678a8dc4897f12fc69f428d9c8e2f840aa8bee84cf0c5401383e50d220d346418e131e5a082c04283590432145426083e9051a086c10e820b041a14cc07b8f1304ce188a260cedb089725ec26043e5851a086c10e8027069a320c18a8e131e5a082c04282190a2a0f94225847507ce10342188de5074612e42604523934a2d7422e44bf97ea12fc2918c5888973d341f2426784360874106844b0892093413381c887cb086c013834d19060c547098f2d0416021410682d505be14541f28f3103a2074c346828104ce093407f90391f150f96013834d19060c547098f2d0416021410c851507ca103426045078a0e0a0c6c58c4d19c23dfc6e5450798b2322c5fa8f7f1945130628385770a6e21848088b80895712ac4da81510981188e1d186228c53118c64b434f8c4e0a0c1a746279c8e2f92311c4310776379230dc80107c918566f38d5508d6350228ac6170c2a14540af82988c2f41a42974615848a0c8c09882968bdf17bc3008c4902a609d45f2461397e209d4609461197362e7c2858a4e8c071d6c0aa860313c5183e657827518ad180e23484671b0d1806683827518e917be62882751959167633b86730391165648f8977133a1fbc4d243f38ef20abc49383f28aef23f415789e889eb03dc0c584f48ae317b4204455d8eca0a5a29bcb4d055e258a287c3cf01c1141e4c282af170d11764d2899d1466247a1dac96d120e3e6c4cd43318662026c7e4430d92063e6a139c6bd081109b63438408804f0b140138273061a16347128e1d002621b42e9826d0bde2a042178368861b009c300864506d20c6409842ab9e423f52139c027058a09cc2c68e1d10da180430f87971c4a01042c68e6d1bd2168c0b4866f08ba167417080230bde03dc32c86ac84e718047418027858a164474689c313a200440098027061a3bcc71182ab0c8208ac1398571076a15da139c2c50b22009c15586410456270c008830d1c46004c77989d11d1a09cc13f8be318b60ed611a850685570aac186c027076a15746f441699cda0c346f44027858a270c00989d11d1a38fc0138ef306d238c429b850702d215dc11a857085570b145444027858a270c00980110bea180430f8369004e10b471a83b506da192418c8307062e084417881e503aa10340eb84091d1e09bc35586a10b2a0aac4db850f150d16564c389811e1e25fa013c27f058a180430f862d13860104013801113a23a3471f83b51ba61924183822d0b2a0f4c5fa86031912314c6438241032e280a301cca30a1309042844601858a16d679687e68b3b078436241a58c4608040d2826e8aff3c0456a457d88ea0f9a1bcc379026219220b7c15913d1045608a874102dd0fee140868c876b0da418c81310f2d0d3e65b8c2102a6354a0d1c0a307f617d41ef83b50afa068c1a7457d87f6149c15181a30bee257a293c91d12ea266c4d1816d12b50d3e1508b45145e0d3c59b43fb8a4e0fec1508b45069228ba1fdc91d0692268a19ec33d0d520fea2bdcc0319c60544653454d807a1fea0b4c27304fe316c6348be302d2319a281c54d18f905a60b482a30a05024e04980b48aef339413a8c5e8ae3303c13a8be68abb0c1c1b4455781ba3d022a6c0d501a230922a4cc950a7b035c5fa45379386004418382268a5f16447e042f18b520bc2296c1f30c1914a60ac815119b10bce22282f303ae07220d1c2af054624444af81a312ad149e15782a312220d244af452382a226b2290d01b0261147613283fb841a0fea28dccf91ec21ce228cc1d5022d145636a868d026105a628182af02d1143e5458f9b14ed07ce14081f28a1b035c10ac289009200b403786f70dfe37843b882150aba1f0a284c5851829140e0248599048200b42c285028a0f24ac1508a688a071cd42da82a10df9140602485991ee910de31e85bd0b1210dc0e4442d885a29cc11542bd885a1824302825f057913ee0f086c2896b03dc25a44ed86420da41b7872f01b513a635e845889c7006c22a44e18b7a0dea266c4cd1279137e07b84ee89bb1b54323408d811a0bec2cf85c8899b2b3c2088ad6897f36c41e88c9e81e303c43e444058dea10144f044bd8b9e167432343f98c320fe225bc02f1f2a02aa25ac5ed076d)) (q (ReplayFast.packedGroup 6 0x2f404280790b8a0c8c2dc8161007e110406f8097093a1a3c57886d50be60a02042c315017a021401382df025e05c2042c0bd02c202fc042802705be0834097c49d06ae037e0b08027069a0d6406f8283025d021618a8321010904be0b0812b004e0d041ab834d01be04bc2fb852705420c3c0bc8a2e810b058405e81c500f202fc1248161017a009c01e82d5010a05740798303027102f618a80bd00f209244f240bd80f23fdc19080bd004e0b6c6fb424d82c20de20adc161009a0c0c4b4891309fe25aa05ec02700f20b6c70985c70262191c206824902b613440a5834d06b2029603c85c702c20af416680a5054209dc58f40a582c209344c040a1804e0d0415080a48123058405e80a111e2242c0b688fa809b05840138341009a0c0c04882a1160e1a5c589409192d2244c186896a809b0584013834106060d3c1508b07161a28940268090869f02f44b48913061b01344b0415b804e0b7c16d815b059a0836186834e814b27644d480a50419056e03c816102b6095c27641fd83fa1892166c16111fa0a844ea415b80f2171c098864707a2103419080a30b8616f40b0802705b6092401e82df05aa05741b78e1306ae0d341ac81ab010a02d40f283d5003e025c21c815b093a01ec204869302ca0b341bcc98105422c7a166c02706820934150820d04ef2184584424d82c225c40508915092a261a0b2c02706820594150824d168e2ce413b8b3f09fa14ca0b2c161004e0d0422e82770b2902f6050899f12e624144b5899713121b6c18180bd02c908364d489ad0a96274a0adce13026205840138341090a10cc229820d059a0a8c255861102b619dc1818b9d054225a219fc33f09ed0dde35e89b308110cfe2748df4861f2cf45a281b7145d0c3614682830a510a8e240807d13c5056e1518303147e28d40ad8a38812302444ec42cd9a3209dc6df42a3935e0c0c51d4223893e12020e1c58914a2283435e84a083131a9435482cc8237168424c40ff8812108431140e98c861502057c11b0049020e352833e80f301e405780e92056020a074c0af01fe2a2454b80af13a201e2057c079015e03a412884ec81d3088c0e1849d054606240748f408313062411142bd96460a844c242a3838612741118079004e094415182df02620c84709864908660f3c26041c3844601e40e182bd0546062215ec027038603fc1a68eb10eb5070e11181c300f209442ab8188838702bc1118079004e0c84128824705be0dbc709872d03a6015c1bc83210c7e0f3c08184d109460f4c1bd807b0b5902be11180af03850abe65a8d4718e6350c1f88d4a8547094434840af844601e41288557015e19a415e42239e32088a12ec2d502b9088e07f90150445093659f8a31168e1fbc58d422381fe4012106cd0704ee354a048c303161d01ee268852109a501e603c8091004e0834322807b05b618641fd4085810a02541a98268841b01e4048818982621912048c0ff041a02440cd40a1929e256443088f6812301e43028609064203fc01382df12f234241a6826b012204c432483d7079e0ef41e9842300c2028421a837b0a82134443a875a81430c541b781d503a21814013834d04d602840e9820b1a12182c19086d1107a09741118e3d049a13c40c484430c02180c307425d82620dec25184d10eb5088624f8450843f0ecc39d420d80f207fc79281c382623eaa097c12f12ea0a8458c412f855e0a8c4a840f3a02e03ca095d007055e0a8c4af4079804e0d5c013835900f102fe24882af054623da048c32307f501e607f807916420244013834d062a0b5470980bf016e0c446ff83f309a2037c1418c9a817f03fc03c8b21062a0964709802705be0d340488f59017e3e84329849d01be0a0c13b8c6317c6313c0a88576817f03fc03c8b21062a0964013834d1eb2084470982df0416083404881c5025602fc09783b502e23bfc24e825d027a037c1d9828308623252097c02701fe2c8418a8e13069a0244206863b0a4e03542a4412b838a04c47ad82110bea283430680df045e179424e8059081605c44bd83b481e725b41508b1081bf009c1a080df0a4e0a8459e8b45145e05dc58c40df804e0d0415782a31222257c4a8817712b101e63c58079038502fe05f8377194102fe13a82831a3d01e6799809101c210ac0ff80df017e103407f802705be0b6c105807904b2084433c80f3170e27a47cd8b4c81e70a8c095812f061a2c8a048c02706ae112c01380ff0a862c8416b8607007e024404b8131061e096410f8e1304420b546ff83a301e5181e2a1803f0122025c013844b01fe150c590830f1c260b5405b83111bfe04c41f9873b09a225ec6d745438f16112e0b080ff16420c8407f81611642009c1ab82db007e384c12c8019012e02447ad822f0a86102c303844a876b19fc1da82a1167a2c447cd89da8cff0abc151895911ee3e6c4a74679963e0a8c5c0416182c2009a25fc48509de01f425f4677965a28ac5978f1b165519ce00881ab00b9070e54480ff81fe070c74781d506de0b6c013466f8b3a1022330c0270cbe1af414b829900b2198232fca0d0f3629ea0e1c1c31f4204c432f864501ff03fc2da41c381fe070c147cf2d0105070e14781c30cbe03fc74187e68ca70c64348428f9e5a197c14782910c8a194a147c28f004e0d34774428f8cbe03fc14786450b69) (q (ReplayFast.packedGroup 6 0xbee7af818d1f5d0be622f8db685df27ec52e8a6302ee295a16cc4eb09ce0f8a103c2070de23d42166c16d0afd0af623583668577009c34042b9804e37ea15bc02705750abe01382b88547009c15b424d8d4a0932150c1eb0ffd0a7e2d48408851b00b420b427f84fe1e9a145c5e108c903ee01380fa817f34646c98cfd1b5a02fc6d0428383a60db2140ce051c0d043e019810e84ef004c1be40918c7a024212fc25f1c1e354a13ac49f092d09ae24e896e84d33e347628e0884bf34f463a8d531a8a161c01885fb1d8a3e32126c2c90671088e14482d883cb127c26f41cb839e123403141398b8e04e42ab416d82da389a0e1c9c115ae2b6c0d9c8611561068e01389c081bb0374324419b8a6e10220c5c29f085d05de1a3817682db0c542164085845202141134165804e05320b0c02701f619220adc7d71c0d05564e0839115ad05364b28ada82730a2c335868c820f041c1958a4b09fe2dfa095c46107e103fe0e486750b5903ce140802281d308ec28040df8afa377a062c4b11f7102fe2ef808f07de1e747e640bd80c6062a052ce55073a004425c8dde814307242ce84450395001e1f78f89000e106a042c56b1ecd01e613582690ada004c107403b94ea09aa013c02700f20584042803b01422c8419f80a5017a0c4c4d98660817b02940508161007601e40428b2106de07544d98298814b028401d802700f2021419f85890bce3f041408376814301e47fb83210142009c03c824905b602940af8294814b0284042802700f2092416d803b0b12058405f8e13038616fc79885b903ca07440e9808d01e6029409c802705b600ec70982df036617bc13a857b05ca0b5406f8155195502960b0803b004e01e404281c305b6384c16f858907be00fc1ee83cb069a0d6406f801f08721e6c500812b0346127420486dd090a19b428a814c8143021401d8616813300f4283403b80f23fdc815803b014201e404c80850b1205840cd8e8f0ff2032453340a1807602641b781d51d1e0312048c44504bd00ee18a803a809b05240ef873a807701e42de85c70132021431e85891c260dbc0e981d51d1e02f4268803b0c0a0724021844509460be47ad403b80f2171c70980bd09a2121c2698457013202141b781d51d1e37dc2de863d0c821624013814b05be18140e48043093e150407f86930d7a03dc02683d907861cec04880a5013200ec0b080d501ae2d8c5f48bed09ae184a048c08500f219041b781d50c7a0f0c39d8df7004e026474781e51c26171c01d85f502c20d04074852301220aba026c079010a1624013803b1c2637dc1b781d5017a181431e85c709a216f40e485410d7a010c07f80f70d260b7c0a5848709a6115c24e80991d1e079432083e509f20f1c39d815b02da3534050804d02c905b606a853c82b702142fa8161004e0d040748d4d0a4602460ad809081d305841268953122a261c0b684ac817b01e41248079010a0dbc0e980bd02ba0bec32a84e0817b01e4042836f03a6384c2de85c70b1209dc0e4838d00f2021431e81610b1216f413b81c9093e009c16f80990b8e00ec3208601191e082c05e822300fa0a8c4b38303131d02660428079004e03a4141833106ca0bbc04c86588363167417c40e985060dbc0fd8079004e02140ea8ded0b46074c2c485e7039203a42f3863d0b1206c473b8a83037e29d2074c0791bda168c1088a290076021431e864102c216bc2e382190a7e03a425184d110ea323c47e898512c61a744c04283810a009c1a68eb083670a3431341b18b12199c22c8e7681d318f432085890e1e033476d80e90b4902f67e283d908fd00ee04280790c7a058401380bd03623fe401d812f1c3d06c603c802702c2021405e819b033f0b7c097c64107be3cdc2e3832109a60f7431e83e509c102f604280790c7a0584013812f036602f42c48e771cda11640cf87f8817b06c41b78e1b017a19cc53541b3818a04be0138161010a01e42c483cb0c820f7c2aa863d0b8e16f419083dd036604bc203870f062a0f74051834106de37dc0e981d51d1e005c0cf849f094612fa0d9c3df007606cc028864f08f904be18a812e84ef1814042412f804e01e40b080850c7a0c847fb83dd0b7a171c32083df0aaa028c2c4834106de37dc0e881d507960dec21c873b093e088c151807d086619dc43c82a116c626344c78f1b122d0216042812f0b6902de16d8e2506de0d3405b801303aa37a4755412f84ee04bc03c802705b60dbc05b81d51bd237b213bc131025e021403c802705b61634712834d002609dc2398c2915e509de1b781d50611083621f849a836307542e085bb0c3e3a3c6f681bf03620044535412f810a03160b0819a810b03147d080c5063a021205ec42f033e0a5a042c079018a17140428027049204bc7098f3103aa0a6c36a86d30402083405e81c505aa197205ec079018a058404282491e62075414a8edf017a10c46818079018a02141248edf02c202f421885c51e62075414d82010da61b5414a85b9004e0cbc1a8865d04ee11b41f542778c360faa106c16100f202f4097802705be3fdc1068576838b11bc7a6412f810a009c03c824902c204ba062c027010a01e412481310536031414b80bd069a10f4137412f86ae1532042cd0900f23fdc09780bd02c202147d080bf064616e401382df041a04e624e80de825f) (ReplayFast.packedGroup 6 0xc646388365069a01ec0f1829f069e017219fc30707a60b7407f83a5081a070410883170632009c19f867d17ed0e961d2805981fe0f9418a83bd08620c1c02c43e5862a03fc71a830706b20d34506822d045200647e4865e81ff117422d80fd05ba0f3c2c8863f062e0c6426984d107a601ec1f2848303ae123407f445d874a116e18a904308623b7c39b40fd862e03f219ac485066a120207ec2db01f90cfe4d38a1d14223e6c51040fd867e0b742068315060e0c6463880270cfa05345f78bf9184e064c4d38a1d142203f4510433f874a156c18a8319004e19f419f814d18810e9631f8a60861f0e9457c830e874b32f463f81951add0b1e00f82c71f910c0618083a488a32bd42828afe8897176c15c444589c60e921f4c02715a10bee17d83e8827f04fc73184888887066c24d42ad88f636242c18d8a820f041c1568a4b068a2902083c10715b910fe1198d00863b286c18e41e983ce07a2127c24f1f6d10d650e8aff068e2b1a219cc93199e064c6b4442d80622f82215c027141e0a944fd4421984a064c5f5441b955a283c5508177154d105e5298aea80bb01742ae44139876034464a40d983da036214fc2290b4e38f414f4387987e034464c429185220e1a079c5c101e50cd62f1833484e317c4138435186a23c42126c5eb0499072e00881ca814b168405241a5834a174a19ec51d06790ffe0168508873f0b24161431d95fe2bd42828a1c824b101c3da876f128e104c5704119804e2ab44a682a916050096092811900490a560138a0f0552287a00ec01d06390a4606b80d517e1093e0f783fe849b0a4460f41f78b3a093a0f2c57503c901666eb889700b100761ce801c810707dc14a81db0105087e00a8d56818f0094063821e83c7134421f824c819b39e40f140c98b4a0324066839e859707dc165819c83c7078c030856b13f1102e344840a817b144c05e84f28817094c2e8439d832e066462a419d833a0a521c8c44d00f90e1e64880d11869017602e822c835318ec4c1400980120a32002c1a90009089e2358de683c739e403081f714260a520d7c1db03aa06ea065c19d053101664e682270b4e016420540c7818e032a0d4c1af0352078a19ac6bb0cae289a17cc1931939093654684f08043008412642f793be01a44b1402180420be46c2424d9b82361c22d8db8821f093419b8201021d0016008800483371b4436a819a84e3027c19a827085df0bdc2fd42ad86860d245ad41a7834e398a12fc6291915083628b83e88133373404c41c38a06035406b8be6833f005468841658a3e133a0aacdfd18e9052e15686c2825f123c25340999c2602640b282bb0bea0964013812f05de08f4119823f180d04be12c8027180a0bba083ca15068e2b0a05fc0111c49026604c85c702ca05b41b48a0b20ce0d3405f80270cfa0e741198c0a817f02642e3816d004e19f46114099833e026412c825e813305540e18641033e05940b68099004e24f44e08adb191e0c0c268814b156102661b781d50b120da416f8df70b7a18f4320816d007a0f2c1ef809913e604bc27a90670e76041c1d080be82ab070c31e864102aa39dc52684d106d20dbc833834d0b3e116471e81d304190976647826483870e1c1c8840d004e070c12e83688723067c26e802713822b6c181890d15610e1e0cf825f804e0e420cfc38704be19040cf8217081305b4132c0271279067e12f8165004e18f40b6893d04ca1fe455182a50f1a29640cf836884cb162477a86af1dbe099426681c31c3d0e1e12c8c0506f902f60ec81db017909f647a894b128e218449c425f857605941d9825f09a2052c2698457081a0e1c01381c306de07546f6836902da19f460c8c2117ca00c413e807918190e1e0b283b3081a0dbc0fa8369068205b405189f307aa0efc0138e1f1ff616f401e84f520d2111c56b8a15020e152c561425f86de07546f68369183a009c69e802d1aa605b4316838718ea034412f893706161e321c3c2df1a7a0d0431683d5077e351430a8fa484fb05b4316827d0bba19f41c38c1885ef38141c2426584ca19bc2ce833505ed07a60f4890487ff07c40f588f0818b13e406243f38b0e17e47174165893a071c12c85c702c909d62148fd68237046c0e4804304e90ed62c58e6c8247048c1da43f18c3e0b4a1dac58b1e89016e02d8372808301044e1405d803601720e3ce13038d0e461c88a58876703ec3234079869a01e21bec02714b1071e1be81c702e10e3620484590c550df61c6837d0d210e360138a59071a05541be802707220cfc6a8439d94ba27ec5318a571d720a821c8c9c1060a2b6a1c6c37d004e1a440a642ef9bee0da4833834d05dd0df6713815506fa17420aac155004e05b433e8c4486fb1cdc05b836882ab009c0aa814d0cda1a3a10bce45042d063e2d185d480bb00640c7805c853b16341f041298b160f82087c1db0539002e087877100163da2057c129015d057e0af873a867714144cb433993ce01a44c042c386720cec13182c286f3147c1f5437781ee13ca17fca5505fe2afa1b3c0331d090d3e71e8408867f296456d85b115b10cae1958d88866317a42b8426d8bd217b4136432f81f61292195ccdf08d6371a18ecd651922064c6664313955e3bda187cc990326335a186ce791906225a039c6b3033201ca184c5730ada173202bc05707fd)))) (q (q (ReplayFast.packedGroup 6 0x34e4049c23f0d9101b62208d05007a024c05a819f0016010469d80590206305c04b854f1a520cdc13d8a1501f63fe403680d71c6a419c698843502320f542858d36812f016408082e1008234ec0058441033e040c60b803d016a025c6978d0500b2009c07d8a151ff20d341ac8e130232042c31a86391a7234c412483d519ce34dc1448505040d042e013894915922bec06b8eba8207341401e8ff7048e067469c8ce7004e18d41448aa88017010402c80a919660b84071800b02063fdc15d41039a76305c015803507a20eca01acc171a56043c0d88d38801700f405a809713e6067c0d580591a4a387471f8e250ad616042b78d2b1a7200d460b81c701320544121822d001626f46ff8d371a6606e47b540e3815201641ab82e081530b7c02c8368808301641b4804118de3a340548c17048e339c01f8ef51a0a0a240138aa28153010463780a907ba34aa054c54f00b234940a8804118de0f7c69b8e8d0462002e235802b00160af2020c02700b201041b4406d864a419c6fb813a808302a407d80e3008201b468280591a4a0b7c2a78103182e034404d8121053224dc1ac81fb0512283409f8ce6820717d402c8ff7048e34e4673800505122aa449b834d06b20d5c709863b052a2a8408c8167154d038e020806d1a0a16441668e9701c60b7c2a78103048e3dec673410381460a4c07083d31a6e1d5c0ca8a1481c701641c540418152016402082e106b205a2054c0a902da01646928dcd06d205742a78e5f0136305a054c16d00da34142c885f500b234946fb8a1520ce37341b48e1301f6153c04d8c171fb63fdc1238ce70206111c1b286490ff20a242068aad02ce2a8204dc0d11e9101b602c802700da082c0718087003e026c05490351d6102a63168231050e0fc41238c170052034405482a28137009c2c88fc10136153c1ae86c1142a065469b409b81c6026c2c88fc113623ac4013809f024a3cb4085412580b234a42c88fc1004e34dc0cc835b1429042e1e98525024a34c2071c027014616447798fc902163f040c189b106aa28540e881db1a52066469b83d3078e149469880e30249042e7e48ef300b201b410585e70b2205b4002821d04360724321834d073d01b64e1804100261964170405980da0b6c69480591a72094c7468c6f021609e44e18d0500260432085c2db1a520b74659806d00b234e41298e8d18de064c085816d051603fc50a410b80da016469c82531d1a31bc49e8187182e033c069805d1a61016616d8d2900da061c60b85af062a3a34637810b1a5616144e18013021a341413c808903960ea406780591a61072e6958c6f030e0a3460b410d83c63bca085c06d062a3a346378187182e0904068850f125501b60d28c171a760b7416d8cb31a52072c637810b1a5604340368d34821b32cc6948c6f032634ec7a684751a6e07043658f6c80db064c142802b02a604342338d37079a34c40698f8f0e0e1c0c38b86f900da0422086c15303260a1408687150e0a0344055410b85ba32cc16d8d29039631bc0c98d3b050a069460b858719663f0c3e1800d01161dc40858d2f0e1634dc7c783bb1a6108060a98469075507662c682530b423e620e5c1cb1a72094c70f41cb834a305c16e8cb3005634ec2d782410b0618d40e58d2b07a234c432580d701d2339c12286c8839734ec0d28c1705ba32cc01581b18c6a160c01383ff0ac60bba0d7c793196506961288317051d061e12889d0813b009c04e40db9a5e0c2c682405382da2b6201ac035035609dc06d805282e72a8c152893c82d303ec79687370a5e0a6432f81d51e3d059e34b8347146505161c287c30859045e0d8822d013104560a28390821f094c1a7410781163f0a065c1c1061e285204acf2d006e095450340838c660bba03bcedf0e1d006e1b48005007e164416e82d100ba09140f189d1041e0044178801b022e0a640ed81af066e041c01381c3127900761228168803739e44e8803f01f60a6425281af004e28545fb801d0cfa059c2664005800a03ec2ae40058b22001401b804500360b6c16a8355013214bc041401b86d2164416881e3021d00162c889c30596098c00d86d50da6080408b824d05920d54363865d13620c54161818d0a560764170844f000a01dc0e5817280370b4c2c882cb058e270c1a685910596179c1698187136214bc14d81df03aa006c18a82c3067a10dc36882590b5a032408a821e807f1644746803d071a032c35785e7012a1a841aa83a51e0200fc1ef81a506a50e9610d821d073e07221c6ce8d0b22045c7fc83a502da0e321a9c55d05a60a6c1a98518874b164408b8ff91d1a18343e8838d95ce00fa08bc61f15a9032e78083df01f600f47fc8299019600fc0ea835d022d04e61918138854f283c4fd842b054e287c0b6890e86c31b8c36f8b0486630cc41c642618bba0982145c28b06c10e0e07d852c86cb409c4e540b986be02e41c1407f9e5a01fa0f9c58903e629420fec5c7132621ec24e81fc869f092412a809883c7179c18a89c300263f240f1859102da0174745861f01e6297c3cb433f804e13320f1c3151386004c16885911f922b8c7e040ff8a62070207ecad9127a105456b405d80ba190403dc3150632174202ec0591fda0c6c4e8405987ae0c541d280590c7e03fc07e82dd07a60ef41e7860b0846018419f8307062e) (q (ReplayFast.packedGroup 6 0x16847a6809b09ba01b466e83c108e20fd4664877d07da05241b9406d813633440038005180200f462c805919c213e41f3806d0f6e32c471f830b049201da036c005180201646708007007a3164068862d004e01cc0368cbf013613e41f38cd11e9a115c3808799016a02e42a38cdb038a33547c2854e8173026c668803d000a300462c80d10c5a1c0c3c7841e816b0164670862d004e1c2c3ec85fd0e061e3c0028c01007a316406884d509fa10741f680611f5e32a4057c2231961026e0028c01007a31640688029004e0164670862d079a0ee466e8cc900e63e3403687030e8a0ada003c0051802331c025803d18b20344014802700b23384316800719a20f3466e8073077201b47b18cc880df3e9c7c64007800a3004663804b007a31640688029004e0164670862d000e33241e08cdd00e601b403786fb0f221c143ea841f1f1e142c2fe406d847a379a01ec005180201b41e88cd101ae05b47a683db19ba00f40e28cdb04ea0ec201ec05900da0f444fe8cdd000a300466880d7007a3324013816d19aa13bc26b894480db0164670803d1992176c0138005180218b40368cc480c7008c662403d80b200f41df864a807b00f42c683c5021e083a02cc027000a30040b680591c16334202cc05907ae316202cc005180203442044043835a10bc0e34005800a40ac147400581f6009c1238ca9000a32c414b8f7a800b010c12380fb004e3fdc0028ad90c8a091c12880fb206a1d92002c027127a3fdc66f8635055233840028aa2808709440138ff719be05b456c836b0c6a14bc670402599a201941248ca9004e03ec06b88f501c2030477a89bb051232c200bc09b002d007e0b284d0802f00842e385890c7a19040b680b9004a004c00c801f0c1613840638e55021e11e41ee8fc5078607940218027099a285402c8016808706040de811f09461342012c0250172171c2de85890c7a1904010816d0c0a182c270806309a613240a08043015e00444f981b51bbe0f8c47c84b501c5018e08783c302da00841c484790c0a02e42e3864100c6134405a81cf015e06d419f4063804211e42de863d0c8212ec09e8ff70636016c05781210492018a012c0db024e043c1ee81c1004a047c7fb831b034d00962de80db0172049c08783c3004a05b419f80b58c82009c05a40258c7a1904010861d0e76016c246839b03b607540128f4f090502be01080bf015e11bc08740af8172171c01080af06421342057c5bd0b1218f43208443074202bc24183150786057a071c44903ba13ca06dcf4d021d02fe05c85c700420c8426940b98c823cda05ac5bd0c7a044c2c4802102da0f641ee8253002e02d405c8e1304fa134c2378ff7042e070c1b2836f1bee0d640e88377143502e601083d90b7a18f40898589017213442ac81d30c0a07da05ac341073a3f2a00bc16d0042005c344858914be33dc05a802714b2094c00bc0bf002e352c188828f186a08f41be40bf802e16f431e81130b1200841888e1309a202e626382f31bfd005e6388027004212742c4863d0bea05b405c81130b7a036c1b48e1306de0d6413e84d103a6075481a80171d6202fc497841a802f157476d801700c2128a06dc321017102fe08e822f13e60a4205ccdcd004e05b4147867d186902d611982351a9629b461a40978ee61ba402583ef075a0e5a03cc50b0675016650d8450809b051c17a40419b8e311c011c02d03610086011801d0b7a190431e802107ba13841ef83cb093e155423e805b0c3a0162010c023003a025c12b85c70c8205b412e802104ea0c6c43a402380460074320863d0b12138430283c7093e19c403c4023803a190431e858909c2181424f8671009a008c1e1804081370f640874097803a18f40878f4d07b2138424f847f00fb0b7c1b440798046124a02cc16d03fa009c2668dae809b066c249402193261e5443d401d9c7e190431e858902da3fdc0e3801d000a01642d08a4d009a00841bd40599fee071c02c83190abd016671f86411fee071c712801305b6043416884271d1a181402c8079026a0cd203cc6d107d2045416c807c80b316242128459059e173a026c0bf0745008e2d0805b009a046a010c5790c7a05b434280230c821624217818b093e046c34980f70292068409681df0e760f1c010847d16de2dcc5ab8b1d12fa2b445b6853503e20d140be80b88083008423e83e8806b09241f0400b806a002c71f8d2a8017026c0058c6f00f2305c0208d3b00b2349406880968153034c3db8fa71539026e03c8c17006a0164023804b009234b46738dd7139a16ac6ff8300812f08f43f8407980f23fdc69c4079808234ec03c803500b2024c69240799fee02a40208d3b1a72160c02c82e10c5a00d40058c6f1d0638fc03c8d2b1a0a0a040d7403580b20da404b80410766002c637854f005e025c3168231008234ec04d8d2b021e00d469c82470eda339a04dc3cd0a9e002c63780591a6e06540138df71429025e796800b18de025c7fb8c1701a200a41248ce701f6009c0208d3b00b234941b482df0a9e277404d86f70df6048439e87050536163c7c680da812f01641b4800b18de01640208d3b1a7218d40138f2d1292034460b824719ce0ad406a802706ae0d341ac8e13142a2b2458187ef15f5002e796800a80db161c580400b81c601b400580591a4a010469d803d1c4a) (ReplayFast.packedGroup 6 0x164402e822b05b6006c746805905ba01ac5fb859100ba08ac16d8009063240ac00e8e771c6a0db40ec859f03a602c2035c59100ba08ac16d801b004e31c4153406383262fd202ec05d05b638c202dc6490d12008202cc05b062a016200fc319062e007a02cc16d00b1016e16d8e3100b5017e53e891480b70b6c18a801b0e6d0166013902b0cf9015616e800480a73cb402a40518b0e3822027c1eb03d101160978220807f08c417f403d8c92005c32340398c920174322403582c60832016c48d0889009623b80508027009c50a400d862a0962004c1610e6d001e76f85ab1ded0016039801319c2001466f800d00c500160038ff7180200141188235053a32a2002cff71802009c0068cc5002633842c3800518b2034400440058b1a00940068cc5002633842c383850ee21bfc70e8ff71802001466d80250492094c654867b197100960068cc5005a01ca002c00519a2004c6708639004e001c56c4005802633840068cc5000e00146008025006a32a2012c005180208d40068cc50026338424e8005180200e466f858d009200942c38c11019e034462c84411c3a094c6fb4039809200b42c39001047616643b3876d182201d42db8de10c6207b41c98eee804b32c401c8ca9001a33140028c01005a004c6708587004e008c11a828919be00f428d8cc7019a009462c80891e7203443844025802633840028c01001a33140118cdf000e16342c38ca9046a146c66385a104a6017c0468cb9004e03ec54f802505ca0f542a78aad19ba1acc65f403d995232c41448235000e26fc14b8a6880730014600801319c200346628007006b008c66f858d006900960f0840e8027009400983151d19004e0128005180231640688315000e009417e8591004e083c0b482db00260b446f3810d001639bc65883291c6224ea012c005180232e411e837d01f600e462c8025000a009c0038249007a32c42f3852f03e6167c139832f197e03fc66e8199142900f66548c0118b2034465c823d001a08546624039804a00146008cb9047a00346628e8d049200fc6548ef507ae32c42868cd0804b337c0028c01197208f4013800d198a009462c80d10b0a0022012c00d198a00146008cdf197208f480087710e920f5c668863b01ae0ada006c00d046238fa006c00d079e33841dc8cc90bb60dd401e83d118b2022c7fb8c0100520f3466e8bb317620114663804b004a38fc01c8cb904921584654802701a21df47c683f70e021c0c6f087730dce1be402783af1ef201ac17282e709b6055c2e54045807a3fdc600800d07a2316401483b919920f3c670858b000e16842e685c904a6092465c8ca90092009c068877d1f1a0fb438180a50df2336c0ac806a807300341e78ce1077233242ed8375007a0f4462c808b1fee300401483cd19ba2ecc5d8804b004a32e471f8249195208142cd802701a209a47c686370c5e1c046f087730dce15a402783af1ef204dc33282e509b2136c078402586c600f2006c00d19b60204668803d1fee300471f8253007232e46708159004900e67fb8c0104a618e4029400d99a200f47fb8c010b16001c04b8cb901361a0c03b8059198e168405285cd001a0f1420083c318b206b467080d3049206246548edf0c723d7c057400d801a00f4003858b19a2026c3418059198e168402280df03ae0e0a006ccd10136332404f8ca9007a162c3418059198e029420383ed0b420f741ed803919c2337422b846f0972176c66a805b09ae3ecc12586210f0e1e0c32687430dde10ec0068fd51962009c7c0409f807a162c3418059198e001c2d082490b99016604b8cb900ee00f47fb8c010b16001c025809f199201641f78c5907ba0f6c01c8ce119ba11bc66a8fb30efe1dd47e680aa80ef00f47fb8c010b16001c118823900ed027e01e8ff718020f1462c80d3078633840258007153a02a437b8cb10dd2378404f80ab99520924094409f9f76013c67c83ed05ca0a1c00582710661026e66880971972020401e8ff71802162c00385d10b92200c21e82310b42168c6638ca90096026c67080ab078a31640698a9d01521bdc65886e91bc2027c7dd8e11009e33e41f6848705ca0a1c1db84d1001609c402281c5017902ae6638cd11992100c7e683ef0ef610145b4409b807a3fdc60080070b1617242d08cc70096174411883dd0786316402c8cc8812f00f4003840a8103334401e8ff7000e025c796858b008a3d3426184c512f6174404082530241025e01e8ff7000e0c7c0b8407787c232a201ec03d00e700146004059811600a406980971ffd014e66d8065000e32e40b8816e807b00f462c805301ae0162029ccdf007a31641ee8ce10c6a009c0298007130501661e88cd0807b337c05180d1007a33841e78065000e334407081a8807b18d42c180d10052028c0138065000e09a466483b901c2260a003c62d000a300402c8ce1004e00f462c802901a2001c66f864b0b06008c66283b904d23322003c05919c2009c01e8c59000a30040688007198a161c039800980123042039c007021e00146008cc5046a08f46548cb90b460b6c65f803d18b201646708587000a30040688029004e18b40a282ef051a1d9c3b8876b0ace0034073870b0e921f5405585fd068e0b04157800b050e0bb4114406d8b0e056a003c005180200f462c80d10052009c02c8ce1000e))) (q (ReplayFast.packedGroup 6 0x8e098803c803f009c551893d05522b6200ecfe704cd006e30f8e1b037e2ba2009c009002610fc6ac8013846e08fc0048cee801f012402e400b81ae104a004c01d034a002416d800f0026007c00d8c2f189630ec6168c4d1e9a18cc22b89ff00162fd41ed864b188e009c3598b02801700240d28c4d05b630b402a82d1001603ac14280d5096d006e02a82d1001603ac00f8013001e00740d2800905b600ac00d8db31b0235ac6da8f4d08ae044438a87d5004632541428413096d008e1e2844b1b39006e02a802b05a2002c075801f0026007400482db003636246bb8dcb1e9a115c08887150e0a1f54013892d04fe17f465186b307b6371a00fc01d0012069416d801f00d635da00fc05505a2002c075803300260074004847b0702003c0d287930ee21c6c084814f0e161d9c07386e90e7a0d9c231846908ae1cfc104837105ba00b40118db5189a37243d88dbd003e366c0258f710732165c3738da9090e0fb404384e5099e09b41db401f891a007a011c00f00260074004847b07020154168800b01d60d9c23487930ece1cf437480e70ee21c2c016802700aa0b4400580eb00661e4c3b587d50ed21bac3b380e706ce11a400081a505fa00d40118c3a806b18cc04185fd0ac6159c2eb85d90d6216cc16082bf0cc6196c1af8fbc805b115c009800f003a069400482dd1b96312c6d9832b1b8627140168ca3050a3e3a016c01d0012372c02a82d1001603ac00782db0792369c01a8d21062a00b201ac27b0652023c130402d9b4e36cc00582ab1c3a101c2b5856d0ade3f9c193818d058211340168565090e3f7c6cc4013801e00740d2800900aa0b6c16882dd032200d41568013008201646bb8dcb0f26065c3b3876b1b8e1cf43ea83c91b4e17fc0318d2080b30b4416d80550012069400e800f006a004c1568059187631343c9876b0faa1d9c07380330c66002c61680eb00cd016601a80130012003c02c80231b69016601a801305b601540048059032e017a02cc03500260b6c004805f00aa0b4400580eb006a004c80087670e7a0b7416d8009034a0074007804100660ab40c880591b920f246d4807500ee0d2470b807280ef0024168800b00aa00d4009900105ba0b6c0d2801d001e010403a87710ec2009c1a5407583220ca4039cd2300c73cb42204059a0021dac3ea876701ce01ca020c033055a010402c87930ece1dac07387d500c6017c0c9800b194a03ac039c63300cf019c1f985fd0ace0d0c160406786920d1c3d4808280c7018c61640598842008c219404180e635da01ac00f003a069402a82db05ba3d3422b804100b22fcc01a83f5078201cc0338d6680e7064c651406780aa0b6c1688d27190235846b880eb01a6054c013841880b3007402a82db07b6371c0cb8d768083003c00d805505b601041ed8d6b032e36c2020cd6b0326325200dc009001e0074325809c8027003c00e81a50012015415680130036065c6c38d811b12362c6178c8b079200ac6be804119e6091417482e31af50106319819101d2166411d80cf1eee11043e587cf1a261cf43ea85fe80370b6c6ae401380aa0b6c0c98d5c801f0b6c02a8009034a00740098073001e0ab46ae8d871b12362c61783d5077600ac6458d7d050a0162007c073002600740d2800900aa0b6c168800b041203ac00d806700ea015400481a5003a01cc168800b041203ac16d80130036019c02080550012069400e807305a2002c10480eb05b6004c00d806700660ab41dd800f19462fd480082010ece1dc41b38c9b0dd21c6c22b825f0aa604240a784cb090e12341cc8c8c801f002400e82ad034a0b6c0078c2d18620a14083400f80aa0b4400580eb0412002400e82ad001e008c6d3400f80660dc4045800f0ee21f0a007c71b0e16003a033c03306e2372c6e48c4d20020f541dd8771194a36a438d870b0116003e084800f00ce029a00dc01b1af237240c983d51949006e00580eb041200cc1b882ad00ea006c1dd8077190a30b46b1879301161d9c3b8800f0ee601240258f8919e2357c1f6806080ef064c651802317e9006e00d8d7480eb0f54020407380e60b6c00484f90d96007400982ad00aa0b4403a800b01d61cfc6c586b3004e2b7203ac009003a0ab402a82db05a20b7417e800b1aba03ac113836680e70b6c0048013003a069402a81971aee3574035cc2d00bf008c6bc401380aa0b6c1e883cd0026017c0cb81951909017e02a801b05b635d202cc63501a209a2009cf4d05b60f4449a8012806b00d40cb8195190100d617c8d72803b0074129858d0b420c642e7401d84a6163470e836300b20b7416882db0012094c2c6801d00f60c6402f855f0b9e39b40fc807308460c5c035859f0abe2a044ff845906da1e5c01a86ad03a60cdc05882fa80e7002403d805f00d6094c2c682db0632173c2cf805907d60c5c14180b080d710a41bc405f80b20024129858d00f60c6402f84290979017e18b84d280b30b7416d8055034a094c2c6801d00f60c640b685af05fa173c2cf8307062e016453f806b146e29244d58a4700be12a2035c05902da01cc035828304d501ae187806b09f20bdc7338663049e0ce2039c98b136e29dc5458a87061e198c062406b984e064c5f7405d846a1fc202cc1f5037500760e8848a8037065c0c98c9e8013061c18a805d0b220b6c115801b0e6e) (q (ReplayFast.packedGroup 6 0x37420680211279001e0048df7004e111c50a80030012384c011840d004e41a449e800f15ad000e00180271a122b5a001c003000e15144bd8321004e007c4e08adb001208640d94003800e15144bd80271e6216e40ea80fb003e285414c9069088e096c0014007862a384c8348ae7004e007c07e8ad715ba285473c825b06d21fbc1a68ac280072b743f78ac28003009c52c80011e5a0ac4132400186fa009c0008ad9056640ac01389c1205605b400180fb004e002c4a58afd054a01a4077834d155600fc55f83690f2e001c09980390b46053473b8ead06a20d82005d02b02da009c006894701de002a006c16d01f6009c1528069001a2a9c077834d153e0da425485af00710036001800d000f05b407d840d076619240038e76801b000c07780fb069a1e5c108902b00610006013800118e22852000cf2d001a00440008203085215641ef83b28003004c81580270cfa24f4013902b000605340c880a3054a005c2668ad70006009c00a80d900021c3456587bf1f0d00560e680bb15ca0c14781400183ce000c01380d90e1a1efc2a88f8706c200048334013a056068a006c027205627047968011208a005407d81050026064400682a5002f009c2118df31db617d4305841a801b000c2d78027205619f4027894b128e003418286e312721f944a18029098d00560138f2d00224114009902b051e000c07d8017060a005449d8947001a05e43718939060e006c1b49067068225340b5850b02ee1a5c0db87b9156e17d401787590c8a0cb41da806d0cfa306200ad045002e0c140098019054a03ec01c8307000603ec01384cd150200545388aa702ea2a7a00ac5a3002a063a00cc2a520560a3c0c8800301f6009c722801b06de071c10881d300c213442519067005219142fa837b083608940164017a056013c0098003004e252c5658afd15ca0a9403480bb08222aac000836f03aa3a3c12d87ef20ce2c12000c17906be0bf482a80008027127453f80272056000c0a6400180023f1a008c02715b1001e01380070999000e11880030022004c00b8dd7010a0c6481a830c802f0b5c008c00304623e8414780fb06320dbc0ea8011002e17042dd84231be6182c1fc8dd5014203cc14f801a802f08c400b873700230c6400182310032108c008401986d202cc189401180063b7c2d180fb1cf20c641b48df7002e08c47d0828f004e0c2409489a10cfa071c0218a8306660064186801d1e8e032401289b50972004200bc00304623e8414780c303fe0392008c027082d000e00180110576004400b816d0055006e1188e3f0131005e18c836f03aa0da400885c1000605fc1188fa1051e006c30f8e8f14ea005a015c02702e5004600182311f420a3c01383191c4e384c1b4802b0e6e19f44bd8c391836024c05b8c368007000c004823120ce05a2001c03304623e8414780fb00062a4402d864906de1a0c2dd81d303ae02447128e3f0022045a019c31900561904302860907f500ae7138e13086100a62c68e6c802f2a0c0214015807609ba005c00d12710016002825300f900162e38023021e002400a85c30b7a05b42e38131079a001406d847f093e005c27d83b91fee0e241e8840d0052009c005824901960b54015827d15ba0e1c0aa83651bee21a2015c4c7009a050c27a8454802b171c0148027029a002e7fb810f0246208c002c10f000a108c0194005801609541fa801507a20ee423c82530492311c002802700562b3464f8d5519fe369403789dc802b0fd400585c71b6205b401380290999002e23c800501b600d400a84f904aa170c00b85bd0462115c237814b0016137c01e83d10852094c124802701a2257464b8c6102a200dc0c8831c806f0124076802b00e1002e1e283b9001500d62e38037006900f62e38022806b005412a8bf5006a071461e403588f200140958c3101aa0ee461d4015802a13e42e185c7002e16f4129814b005213e40b68df7058a0b5410986470772137c01a838e802b13e42e185c70b7a11bc6ef80150262011411084530872123c259403787a2008a01ac079133213fc4cf4033802e37c2018c027005b270456d8ab11f362b5a014c4290045008656b8a15001f2b0c75d8adc80030004379400d91ea12c40f78303001a1ef44eb84f9001e25347198a1509fe251434f84ae801f275c27c86631f3e0a8427e8941142a25140c2837e801b198c18181330dc612c438f87530fc63c341758f270a22019410885af001a248a001c0fb0c9200841d94001801e2f7c00083cf177e009c0078bdf00020f4c1eb83bd17b62ebc5e4808b0062000c3c3870b015a164c0ca8bbd05be0012007c029000200cc5e483fd0bea14ec0078bad00ae02545ee86350c8a2d9a007c001005200cc5e483b9177e00b45d780d1001e19445db402d806600b45e440338002176c0138033177e0f445d780f501161e1c3b9870b0fa605ec15c8bad1fee2f72019c027005203d401987730c6a1d9c5ee8b0b012a2eb2019c0f50f0a0142014cbc500522eb47fb8029175a00cc37487cb006a2edc2cd8bdd0b06004c70040358052014c5d64033806e14ec29c83951c2203e40238bb717ba092403f40298a7614e402583950dd21d9c5858029175e00cc00040298a7614e402583950dd21d9c3bb8781000200a47c48bc91c5e0ee45df403387a22efa016c3bf0001) (ReplayFast.packedGroup 0 0x7968001004e000c002800702720e9c2dc8323088e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22943 : (runProg 6 (evenMask 217) (s22943,get4 s22943 0) p22943).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.H2 := by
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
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
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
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
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z746 := (m.upC 14 1 [15, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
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
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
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
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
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
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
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
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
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
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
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
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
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
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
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
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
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
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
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
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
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
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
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
  have Z3192 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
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
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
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
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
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
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 26, 44] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6165 := (m.poolC false [9, 57] [30] 0 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6597 := (m.poolC false [34, 57] [30] 0 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6625 := (m.poolC false [36, 57] [30] 0 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6649 := (m.poolC false [39, 57] [30] 0 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6669 := (m.poolC false [40, 57] [30] 0 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6685 := (m.poolC false [43, 57] [30] 0 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6697 := (m.poolC false [45, 57] [30] 0 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h24 h36 h58 h82 h86 h88 h90 h96 h100 h102 h122 h128
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u26 := (R u90 Z1288 90)
  have u32 := (R u96 Z1606 96)
  have u38 := (R u102 Z1924 102)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have u95 := (R u127 (R u96 (R u79 Z1589 79) 96) 127)
  have good : Claims4 f s22943 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3885,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u79 Z793 79),Z5061,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z2015,(R (R Z6747 u58 58) u122 122),Z2015,Z2015⟩,(R Z2779 u38 38)⟩,⟨⟨(R Z191 u100 100),(R (R Z4332 u36 36) u100 100),(R Z191 u100 100),(R Z191 u100 100)⟩,⟨(R u24 Z1091 24),Z5253,(R u24 Z1091 24),(R u24 Z1091 24)⟩,⟨(R Z2186 u122 122),Z6989,(R Z2186 u122 122),(R Z2186 u122 122)⟩,Z3096⟩,⟨⟨Z459,Z4745,Z459,Z459⟩,⟨Z1403,(R Z5415 u86 86),Z1403,Z1403⟩,⟨Z2354,(R (R Z7396 u58 58) u122 122),Z2354,Z2354⟩,Z3372⟩,⟨⟨(R u79 Z646 79),(R (R Z4864 u36 36) u100 100),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1712,(R (R Z5783 u36 36) u100 100),Z1712,Z1712⟩,⟨Z2541,(R (R Z7753 u58 58) u122 122),Z2541,Z2541⟩,Z3665⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4052,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z952,(R Z5086 u86 86),Z952,Z952⟩,⟨(R u102 Z2058 102),Z6827,(R u102 Z2058 102),(R u102 Z2058 102)⟩,(R u127 Z2846 127)⟩,⟨⟨Z244,Z4468,Z244,Z244⟩,⟨(R u24 Z1185 24),(R Z5315 u86 86),(R u24 Z1185 24),(R u24 Z1185 24)⟩,⟨Z2245,Z7034,Z2245,Z2245⟩,(R u127 Z3154 127)⟩,⟨⟨(R u90 Z499 90),Z4767,(R u90 Z499 90),(R u90 Z499 90)⟩,⟨(R u96 Z1437 96),(R (R Z5470 u36 36) u100 100),(R u96 Z1437 96),(R u96 Z1437 96)⟩,⟨Z2386,(R (R Z7487 u58 58) u122 122),Z2386,Z2386⟩,Z3437⟩,⟨⟨Z696,Z4901,Z696,Z696⟩,⟨(R Z1814 u100 100),Z5854,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u113 Z2623 113),Z7808,(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3716⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z4132,(R u82 (R u65 Z69 65) 82),(R u82 (R u65 Z69 65) 82)⟩,⟨(R u24 Z989 24),(R (R Z5128 u36 36) u100 100),(R u24 Z989 24),(R u24 Z989 24)⟩,⟨Z2112,Z6875,Z2112,Z2112⟩,Z2897⟩,⟨⟨(R u79 Z334 79),Z4624,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R Z1260 u26 26),(R Z5351 u86 86),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2280,Z7131,Z2280,Z2280⟩,Z3223⟩,⟨⟨(R u79 Z545 79),(R Z4792 u86 86),(R u79 Z545 79),(R u79 Z545 79)⟩,⟨Z1500,Z5505,Z1500,Z1500⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R Z7651 u58 58) u122 122),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,Z3524⟩,⟨⟨Z722,(R (R (R Z4942 u36 36) u86 86) u100 100),Z722,Z722⟩,⟨(R u102 Z1955 102),(R (R Z6568 u58 58) u122 122),(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨Z2684,(R (R Z7845 u58 58) u122 122),Z2684,Z2684⟩,Z3762⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4244,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1048,(R Z5206 u86 86),Z1048,Z1048⟩,⟨Z2143,(R (R Z6931 u58 58) u122 122),Z2143,Z2143⟩,(R u63 Z3024 63)⟩,⟨⟨(R Z402 u88 88),Z4700,(R Z402 u88 88),(R Z402 u88 88)⟩,⟨(R (R u90 Z1337 90) u122 122),(R Z5393 u86 86),(R (R u90 Z1337 90) u122 122),(R (R u90 Z1337 90) u122 122)⟩,⟨Z2318,(R (R Z7172 u58 58) u122 122),Z2318,Z2318⟩,(R u63 Z3269 63)⟩,⟨⟨Z591,Z4826,Z591,Z591⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5762 u36 36) u100 100),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2513 49),Z7709,(R u49 Z2513 49),(R u49 Z2513 49)⟩,Z3604⟩,⟨⟨(R u79 Z755 79),(R (R Z5013 u36 36) u100 100),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u102 Z1971 102),Z6713,(R u102 Z1971 102),(R u102 Z1971 102)⟩,(R u113 Z2727 113),Z3858⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3984,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u49 (R u1 Z831 1) 49),Z5069,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2028,Z6777,Z2028,Z2028⟩,(R u102 Z2791 102)⟩,⟨⟨(R u1 Z200 1),Z4352,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u24 Z1130 24),(R (R Z5274 u36 36) u100 100),(R u24 Z1130 24),(R u24 Z1130 24)⟩,⟨Z2212,Z6998,Z2212,Z2212⟩,Z3117⟩,⟨⟨(R Z480 u26 26),Z4749,(R Z480 u26 26),(R Z480 u26 26)⟩,⟨(R u90 Z1422 90),(R (R Z5433 u36 36) u100 100),(R u90 Z1422 90),(R u90 Z1422 90)⟩,⟨Z2361,Z7432,Z2361,Z2361⟩,Z3378⟩,⟨⟨(R u79 Z657 79),Z4879,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u102 Z1756 102),Z5820,(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨(R u113 Z2568 113),(R (R Z7767 u58 58) u122 122),(R u113 Z2568 113),(R u113 Z2568 113)⟩,Z3680⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4076,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z965 u81 81),Z5094,(R Z965 u81 81),(R Z965 u81 81)⟩,⟨(R u102 Z2070 102),Z6835,(R u102 Z2070 102),(R u102 Z2070 102)⟩,(R u127 Z2852 127)⟩,⟨⟨(R Z270 u38 38),Z4496,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R u24 Z1192 24),(R Z5324 u86 86),(R u24 Z1192 24),(R u24 Z1192 24)⟩,⟨Z2252,(R (R Z7067 u58 58) u122 122),Z2252,Z2252⟩,(R u127 Z3165 127)⟩,⟨⟨(R u90 Z505 90),Z4772,(R u90 Z505 90),(R u90 Z505 90)⟩,⟨Z1452,Z5487,Z1452,Z1452⟩,⟨Z2390,(R (R Z7587 u58 58) u122 122),Z2390,Z2390⟩,Z3458⟩,⟨⟨Z704,Z4906,Z704,Z704⟩,⟨(R Z1892 u38 38),Z5869,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u113 Z2635 113),(R (R Z7817 u58 58) u122 122),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3729⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4160,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u82 Z1000 82),(R (R Z5155 u36 36) u100 100),(R u82 Z1000 82),(R u82 Z1000 82)⟩,⟨Z2121,Z6881,Z2121,Z2121⟩,(R (R Z2910 u88 88) u128 128)⟩,⟨⟨(R u79 Z343 79),Z4640,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u90 Z1268 90),(R Z5360 u86 86),(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨(R Z2289 u100 100),(R (R Z7151 u58 58) u122 122),(R Z2289 u100 100),(R Z2289 u100 100)⟩,(R Z3227 u128 128)⟩,⟨⟨(R u79 Z556 79),(R Z4796 u86 86),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1520,Z5595,Z1520,Z1520⟩,⟨Z2475,Z7668,Z2475,Z2475⟩,Z3551⟩,⟨⟨(R u15 Z731 15),(R Z4947 u86 86),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u102 Z1959 102),(R (R Z6627 u58 58) u122 122),(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R Z2694 u100 100),(R (R Z7851 u58 58) u122 122),(R Z2694 u100 100),(R Z2694 u100 100)⟩,Z3774⟩⟩,⟨⟨⟨Z158,(R Z4268 u86 86),Z158,Z158⟩,⟨(R (R Z1070 u81 81) u86 86),(R (R Z5212 u36 36) u100 100),(R (R Z1070 u81 81) u86 86),(R (R Z1070 u81 81) u86 86)⟩,⟨Z2151,Z6943,Z2151,Z2151⟩,(R u127 Z3045 127)⟩,⟨⟨(R u1 Z408 1),Z4716,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1364,(R Z5399 u86 86),Z1364,Z1364⟩,⟨Z2329,Z7338,Z2329,Z2329⟩,Z3318⟩,⟨⟨Z608,Z4833,Z608,Z608⟩,⟨(R (R u96 (R (R Z1654 u88 88) u95 95) 96) u128 128),(R (R Z5766 u36 36) u100 100),(R (R u96 (R (R Z1654 u88 88) u95 95) 96) u128 128),(R (R u96 (R (R Z1654 u88 88) u95 95) 96) u128 128)⟩,⟨(R u49 Z2524 49),Z7716,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3633⟩,⟨⟨(R u15 Z760 15),(R (R Z5018 u36 36) u100 100),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u102 Z1975 102),Z6723,(R u102 Z1975 102),(R u102 Z1975 102)⟩,(R u113 Z2738 113),Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4004,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z917,(R Z5075 u86 86),Z917,Z917⟩,⟨Z2039,Z6786,Z2039,Z2039⟩,(R u63 Z2814 63)⟩,⟨⟨(R u65 Z221 65),Z4424,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1171,Z5297,Z1171,Z1171⟩,⟨Z2224,Z7018,Z2224,Z2224⟩,(R (R Z3123 u122 122) u128 128)⟩,⟨⟨(R Z484 u26 26),Z4753,(R Z484 u26 26),(R Z484 u26 26)⟩,⟨(R u96 Z1426 96),Z5440,(R u96 Z1426 96),(R u96 Z1426 96)⟩,⟨(R Z2370 u38 38),(R (R Z7443 u58 58) u122 122),(R Z2370 u38 38),(R Z2370 u38 38)⟩,Z3412⟩,⟨⟨Z671,Z4888,Z671,Z671⟩,⟨Z1783,Z5832,Z1783,Z1783⟩,⟨(R u113 (R u82 Z2574 82) 113),(R (R Z7786 u58 58) u122 122),(R u113 (R u82 Z2574 82) 113),(R u113 (R u82 Z2574 82) 113)⟩,Z3691⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4100,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z970,Z5100,Z970,Z970⟩,⟨(R Z2081 u100 100),(R (R Z6862 u58 58) u122 122),(R Z2081 u100 100),(R Z2081 u100 100)⟩,Z2870⟩,⟨⟨(R u102 Z282 102),(R (R Z4560 u36 36) u100 100),(R u102 Z282 102),(R u102 Z282 102)⟩,⟨(R u24 Z1201 24),(R (R (R Z5342 u36 36) u86 86) u100 100),(R u24 Z1201 24),(R u24 Z1201 24)⟩,⟨Z2261,(R (R Z7081 u58 58) u122 122),Z2261,Z2261⟩,Z3192⟩,⟨⟨(R u15 Z517 15),Z4781,(R u15 Z517 15),(R u15 Z517 15)⟩,⟨Z1481,Z5493,Z1481,Z1481⟩,⟨(R u102 Z2394 102),(R (R Z7617 u58 58) u122 122),(R u102 Z2394 102),(R u102 Z2394 102)⟩,Z3465⟩,⟨⟨Z711,Z4920,Z711,Z711⟩,⟨(R u102 Z1899 102),(R (R Z6165 u58 58) u122 122),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨Z2665,(R (R Z7829 u58 58) u122 122),Z2665,Z2665⟩,Z3742⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4176,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u82 Z1010 82),Z5187,(R u82 Z1010 82),(R u82 Z1010 82)⟩,⟨Z2133,Z6889,Z2133,Z2133⟩,(R u49 Z2932 49)⟩,⟨⟨(R u24 Z365 24),Z4660,(R u24 Z365 24),(R u24 Z365 24)⟩,⟨(R u90 (R u82 Z1316 82) 90),(R (R (R Z5375 u36 36) u86 86) u100 100),(R u90 (R u82 Z1316 82) 90),(R u90 (R u82 Z1316 82) 90)⟩,⟨(R Z2293 u100 100),(R (R Z7157 u58 58) u122 122),(R Z2293 u100 100),(R Z2293 u100 100)⟩,(R u127 Z3253 127)⟩,⟨⟨Z579,Z4801,Z579,Z579⟩,⟨(R u96 Z1530 96),Z5647,(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨Z2479,Z7679,Z2479,Z2479⟩,Z3572⟩,⟨⟨(R u79 Z742 79),(R Z4951 u86 86),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u102 Z1963 102),(R (R Z6671 u58 58) u122 122),(R u102 Z1963 102),(R u102 Z1963 102)⟩,(R Z2698 u100 100),Z3799⟩⟩,⟨⟨⟨(R Z165 u36 36),(R Z4292 u86 86),(R Z165 u36 36),(R Z165 u36 36)⟩,⟨(R Z1075 u81 81),Z5219,(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨Z2167,Z6972,Z2167,Z2167⟩,(R u127 Z3056 127)⟩,⟨⟨Z429,Z4733,Z429,Z429⟩,⟨Z1376,(R Z5404 u86 86),Z1376,Z1376⟩,⟨Z2343,(R (R Z7352 u58 58) u122 122),Z2343,Z2343⟩,Z3326⟩,⟨⟨Z615,(R (R Z4839 u36 36) u100 100),Z615,Z615⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5772 u36 36) u100 100),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2528 113),Z7724,(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3641⟩,⟨⟨(R u15 Z767 15),Z5047,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1980,Z6727,Z1980,Z1980⟩,(R u113 Z2745 113),Z3875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4028,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z948,(R Z5081 u86 86),Z948,Z948⟩,⟨(R (R Z2052 u36 36) u38 38),Z6819,(R (R Z2052 u36 36) u38 38),(R (R Z2052 u36 36) u38 38)⟩,(R u127 Z2834 127)⟩,⟨⟨(R u65 Z232 65),Z4448,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R (R Z1179 u88 88) u95 95),Z5309,(R (R Z1179 u88 88) u95 95),(R (R Z1179 u88 88) u95 95)⟩,⟨Z2240,Z7027,Z2240,Z2240⟩,(R u63 Z3140 63)⟩,⟨⟨Z492,Z4763,Z492,Z492⟩,⟨(R u96 (R u90 Z1433 90) 96),Z5451,(R u96 (R u90 Z1433 90) 96),(R u96 (R u90 Z1433 90) 96)⟩,⟨Z2380,Z7479,Z2380,Z2380⟩,Z3418⟩,⟨⟨Z691,Z4897,Z691,Z691⟩,⟨(R Z1789 u36 36),Z5847,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u49 Z2598 49),(R (R Z7795 u58 58) u122 122),(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3697⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4116,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z978,Z5120,Z978,Z978⟩,⟨Z2107,Z6867,Z2107,Z2107⟩,(R u24 Z2875 24)⟩,⟨⟨(R u15 Z308 15),(R (R Z4576 u36 36) u100 100),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R (R u24 Z1206 24) u32 32),(R Z5347 u86 86),(R (R u24 Z1206 24) u32 32),(R (R u24 Z1206 24) u32 32)⟩,⟨Z2271,(R (R Z7117 u58 58) u122 122),Z2271,Z2271⟩,Z3201⟩,⟨⟨(R u15 Z531 15),(R Z4786 u86 86),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R Z1495 u95 95),Z5501,(R Z1495 u95 95),(R Z1495 u95 95)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R Z7631 u58 58) u122 122),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,Z3505⟩,⟨⟨Z717,Z4934,Z717,Z717⟩,⟨(R u102 Z1951 102),(R (R Z6447 u58 58) u122 122),(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨(R Z2673 u36 36),(R (R Z7839 u58 58) u122 122),(R Z2673 u36 36),(R Z2673 u36 36)⟩,Z3758⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4196,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1021 u88 88),(R (R (R Z5198 u36 36) u86 86) u100 100),(R Z1021 u88 88),(R Z1021 u88 88)⟩,⟨Z2137,(R (R Z6900 u58 58) u122 122),Z2137,Z2137⟩,(R u113 Z2956 113)⟩,⟨⟨Z375,Z4680,Z375,Z375⟩,⟨(R u90 (R u82 Z1322 82) 90),(R (R (R Z5379 u36 36) u86 86) u100 100),(R u90 (R u82 Z1322 82) 90),(R u90 (R u82 Z1322 82) 90)⟩,⟨Z2303,Z7165,Z2303,Z2303⟩,(R (R u127 (R Z3263 u95 95) 127) u128 128)⟩,⟨⟨Z585,Z4809,Z585,Z585⟩,⟨(R u96 (R u90 Z1539 90) 96),(R (R Z5668 u36 36) u100 100),(R u96 (R u90 Z1539 90) 96),(R u96 (R u90 Z1539 90) 96)⟩,⟨(R Z2504 u128 128),(R (R Z7686 u58 58) u122 122),(R Z2504 u128 128),(R Z2504 u128 128)⟩,Z3589⟩,⟨⟨(R u79 Z747 79),Z4962,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u102 Z1967 102),(R (R Z6697 u58 58) u122 122),(R u102 Z1967 102),(R u102 Z1967 102)⟩,(R u49 Z2705 49),Z3817⟩⟩,⟨⟨⟨Z184,(R Z4308 u86 86),Z184,Z184⟩,⟨Z1084,Z5243,Z1084,Z1084⟩,⟨Z2177,Z6980,Z2177,Z2177⟩,(R u127 Z3063 127)⟩,⟨⟨(R u65 Z441 65),Z4738,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R Z1390 u95 95),(R Z5411 u86 86),(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨Z2348,Z7381,Z2348,Z2348⟩,Z3352⟩,⟨⟨(R u15 Z621 15),Z4848,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5777 u36 36) u100 100),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2534 113),(R (R Z7732 u58 58) u122 122),(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3649⟩,⟨⟨(R u79 Z789 79),Z5054,(R u79 Z789 79),(R u79 Z789 79)⟩,⟨Z2001,Z6743,Z2001,Z2001⟩,(R Z2774 u38 38),Z3880⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3886,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u96 (R u79 Z794 79) 96),(R (R Z5063 u36 36) u100 100),(R u96 (R u79 Z794 79) 96),(R u96 (R u79 Z794 79) 96)⟩,⟨Z2024,Z6764,Z2024,Z2024⟩,Z2781⟩,⟨⟨(R Z192 u100 100),Z4340,(R Z192 u100 100),(R Z192 u100 100)⟩,⟨(R u24 Z1092 24),Z5254,(R u24 Z1092 24),(R u24 Z1092 24)⟩,⟨(R Z2187 u122 122),Z6990,(R Z2187 u122 122),(R Z2187 u122 122)⟩,Z3105⟩,⟨⟨Z460,Z4746,Z460,Z460⟩,⟨Z1404,(R Z5416 u86 86),Z1404,Z1404⟩,⟨Z2355,(R (R Z7397 u58 58) u122 122),Z2355,Z2355⟩,Z3373⟩,⟨⟨(R u79 Z647 79),(R (R Z4865 u36 36) u100 100),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R (R Z1734 u36 36) u38 38),(R (R Z5784 u36 36) u100 100),(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨(R u49 Z2542 49),(R (R Z7758 u58 58) u122 122),(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3666⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4060 u86 86),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z953,(R Z5087 u86 86),Z953,Z953⟩,⟨(R u102 Z2059 102),(R (R Z6828 u58 58) u122 122),(R u102 Z2059 102),(R u102 Z2059 102)⟩,(R u127 Z2847 127)⟩,⟨⟨Z247,(R (R Z4476 u36 36) u100 100),Z247,Z247⟩,⟨(R u24 Z1186 24),(R (R (R Z5317 u36 36) u86 86) u100 100),(R u24 Z1186 24),(R u24 Z1186 24)⟩,⟨Z2246,(R (R Z7035 u58 58) u122 122),Z2246,Z2246⟩,(R u127 Z3162 127)⟩,⟨⟨(R u90 Z501 90),(R Z4768 u86 86),(R u90 Z501 90),(R u90 Z501 90)⟩,⟨(R u96 Z1438 96),(R (R Z5471 u36 36) u100 100),(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨Z2387,(R (R Z7488 u58 58) u122 122),Z2387,Z2387⟩,Z3451⟩,⟨⟨Z697,Z4902,Z697,Z697⟩,⟨(R Z1815 u100 100),Z5857,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u113 Z2624 113),(R (R Z7811 u58 58) u122 122),(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3718⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4140,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z990,(R (R Z5150 u36 36) u100 100),Z990,Z990⟩,⟨Z2113,Z6876,Z2113,Z2113⟩,(R Z2906 u128 128)⟩,⟨⟨(R u79 Z335 79),Z4628,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R u90 Z1262 90),(R (R (R Z5353 u36 36) u86 86) u100 100),(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨Z2281,Z7133,Z2281,Z2281⟩,(R (R Z3224 u122 122) u128 128)⟩,⟨⟨(R u79 Z550 79),(R Z4793 u86 86),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1508,Z5506,Z1508,Z1508⟩,⟨(R u127 (R u79 Z2447 79) 127),Z7660,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,Z3525⟩,⟨⟨Z723,(R Z4944 u86 86),Z723,Z723⟩,⟨(R u102 Z1956 102),(R (R Z6597 u58 58) u122 122),(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨Z2686,(R (R Z7847 u58 58) u122 122),Z2686,Z2686⟩,Z3763⟩⟩,⟨⟨⟨Z139,Z4252,Z139,Z139⟩,⟨Z1063,(R Z5207 u86 86),Z1063,Z1063⟩,⟨Z2145,Z6934,Z2145,Z2145⟩,(R u63 Z3025 63)⟩,⟨⟨(R Z403 u88 88),Z4704,(R Z403 u88 88),(R Z403 u88 88)⟩,⟨Z1341,(R Z5394 u86 86),Z1341,Z1341⟩,⟨Z2319,Z7295,Z2319,Z2319⟩,(R u63 Z3270 63)⟩,⟨⟨Z599,(R (R Z4828 u36 36) u100 100),Z599,Z599⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z5763 u36 36) u100 100),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2514 49),(R (R Z7711 u58 58) u122 122),(R u49 Z2514 49),(R u49 Z2514 49)⟩,Z3613⟩,⟨⟨(R (R u79 Z757 79) u95 95),(R (R Z5014 u36 36) u100 100),(R (R u79 Z757 79) u95 95),(R (R u79 Z757 79) u95 95)⟩,⟨(R u102 Z1972 102),Z6716,(R u102 Z1972 102),(R u102 Z1972 102)⟩,(R u113 Z2731 113),Z3860⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z3988 u86 86),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u90 (R u82 Z904 82) 90),Z5070,(R u90 (R u82 Z904 82) 90),(R u90 (R u82 Z904 82) 90)⟩,⟨Z2029,(R (R Z6778 u58 58) u122 122),Z2029,Z2029⟩,(R u102 Z2793 102)⟩,⟨⟨(R u1 Z201 1),Z4356,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u24 Z1136 24),(R (R Z5275 u36 36) u100 100),(R u24 Z1136 24),(R u24 Z1136 24)⟩,⟨Z2214,(R (R Z7000 u58 58) u122 122),Z2214,Z2214⟩,(R (R Z3118 u122 122) u128 128)⟩,⟨⟨Z481,Z4750,Z481,Z481⟩,⟨(R u90 Z1423 90),Z5436,(R u90 Z1423 90),(R u90 Z1423 90)⟩,⟨Z2364,(R (R Z7433 u58 58) u122 122),Z2364,Z2364⟩,Z3380⟩,⟨⟨(R u79 Z659 79),Z4882,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R Z1762 u100 100),Z5823,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u113 Z2570 113),(R (R Z7768 u58 58) u122 122),(R u113 Z2570 113),(R u113 Z2570 113)⟩,Z3684⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4084 u36 36) u100 100),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z966 u81 81),Z5095,(R Z966 u81 81),(R Z966 u81 81)⟩,⟨(R u102 Z2071 102),Z6836,(R u102 Z2071 102),(R u102 Z2071 102)⟩,Z2855⟩,⟨⟨(R Z271 u38 38),Z4500,(R Z271 u38 38),(R Z271 u38 38)⟩,⟨(R u24 Z1194 24),(R Z5325 u86 86),(R u24 Z1194 24),(R u24 Z1194 24)⟩,⟨Z2254,Z7069,Z2254,Z2254⟩,(R u127 Z3166 127)⟩,⟨⟨Z507,(R (R Z4774 u36 36) u100 100),Z507,Z507⟩,⟨Z1470,Z5489,Z1470,Z1470⟩,⟨(R u102 Z2391 102),(R (R Z7596 u58 58) u122 122),(R u102 Z2391 102),(R u102 Z2391 102)⟩,Z3460⟩,⟨⟨Z705,(R (R Z4911 u36 36) u100 100),Z705,Z705⟩,⟨(R Z1893 u38 38),Z5870,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u113 Z2636 113),(R (R Z7822 u58 58) u122 122),(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3733⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4164,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1004,(R (R Z5156 u36 36) u100 100),Z1004,Z1004⟩,⟨Z2122,(R (R Z6882 u58 58) u122 122),Z2122,Z2122⟩,(R (R Z2911 u88 88) u128 128)⟩,⟨⟨(R u79 Z344 79),Z4648,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1280,(R Z5361 u86 86),Z1280,Z1280⟩,⟨(R Z2290 u100 100),Z7153,(R Z2290 u100 100),(R Z2290 u100 100)⟩,(R (R Z3229 u122 122) u128 128)⟩,⟨⟨(R u79 Z557 79),(R Z4797 u86 86),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R (R Z1522 u26 26) u32 32),(R (R Z5610 u36 36) u100 100),(R (R Z1522 u26 26) u32 32),(R (R Z1522 u26 26) u32 32)⟩,⟨Z2476,Z7669,Z2476,Z2476⟩,Z3553⟩,⟨⟨(R u15 Z732 15),(R Z4948 u86 86),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u102 Z1960 102),(R (R Z6649 u58 58) u122 122),(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨Z2695,(R (R Z7852 u58 58) u122 122),Z2695,Z2695⟩,Z3793⟩⟩,⟨⟨⟨Z162,(R (R (R Z4276 u36 36) u86 86) u100 100),Z162,Z162⟩,⟨(R (R Z1071 u81 81) u86 86),Z5214,(R (R Z1071 u81 81) u86 86),(R (R Z1071 u81 81) u86 86)⟩,⟨Z2154,Z6944,Z2154,Z2154⟩,(R u127 Z3049 127)⟩,⟨⟨(R u1 Z414 1),Z4720,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1366,(R Z5400 u86 86),Z1366,Z1366⟩,⟨Z2338,Z7340,Z2338,Z2338⟩,Z3320⟩,⟨⟨Z611,Z4834,Z611,Z611⟩,⟨(R (R u96 (R Z1655 u95 95) 96) u128 128),(R (R Z5768 u36 36) u100 100),(R (R u96 (R Z1655 u95 95) 96) u128 128),(R (R u96 (R Z1655 u95 95) 96) u128 128)⟩,⟨(R u113 Z2525 113),(R (R Z7717 u58 58) u122 122),(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3635⟩,⟨⟨(R u15 Z762 15),(R (R Z5019 u36 36) u100 100),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u102 Z1976 102),Z6724,(R u102 Z1976 102),(R u102 Z1976 102)⟩,(R u113 Z2739 113),Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4012 u36 36) u100 100),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z922,(R Z5076 u86 86),Z922,Z922⟩,⟨Z2040,Z6789,Z2040,Z2040⟩,(R u63 Z2815 63)⟩,⟨⟨(R u65 Z225 65),(R (R Z4432 u36 36) u100 100),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1174,Z5306,Z1174,Z1174⟩,⟨Z2236,Z7020,Z2236,Z2236⟩,Z3124⟩,⟨⟨(R Z485 u26 26),Z4755,(R Z485 u26 26),(R Z485 u26 26)⟩,⟨(R u96 Z1427 96),Z5442,(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨(R u102 Z2376 102),(R (R Z7452 u58 58) u122 122),(R u102 Z2376 102),(R u102 Z2376 102)⟩,Z3413⟩,⟨⟨Z688,Z4890,Z688,Z688⟩,⟨(R Z1786 u36 36),Z5836,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u113 (R u82 Z2577 82) 113),Z7787,(R u113 (R u82 Z2577 82) 113),(R u113 (R u82 Z2577 82) 113)⟩,Z3692⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4104,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u24 Z975 24),Z5101,(R u24 Z975 24),(R u24 Z975 24)⟩,⟨Z2083,Z6864,Z2083,Z2083⟩,Z2871⟩,⟨⟨(R u102 Z288 102),(R (R Z4564 u36 36) u100 100),(R u102 Z288 102),(R u102 Z288 102)⟩,⟨(R (R u24 Z1203 24) u32 32),(R Z5344 u86 86),(R (R u24 Z1203 24) u32 32),(R (R u24 Z1203 24) u32 32)⟩,⟨(R Z2264 u36 36),(R (R Z7106 u58 58) u122 122),(R Z2264 u36 36),(R Z2264 u36 36)⟩,Z3197⟩,⟨⟨(R u15 Z518 15),Z4782,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1482,Z5494,Z1482,Z1482⟩,⟨Z2397,(R (R Z7622 u58 58) u122 122),Z2397,Z2397⟩,Z3467⟩,⟨⟨Z714,(R Z4921 u86 86),Z714,Z714⟩,⟨(R u102 Z1901 102),(R (R Z6167 u58 58) u122 122),(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R Z2668 u36 36),(R (R Z7831 u58 58) u122 122),(R Z2668 u36 36),(R Z2668 u36 36)⟩,Z3745⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4184,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u82 Z1011 82),(R Z5193 u86 86),(R u82 Z1011 82),(R u82 Z1011 82)⟩,⟨Z2134,Z6891,Z2134,Z2134⟩,(R u113 Z2952 113)⟩,⟨⟨Z366,Z4664,Z366,Z366⟩,⟨(R u90 Z1317 90),(R (R (R Z5376 u36 36) u86 86) u100 100),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨(R Z2294 u100 100),Z7159,(R Z2294 u100 100),(R Z2294 u100 100)⟩,(R u127 Z3254 127)⟩,⟨⟨Z580,(R (R Z4803 u36 36) u100 100),Z580,Z580⟩,⟨(R u90 Z1532 90),Z5651,(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨Z2491,Z7680,Z2491,Z2491⟩,Z3575⟩,⟨⟨(R u79 Z743 79),Z4954,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u102 Z1964 102),(R (R Z6672 u58 58) u122 122),(R u102 Z1964 102),(R u102 Z1964 102)⟩,(R Z2699 u100 100),Z3810⟩⟩,⟨⟨⟨(R Z166 u36 36),(R Z4296 u86 86),(R Z166 u36 36),(R Z166 u36 36)⟩,⟨(R u24 Z1078 24),Z5220,(R u24 Z1078 24),(R u24 Z1078 24)⟩,⟨Z2171,Z6975,Z2171,Z2171⟩,(R u127 Z3057 127)⟩,⟨⟨(R u65 Z434 65),Z4734,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1382,(R Z5406 u86 86),Z1382,Z1382⟩,⟨Z2344,(R (R Z7361 u58 58) u122 122),Z2344,Z2344⟩,Z3327⟩,⟨⟨Z616,Z4845,Z616,Z616⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5773 u36 36) u100 100),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2530 113),Z7727,(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3642⟩,⟨⟨(R u79 Z785 79),Z5050,(R u79 Z785 79),(R u79 Z785 79)⟩,⟨Z1983,Z6728,Z1983,Z1983⟩,Z2750,Z3876⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4032,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z949,(R Z5083 u86 86),Z949,Z949⟩,⟨(R (R Z2053 u36 36) u38 38),Z6822,(R (R Z2053 u36 36) u38 38),(R (R Z2053 u36 36) u38 38)⟩,(R u127 Z2837 127)⟩,⟨⟨(R u65 Z237 65),Z4452,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R (R Z1180 u88 88) u95 95),Z5310,(R (R Z1180 u88 88) u95 95),(R (R Z1180 u88 88) u95 95)⟩,⟨Z2241,(R (R Z7030 u58 58) u122 122),Z2241,Z2241⟩,(R u127 Z3151 127)⟩,⟨⟨(R u90 Z495 90),Z4764,(R u90 Z495 90),(R u90 Z495 90)⟩,⟨(R u90 Z1434 90),Z5452,(R u90 Z1434 90),(R u90 Z1434 90)⟩,⟨(R u102 Z2382 102),(R (R Z7482 u58 58) u122 122),(R u102 Z2382 102),(R u102 Z2382 102)⟩,Z3420⟩,⟨⟨Z693,Z4898,Z693,Z693⟩,⟨Z1809,Z5848,Z1809,Z1809⟩,⟨(R u49 Z2610 49),(R (R Z7796 u58 58) u122 122),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3701⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4120,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z980,Z5123,Z980,Z980⟩,⟨Z2108,(R (R Z6868 u58 58) u122 122),Z2108,Z2108⟩,(R u24 Z2878 24)⟩,⟨⟨(R u15 Z309 15),(R (R Z4580 u36 36) u100 100),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R (R u24 Z1208 24) u32 32),(R Z5348 u86 86),(R (R u24 Z1208 24) u32 32),(R (R u24 Z1208 24) u32 32)⟩,⟨Z2272,Z7121,Z2272,Z2272⟩,Z3211⟩,⟨⟨(R u79 Z539 79),(R Z4787 u86 86),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨(R Z1496 u95 95),Z5502,(R Z1496 u95 95),(R Z1496 u95 95)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R Z7632 u58 58) u122 122),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,Z3506⟩,⟨⟨Z718,(R Z4937 u86 86),Z718,Z718⟩,⟨(R u102 Z1952 102),(R (R Z6491 u58 58) u122 122),(R u102 Z1952 102),(R u102 Z1952 102)⟩,⟨Z2678,(R (R Z7841 u58 58) u122 122),Z2678,Z2678⟩,Z3759⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4208,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1023,(R Z5201 u86 86),Z1023,Z1023⟩,⟨Z2138,Z6917,Z2138,Z2138⟩,(R u113 Z2958 113)⟩,⟨⟨Z390,Z4684,Z390,Z390⟩,⟨(R u90 (R u82 Z1325 82) 90),(R (R (R Z5380 u36 36) u86 86) u100 100),(R u90 (R u82 Z1325 82) 90),(R u90 (R u82 Z1325 82) 90)⟩,⟨Z2304,(R (R Z7166 u58 58) u122 122),Z2304,Z2304⟩,(R u63 Z3265 63)⟩,⟨⟨Z587,Z4810,Z587,Z587⟩,⟨(R u96 Z1542 96),(R (R Z5671 u36 36) u100 100),(R u96 Z1542 96),(R u96 Z1542 96)⟩,⟨(R Z2505 u128 128),(R (R Z7687 u58 58) u122 122),(R Z2505 u128 128),(R Z2505 u128 128)⟩,Z3591⟩,⟨⟨(R u79 Z748 79),Z4963,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u102 Z1968 102),(R (R Z6699 u58 58) u122 122),(R u102 Z1968 102),(R u102 Z1968 102)⟩,(R u49 Z2706 49),Z3823⟩⟩,⟨⟨⟨Z188,(R Z4312 u86 86),Z188,Z188⟩,⟨Z1085,Z5244,Z1085,Z1085⟩,⟨Z2180,(R (R Z6981 u58 58) u122 122),Z2180,Z2180⟩,Z3071⟩,⟨⟨(R u65 Z447 65),Z4739,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R Z1392 u95 95),(R Z5412 u86 86),(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨Z2349,(R (R Z7382 u58 58) u122 122),Z2349,Z2349⟩,Z3353⟩,⟨⟨(R u15 Z622 15),(R (R Z4860 u36 36) u100 100),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5779 u36 36) u100 100),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2535 113),(R (R Z7740 u58 58) u122 122),(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3651⟩,⟨⟨(R u96 (R u79 Z790 79) 96),(R Z5057 u86 86),(R u96 (R u79 Z790 79) 96),(R u96 (R u79 Z790 79) 96)⟩,⟨Z2002,Z6744,Z2002,Z2002⟩,(R Z2776 u38 38),Z3881⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3976,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u49 (R u1 Z827 1) 49),Z5066,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z2025,Z6767,Z2025,Z2025⟩,(R u102 Z2782 102)⟩,⟨⟨(R Z193 u100 100),Z4344,(R Z193 u100 100),(R Z193 u100 100)⟩,⟨Z1096,Z5255,Z1096,Z1096⟩,⟨(R Z2188 u122 122),(R (R Z6991 u58 58) u122 122),(R Z2188 u122 122),(R Z2188 u122 122)⟩,Z3106⟩,⟨⟨Z470,Z4747,Z470,Z470⟩,⟨Z1414,(R Z5417 u86 86),Z1414,Z1414⟩,⟨Z2358,(R (R Z7422 u58 58) u122 122),Z2358,Z2358⟩,Z3375⟩,⟨⟨(R u79 Z648 79),(R (R Z4866 u36 36) u100 100),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R (R Z1735 u36 36) u38 38),(R (R Z5785 u36 36) u100 100),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R u49 Z2544 49),(R (R Z7762 u58 58) u122 122),(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3668⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u81 81),Z4064,(R (R u65 Z34 65) u81 81),(R (R u65 Z34 65) u81 81)⟩,⟨Z961,Z5089,Z961,Z961⟩,⟨(R u102 Z2060 102),Z6832,(R u102 Z2060 102),(R u102 Z2060 102)⟩,(R u127 Z2849 127)⟩,⟨⟨Z261,Z4484,Z261,Z261⟩,⟨(R u24 Z1188 24),(R Z5320 u86 86),(R u24 Z1188 24),(R u24 Z1188 24)⟩,⟨Z2248,(R (R Z7036 u58 58) u122 122),Z2248,Z2248⟩,(R u127 Z3163 127)⟩,⟨⟨Z503,Z4769,Z503,Z503⟩,⟨(R u96 Z1439 96),Z5484,(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨(R u102 Z2388 102),(R (R Z7577 u58 58) u122 122),(R u102 Z2388 102),(R u102 Z2388 102)⟩,Z3452⟩,⟨⟨Z702,Z4903,Z702,Z702⟩,⟨Z1817,Z5860,Z1817,Z1817⟩,⟨(R u113 Z2632 113),(R (R Z7814 u58 58) u122 122),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3719⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z4144,(R u82 (R u65 Z71 65) 82),(R u82 (R u65 Z71 65) 82)⟩,⟨(R u82 Z998 82),(R (R Z5152 u36 36) u100 100),(R u82 Z998 82),(R u82 Z998 82)⟩,⟨Z2115,(R (R Z6877 u58 58) u122 122),Z2115,Z2115⟩,(R (R Z2907 u88 88) u128 128)⟩,⟨⟨(R u79 Z340 79),Z4632,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u90 Z1265 90),(R Z5356 u86 86),(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨Z2284,(R (R Z7136 u58 58) u122 122),Z2284,Z2284⟩,(R (R Z3225 u122 122) u128 128)⟩,⟨⟨(R u79 Z551 79),(R Z4794 u86 86),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1509,Z5507,Z1509,Z1509⟩,⟨Z2454,Z7662,Z2454,Z2454⟩,Z3546⟩,⟨⟨(R u15 Z726 15),(R Z4945 u86 86),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u102 Z1957 102),(R (R Z6599 u58 58) u122 122),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨Z2688,(R (R Z7848 u58 58) u122 122),Z2688,Z2688⟩,Z3764⟩⟩,⟨⟨⟨Z141,(R Z4256 u86 86),Z141,Z141⟩,⟨Z1064,Z5209,Z1064,Z1064⟩,⟨Z2147,Z6935,Z2147,Z2147⟩,(R u63 Z3031 63)⟩,⟨⟨(R Z404 u88 88),Z4708,(R Z404 u88 88),(R Z404 u88 88)⟩,⟨Z1343,(R Z5395 u86 86),Z1343,Z1343⟩,⟨Z2326,Z7296,Z2326,Z2326⟩,(R u63 Z3272 63)⟩,⟨⟨Z606,Z4830,Z606,Z606⟩,⟨(R u96 Z1644 96),(R (R Z5764 u36 36) u100 100),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u49 Z2515 49),Z7714,(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3620⟩,⟨⟨Z758,(R (R Z5015 u36 36) u100 100),Z758,Z758⟩,⟨(R u102 Z1973 102),Z6719,(R u102 Z1973 102),(R u102 Z1973 102)⟩,(R u113 Z2732 113),Z3861⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3992,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u90 (R u82 Z905 82) 90),Z5072,(R u90 (R u82 Z905 82) 90),(R u90 (R u82 Z905 82) 90)⟩,⟨Z2030,Z6781,Z2030,Z2030⟩,(R Z2801 u86 86)⟩,⟨⟨(R u1 Z206 1),Z4360,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1167,Z5288,Z1167,Z1167⟩,⟨Z2217,(R (R Z7008 u58 58) u122 122),Z2217,Z2217⟩,(R (R Z3119 u122 122) u128 128)⟩,⟨⟨(R Z482 u26 26),Z4751,(R Z482 u26 26),(R Z482 u26 26)⟩,⟨(R u90 Z1424 90),Z5438,(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨Z2367,Z7437,Z2367,Z2367⟩,Z3395⟩,⟨⟨(R u79 Z660 79),Z4885,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1765,Z5824,Z1765,Z1765⟩,⟨(R u113 (R u82 Z2571 82) 113),(R (R Z7775 u58 58) u122 122),(R u113 (R u82 Z2571 82) 113),(R u113 (R u82 Z2571 82) 113)⟩,Z3689⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4092,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z967 u81 81),Z5098,(R Z967 u81 81),(R Z967 u81 81)⟩,⟨(R u102 Z2072 102),(R (R Z6838 u58 58) u122 122),(R u102 Z2072 102),(R u102 Z2072 102)⟩,Z2859⟩,⟨⟨(R Z272 u38 38),Z4504,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R u24 Z1195 24),(R Z5326 u86 86),(R u24 Z1195 24),(R u24 Z1195 24)⟩,⟨Z2255,Z7070,Z2255,Z2255⟩,Z3175⟩,⟨⟨Z512,Z4776,Z512,Z512⟩,⟨Z1471,Z5490,Z1471,Z1471⟩,⟨(R u102 Z2392 102),(R (R Z7604 u58 58) u122 122),(R u102 Z2392 102),(R u102 Z2392 102)⟩,Z3462⟩,⟨⟨Z708,Z4916,Z708,Z708⟩,⟨(R Z1894 u38 38),(R (R Z6027 u58 58) u122 122),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨Z2645,Z7823,Z2645,Z2645⟩,Z3735⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4168,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1005,Z5169,Z1005,Z1005⟩,⟨Z2130,(R (R Z6883 u58 58) u122 122),Z2130,Z2130⟩,Z2912⟩,⟨⟨(R u79 Z346 79),Z4652,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R Z1287 u81 81),(R Z5362 u86 86),(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨Z2291,Z7154,Z2291,Z2291⟩,(R u63 Z3237 63)⟩,⟨⟨Z562,(R Z4798 u86 86),Z562,Z562⟩,⟨(R u96 (R u90 Z1527 90) 96),(R (R Z5614 u36 36) u100 100),(R u96 (R u90 Z1527 90) 96),(R u96 (R u90 Z1527 90) 96)⟩,⟨Z2477,(R (R Z7672 u58 58) u122 122),Z2477,Z2477⟩,Z3559⟩,⟨⟨(R u15 Z735 15),(R Z4949 u86 86),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u102 Z1961 102),(R (R Z6651 u58 58) u122 122),(R u102 Z1961 102),(R u102 Z1961 102)⟩,(R Z2696 u100 100),Z3794⟩⟩,⟨⟨⟨(R Z163 u36 36),(R Z4284 u86 86),(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R (R Z1072 u81 81) u86 86),Z5215,(R (R Z1072 u81 81) u86 86),(R (R Z1072 u81 81) u86 86)⟩,⟨Z2163,(R (R Z6945 u58 58) u122 122),Z2163,Z2163⟩,(R u127 Z3050 127)⟩,⟨⟨(R u1 Z415 1),Z4724,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1369,(R Z5401 u86 86),Z1369,Z1369⟩,⟨Z2340,Z7341,Z2340,Z2340⟩,Z3323⟩,⟨⟨Z612,Z4835,Z612,Z612⟩,⟨(R (R u96 (R (R Z1656 u88 88) u95 95) 96) u128 128),(R (R Z5769 u36 36) u100 100),(R (R u96 (R (R Z1656 u88 88) u95 95) 96) u128 128),(R (R u96 (R (R Z1656 u88 88) u95 95) 96) u128 128)⟩,⟨(R u113 Z2526 113),(R (R Z7722 u58 58) u122 122),(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3637⟩,⟨⟨(R u15 Z763 15),Z5039,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1977,Z6725,Z1977,Z1977⟩,(R u113 Z2743 113),Z3873⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4020,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z940,(R (R (R Z5078 u36 36) u86 86) u100 100),Z940,Z940⟩,⟨Z2050,Z6811,Z2050,Z2050⟩,(R u63 Z2820 63)⟩,⟨⟨(R u65 Z226 65),Z4440,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R (R Z1176 u88 88) u95 95),Z5307,(R (R Z1176 u88 88) u95 95),(R (R Z1176 u88 88) u95 95)⟩,⟨Z2237,(R (R Z7021 u58 58) u122 122),Z2237,Z2237⟩,(R u63 Z3127 63)⟩,⟨⟨(R u90 Z488 90),(R (R Z4758 u36 36) u100 100),(R u90 Z488 90),(R u90 Z488 90)⟩,⟨(R u96 (R u90 Z1431 90) 96),Z5446,(R u96 (R u90 Z1431 90) 96),(R u96 (R u90 Z1431 90) 96)⟩,⟨Z2378,Z7470,Z2378,Z2378⟩,Z3415⟩,⟨⟨Z689,Z4892,Z689,Z689⟩,⟨(R Z1787 u36 36),Z5840,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2594,(R (R Z7790 u58 58) u122 122),Z2594,Z2594⟩,Z3694⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4108,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u24 Z976 24),Z5115,(R u24 Z976 24),(R u24 Z976 24)⟩,⟨Z2084,Z6865,Z2084,Z2084⟩,(R u24 Z2872 24)⟩,⟨⟨(R Z294 u86 86),(R (R Z4568 u36 36) u100 100),(R Z294 u86 86),(R Z294 u86 86)⟩,⟨(R (R u24 Z1204 24) u32 32),(R Z5345 u86 86),(R (R u24 Z1204 24) u32 32),(R (R u24 Z1204 24) u32 32)⟩,⟨(R Z2267 u36 36),Z7111,(R Z2267 u36 36),(R Z2267 u36 36)⟩,(R Z3198 u58 58)⟩,⟨⟨(R u15 Z519 15),Z4783,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1491,Z5495,Z1491,Z1491⟩,⟨(R u63 (R u15 Z2411 15) 63),(R (R Z7626 u58 58) u122 122),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,Z3498⟩,⟨⟨Z715,Z4922,Z715,Z715⟩,⟨(R u102 Z1906 102),(R (R Z6168 u58 58) u122 122),(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R Z2670 u36 36),(R (R Z7832 u58 58) u122 122),(R Z2670 u36 36),(R Z2670 u36 36)⟩,Z3746⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4188,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u82 Z1012 82),(R Z5195 u86 86),(R u82 Z1012 82),(R u82 Z1012 82)⟩,⟨Z2135,Z6894,Z2135,Z2135⟩,(R u113 Z2953 113)⟩,⟨⟨(R u24 Z369 24),Z4668,(R u24 Z369 24),(R u24 Z369 24)⟩,⟨(R u90 (R u82 Z1319 82) 90),(R (R (R Z5377 u36 36) u86 86) u100 100),(R u90 (R u82 Z1319 82) 90),(R u90 (R u82 Z1319 82) 90)⟩,⟨Z2295,(R (R Z7162 u58 58) u122 122),Z2295,Z2295⟩,(R u127 Z3257 127)⟩,⟨⟨Z581,Z4806,Z581,Z581⟩,⟨(R u90 Z1533 90),(R (R Z5664 u36 36) u100 100),(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨(R Z2501 u128 128),(R (R Z7684 u58 58) u122 122),(R Z2501 u128 128),(R Z2501 u128 128)⟩,Z3578⟩,⟨⟨(R u79 Z744 79),(R (R Z4956 u36 36) u100 100),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u102 Z1965 102),(R (R Z6685 u58 58) u122 122),(R u102 Z1965 102),(R u102 Z1965 102)⟩,Z2700,Z3813⟩⟩,⟨⟨⟨(R Z167 u36 36),(R Z4300 u86 86),(R Z167 u36 36),(R Z167 u36 36)⟩,⟨(R u24 Z1079 24),Z5221,(R u24 Z1079 24),(R u24 Z1079 24)⟩,⟨Z2173,Z6977,Z2173,Z2173⟩,(R u127 Z3061 127)⟩,⟨⟨(R u65 Z437 65),(R Z4735 u86 86),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R Z1388 u95 95),(R Z5408 u86 86),(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨Z2345,(R (R Z7376 u58 58) u122 122),Z2345,Z2345⟩,Z3328⟩,⟨⟨Z617,Z4846,Z617,Z617⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5774 u36 36) u100 100),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2531 113),(R (R Z7729 u58 58) u122 122),(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3644⟩,⟨⟨(R u96 (R u79 Z787 79) 96),Z5051,(R u96 (R u79 Z787 79) 96),(R u96 (R u79 Z787 79) 96)⟩,⟨Z1989,(R (R Z6730 u58 58) u122 122),Z1989,Z1989⟩,Z2753,Z3878⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4036,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z950,(R Z5084 u86 86),Z950,Z950⟩,⟨(R Z2054 u38 38),Z6824,(R Z2054 u38 38),(R Z2054 u38 38)⟩,(R u127 Z2840 127)⟩,⟨⟨(R u65 Z238 65),Z4456,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R Z1181 u95 95),Z5311,(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨Z2242,Z7031,Z2242,Z2242⟩,(R u127 Z3152 127)⟩,⟨⟨(R u90 Z497 90),Z4765,(R u90 Z497 90),(R u90 Z497 90)⟩,⟨(R u90 Z1435 90),(R (R Z5466 u36 36) u100 100),(R u90 Z1435 90),(R u90 Z1435 90)⟩,⟨(R u102 Z2383 102),(R (R Z7485 u58 58) u122 122),(R u102 Z2383 102),(R u102 Z2383 102)⟩,Z3432⟩,⟨⟨Z694,Z4899,Z694,Z694⟩,⟨(R Z1812 u100 100),Z5849,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u113 Z2621 113),(R (R Z7802 u58 58) u122 122),(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3703⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),Z4124,(R u82 (R u65 Z67 65) 82),(R u82 (R u65 Z67 65) 82)⟩,⟨(R u24 Z987 24),Z5124,(R u24 Z987 24),(R u24 Z987 24)⟩,⟨Z2109,(R (R Z6873 u58 58) u122 122),Z2109,Z2109⟩,Z2886⟩,⟨⟨(R u15 Z320 15),(R (R Z4584 u36 36) u100 100),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1235,(R Z5349 u86 86),Z1235,Z1235⟩,⟨Z2274,Z7123,Z2274,Z2274⟩,Z3212⟩,⟨⟨(R u79 Z543 79),(R (R (R Z4789 u36 36) u86 86) u100 100),(R u79 Z543 79),(R u79 Z543 79)⟩,⟨(R Z1497 u95 95),Z5503,(R Z1497 u95 95),(R Z1497 u95 95)⟩,⟨(R u127 (R u79 Z2437 79) 127),Z7647,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,Z3517⟩,⟨⟨Z719,(R Z4939 u86 86),Z719,Z719⟩,⟨(R u102 Z1953 102),(R (R Z6531 u58 58) u122 122),(R u102 Z1953 102),(R u102 Z1953 102)⟩,⟨Z2680,(R (R Z7842 u58 58) u122 122),Z2680,Z2680⟩,Z3760⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4236,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1025,(R Z5204 u86 86),Z1025,Z1025⟩,⟨Z2140,Z6920,Z2140,Z2140⟩,(R Z2961 u122 122)⟩,⟨⟨Z392,Z4688,Z392,Z392⟩,⟨(R u90 (R u82 Z1328 82) 90),(R (R (R Z5381 u36 36) u86 86) u100 100),(R u90 (R u82 Z1328 82) 90),(R u90 (R u82 Z1328 82) 90)⟩,⟨Z2312,(R (R Z7169 u58 58) u122 122),Z2312,Z2312⟩,(R u63 Z3266 63)⟩,⟨⟨Z588,Z4811,Z588,Z588⟩,⟨(R u90 Z1545 90),Z5700,(R u90 Z1545 90),(R u90 Z1545 90)⟩,⟨(R u49 Z2509 49),(R (R Z7696 u58 58) u122 122),(R u49 Z2509 49),(R u49 Z2509 49)⟩,Z3595⟩,⟨⟨(R u79 Z750 79),Z4965,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u102 Z1969 102),(R (R Z6707 u58 58) u122 122),(R u102 Z1969 102),(R u102 Z1969 102)⟩,(R u49 Z2707 49),Z3830⟩⟩,⟨⟨⟨(R Z189 u100 100),Z4320,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨Z1086,Z5246,Z1086,Z1086⟩,⟨(R Z2183 u122 122),Z6985,(R Z2183 u122 122),(R Z2183 u122 122)⟩,Z3091⟩,⟨⟨(R u65 Z450 65),(R (R Z4741 u36 36) u100 100),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1394,(R Z5413 u86 86),Z1394,Z1394⟩,⟨Z2351,Z7388,Z2351,Z2351⟩,Z3357⟩,⟨⟨(R u15 Z634 15),(R (R Z4861 u36 36) u100 100),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5780 u36 36) u100 100),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2537 113),(R (R Z7747 u58 58) u122 122),(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3661⟩,⟨⟨(R u79 Z791 79),Z5058,(R u79 Z791 79),(R u79 Z791 79)⟩,⟨Z2004,Z6745,Z2004,Z2004⟩,(R Z2777 u38 38),Z3882⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3980,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u49 (R u1 Z830 1) 49),Z5067,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2027,Z6776,Z2027,Z2027⟩,Z2790⟩,⟨⟨Z194,Z4348,Z194,Z194⟩,⟨Z1129,(R (R Z5273 u36 36) u100 100),Z1129,Z1129⟩,⟨Z2189,Z6997,Z2189,Z2189⟩,Z3107⟩,⟨⟨Z472,Z4748,Z472,Z472⟩,⟨(R u96 (R u90 Z1421 90) 96),Z5431,(R u96 (R u90 Z1421 90) 96),(R u96 (R u90 Z1421 90) 96)⟩,⟨Z2360,Z7429,Z2360,Z2360⟩,Z3376⟩,⟨⟨(R u79 Z656 79),(R (R Z4867 u36 36) u100 100),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R Z1736 u36 36),(R (R Z5786 u36 36) u100 100),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u49 Z2547 49),(R (R Z7765 u58 58) u122 122),(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3670⟩⟩,⟨⟨⟨Z35,Z4072,Z35,Z35⟩,⟨(R Z964 u81 81),Z5090,(R Z964 u81 81),(R Z964 u81 81)⟩,⟨Z2065,Z6834,Z2065,Z2065⟩,(R u127 Z2850 127)⟩,⟨⟨(R Z269 u38 38),Z4492,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R u24 Z1189 24),(R Z5323 u86 86),(R u24 Z1189 24),(R u24 Z1189 24)⟩,⟨Z2249,Z7053,Z2249,Z2249⟩,(R u127 Z3164 127)⟩,⟨⟨(R u90 Z504 90),Z4771,(R u90 Z504 90),(R u90 Z504 90)⟩,⟨Z1447,Z5486,Z1447,Z1447⟩,⟨(R u102 Z2389 102),Z7585,(R u102 Z2389 102),(R u102 Z2389 102)⟩,Z3456⟩,⟨⟨Z703,(R Z4905 u86 86),Z703,Z703⟩,⟨Z1871,Z5863,Z1871,Z1871⟩,⟨(R u113 Z2633 113),(R (R Z7816 u58 58) u122 122),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3727⟩⟩,⟨⟨⟨Z88,(R (R Z4152 u36 36) u100 100),Z88,Z88⟩,⟨(R u82 Z999 82),(R (R Z5153 u36 36) u100 100),(R u82 Z999 82),(R u82 Z999 82)⟩,⟨Z2116,(R (R Z6880 u58 58) u122 122),Z2116,Z2116⟩,(R (R Z2909 u88 88) u128 128)⟩,⟨⟨(R u79 Z341 79),Z4636,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R u90 Z1267 90),(R Z5359 u86 86),(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨Z2287,(R (R Z7144 u58 58) u122 122),Z2287,Z2287⟩,(R (R Z3226 u122 122) u128 128)⟩,⟨⟨(R u79 Z555 79),(R Z4795 u86 86),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1510,Z5508,Z1510,Z1510⟩,⟨Z2465,Z7667,Z2465,Z2465⟩,Z3547⟩,⟨⟨(R u15 Z727 15),(R Z4946 u86 86),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u102 Z1958 102),(R (R Z6625 u58 58) u122 122),(R u102 Z1958 102),(R u102 Z1958 102)⟩,⟨Z2691,(R (R Z7850 u58 58) u122 122),Z2691,Z2691⟩,Z3765⟩⟩,⟨⟨⟨Z146,(R Z4264 u86 86),Z146,Z146⟩,⟨Z1065,Z5210,Z1065,Z1065⟩,⟨Z2149,Z6936,Z2149,Z2149⟩,(R u63 Z3037 63)⟩,⟨⟨(R Z405 u88 88),Z4712,(R Z405 u88 88),(R Z405 u88 88)⟩,⟨Z1349,(R Z5396 u86 86),Z1349,Z1349⟩,⟨Z2327,(R (R Z7331 u58 58) u122 122),Z2327,Z2327⟩,Z3317⟩,⟨⟨Z607,Z4831,Z607,Z607⟩,⟨(R u96 (R (R Z1653 u88 88) u95 95) 96),(R (R Z5765 u36 36) u100 100),(R u96 (R (R Z1653 u88 88) u95 95) 96),(R u96 (R (R Z1653 u88 88) u95 95) 96)⟩,⟨(R u49 Z2518 49),Z7715,(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3632⟩,⟨⟨(R u15 Z759 15),(R (R Z5017 u36 36) u100 100),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u102 Z1974 102),Z6720,(R u102 Z1974 102),(R u102 Z1974 102)⟩,(R u113 Z2733 113),Z3863⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4000,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R u82 (R Z913 u81 81) 82) u86 86),(R Z5073 u86 86),(R (R u82 (R Z913 u81 81) 82) u86 86),(R (R u82 (R Z913 u81 81) 82) u86 86)⟩,⟨Z2038,Z6782,Z2038,Z2038⟩,Z2806⟩,⟨⟨(R u1 Z213 1),Z4368,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1168,Z5291,Z1168,Z1168⟩,⟨Z2218,Z7017,Z2218,Z2218⟩,(R (R Z3120 u122 122) u128 128)⟩,⟨⟨(R Z483 u26 26),(R Z4752 u86 86),(R Z483 u26 26),(R Z483 u26 26)⟩,⟨(R u96 Z1425 96),Z5439,(R u96 Z1425 96),(R u96 Z1425 96)⟩,⟨(R Z2369 u38 38),Z7442,(R Z2369 u38 38),(R Z2369 u38 38)⟩,Z3403⟩,⟨⟨Z669,Z4887,Z669,Z669⟩,⟨Z1782,Z5829,Z1782,Z1782⟩,⟨(R u113 Z2573 113),(R (R Z7781 u58 58) u122 122),(R u113 Z2573 113),(R u113 Z2573 113)⟩,Z3690⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4096,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z969 u81 81),Z5099,(R Z969 u81 81),(R Z969 u81 81)⟩,⟨Z2076,(R (R Z6847 u58 58) u122 122),Z2076,Z2076⟩,(R u24 Z2863 24)⟩,⟨⟨(R Z273 u38 38),Z4512,(R Z273 u38 38),(R Z273 u38 38)⟩,⟨(R u24 Z1198 24),(R Z5340 u86 86),(R u24 Z1198 24),(R u24 Z1198 24)⟩,⟨Z2258,Z7077,Z2258,Z2258⟩,Z3177⟩,⟨⟨(R u15 Z513 15),Z4780,(R u15 Z513 15),(R u15 Z513 15)⟩,⟨Z1478,Z5492,Z1478,Z1478⟩,⟨Z2393,(R (R Z7611 u58 58) u122 122),Z2393,Z2393⟩,Z3463⟩,⟨⟨Z710,Z4917,Z710,Z710⟩,⟨(R Z1896 u38 38),(R (R Z6099 u58 58) u122 122),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨Z2647,(R (R Z7826 u58 58) u122 122),Z2647,Z2647⟩,Z3739⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4172,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1006,Z5176,Z1006,Z1006⟩,⟨Z2131,Z6886,Z2131,Z2131⟩,(R u49 Z2929 49)⟩,⟨⟨Z353,Z4656,Z353,Z353⟩,⟨(R u90 Z1315 90),(R (R (R Z5374 u36 36) u86 86) u100 100),(R u90 Z1315 90),(R u90 Z1315 90)⟩,⟨(R Z2292 u100 100),Z7156,(R Z2292 u100 100),(R Z2292 u100 100)⟩,(R u63 Z3247 63)⟩,⟨⟨Z565,Z4800,Z565,Z565⟩,⟨(R u96 Z1529 96),Z5629,(R u96 Z1529 96),(R u96 Z1529 96)⟩,⟨Z2478,(R (R Z7677 u58 58) u122 122),Z2478,Z2478⟩,Z3561⟩,⟨⟨(R u15 Z741 15),(R Z4950 u86 86),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u102 Z1962 102),(R (R Z6669 u58 58) u122 122),(R u102 Z1962 102),(R u102 Z1962 102)⟩,(R Z2697 u100 100),Z3795⟩⟩,⟨⟨⟨(R Z164 u36 36),(R Z4288 u86 86),(R Z164 u36 36),(R Z164 u36 36)⟩,⟨(R (R Z1074 u81 81) u86 86),Z5218,(R (R Z1074 u81 81) u86 86),(R (R Z1074 u81 81) u86 86)⟩,⟨Z2164,(R (R Z6970 u58 58) u122 122),Z2164,Z2164⟩,(R u127 Z3051 127)⟩,⟨⟨(R u1 Z426 1),Z4728,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1375,(R Z5402 u86 86),Z1375,Z1375⟩,⟨Z2342,(R (R Z7342 u58 58) u122 122),Z2342,Z2342⟩,Z3324⟩,⟨⟨Z614,Z4837,Z614,Z614⟩,⟨(R (R u96 (R (R Z1657 u88 88) u95 95) 96) u128 128),(R (R Z5770 u36 36) u100 100),(R (R u96 (R (R Z1657 u88 88) u95 95) 96) u128 128),(R (R u96 (R (R Z1657 u88 88) u95 95) 96) u128 128)⟩,⟨(R u113 Z2527 113),Z7723,(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3639⟩,⟨⟨(R u15 Z765 15),Z5044,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1978,Z6726,Z1978,Z1978⟩,(R u113 Z2744 113),Z3874⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4024,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z941,(R Z5080 u86 86),Z941,Z941⟩,⟨(R (R Z2051 u36 36) u38 38),(R (R Z6817 u58 58) u122 122),(R (R Z2051 u36 36) u38 38),(R (R Z2051 u36 36) u38 38)⟩,(R u63 Z2826 63)⟩,⟨⟨(R u65 Z227 65),Z4444,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R (R Z1177 u88 88) u95 95),Z5308,(R (R Z1177 u88 88) u95 95),(R (R Z1177 u88 88) u95 95)⟩,⟨Z2238,(R (R Z7026 u58 58) u122 122),Z2238,Z2238⟩,(R u63 Z3128 63)⟩,⟨⟨(R u90 Z491 90),Z4761,(R u90 Z491 90),(R u90 Z491 90)⟩,⟨(R u96 (R u90 Z1432 90) 96),Z5450,(R u96 (R u90 Z1432 90) 96),(R u96 (R u90 Z1432 90) 96)⟩,⟨(R u102 Z2379 102),Z7472,(R u102 Z2379 102),(R u102 Z2379 102)⟩,Z3417⟩,⟨⟨Z690,Z4894,Z690,Z690⟩,⟨(R Z1788 u36 36),Z5843,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u49 Z2597 49),(R (R Z7793 u58 58) u122 122),(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3696⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z4112,(R u82 (R u65 Z64 65) 82),(R u82 (R u65 Z64 65) 82)⟩,⟨(R u24 Z977 24),(R (R Z5117 u36 36) u100 100),(R u24 Z977 24),(R u24 Z977 24)⟩,⟨Z2105,Z6866,Z2105,Z2105⟩,(R u24 Z2874 24)⟩,⟨⟨Z300,(R (R Z4572 u36 36) u100 100),Z300,Z300⟩,⟨(R u24 Z1205 24),(R Z5346 u86 86),(R u24 Z1205 24),(R u24 Z1205 24)⟩,⟨Z2269,Z7116,Z2269,Z2269⟩,(R Z3200 u58 58)⟩,⟨⟨(R u15 Z524 15),(R Z4784 u86 86),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨(R Z1494 u95 95),Z5500,(R Z1494 u95 95),(R Z1494 u95 95)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R Z7629 u58 58) u122 122),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,Z3501⟩,⟨⟨Z716,(R (R Z4927 u36 36) u100 100),Z716,Z716⟩,⟨Z1923,(R (R Z6291 u58 58) u122 122),Z1923,Z1923⟩,⟨(R Z2671 u36 36),(R (R Z7836 u58 58) u122 122),(R Z2671 u36 36),(R Z2671 u36 36)⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4192 u86 86),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1016,(R Z5196 u86 86),Z1016,Z1016⟩,⟨Z2136,Z6896,Z2136,Z2136⟩,(R u113 Z2955 113)⟩,⟨⟨(R u24 Z372 24),Z4676,(R u24 Z372 24),(R u24 Z372 24)⟩,⟨(R u90 Z1320 90),(R (R (R Z5378 u36 36) u86 86) u100 100),(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨Z2300,Z7163,Z2300,Z2300⟩,(R u127 Z3260 127)⟩,⟨⟨Z582,Z4808,Z582,Z582⟩,⟨(R u96 (R u90 Z1538 90) 96),(R (R Z5665 u36 36) u100 100),(R u96 (R u90 Z1538 90) 96),(R u96 (R u90 Z1538 90) 96)⟩,⟨(R Z2503 u128 128),Z7685,(R Z2503 u128 128),(R Z2503 u128 128)⟩,Z3579⟩,⟨⟨(R u79 Z746 79),Z4958,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u102 Z1966 102),(R (R Z6687 u58 58) u122 122),(R u102 Z1966 102),(R u102 Z1966 102)⟩,(R u49 Z2701 49),Z3816⟩⟩,⟨⟨⟨Z175,(R Z4304 u86 86),Z175,Z175⟩,⟨(R u24 Z1080 24),(R (R Z5237 u36 36) u100 100),(R u24 Z1080 24),(R u24 Z1080 24)⟩,⟨Z2175,Z6979,Z2175,Z2175⟩,(R u127 Z3062 127)⟩,⟨⟨(R u65 Z440 65),Z4736,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R Z1389 u95 95),(R Z5410 u86 86),(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨Z2347,Z7379,Z2347,Z2347⟩,Z3351⟩,⟨⟨Z618,Z4847,Z618,Z618⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5775 u36 36) u100 100),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2532 113),(R (R Z7731 u58 58) u122 122),(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3645⟩,⟨⟨(R u79 Z788 79),Z5053,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1990,Z6737,Z1990,Z1990⟩,Z2768,Z3879⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4048,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z951,(R Z5085 u86 86),Z951,Z951⟩,⟨(R (R Z2056 u36 36) u38 38),Z6826,(R (R Z2056 u36 36) u38 38),(R (R Z2056 u36 36) u38 38)⟩,(R u127 Z2841 127)⟩,⟨⟨(R u65 Z239 65),Z4460,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u24 Z1183 24),(R Z5314 u86 86),(R u24 Z1183 24),(R u24 Z1183 24)⟩,⟨Z2243,(R (R Z7033 u58 58) u122 122),Z2243,Z2243⟩,(R u127 Z3153 127)⟩,⟨⟨Z498,Z4766,Z498,Z498⟩,⟨(R u90 Z1436 90),(R (R Z5469 u36 36) u100 100),(R u90 Z1436 90),(R u90 Z1436 90)⟩,⟨(R u102 Z2385 102),Z7486,(R u102 Z2385 102),(R u102 Z2385 102)⟩,Z3434⟩,⟨⟨Z695,Z4900,Z695,Z695⟩,⟨(R Z1813 u100 100),Z5852,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u113 Z2622 113),(R (R Z7807 u58 58) u122 122),(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3706⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4128 u86 86),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u24 Z988 24),Z5126,(R u24 Z988 24),(R u24 Z988 24)⟩,⟨Z2110,Z6874,Z2110,Z2110⟩,Z2888⟩,⟨⟨(R u79 Z328 79),(R (R Z4588 u36 36) u100 100),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R Z1259 u26 26),(R Z5350 u86 86),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2275,(R (R Z7127 u58 58) u122 122),Z2275,Z2275⟩,Z3213⟩,⟨⟨(R u79 Z544 79),(R Z4791 u86 86),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨(R Z1499 u95 95),Z5504,(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z7650,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,Z3519⟩,⟨⟨Z720,(R Z4940 u86 86),Z720,Z720⟩,⟨(R u102 Z1954 102),(R (R Z6567 u58 58) u122 122),(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨Z2682,Z7844,Z2682,Z2682⟩,Z3761⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4240,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1046,(R Z5205 u86 86),Z1046,Z1046⟩,⟨Z2141,Z6921,Z2141,Z2141⟩,Z3018⟩,⟨⟨(R Z400 u88 88),Z4696,(R Z400 u88 88),(R Z400 u88 88)⟩,⟨(R u90 (R u82 Z1331 82) 90),(R Z5390 u86 86),(R u90 (R u82 Z1331 82) 90),(R u90 (R u82 Z1331 82) 90)⟩,⟨Z2315,(R (R Z7171 u58 58) u122 122),Z2315,Z2315⟩,(R u63 Z3267 63)⟩,⟨⟨Z590,Z4812,Z590,Z590⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5702,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2510 49),(R (R Z7704 u58 58) u122 122),(R u49 Z2510 49),(R u49 Z2510 49)⟩,Z3596⟩,⟨⟨(R u79 Z751 79),(R (R Z4981 u36 36) u100 100),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u102 Z1970 102),(R (R Z6711 u58 58) u122 122),(R u102 Z1970 102),(R u102 Z1970 102)⟩,(R u49 Z2719 49),Z3854⟩⟩,⟨⟨⟨(R Z190 u100 100),Z4324,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨(R u24 Z1090 24),Z5251,(R u24 Z1090 24),(R u24 Z1090 24)⟩,⟨(R Z2185 u122 122),Z6987,(R Z2185 u122 122),(R Z2185 u122 122)⟩,(R Z3094 u58 58)⟩,⟨⟨Z455,Z4743,Z455,Z455⟩,⟨Z1402,(R Z5414 u86 86),Z1402,Z1402⟩,⟨Z2352,(R (R Z7394 u58 58) u122 122),Z2352,Z2352⟩,Z3359⟩,⟨⟨(R u79 Z645 79),(R (R Z4863 u36 36) u100 100),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5782 u36 36) u100 100),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 (R Z2540 u81 81) 113),Z7752,(R u113 (R Z2540 u81 81) 113),(R u113 (R Z2540 u81 81) 113)⟩,Z3663⟩,⟨⟨(R u96 (R u79 Z792 79) 96),Z5060,(R u96 (R u79 Z792 79) 96),(R u96 (R u79 Z792 79) 96)⟩,⟨Z2009,Z6746,Z2009,Z2009⟩,(R Z2778 u38 38),Z3883⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22943 ok22943)
