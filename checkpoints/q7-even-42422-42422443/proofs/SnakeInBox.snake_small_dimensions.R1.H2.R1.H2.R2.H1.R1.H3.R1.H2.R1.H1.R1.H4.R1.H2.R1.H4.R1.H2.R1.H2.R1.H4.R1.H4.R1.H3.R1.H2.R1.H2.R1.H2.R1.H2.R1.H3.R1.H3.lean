import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1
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
private def s32705 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3490073) (lf 8117414150532183326740) (lf 57349)) (node (lf 86322065875085) (lf 1080977173353726030) (lf 9003056051943247773766) (lf 86322065875085)) (node (lf 12953559197) (lf 1080959575597105196) (lf 12953559197) (lf 12953559197)) (node (lf 139103053717661) (lf 101161445752888) (lf 139103053717661) (lf 139103053717661))) (node (node (lf 84122371432583) (lf 3195211) (lf 9002893904764476096550) (lf 84122371432583)) (node (lf 88859811084653856798556166) (lf 8855220860888101011472) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 15906611397) (lf 131953073193006) (lf 15906611397) (lf 15906611397)) (node (lf 6912794663) (lf 6789032397843495747592) (lf 6912794663) (lf 6912794663))) (node (node (lf 44531361898505) (lf 3277173) (lf 972875381953134642) (lf 44531361898505)) (node (lf 11745444006) (lf 95667712540696) (lf 11745444006) (lf 11745444006)) (node (lf 64327135158341) (lf 9150593972437638709312) (lf 64327135158341) (lf 64327135158341)) (node (lf 16175169768) (lf 8707745983091911983112) (lf 16175169768) (lf 16175169768))) (node (node (lf 12282175639) (lf 92363473387560) (lf 7969885255928744820796) (lf 12282175639)) (node (lf 101167352135846) (lf 9150422815860589019164) (lf 101167352135846) (lf 101167352135846)) (node (lf 12691900407449987498068) (lf 9298276025712291807322) (lf 12691900407449987498068) (lf 12691900407449987498068)) (node (lf 68727732019261) (lf 8560172032700990390284) (lf 68727732019261) (lf 68727732019261)))) (node (node (node (lf 1204363) (lf 3162411) (lf 909808493958610964) (lf 1204363)) (node (lf 270363) (lf 1135030264486920288) (lf 1062968266563715152) (lf 270363)) (node (lf 614467) (lf 927847081589604396) (lf 614467) (lf 614467)) (node (lf 843877) (lf 990899676537126980) (lf 843877) (lf 843877))) (node (node (lf 2885787659) (lf 3342675) (lf 9002857878166480322602) (lf 2885787659)) (node (lf 7046766631) (lf 9150449830861283524624) (lf 7046766631) (lf 7046766631)) (node (lf 100949364644900102929465358) (lf 8855274924974350483510) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 132506789404841) (lf 7748299118475156291592) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 1543675923) (lf 3506557) (lf 9003074055346641010738) (lf 1543675923)) (node (lf 7583670313) (lf 8043645190834743672856) (lf 7583670313) (lf 7583670313)) (node (lf 119311307530389) (lf 136353669906516) (lf 119311307530389) (lf 119311307530389)) (node (lf 66528306159701) (lf 8707908112678497615880) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 84628054252200188107210772) (lf 119859854393388) (lf 1098981670956695612) (lf 84628054252200188107210772)) (node (lf 11511308769138242289688) (lf 8855364982673246896156) (lf 11511308769138242289688) (lf 11511308769138242289688)) (node (lf 9150593986187843240088) (lf 990866691188293640) (lf 9150593986187843240088) (lf 9150593986187843240088)) (node (lf 139104127525053) (lf 9003056020057410568204) (lf 139104127525053) (lf 139104127525053)))) (node (node (node (lf 1155205) (lf 3522871) (lf 8560262109091584475156) (lf 1155205)) (node (lf 1318945) (lf 85771570872336) (lf 8707908158857985982556) (lf 1318945)) (node (lf 12027736550504854511682) (lf 981897974504865836) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 1876163) (lf 972888576562495562) (lf 1876163) (lf 1876163))) (node (node (lf 9887580933094851559428) (lf 3277149) (lf 9003074050948594499626) (lf 9887580933094851559428)) (node (lf 15637749897) (lf 9150548910053085855760) (lf 15637749897) (lf 15637749897)) (node (lf 1513271053890756624) (lf 9150666024534118629430) (lf 1513271053890756624) (lf 1513271053890756624)) (node (lf 7181262891) (lf 6936777487219280986120) (lf 7181262891) (lf 7181262891))) (node (node (lf 14161436819) (lf 981891930814890000) (lf 8707746009480191049784) (lf 14161436819)) (node (lf 12550824083) (lf 8043744270026546003992) (lf 12550824083) (lf 12550824083)) (node (lf 8117540287063797563540) (lf 8043735292514105196622) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 8121147495) (lf 9002677717688710758412) (lf 8121147495) (lf 8121147495))) (node (node (lf 7969822190145161576596) (lf 1135014320159031342) (lf 7453376426261984362564) (lf 7969822190145161576596)) (node (lf 1531963) (lf 783718697226567720) (lf 1531963) (lf 1531963)) (node (lf 120960977617050) (lf 747678908379611156) (lf 120960977617050) (lf 120960977617050)) (node (lf 1135043461647171776) (lf 8117333085738890510356) (lf 1135043461647171776) (lf 1135043461647171776)))) (node (node (node (lf 11208351879) (lf 3506497) (lf 7305739406784581795878) (lf 11208351879)) (node (lf 12953329817) (lf 864770297587662864) (lf 12953329817) (lf 12953329817)) (node (lf 12175328519691862294538) (lf 1135030259721961516) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 16443580645) (lf 1062964968028889170) (lf 16443580645) (lf 16443580645))) (node (node (lf 5301723147) (lf 3211625) (lf 7305793456577180106802) (lf 5301723147)) (node (lf 3020251149) (lf 8855139800492854706200) (lf 3020251149) (lf 3020251149)) (node (lf 120410953375891) (lf 9298167921729048674362) (lf 120410953375891) (lf 120410953375891)) (node (lf 1135039063399416036) (lf 8707691939896383438856) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 86321931657349) (lf 1116999920173121560) (lf 8707836081472738623544) (lf 86321931657349)) (node (lf 16443220153) (lf 1008892084880769052) (lf 16443220153) (lf 16443220153)) (node (lf 118761685926086) (lf 8855419056655101018196) (lf 118761685926086) (lf 118761685926086)) (node (lf 136905641238745) (lf 828739302619283468) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 14698111115) (lf 1080971125435793466) (lf 9002956971651933814852) (lf 14698111115)) (node (lf 35738222026781) (lf 7822284270745919422504) (lf 35738222026781) (lf 35738222026781)) (node (lf 12839492374438441861148) (lf 828753595129593894) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 3178765) (lf 7231952420594004721684) (lf 3178765) (lf 3178765))))) (node (node (node (node (lf 548869) (lf 3522845) (lf 7305793440084505690132) (lf 548869)) (node (lf 121506840682645) (lf 1080980471888609364) (lf 1098989367538090058) (lf 121506840682645)) (node (lf 532543) (lf 12214255660) (lf 532543) (lf 532543)) (node (lf 778331) (lf 882808887433527356) (lf 778331) (lf 778331))) (node (node (lf 92918464454789) (lf 3359055) (lf 8707908129171172032550) (lf 92918464454789)) (node (lf 127005338443943) (lf 100065222246416) (lf 127005338443943) (lf 127005338443943)) (node (lf 129757137682628) (lf 8265096203806836424750) (lf 129757137682628) (lf 129757137682628)) (node (lf 127558852591782) (lf 7748263089678137262088) (lf 127558852591782) (lf 127558852591782))) (node (node (lf 5435957261) (lf 3375481) (lf 1098976173398556722) (lf 5435957261)) (node (lf 3154485289) (lf 9150368770466037219352) (lf 3154485289) (lf 3154485289)) (node (lf 64327672078421) (lf 9298276011418640646208) (lf 64327672078421) (lf 64327672078421)) (node (lf 7852679251) (lf 945830694042075144) (lf 7852679251) (lf 7852679251))) (node (node (lf 12282159239) (lf 963877533915988008) (lf 9002902924058358759484) (lf 12282159239)) (node (lf 1515577) (lf 8043645193033766928412) (lf 1515577) (lf 1515577)) (node (lf 12691900407449987498008) (lf 9298276037806919712880) (lf 12691900407449987498008) (lf 12691900407449987498008)) (node (lf 68726792364093) (lf 972854491232206860) (lf 68726792364093) (lf 68726792364093)))) (node (node (node (lf 1089541) (lf 3326251) (lf 9002920916466635718676) (lf 1089541)) (node (lf 221199) (lf 6420151563962208682000) (lf 1098999263142838352) (lf 221199)) (node (lf 1663171) (lf 1008911876090232876) (lf 1663171) (lf 1663171)) (node (lf 876647) (lf 1098986069003329604) (lf 876647) (lf 876647))) (node (node (lf 80396297311661228071944203) (lf 3424599) (lf 8560172049193664806954) (lf 80396297311661228071944203)) (node (lf 3825541129) (lf 119856431841296) (lf 3825541129) (lf 3825541129)) (node (lf 113813011087502) (lf 8265006136212335362102) (lf 113813011087502) (lf 113813011087502)) (node (lf 136905372803241) (lf 9002677715489687502856) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 3422740499) (lf 3408255) (lf 846777890384609336) (lf 3422740499)) (node (lf 4362412049) (lf 9298023787849274884120) (lf 4362412049) (lf 4362412049)) (node (lf 134704470319301) (lf 136353804124246) (lf 134704470319301) (lf 134704470319301)) (node (lf 13724936103172250681444) (lf 6272559594774731063308) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 101715094462601) (lf 136352529055788) (lf 8707809062073997606972) (lf 101715094462601)) (node (lf 16711622839) (lf 9298113862040845713436) (lf 16711622839) (lf 16711622839)) (node (lf 1794139) (lf 666609717040283660) (lf 1794139) (lf 1794139)) (node (lf 974943) (lf 7231871355800711905300) (lf 974943) (lf 974943)))) (node (node (node (lf 1613957) (lf 3326265) (lf 8707854076080038838292) (lf 1613957)) (node (lf 6509830173) (lf 8855139796094808195088) (lf 6509830173) (lf 6509830173)) (node (lf 98531217821735768159698950) (lf 1008922871206674476) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1990891) (lf 1098989367538040895) (lf 1990891) (lf 1990891))) (node (node (lf 9887652997286160605188) (lf 3408225) (lf 8117396152626348228658) (lf 9887652997286160605188)) (node (lf 32438747504683) (lf 8855446040869469945872) (lf 32438747504683) (lf 32438747504683)) (node (lf 102158438020456222141603906) (lf 8265006138411358617658) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 129758144315562) (lf 7969795155348894924808) (lf 129758144315562) (lf 129758144315562))) (node (node (lf 15944596496389) (lf 878294296514854936) (lf 9002920936257845018680) (lf 15944596496389)) (node (lf 1089973376620322962) (lf 8855446045267516456984) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 9003002018649834291348) (lf 8855401038958056620110) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 7986667575) (lf 6789167508031340363788) (lf 7986667575) (lf 7986667575))) (node (node (lf 1269787) (lf 954870335600754742) (lf 909834882237677636) (lf 1269787)) (node (lf 94905178124558541550665770) (lf 11274649640) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 53332555817045) (lf 882786895388991508) (lf 53332555817045) (lf 53332555817045)) (node (lf 3252619) (lf 6936777493816350752788) (lf 3252619) (lf 3252619)))) (node (node (node (lf 13356032135) (lf 3195205) (lf 8707691956389057855526) (lf 13356032135)) (node (lf 8265006124671490523280) (lf 981863889644126224) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 13893197963) (lf 8264961095818015064110) (lf 13893197963) (lf 13893197963)) (node (lf 15906676933) (lf 1044953867785855064) (lf 15906676933) (lf 15906676933))) (node (node (lf 9731956875) (lf 3178861) (lf 7969876243231931924530) (lf 9731956875)) (node (lf 59926403964941) (lf 6420223625954293252120) (lf 59926403964941) (lf 59926403964941)) (node (lf 8043744303020015894674) (lf 119859653066816) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 7449960495) (lf 846751502105542664) (lf 7449960495) (lf 7449960495))) (node (node (lf 14295441557) (lf 878297595318222876) (lf 8707908139066776682552) (lf 14295441557)) (node (lf 1548437) (lf 7084333436405832597532) (lf 1548437) (lf 1548437)) (node (lf 118211594469526) (lf 9298167936022699835476) (lf 118211594469526) (lf 118211594469526)) (node (lf 16711884985) (lf 8707691942095406694412) (lf 16711884985) (lf 16711884985))) (node (node (lf 15944730714125) (lf 1116999922857476160) (lf 9002983993249698086980) (lf 15944730714125)) (node (lf 68723570860061) (lf 123156577386536) (lf 68723570860061) (lf 68723570860061)) (node (lf 123709890977949) (lf 972868785353195558) (lf 123709890977949) (lf 123709890977949)) (node (lf 3293453) (lf 7748461254658811691028) (lf 3293453) (lf 3293453))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3473695) (lf 7969876226739257507860) (lf 77978150488493595035746308)) (node (lf 121508719730837) (lf 1117010368419266646) (lf 8560280153176907939914) (lf 121508719730837)) (node (lf 1581121) (lf 864793387331960876) (lf 1581121) (lf 1581121)) (node (lf 53332555800657) (lf 1062952873400983612) (lf 53332555800657) (lf 53332555800657))) (node (node (lf 684626317392527492) (lf 3260753) (lf 6936804527508742930474) (lf 684626317392527492)) (node (lf 819750800968704134) (lf 102264245534736) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 1062970471896088716) (lf 8855419035764380090414) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 66528037642341) (lf 8707493781512778776584) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 88520417976457) (lf 3506553) (lf 8560262125584258891826) (lf 88520417976457)) (node (lf 4362461225) (lf 8043600154838469885976) (lf 4362461225) (lf 4362461225)) (node (lf 64327403610133) (lf 123159127523406) (lf 64327403610133) (lf 64327403610133)) (node (lf 7718199347) (lf 1062924286098538504) (lf 7718199347) (lf 7718199347))) (node (node (lf 1253401) (lf 1116999921246863400) (lf 8560199080687033729084) (lf 1253401)) (node (lf 31339772715033) (lf 113260167282716) (lf 31339772715033) (lf 31339772715033)) (node (lf 136904298930391) (lf 828737104602660872) (lf 136904298930391) (lf 136904298930391)) (node (lf 14020088513050138345532) (lf 1098955282677628940) (lf 14020088513050138345532) (lf 14020088513050138345532)))) (node (node (node (lf 1409392645) (lf 3162419) (lf 1044916484390387732) (lf 1409392645)) (node (lf 86441664369572614215221262) (lf 7895891089861657165840) (lf 9002984000946279481426) (lf 86441664369572614215221262)) (node (lf 1459212463387459588) (lf 13825065004) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 876611) (lf 972886377539240006) (lf 876611) (lf 876611))) (node (node (lf 13624254603) (lf 3227993) (lf 990885382684540970) (lf 13624254603)) (node (lf 12416524455) (lf 138548129792016) (lf 12416524455) (lf 12416524455)) (node (lf 62128917192783) (lf 119858981978166) (lf 62128917192783) (lf 62128917192783)) (node (lf 1117020816129425576) (lf 7969741112153366380552) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 10134659219) (lf 107212852977692) (lf 8560136028093227171896) (lf 10134659219)) (node (lf 11216124825265393434640) (lf 119856968712216) (lf 11216124825265393434640) (lf 11216124825265393434640)) (node (lf 121510599237781) (lf 138553095848026) (lf 121510599237781) (lf 121510599237781)) (node (lf 13724936103172250566740) (lf 7231790286609372577804) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 101715094446217) (lf 878304193596047406) (lf 8707836083671761879100) (lf 101715094446217)) (node (lf 12953526441) (lf 9150566931048665137180) (lf 12953526441) (lf 12953526441)) (node (lf 67626072629275) (lf 909804096918732812) (lf 67626072629275) (lf 67626072629275)) (node (lf 2072801) (lf 8707610881700160389140) (lf 2072801) (lf 2072801)))) (node (node (node (lf 2617319431) (lf 3506491) (lf 9003074038853966594068) (lf 2617319431)) (node (lf 4362346513) (lf 6420223621556246741008) (lf 4362346513) (lf 4362346513)) (node (lf 963883583311200390) (lf 1008923970718318636) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 1876069) (lf 120952655151184) (lf 1876069) (lf 1876069))) (node (node (lf 86321394720901) (lf 3539297) (lf 7231970451485188653106) (lf 86321394720901)) (node (lf 129205167055019) (lf 9298239956233342550032) (lf 129205167055019) (lf 129205167055019)) (node (lf 102158438020456222074355730) (lf 119859250413626) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 110016824881924623630630956) (lf 9002812823478508863496) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 10182981044251920580612) (lf 878304192119652376) (lf 1062950674377605176) (lf 10182981044251920580612)) (node (lf 1548467) (lf 9298275989428408090648) (lf 1548467) (lf 1548467)) (node (lf 47834326425623) (lf 9150593980134220103758) (lf 47834326425623) (lf 47834326425623)) (node (lf 66528306077753) (lf 8560054939110678544396) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 6107389979) (lf 1080971125167358006) (lf 9002920942854914785348) (lf 6107389979)) (node (lf 103916399583387) (lf 1116985074618040360) (lf 103916399583387) (lf 103916399583387)) (node (lf 51133398294557) (lf 81370236452884) (lf 51133398294557) (lf 51133398294557)) (node (lf 3178761) (lf 801722102901522452) (lf 3178761) (lf 3178761)))) (node (node (node (lf 22541129293831) (lf 3342661) (lf 8117414160427787976742) (lf 22541129293831)) (node (lf 1384581) (lf 1134986279256424464) (lf 1384581) (lf 1384581)) (node (lf 129207314800843) (lf 8855274920576303972398) (lf 129207314800843) (lf 129207314800843)) (node (lf 1876165) (lf 1062970465587028060) (lf 1876165) (lf 1876165))) (node (node (lf 11745222795) (lf 3309933) (lf 9002893911361545863218) (lf 11745222795)) (node (lf 59927477723149) (lf 10200907800) (lf 59927477723149) (lf 59927477723149)) (node (lf 1744981) (lf 138551351017536) (lf 1744981) (lf 1744981)) (node (lf 62129856946281) (lf 8560136001704948105224) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1237015) (lf 927848736091652124) (lf 7453367414664683094076) (lf 1237015)) (node (lf 1098981675520901268) (lf 100066027552796) (lf 1098981675520901268) (lf 1098981675520901268)) (node (lf 48934106603545) (lf 9298140915524447191126) (lf 48934106603545) (lf 48934106603545)) (node (lf 8389615723) (lf 846753701128798220) (lf 8389615723) (lf 8389615723))) (node (node (lf 33537319477261) (lf 14631329882) (lf 8707908145663846449220) (lf 33537319477261)) (node (lf 68723570745373) (lf 9298239969427482083368) (lf 68723570745373) (lf 68723570745373)) (node (lf 16980353243) (lf 1062942977796333610) (lf 16980353243) (lf 16980353243)) (node (lf 3195157) (lf 8707691946493453205524) (lf 3195157) (lf 3195157))))) (node (node (node (node (lf 1597573) (lf 3227943) (lf 9002893894868871446548) (lf 1597573)) (node (lf 8117414157133615939732) (lf 1117012567442522202) (lf 972892974139195472) (lf 8117414157133615939732)) (node (lf 106115490054304) (lf 1080966172666970156) (lf 106115490054304) (lf 106115490054304)) (node (lf 12986944728738600452128) (lf 107757508788287) (lf 12986944728738600452128) (lf 12986944728738600452128))) (node (node (lf 756688309946753156) (lf 3195219) (lf 8707691958588081111082) (lf 756688309946753156)) (node (lf 1035927981531652230) (lf 7822284257551779889168) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 61028331806795) (lf 9298239972726016966702) (lf 61028331806795) (lf 61028331806795)) (node (lf 13282160193960349040680) (lf 6789068426640514777096) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 87970662170764) (lf 3375485) (lf 8707854092572713254962) (lf 87970662170764)) (node (lf 7583834159) (lf 8855274908481676066840) (lf 7583834159) (lf 7583834159)) (node (lf 64327135043605) (lf 117661971955796) (lf 64327135043605) (lf 64327135043605)) (node (lf 16309182643) (lf 8707836055084459556872) (lf 16309182643) (lf 16309182643))) (node (node (lf 31337759285257) (lf 548908) (lf 972880879511273532) (lf 31337759285257)) (node (lf 66524816023593) (lf 131951865233436) (lf 66524816023593) (lf 66524816023593)) (node (lf 123709622493337) (lf 909801897895477256) (lf 123709622493337) (lf 123709622493337)) (node (lf 16980484317) (lf 8560262104693537964044) (lf 16980484317) (lf 16980484317)))) (node (node (node (lf 10000343173) (lf 3326259) (lf 8117513229723985657876) (lf 10000343173)) (node (lf 1269911) (lf 9297843639466133225488) (lf 9003074072938827055186) (lf 1269911)) (node (lf 15369674949) (lf 15033172012) (lf 15369674949) (lf 15369674949)) (node (lf 106994141370981130044981282) (lf 1098987168514752575) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 13624500363) (lf 3490139) (lf 9002983978956046925866) (lf 13624500363)) (node (lf 128105521160359) (lf 8043735258429244735504) (lf 128105521160359) (lf 128105521160359)) (node (lf 1513271053890756686) (lf 8855392018564662329398) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 7449976939) (lf 6936741458422261956616) (lf 7449976939) (lf 7449976939))) (node (node (lf 12013723795) (lf 878287698908119056) (lf 7748515317645549535288) (lf 12013723795)) (node (lf 11289920815357025861650) (lf 138548666662936) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 134705007206597) (lf 136355548954736) (lf 134705007206597) (lf 134705007206597)) (node (lf 16712114389) (lf 7969660049559096819724) (lf 16712114389) (lf 16712114389))) (node (node (lf 119307817394313) (lf 963877534318641198) (lf 9003002003250161090620) (lf 119307817394313)) (node (lf 16711622825) (lf 9298167905236374257692) (lf 16711622825) (lf 16711622825)) (node (lf 121510733439131) (lf 990868890211549196) (lf 121510733439131) (lf 121510733439131)) (node (lf 2040001) (lf 7231889370199221420052) (lf 2040001) (lf 2040001)))) (node (node (node (lf 9597689991) (lf 3350935) (lf 8707664934791293583398) (lf 9597689991)) (node (lf 10805813393) (lf 8855193839290336739344) (lf 10805813393) (lf 10805813393)) (node (lf 1663051) (lf 1117012562409111596) (lf 1663051) (lf 1663051)) (node (lf 7852630117) (lf 134148203995216) (lf 7852630117) (lf 7852630117))) (node (node (lf 702640716170477700) (lf 3260771) (lf 8117414167024857743410) (lf 702640716170477700)) (node (lf 128654538793098) (lf 7084252369413516525592) (lf 128654538793098) (lf 128654538793098)) (node (lf 133605361361107) (lf 138550948364346) (lf 133605361361107) (lf 133605361361107)) (node (lf 13429788193594314358828) (lf 7748461248061741924360) (lf 13429788193594314358828) (lf 13429788193594314358828))) (node (node (lf 10268876947) (lf 963877532842246168) (lf 8707809059874974351416) (lf 10268876947)) (node (lf 2007219) (lf 864776894657429532) (lf 2007219) (lf 2007219)) (node (lf 119311441748167) (lf 8043744303011894837332) (lf 119311441748167) (lf 119311441748167)) (node (lf 13872496543863466033208) (lf 8560090967907697573900) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 14698127515) (lf 927848738104918074) (lf 1062957271447371844) (lf 14698127515)) (node (lf 103366643761306) (lf 7822203205952626606120) (lf 103366643761306) (lf 103366643761306)) (node (lf 68725987057693) (lf 990873288258060308) (lf 68725987057693) (lf 68725987057693)) (node (lf 3293449) (lf 8560090972305744085012) (lf 3293449) (lf 3293449)))) (node (node (node (lf 9740061023700435124228) (lf 3260743) (lf 7453367402570055188518) (lf 9740061023700435124228)) (node (lf 30239724199943) (lf 95667175669776) (lf 30239724199943) (lf 30239724199943)) (node (lf 13624713357) (lf 9150449847353957941294) (lf 13624713357) (lf 13624713357)) (node (lf 7047274567) (lf 1099008059235991647) (lf 7047274567) (lf 7047274567))) (node (node (lf 13892968591) (lf 3539315) (lf 7969903264829696196658) (lf 13892968591)) (node (lf 7449468967) (lf 1080947480969183256) (lf 7449468967) (lf 7449468967)) (node (lf 48933972369429) (lf 9298113881832055013440) (lf 48933972369429) (lf 48933972369429)) (node (lf 7584194665) (lf 7453367386077380771848) (lf 7584194665) (lf 7584194665))) (node (node (lf 5838675991) (lf 1008913529384468508) (lf 8117450201319434911804) (lf 5838675991)) (node (lf 93696104730989123407855638) (lf 9297978754052024352796) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 66526963769429) (lf 9150666042126304673878) (lf 66526963769429) (lf 66526963769429)) (node (lf 8255135803) (lf 9002857861673805905932) (lf 8255135803) (lf 8255135803))) (node (node (lf 51131384569869) (lf 16913031292) (lf 1098987168514834502) (lf 51131384569869)) (node (lf 12953559227) (lf 11677319212) (lf 12953559227) (lf 12953559227)) (node (lf 16980386013) (lf 1062947375842582578) (lf 16980386013) (lf 16980386013)) (node (lf 3326229) (lf 7453331363877431509012) (lf 3326229) (lf 3326229)))))) (node (node (node (node (node (lf 90117) (lf 3391773) (lf 8560136008302017871892) (lf 90117)) (node (lf 121506572230805) (lf 1135020368882270286) (lf 9003074066341757288518) (lf 121506572230805)) (node (lf 16980123837) (lf 1116988373152940076) (lf 16980123837) (lf 16980123837)) (node (lf 16980353181) (lf 972878680487878712) (lf 16980353181) (lf 16980353181))) (node (node (lf 92918464454791) (lf 3244363) (lf 990883183661285414) (lf 92918464454791)) (node (lf 88859811120682653817520134) (lf 9150368766067990708240) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 14832672909) (lf 136351119769646) (lf 14832672909) (lf 14832672909)) (node (lf 15638257863) (lf 6936606350433440595976) (lf 15638257863) (lf 15638257863))) (node (node (lf 18143082815497) (lf 3309941) (lf 990889780731052082) (lf 18143082815497)) (node (lf 11745443982) (lf 7895990173451506008088) (lf 11745443982) (lf 11745443982)) (node (lf 46734814781461) (lf 9298167925027583557696) (lf 46734814781461) (lf 46734814781461)) (node (lf 1990771) (lf 9002893888271801679880) (lf 1990771) (lf 1990771))) (node (node (lf 14429659287) (lf 878301994170105896) (lf 8117459208518689669180) (lf 14429659287)) (node (lf 101167352135830) (lf 105563585773596) (lf 101167352135830) (lf 101167352135830)) (node (lf 12691792317210438565912) (lf 9150666047623862812768) (lf 12691792317210438565912) (lf 12691792317210438565912)) (node (lf 68727329366109) (lf 8707745985290935238668) (lf 68727329366109) (lf 68727329366109)))) (node (node (node (lf 1597579) (lf 3195179) (lf 7748542319452104507412) (lf 1597579)) (node (lf 270359) (lf 1117024662070427760) (lf 1098997064119550032) (lf 270359)) (node (lf 680003) (lf 954868679756480556) (lf 680003) (lf 680003)) (node (lf 876645) (lf 1044942872669356095) (lf 876645) (lf 876645))) (node (node (lf 5033271307) (lf 3490133) (lf 7453367404769078444074) (lf 5033271307)) (node (lf 31338833174537) (lf 9298023783451228373008) (lf 31338833174537) (lf 31338833174537)) (node (lf 100949364644900102929432590) (lf 9297996782744185028662) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 136904835915945) (lf 8117233999950018412552) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 1812111379) (lf 3539325) (lf 7231970454783723536440) (lf 1812111379)) (node (lf 4362444817) (lf 8265006119719660945432) (lf 4362444817) (lf 4362444817)) (node (lf 121510330785989) (lf 138552693194836) (lf 121510330785989) (lf 121510330785989)) (node (lf 68727597867109) (lf 9003056017858387312648) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 84628054252200188107210760) (lf 123158389325868) (lf 7969939299124273365052) (lf 84628054252200188107210760)) (node (lf 12953526455) (lf 8043735265026314502172) (lf 12953526455) (lf 12953526455)) (node (lf 1117012018962530456) (lf 1044909887320743944) (lf 1117012018962530456) (lf 1117012018962530456)) (node (lf 1139544861982818492) (lf 9003074034455920082956) (lf 1139544861982818492) (lf 1139544861982818492)))) (node (node (node (lf 13221601413) (lf 3178809) (lf 8707836061681529323540) (lf 13221601413)) (node (lf 2214830105) (lf 7600761199080276983824) (lf 9003056064037875679324) (lf 2214830105)) (node (lf 12027664488512300269574) (lf 1008919572671741996) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 1925351) (lf 990902975072010314) (lf 1925351) (lf 1925351))) (node (node (lf 9887652990688889487364) (lf 3293533) (lf 7231952437086679138354) (lf 9887652990688889487364)) (node (lf 128105521160329) (lf 8265123208911926280208) (lf 128105521160329) (lf 128105521160329)) (node (lf 1728595) (lf 9298239977124063477814) (lf 1728595) (lf 1728595)) (node (lf 15906726091) (lf 7231925392399170682888) (lf 15906726091) (lf 15906726091))) (node (node (lf 7748434236364146507923) (lf 1008913528579162128) (lf 9002893914660080746552) (lf 7748434236364146507923)) (node (lf 16308986035) (lf 8855401009271242670104) (lf 16308986035) (lf 16308986035)) (node (lf 9003002018649834406036) (lf 9298113889528636407886) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 8121147479) (lf 6789149493632830849036) (lf 8121147479) (lf 8121147479))) (node (node (lf 7969822186296669536392) (lf 878307492667850806) (lf 8560181070686570725444) (lf 7969822186296669536392)) (node (lf 33539064487979) (lf 819747494782402600) (lf 33539064487979) (lf 33539064487979)) (node (lf 120960977551514) (lf 828743699524943892) (lf 120960977551514) (lf 120960977551514)) (node (lf 3162371) (lf 8560054943508725055508) (lf 3162371) (lf 3162371)))) (node (node (node (lf 13355835527) (lf 3522881) (lf 7969822193439333613606) (lf 13355835527)) (node (lf 15100813465) (lf 9664036880) (lf 15100813465) (lf 15100813465)) (node (lf 99740291233317385788735498) (lf 1117024657037197356) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 15638241477) (lf 1098993765584617535) (lf 15638241477) (lf 15638241477))) (node (node (lf 5301723143) (lf 3228009) (lf 7453367409167124955186) (lf 5301723143)) (node (lf 7315234859) (lf 9150287705672744402968) (lf 7315234859) (lf 7315234859)) (node (lf 133605092909203) (lf 9150666026733141884986) (lf 133605092909203) (lf 133605092909203)) (node (lf 7584211023) (lf 9002839845076273135624) (lf 7584211023) (lf 7584211023))) (node (node (lf 10537345173) (lf 1135014318682636312) (lf 9002983986652628320312) (lf 10537345173)) (node (lf 1515669) (lf 1080949679992438812) (lf 1515669) (lf 1515669)) (node (lf 972895731106496662) (lf 9298140914424935563348) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 136905641238713) (lf 7969822179145682452492) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 14698373275) (lf 1116999922454822970) (lf 8117540277710028996676) (lf 14698373275)) (node (lf 68723839311931) (lf 8855301938875533361192) (lf 68723839311931) (lf 68723839311931)) (node (lf 12839492374438441811996) (lf 828753597277077542) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 3195149) (lf 7305739396888977145876) (lf 3195149) (lf 3195149))))) (node (node (node (node (lf 90119) (lf 3359007) (lf 7453367392674450538516) (lf 90119)) (node (lf 103914654638221) (lf 981902379597906006) (lf 8117513259410799607882) (lf 103914654638221)) (node (lf 516155) (lf 1008906378532012076) (lf 516155) (lf 516155)) (node (lf 778327) (lf 891816086688284732) (lf 778327) (lf 778327))) (node (node (lf 92919001325701) (lf 3178833) (lf 9003056034351061729318) (lf 92919001325701)) (node (lf 100616656707719) (lf 8855256889685120040976) (lf 100616656707719) (lf 100616656707719)) (node (lf 120959836651660) (lf 8855392014166615818286) (lf 120959836651660) (lf 120959836651660)) (node (lf 1908841) (lf 7969624018563054534664) (lf 1908841) (lf 1908841))) (node (node (lf 44532435656713) (lf 3408249) (lf 8560235103986494619698) (lf 44532435656713)) (node (lf 4362461229) (lf 9297942723055982067736) (lf 4362461229) (lf 4362461229)) (node (lf 51133264076821) (lf 116562057658446) (lf 51133264076821) (lf 51133264076821)) (node (lf 7852679219) (lf 972852292208951304) (lf 7852679219) (lf 7852679219))) (node (node (lf 14429642887) (lf 981891932425502760) (lf 909830484191166524) (lf 14429642887)) (node (lf 35737953558569) (lf 8265006121918684200988) (lf 35737953558569) (lf 35737953558569)) (node (lf 123709622509781) (lf 630578720997998600) (lf 123709622509781) (lf 123709622509781)) (node (lf 14020088513050675347548) (lf 990868890010124300) (lf 14020088513050675347548) (lf 14020088513050675347548)))) (node (node (node (lf 872488965) (lf 3211569) (lf 945837291111841812) (lf 872488965)) (node (lf 778267) (lf 6715299469142098378768) (lf 1062977062656868432) (lf 778267)) (node (lf 1728707) (lf 1080969471201902636) (lf 1728707) (lf 1728707)) (node (lf 942183) (lf 909835982755938374) (lf 942183) (lf 942183))) (node (node (lf 9597722763) (lf 3490135) (lf 8707746001783609655338) (lf 9597722763)) (node (lf 7046897705) (lf 123154966773776) (lf 7046897705) (lf 7046897705)) (node (lf 13893189774) (lf 8855301946572114755638) (lf 13893189774) (lf 13893189774)) (node (lf 1117024664621465828) (lf 6789149491433807593480) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 3422773267) (lf 3441023) (lf 7748479288848530505784) (lf 3422773267)) (node (lf 7583834153) (lf 113259898847256) (lf 7583834153) (lf 7583834153)) (node (lf 117112149942421) (lf 123159932829786) (lf 117112149942421) (lf 117112149942421)) (node (lf 13724936103172250681428) (lf 6567707499954620760076) (lf 13724936103172250681428) (lf 13724936103172250681428))) (node (node (lf 119307280507017) (lf 138546786959395) (lf 9002956967253887303740) (lf 119307280507017)) (node (lf 106115288719529) (lf 8043744272225569259548) (lf 106115288719529) (lf 106115288719529)) (node (lf 51133398278219) (lf 765688908842614796) (lf 51133398278219) (lf 51133398278219)) (node (lf 14093861976347205419070) (lf 747678907372978196) (lf 14093861976347205419070) (lf 14093861976347205419070)))) (node (node (node (lf 1105927) (lf 3359035) (lf 9003001981259928535060) (lf 1105927)) (node (lf 2214797329) (lf 9150287701274697891856) (lf 2214797329) (lf 2214797329)) (node (lf 127008023109831) (lf 1080980466318344236) (lf 127008023109831) (lf 127008023109831)) (node (lf 1925315) (lf 1098989367538212938) (lf 1925315) (lf 1925315))) (node (node (lf 86321394720907) (lf 3440993) (lf 8560118010396182773810) (lf 86321394720907)) (node (lf 90068884478223274941366282) (lf 9150593946049359642640) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 102157552558725185994768402) (lf 8855301948771138011194) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 1941613) (lf 8117369107938839773192) (lf 1941613) (lf 1941613))) (node (node (lf 46731190542357) (lf 107212584615960) (lf 972878680488017976) (lf 46731190542357)) (node (lf 12685090995) (lf 9298167903037351002136) (lf 12685090995) (lf 12685090995)) (node (lf 1761367) (lf 9150548944137946316878) (lf 1761367) (lf 1761367)) (node (lf 2039929) (lf 6936741460621285212172) (lf 2039929) (lf 2039929))) (node (node (lf 3959660571) (lf 963877534855512118) (lf 8117477227315245695044) (lf 3959660571)) (node (lf 94905178124558541550665754) (lf 954855485616783400) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 68725987057755) (lf 882786897200971796) (lf 68725987057755) (lf 68725987057755)) (node (lf 3260675) (lf 7231925398996240449556) (lf 3260675) (lf 3260675)))) (node (node (node (lf 7305658333200028598407) (lf 3227973) (lf 9002839861568947552294) (lf 7305658333200028598407)) (node (lf 319523) (lf 1008885487811002384) (lf 319523) (lf 319523)) (node (lf 15772377291) (lf 8855256906177794457646) (lf 15772377291) (lf 15772377291)) (node (lf 1941733) (lf 1062968266563772504) (lf 1941733) (lf 1941733))) (node (node (lf 9731956871) (lf 3195245) (lf 8117450195821876772914) (lf 9731956871)) (node (lf 4094009357) (lf 783709901133545496) (lf 4094009357) (lf 4094009357)) (node (lf 8929188018558074372242) (lf 123158187999296) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 7449927727) (lf 7748479262460251439112) (lf 7449927727) (lf 7449927727))) (node (node (lf 10537312389) (lf 878301993364799516) (lf 9003056044246666379320) (lf 10537312389)) (node (lf 2007229) (lf 95667980976156) (lf 2007229) (lf 2007229)) (node (lf 1777753) (lf 9150666041026793046100) (lf 1777753) (lf 1777753)) (node (lf 136904835801273) (lf 9002839847275296391180) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 33537051025429) (lf 13826023502) (lf 8560280149878373056580) (lf 33537051025429)) (node (lf 35738221912093) (lf 131952670539816) (lf 35738221912093) (lf 35738221912093)) (node (lf 14832853205) (lf 1098969576328912934) (lf 14832853205) (lf 14832853205)) (node (lf 3326221) (lf 7969822183543728963604) (lf 3326221) (lf 3326221))))) (node (node (node (node (lf 1106053) (lf 3490079) (lf 8117450179329202356244) (lf 1106053)) (node (lf 121508719730829) (lf 1135024766928781398) (lf 9003002010946742485066) (lf 121508719730829)) (node (lf 4362575929) (lf 12482723884) (lf 4362575929) (lf 4362575929)) (node (lf 12986944728738600517712) (lf 1098981670956818492) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 756683911430455428) (lf 3293521) (lf 828755795293700138) (lf 756683911430455428)) (node (lf 1035927981531660455) (lf 8855274904083629555728) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 129757137633420) (lf 8855446057362144362542) (lf 129757137633420) (lf 129757137633420)) (node (lf 66528037642281) (lf 9002641686692668473352) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 720655664502898824) (lf 3539321) (lf 8707836078174203740210) (lf 720655664502898824)) (node (lf 3154452497) (lf 8855256894083166552088) (lf 3154452497) (lf 3154452497)) (node (lf 64327672045637) (lf 131955220676686) (lf 64327672045637) (lf 64327672045637)) (node (lf 111830139851395719213236274) (lf 1098953083654373384) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 13745439023113) (lf 95662008287276) (lf 8707773033276978577468) (lf 13745439023113)) (node (lf 66524279136297) (lf 116558702215196) (lf 66524279136297) (lf 66524279136297)) (node (lf 123709622509721) (lf 846751503112175624) (lf 123709622509721) (lf 123709622509721)) (node (lf 14020088509751603462204) (lf 8560235083095773691916) (lf 14020088509751603462204) (lf 14020088509751603462204)))) (node (node (node (lf 4630618117) (lf 3227955) (lf 1062930883168305172) (lf 4630618117)) (node (lf 1319067) (lf 8264825971336519286800) (lf 9003002015344788996178) (lf 1319067)) (node (lf 1459221259480481796) (lf 14227767340) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 876579) (lf 990900776048754758) (lf 876579) (lf 876579))) (node (node (lf 11476787339) (lf 3277145) (lf 1044928579018293290) (lf 11476787339)) (node (lf 11342766217) (lf 7896134284241535614992) (lf 11342766217) (lf 11342766217)) (node (lf 53331750412305) (lf 123157516910646) (lf 53331750412305) (lf 53331750412305)) (node (lf 1117024664621465768) (lf 8560036922513145774088) (lf 1117024664621465768) (lf 1117024664621465768))) (node (node (lf 10403094675) (lf 1597475) (lf 8707709980683172020280) (lf 10403094675)) (node (lf 11216124835160998084624) (lf 123155503644696) (lf 11216124835160998084624) (lf 11216124835160998084624)) (node (lf 134704738771141) (lf 131956428636256) (lf 134704738771141) (lf 134704738771141)) (node (lf 16443662549) (lf 7453151215494289850380) (lf 16443662549) (lf 16443662549))) (node (node (lf 119307280490633) (lf 13087653934) (lf 9002983988851651575868) (lf 119307280490633)) (node (lf 12953526425) (lf 9298140883638609985564) (lf 12953526425) (lf 12953526425)) (node (lf 104576584825608357357961242) (lf 76972189941772) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 2072769) (lf 9002758786880050085908) (lf 2072769) (lf 2072769)))) (node (node (node (lf 4764803079) (lf 3522875) (lf 6789203551122010554406) (lf 4764803079)) (node (lf 6509830161) (lf 7084306408210998558736) (lf 6509830161) (lf 6509830161)) (node (lf 1035941177349128326) (lf 1117010363385823276) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 7315726437) (lf 127550328922192) (lf 7315726437) (lf 7315726437))) (node (node (lf 9731940485) (lf 3162467) (lf 7453331380370105925682) (lf 9731940485)) (node (lf 129204361715851) (lf 9298275985030361579536) (lf 129204361715851) (lf 129204361715851)) (node (lf 120410953392339) (lf 123157785346106) (lf 120410953392339) (lf 120410953392339)) (node (lf 13429734148749317144620) (lf 6936804508817045258248) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 10182981046450943836164) (lf 878307490654584856) (lf 1098979471933440056) (lf 10182981046450943836164)) (node (lf 12685041813) (lf 756690502258327580) (lf 12685041813) (lf 12685041813)) (node (lf 103366625961301253300994070) (lf 9298167932724164952142) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 66528305946681) (lf 8707628891700623392780) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 10537361555) (lf 1116999922186387510) (lf 972885277557784644) (lf 10537361555)) (node (lf 846779546229620890) (lf 1134999473395957800) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 68725718605853) (lf 945837291984273428) (lf 68725718605853) (lf 68725718605853)) (node (lf 3211529) (lf 7748434233061047418900) (lf 3211529) (lf 3211529)))) (node (node (node (lf 22541666230281) (lf 3162439) (lf 8560136018197622521894) (lf 22541666230281)) (node (lf 1876137) (lf 6715398548333900709904) (lf 1876137) (lf 1876137)) (node (lf 8634058124478159274122) (lf 105564793733166) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1892455) (lf 1098999263142862940) (lf 1892455) (lf 1892455))) (node (node (lf 13892706443) (lf 3342701) (lf 7969885250431186681906) (lf 13892706443)) (node (lf 1433647) (lf 963853888912719896) (lf 1433647) (lf 1433647)) (node (lf 51133264076883) (lf 7896134310629814681664) (lf 51133264076883) (lf 51133264076883)) (node (lf 62129856946257) (lf 8707709954294892953608) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 1677910035) (lf 954870333855924252) (lf 882808886426894396) (lf 1677910035)) (node (lf 1499191) (lf 8043600157037493141532) (lf 1499191) (lf 1499191)) (node (lf 66526963769431) (lf 8855446079352376918102) (lf 66526963769431) (lf 66526963769431)) (node (lf 8389615707) (lf 7969840193544191967244) (lf 8389615707) (lf 8389615707))) (node (node (lf 33537050976269) (lf 15033983072) (lf 9003056050843736145988) (lf 33537050976269)) (node (lf 11658900736126696767532) (lf 819750793317302316) (lf 11658900736126696767532) (lf 11658900736126696767532)) (node (lf 14832853149) (lf 882803389875388466) (lf 14832853149) (lf 14832853149)) (node (lf 3227925) (lf 9002839851673342902292) (lf 3227925) (lf 3227925))))) (node (node (node (node (lf 1138823) (lf 3260711) (lf 7748524305053594992660) (lf 1138823)) (node (lf 8117414157133615939724) (lf 1135026965952036954) (lf 990907372917112912) (lf 8117414157133615939724)) (node (lf 1597507) (lf 1116994970222805036) (lf 1597507) (lf 1597507)) (node (lf 12986944728738332016672) (lf 107758515519556) (lf 12986944728738332016672) (lf 12986944728738332016672))) (node (node (lf 1138699) (lf 3227987) (lf 7231970447087142141994) (lf 1138699)) (node (lf 1384489) (lf 8043645186436697161744) (lf 1384489) (lf 1384489)) (node (lf 61028331806791) (lf 9298276001523035996206) (lf 61028331806791) (lf 61028331806791)) (node (lf 13282196222757368004648) (lf 6936642379230459625480) (lf 13282196222757368004648) (lf 13282196222757368004648))) (node (node (lf 87970662170760) (lf 3391869) (lf 9003001997752602951730) (lf 87970662170760)) (node (lf 7583686673) (lf 9150422813661565763608) (lf 7583686673) (lf 7583686673)) (node (lf 102762089264516544363790356) (lf 119860995244116) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 134156727763122) (lf 9002983960264349253640) (lf 134156727763122) (lf 134156727763122))) (node (node (lf 48929945329673) (lf 1597484) (lf 990895278289190972) (lf 48929945329673)) (node (lf 66524816023577) (lf 136349911810076) (lf 66524816023577) (lf 66524816023577)) (node (lf 136903762026649) (lf 74773166686216) (lf 136903762026649) (lf 136903762026649)) (node (lf 16980484285) (lf 9002983962463372509196) (lf 16980484285) (lf 16980484285)))) (node (node (node (lf 1122437) (lf 3359031) (lf 8560235087493820203028) (lf 1122437)) (node (lf 1269903) (lf 702640709660016656) (lf 8707908156658962727000) (lf 1269903)) (node (lf 14295801989) (lf 16107044908) (lf 14295801989) (lf 14295801989)) (node (lf 1892581) (lf 1098987168514957382) (lf 1892581) (lf 1892581))) (node (node (lf 7453250302387237781643) (lf 3178845) (lf 9003001993354556440618) (lf 7453250302387237781643)) (node (lf 128104447402121) (lf 8265096187314162008080) (lf 128104447402121) (lf 128104447402121)) (node (lf 1513262256791076880) (lf 8043744286519220420662) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 8255283307) (lf 7231889363602151653384) (lf 8255283307) (lf 8255283307))) (node (node (lf 14161207443) (lf 107212047745040) (lf 7969876246530466807864) (lf 14161207443)) (node (lf 12550856883) (lf 7896134288639582126104) (lf 12550856883) (lf 12550856883)) (node (lf 121510330671253) (lf 138554572243056) (lf 121510330671253) (lf 121510330671253)) (node (lf 16980549845) (lf 8117234002149041668108) (lf 16980549845) (lf 16980549845))) (node (node (lf 119309428007049) (lf 981891932828155950) (lf 8707908141265799938108) (lf 119309428007049)) (node (lf 16711622809) (lf 9150666010240467468316) (lf 16711622809) (lf 16711622809)) (node (lf 121510733373595) (lf 1044912086343999500) (lf 121510733373595) (lf 121510733373595)) (node (lf 1974497) (lf 7453250299084138692628) (lf 1974497) (lf 1974497)))) (node (node (node (lf 10134560903) (lf 3375425) (lf 9002812839971183280166) (lf 10134560903)) (node (lf 12953329821) (lf 783705503087034384) (lf 12953329821) (lf 12953329821)) (node (lf 12175328519692063694914) (lf 1135026961187029036) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 7315693637) (lf 972892974609006674) (lf 7315693637) (lf 7315693637))) (node (node (lf 1171471) (lf 3309923) (lf 8560136024794692288562) (lf 1171471)) (node (lf 128655344099466) (lf 85772107743256) (lf 128655344099466) (lf 128655344099466)) (node (lf 120410819158163) (lf 8043744288718243676218) (lf 120410819158163) (lf 120410819158163)) (node (lf 16175177963) (lf 7969822176946659196936) (lf 16175177963) (lf 16175177963))) (node (node (lf 10537312403) (lf 981891931351760920) (lf 9002956965054864048184) (lf 10537312403)) (node (lf 16443138197) (lf 10469343260) (lf 16443138197) (lf 16443138197)) (node (lf 119311441748119) (lf 8265105231896812109908) (lf 119311441748119) (lf 119311441748119)) (node (lf 13872496543862660726840) (lf 8707664920497642422284) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 12550627475) (lf 963877535123947578) (lf 1098986069003206724) (lf 12550627475)) (node (lf 102816283967642) (lf 8855220874082240544808) (lf 102816283967642) (lf 102816283967642)) (node (lf 68725718556701) (lf 1044916484390510612) (lf 68725718556701) (lf 68725718556701)) (node (lf 3326217) (lf 8707664924895688933396) (lf 3326217) (lf 3326217)))) (node (node (node (lf 9740061028098481635332) (lf 3293511) (lf 7969876236634862157862) (lf 9740061028098481635332)) (node (lf 56628540137479) (lf 7822203192758487072784) (lf 56628540137479) (lf 56628540137479)) (node (lf 15906611403) (lf 9298023799943902789678) (lf 15906611403) (lf 15906611403)) (node (lf 7047274535) (lf 5460866824533992112136) (lf 7047274535) (lf 7047274535))) (node (node (lf 1187857) (lf 3178869) (lf 8707773027779420438578) (lf 1187857)) (node (lf 61026049777679) (lf 1116976278525018136) (lf 61026049777679) (lf 61026049777679)) (node (lf 51132995625029) (lf 8043744292016778559552) (lf 51132995625029) (lf 51132995625029)) (node (lf 7584194641) (lf 882780299124572168) (lf 7584194641) (lf 7584194641))) (node (node (lf 5838921751) (lf 1080971123422527516) (lf 8560172059089269456956) (lf 5838921751)) (node (lf 93696104730989123407757334) (lf 102265050841116) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 53332287332377) (lf 8855446081551400173658) (lf 53332287332377) (lf 53332287332377)) (node (lf 2072701) (lf 882782498147827724) (lf 2072701) (lf 2072701))) (node (node (lf 85837127537679366701088780) (lf 954876383787122766) (lf 8117513257211776352326) (lf 85837127537679366701088780)) (node (lf 106115557187741) (lf 954858784151683116) (lf 106115557187741) (lf 106115557187741)) (node (lf 15101304989) (lf 1098976173398679602) (lf 15101304989) (lf 15101304989)) (node (lf 3375385) (lf 846758099175309332) (lf 3375385) (lf 3375385)))))) (node (node (node (node (node (lf 155653) (lf 3440925) (lf 8707709960891962720276) (lf 155653)) (node (lf 103914386186381) (lf 963886881576763476) (lf 972888576092667978) (lf 103914386186381)) (node (lf 16980091037) (lf 1135002771930857516) (lf 16980091037) (lf 16980091037)) (node (lf 9298167940976811344028) (lf 1044936275599810616) (lf 9298167940976811344028) (lf 9298167940976811344028))) (node (node (lf 92919001325703) (lf 3260747) (lf 8560262118987189125158) (lf 92919001325703)) (node (lf 100617059377319) (lf 9297942718657935556624) (lf 100617059377319) (lf 100617059377319)) (node (lf 15906414733) (lf 138550143057966) (lf 15906414733) (lf 15906414733)) (node (lf 15638257831) (lf 7231754255613330292744) (lf 15638257831) (lf 15638257831))) (node (node (lf 1140957193) (lf 3342709) (lf 1044932977064804402) (lf 1140957193)) (node (lf 11745411214) (lf 8264925054926368129048) (lf 11745411214) (lf 11745411214)) (node (lf 64327135158293) (lf 9150666030031676768320) (lf 64327135158293) (lf 64327135158293)) (node (lf 7986913395) (lf 8707773004689676255240) (lf 7986913395) (lf 7986913395))) (node (node (lf 12282159251) (lf 11274616867) (lf 8560181066288524214332) (lf 12282159251)) (node (lf 101167352037526) (lf 7600923335263932383260) (lf 101167352037526) (lf 101167352037526)) (node (lf 103972048137830297584173080) (lf 9298240000213807661152) (lf 103972048137830297584173080) (lf 103972048137830297584173080)) (node (lf 68727329366077) (lf 9002893890470824935436) (lf 68727329366077) (lf 68727329366077)))) (node (node (node (lf 1597587) (lf 3244331) (lf 8117477200926966628372) (lf 1597587)) (node (lf 778273) (lf 1135043458626453624) (lf 1044956066809086032) (lf 778273)) (node (lf 1614019) (lf 963875879145439276) (lf 1614019) (lf 1614019)) (node (lf 942181) (lf 1044942872669577284) (lf 942181) (lf 942181))) (node (node (lf 5033287691) (lf 3359063) (lf 882798990822244394) (lf 5033287691)) (node (lf 57728185999399) (lf 113259361976336) (lf 57728185999399) (lf 57728185999399)) (node (lf 113813078204559) (lf 105565330604086) (lf 113813078204559) (lf 113813078204559)) (node (lf 132506789388457) (lf 8559955857719852957704) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 3422724115) (lf 3359103) (lf 7305757431078695960632) (lf 3422724115)) (node (lf 7583834157) (lf 8855301930079440338968) (lf 7583834157) (lf 7583834157)) (node (lf 134705007206611) (lf 119861129461846) (lf 134705007206611) (lf 134705007206611)) (node (lf 68727597867093) (lf 9003074032256896827400) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 84122774184073) (lf 131948912074796) (lf 8117513251714218213436) (lf 84122774184073)) (node (lf 12416639145) (lf 8265096193911231774748) (lf 12416639145) (lf 12416639145)) (node (lf 1117015867454570648) (lf 1062924286098661384) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 1007735) (lf 6789149498030877360148) (lf 1007735) (lf 1007735)))) (node (node (node (lf 1220741) (lf 3277113) (lf 9002983966861419020308) (lf 1220741)) (node (lf 2214830097) (lf 8043483056850111528976) (lf 9003074078436385194076) (lf 2214830097)) (node (lf 12027736546106338197510) (lf 1080977167783411756) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1990887) (lf 1044946171204460618) (lf 1990887) (lf 1990887))) (node (node (lf 9887652997286160605194) (lf 3318163) (lf 7748461271151486107698) (lf 9887652997286160605194)) (node (lf 1044936279962468488) (lf 9150566924451595370512) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 50033618231379) (lf 105565599039546) (lf 50033618231379) (lf 50033618231379)) (node (lf 15906726059) (lf 801715505831755784) (lf 15906726059) (lf 15906726059))) (node (node (lf 1220629) (lf 1135014318145765392) (lf 7969885253729721565240) (lf 1220629)) (node (lf 16308920467) (lf 8265123213309972791320) (lf 16308920467) (lf 16308920467)) (node (lf 9002984002601856041108) (lf 8043744299713359953998) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 8121147447) (lf 6936723446222775697420) (lf 8121147447) (lf 8121147447))) (node (node (lf 7969822190145161576584) (lf 13087719478) (lf 8707755023276515573828) (lf 7969822190145161576584)) (node (lf 33539064487963) (lf 837761893560320040) (lf 33539064487963) (lf 33539064487963)) (node (lf 120410617757850) (lf 846758098034458644) (lf 120410617757850) (lf 120410617757850)) (node (lf 3187075) (lf 8707628896098669903892) (lf 3187075) (lf 3187075)))) (node (node (node (lf 11208417415) (lf 3547567) (lf 8117396146029278461990) (lf 11208417415)) (node (lf 12953329809) (lf 927820693310373904) (lf 12953329809) (lf 12953329809)) (node (lf 14698537163) (lf 1135039055815114796) (lf 14698537163) (lf 14698537163)) (node (lf 1908965) (lf 1098993765584724050) (lf 1908965) (lf 1908965))) (node (node (lf 5301985295) (lf 3309929) (lf 882803388868755506) (lf 5301985295)) (node (lf 33538124898317) (lf 9297861658262689251352) (lf 33538124898317) (lf 33538124898317)) (node (lf 133605361344659) (lf 113262583201856) (lf 133605361344659) (lf 133605361344659)) (node (lf 7584210991) (lf 7231970428395444469768) (lf 7584210991) (lf 7584210991))) (node (node (lf 117108525703317) (lf 878294296783290396) (lf 8707854095871248138296) (lf 117108525703317)) (node (lf 2007225) (lf 1116978477548273692) (lf 2007225) (lf 2007225)) (node (lf 118761685926038) (lf 8855446078252865290324) (lf 118761685926038) (lf 118761685926038)) (node (lf 16712016089) (lf 8117396131735627300876) (lf 16712016089) (lf 16712016089))) (node (node (lf 8043618171440365453450) (lf 1135014320964337722) (lf 8560262135479863541828) (lf 8043618171440365453450)) (node (lf 33539064438813) (lf 9150449844055423057960) (lf 33539064438813) (lf 33539064438813)) (node (lf 123709890978005) (lf 882796792805621798) (lf 123709890978005) (lf 123709890978005)) (node (lf 3244301) (lf 7453313349478921994260) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 155655) (lf 3408159) (lf 882786896194338836) (lf 155655)) (node (lf 103914386137229) (lf 1008923977362178134) (lf 9002956974950468698186) (lf 103914386137229)) (node (lf 516151) (lf 1080963973643681836) (lf 516151) (lf 516151)) (node (lf 778319) (lf 103360469008444) (lf 778319) (lf 778319))) (node (node (lf 92919001391241) (lf 3211601) (lf 7231925411090868355114) (lf 92919001391241)) (node (lf 127005875314855) (lf 9150404794865009737744) (lf 127005875314855) (lf 127005875314855)) (node (lf 129755929673868) (lf 8265105211006091182126) (lf 129755929673868) (lf 129755929673868)) (node (lf 66528037642343) (lf 8117197971152999383048) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 5435957257) (lf 3424633) (lf 8707809056576439468082) (lf 5435957257)) (node (lf 3154485265) (lf 6863008534118911098904) (lf 3154485265) (lf 3154485265)) (node (lf 64327403610181) (lf 117661569302606) (lf 64327403610181) (lf 64327403610181)) (node (lf 7986896979) (lf 990866690986868744) (lf 7986896979) (lf 7986896979))) (node (node (lf 14429905047) (lf 1008913530189774888) (lf 7969903270327254335548) (lf 14429905047)) (node (lf 35737953558553) (lf 8855301932278463594524) (lf 35737953558553) (lf 35737953558553)) (node (lf 136903762043093) (lf 666607518017028104) (lf 136903762043093) (lf 136903762043093)) (node (lf 14020088513050675347516) (lf 1044912086343876620) (lf 14020088513050675347516) (lf 14020088513050675347516)))) (node (node (node (lf 1409359877) (lf 3244337) (lf 972858889278717972) (lf 1409359877)) (node (lf 188431) (lf 7084234350616960499728) (lf 1099005860212703312) (lf 188431)) (node (lf 1613893) (lf 1116998268757737516) (lf 1613893) (lf 1613893)) (node (lf 843843) (lf 108858027147334) (lf 843843) (lf 843843))) (node (node (lf 10403029131) (lf 3178841) (lf 9002893906963499352106) (lf 10403029131)) (node (lf 7046766601) (lf 131951059927056) (lf 7046766601) (lf 7046766601)) (node (lf 13893157006) (lf 9298023804341949300790) (lf 13893157006) (lf 13893157006)) (node (lf 9150666052579048063144) (lf 6936723444023752441864) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 5570256915) (lf 3506559) (lf 7969840217733447778360) (lf 5570256915)) (node (lf 7583637521) (lf 116558433779736) (lf 7583637521) (lf 7583637521)) (node (lf 121510599237829) (lf 131956025983066) (lf 121510599237829) (lf 121510599237829)) (node (lf 13724918087124272316500) (lf 6789068428839538032652) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 88520954912905) (lf 138546787147820) (lf 8117540273311982485564) (lf 88520954912905)) (node (lf 106115288719513) (lf 8265105201110486532124) (lf 106115288719513) (lf 106115288719513)) (node (lf 67626072694859) (lf 882782499154460684) (lf 67626072694859) (lf 67626072694859)) (node (lf 2072825) (lf 7969741118750436147220) (lf 2072825) (lf 2072825)))) (node (node (node (lf 1006706695) (lf 3391803) (lf 8707908119275567382548) (lf 1006706695)) (node (lf 4362346521) (lf 9297861653864642740240) (lf 4362346521) (lf 4362346521)) (node (lf 118211393151111) (lf 1117009263874179116) (lf 118211393151111) (lf 118211393151111)) (node (lf 1990851) (lf 115455096930384) (lf 1990851) (lf 1990851))) (node (node (lf 9731940491) (lf 3490145) (lf 8707691962986127622194) (lf 9731940491)) (node (lf 90068884532266470469812234) (lf 9298167898639304491024) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 102158438002440724053245970) (lf 9150449853951027707962) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 68727060930605) (lf 8560090965708674318344) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 10182728842672787832836) (lf 878297595049787416) (lf 990893079265935416) (lf 10182728842672787832836)) (node (lf 1515699) (lf 9150666008041444212760) (lf 1515699) (lf 1515699)) (node (lf 48934106587207) (lf 9298122896727891165262) (lf 48934106587207) (lf 48934106587207)) (node (lf 66528440393833) (lf 765688907835981836) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 6107144219) (lf 981891933365026870) (lf 8560199085085080240196) (lf 6107144219)) (node (lf 94905178124558541550600218) (lf 1008898681950535720) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 53332555816989) (lf 891794096455729172) (lf 53332555816989) (lf 53332555816989)) (node (lf 3285391) (lf 7305712375291212873748) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1122313) (lf 3260741) (lf 7231970444888118886438) (lf 1122313)) (node (lf 352291) (lf 1080943082922672144) (lf 352291) (lf 352291)) (node (lf 14698504331) (lf 9150404811357684154414) (lf 14698504331) (lf 14698504331)) (node (lf 16443547845) (lf 1098997064119607384) (lf 16443547845) (lf 16443547845))) (node (node (lf 11745239183) (lf 3244397) (lf 8560172053591711318066) (lf 11745239183)) (node (lf 7315365933) (lf 819738698689380376) (lf 7315365933) (lf 7315365933)) (node (lf 8929206032956583854226) (lf 131954281152576) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 7449731119) (lf 7969840191345168711688) (lf 7449731119) (lf 7449731119))) (node (node (lf 14295474325) (lf 878304192388087836) (lf 9003074058645175894072) (lf 14295474325)) (node (lf 16443220117) (lf 7822203199355556839452) (lf 16443220117) (lf 16443220117)) (node (lf 53332287348821) (lf 8265123247394833252438) (lf 53332287348821) (lf 53332287348821)) (node (lf 1121530463204868280) (lf 7305757406889440149516) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 18143888187405) (lf 14228676692) (lf 8707854102468317904964) (lf 18143888187405)) (node (lf 68723839311917) (lf 136350717116456) (lf 68723839311917) (lf 68723839311917)) (node (lf 139103053766869) (lf 882798991828877354) (lf 139103053766869) (lf 139103053766869)) (node (lf 3244303) (lf 8117396136133673811988) (lf 3244303) (lf 3244303))))) (node (node (node (node (lf 1138821) (lf 3522847) (lf 8560172037099036901396) (lf 1138821)) (node (lf 6936696433977169445004) (lf 1008926176385433690) (lf 9003056054142271029322) (lf 6936696433977169445004)) (node (lf 11806208975238779568160) (lf 954865381221548076) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 106389051217826615441096736) (lf 891820484734795844) (lf 106389051217826615441096736) (lf 106389051217826615441096736))) (node (node (lf 756688309476966532) (lf 3342673) (lf 7969822195638356869162) (lf 756688309476966532)) (node (lf 1035923583082487942) (lf 9297996761853464100880) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 1695823) (lf 9150593962542034059310) (lf 1695823) (lf 1695823)) (node (lf 13282196226605860044900) (lf 6124985639985762959368) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 720655664502898824) (lf 3187075) (lf 9002983983354093436978) (lf 720655664502898824)) (node (lf 7583686697) (lf 7084387477402337886232) (lf 7583686697) (lf 7583686697)) (node (lf 51132995510293) (lf 136353267253326) (lf 51132995510293) (lf 51132995510293)) (node (lf 16443662547) (lf 8707809033486695284744) (lf 16443662547) (lf 16443662547))) (node (node (lf 31337759301653) (lf 107214061027372) (lf 9002920938456868274236) (lf 31337759301653)) (node (lf 66524279136281) (lf 119857237147676) (lf 66524279136281) (lf 66524279136281)) (node (lf 136903762043033) (lf 882780300131205128) (lf 136903762043033) (lf 136903762043033)) (node (lf 16980549869) (lf 9002956940865608237068) (lf 16980549869) (lf 16980549869)))) (node (node (node (lf 4630683653) (lf 3277107) (lf 1098959680724140052) (lf 4630683653)) (node (lf 1319063) (lf 8855121781696298680336) (lf 8707908153360427843666) (lf 1319063)) (node (lf 11953940565910645915652) (lf 14362001452) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 942147) (lf 1044943972181205062) (lf 942147) (lf 942147))) (node (node (lf 11476885643) (lf 3359067) (lf 8560262121186212380714) (lf 11476885643)) (node (lf 15637749927) (lf 9150512881256066826256) (lf 15637749927) (lf 15637749927)) (node (lf 62127843434513) (lf 131953610063926) (lf 62127843434513) (lf 62127843434513)) (node (lf 1117024664621449384) (lf 6567806576947399835656) (lf 1117024664621449384) (lf 1117024664621449384))) (node (node (lf 12013707411) (lf 136352529055779) (lf 9002857885863061717048) (lf 12013707411)) (node (lf 1466419) (lf 131951596797976) (lf 1466419) (lf 1466419)) (node (lf 119311307415701) (lf 136354475212896) (lf 119311307415701) (lf 119311307415701)) (node (lf 16980582645) (lf 666609716033650700) (lf 16980582645) (lf 16980582645))) (node (node (lf 119309428007061) (lf 927848737299611694) (lf 8560280145480326545468) (lf 119309428007061)) (node (lf 16711688377) (lf 8855446047466539712540) (lf 16711688377) (lf 16711688377)) (node (lf 104576584825608357357895706) (lf 945832893937762316) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 2040049) (lf 6789167512429386874900) (lf 2040049) (lf 2040049)))) (node (node (node (lf 4764852231) (lf 3244349) (lf 7231925408891845099558) (lf 4764852231)) (node (lf 6510092321) (lf 92368640737296) (lf 6510092321) (lf 6510092321)) (node (lf 1035945575395639430) (lf 1008926169741606956) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7852597349) (lf 129749620613200) (lf 7852597349) (lf 7852597349))) (node (node (lf 10537279629) (lf 3195235) (lf 846774591849726002) (lf 10537279629)) (node (lf 102266259726474) (lf 702645107706527768) (lf 102266259726474) (lf 102266259726474)) (node (lf 133605092925651) (lf 131953878499386) (lf 133605092925651) (lf 133605092925651)) (node (lf 13429788193594314407980) (lf 7231952413996934955016) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 10182981046451145187332) (lf 13087473688) (lf 7969939296925250109496) (lf 10182981046451145187332)) (node (lf 16443220147) (lf 92369446043676) (lf 16443220147) (lf 16443220147)) (node (lf 103367511432038939215151126) (lf 9150666037728258162766) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 66527500640313) (lf 9002776796880513089548) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 10537361547) (lf 1135014320695902262) (lf 990899676335702084) (lf 10537361547)) (node (lf 103366643826858) (lf 7084333443002902364200) (lf 103366643826858) (lf 103366643826858)) (node (lf 68725987057749) (lf 972858889748545556) (lf 68725987057749) (lf 68725987057749)) (node (lf 3227913) (lf 7969795161945964691476) (lf 3227913) (lf 3227913)))) (node (node (node (lf 79790579942186610048679940) (lf 3211591) (lf 8707709970787567370278) (lf 79790579942186610048679940)) (node (lf 15302197380) (lf 6862972500923845558288) (lf 15302197380) (lf 15302197380)) (node (lf 14832722117) (lf 7822284274044454305838) (lf 14832722117) (lf 14832722117)) (node (lf 7449944167) (lf 1062977062656868447) (lf 7449944167) (lf 7449944167))) (node (node (lf 11745222791) (lf 3285391) (lf 8707755013380910923826) (lf 11745222791)) (node (lf 3154468903) (lf 981868287690637336) (lf 3154468903) (lf 3154468903)) (node (lf 48933972369477) (lf 8855365002464456196160) (lf 48933972369477) (lf 48933972369477)) (node (lf 7584211049) (lf 9002857859474782650376) (lf 7584211049) (lf 7584211049))) (node (node (lf 1677910023) (lf 963877533110681628) (lf 7748515319844572790844) (lf 1677910023)) (node (lf 31339772796967) (lf 8855256896282189807644) (lf 31339772796967) (lf 31339772796967)) (node (lf 53332287348761) (lf 9150593984532266614870) (lf 53332287348761) (lf 53332287348761)) (node (lf 8389615675) (lf 8560136003903971360780) (lf 8389615675) (lf 8389615675))) (node (node (lf 51129237020685) (lf 16107724912) (lf 9003074065242245660740) (lf 51129237020685)) (node (lf 11658900734477227884572) (lf 837765192095219756) (lf 11658900734477227884572) (lf 11658900734477227884572)) (node (lf 139103053766813) (lf 97862910869554) (lf 139103053766813) (lf 139103053766813)) (node (lf 3277077) (lf 7231970434992514236436) (lf 3277077) (lf 3277077))))) (node (node (node (node (lf 1204359) (lf 3309863) (lf 8117459186528457113620) (lf 1204359)) (node (lf 8117414155484147122316) (lf 1080987068958376032) (lf 1098993765584617552) (lf 8117414155484147122316)) (node (lf 565315) (lf 1135009369000722476) (lf 565315) (lf 565315)) (node (lf 15101305049) (lf 945863680263340100) (lf 15101305049) (lf 15101305049))) (node (node (lf 1006739467) (lf 3277139) (lf 8117414162626811232298) (lf 1006739467)) (node (lf 3825541159) (lf 8265006115321614434320) (lf 3825541159) (lf 3825541159)) (node (lf 44535523106831) (lf 102266795671606) (lf 44535523106831) (lf 44535523106831)) (node (lf 13282196226605860044840) (lf 7231790284410349322248) (lf 13282196226605860044840) (lf 13282196226605860044840))) (node (node (lf 87970662154376) (lf 3416479) (lf 8707908135768241799218) (lf 87970662154376)) (node (lf 4362444841) (lf 9297996766251510611992) (lf 4362444841) (lf 4362444841)) (node (lf 121510599237843) (lf 123159530176596) (lf 121510599237843) (lf 121510599237843)) (node (lf 2007157) (lf 8707854069482969071624) (lf 2007157) (lf 2007157))) (node (node (lf 48932092846101) (lf 116561319460908) (lf 1044938474622943292) (lf 48932092846101)) (node (lf 66524279021593) (lf 138548935098396) (lf 66524279021593) (lf 66524279021593)) (node (lf 1117015867454570708) (lf 945830694914506760) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 16980353213) (lf 8560280119092047478796) (lf 16980353213) (lf 16980353213)))) (node (node (node (lf 13221568645) (lf 3424567) (lf 9002956945263654748180) (lf 13221568645)) (node (lf 1237135) (lf 6420169578360718196752) (lf 9003056061838852423768) (lf 1237135)) (node (lf 1026937276495052932) (lf 16643981356) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1925349) (lf 111057050402890) (lf 1925349) (lf 1925349))) (node (node (lf 1155085) (lf 3195229) (lf 8707908131370195288106) (lf 1155085)) (node (lf 12416524425) (lf 9298113855443775946768) (lf 12416524425) (lf 12416524425)) (node (lf 1513271052884099088) (lf 9298140897932261146678) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 7315742795) (lf 9002776794681489833992) (lf 7315742795) (lf 7315742795))) (node (node (lf 12013756563) (lf 13087408144) (lf 8117450199120411656248) (lf 12013756563)) (node (lf 12282388627) (lf 8855364980474223640600) (lf 12282388627) (lf 12282388627)) (node (lf 134704470204565) (lf 138555109113976) (lf 134704470204565) (lf 134704470204565)) (node (lf 16443547861) (lf 8559955859918876213260) (lf 16443547861) (lf 16443547861))) (node (node (lf 6789122479188201341064) (lf 1008913530592428078) (lf 9003056046445689634876) (lf 6789122479188201341064)) (node (lf 106115288604825) (lf 9298239962830412316700) (lf 106115288604825) (lf 106115288604825)) (node (lf 120960977617098) (lf 1062926485121916940) (lf 120960977617098) (lf 120960977617098)) (node (lf 1974465) (lf 765693305882492948) (lf 1974465) (lf 1974465)))) (node (node (node (lf 11208302727) (lf 3408193) (lf 6936804525309719674918) (lf 11208302727)) (node (lf 15100813469) (lf 819734300642869264) (lf 15100813469) (lf 15100813469)) (node (lf 12175256455500754599946) (lf 1080987063388209196) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 7852564549) (lf 990907373118521426) (lf 7852564549) (lf 7852564549))) (node (node (lf 3154255887) (lf 3342691) (lf 8707709977384637136946) (lf 3154255887)) (node (lf 1053944579064422538) (lf 8043483061248158040088) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 133604958691475) (lf 8855419042361449857082) (lf 133604958691475) (lf 133604958691475)) (node (lf 16175177957) (lf 8117396129536604045320) (lf 16175177957) (lf 16175177957))) (node (node (lf 117108525670547) (lf 1008913529116033048) (lf 8117540271112959230008) (lf 117108525670547)) (node (lf 1548473) (lf 954848888547016732) (lf 1548473) (lf 1548473)) (node (lf 119311441649815) (lf 8855401042256591503444) (lf 119311441649815) (lf 119311441649815)) (node (lf 16712114393) (lf 9002812825677532119052) (lf 16712114393) (lf 16712114393))) (node (node (lf 14698111123) (lf 981891933633462330) (lf 7969939303522319876164) (lf 14698111123)) (node (lf 1548349) (lf 9297996775047603634216) (lf 1548349) (lf 1548349)) (node (lf 12839492374438441861204) (lf 1062930883168428052) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 3391755) (lf 9002812830075578630164) (lf 3391755) (lf 3391755)))) (node (node (node (lf 9740061028098951421958) (lf 3342663) (lf 8560172046994641551398) (lf 9740061028098951421958)) (node (lf 88858040197222780681601030) (lf 8043564121643404345360) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 14832722061) (lf 119858445107246) (lf 14832722061) (lf 14832722061)) (node (lf 7449927751) (lf 6272523563778688778248) (lf 7449927751) (lf 7449927751))) (node (node (lf 9346855575561) (lf 3195253) (lf 9002920932959310135346) (lf 9346855575561)) (node (lf 96218744414351) (lf 1134990677302935576) (lf 96218744414351) (lf 96218744414351)) (node (lf 64327672045651) (lf 8265105220901695832128) (lf 64327672045651) (lf 64327672045651)) (node (lf 7584161873) (lf 8117450172732132589576) (lf 7584161873) (lf 7584161873))) (node (node (lf 10268893331) (lf 1116999920441557020) (lf 8707746011679214305340) (lf 10268893331)) (node (lf 101717107957927) (lf 8264979100320919928860) (lf 101717107957927) (lf 101717107957927)) (node (lf 66526426865689) (lf 9150593986731289870426) (lf 66526426865689) (lf 66526426865689)) (node (lf 68727732084845) (lf 7748515293456293724172) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 85837127663781805736280084) (lf 963883583041880142) (lf 9002956972751445442630) (lf 85837127663781805736280084)) (node (lf 12685107357) (lf 981880382318559276) (lf 12685107357) (lf 12685107357)) (node (lf 16980353237) (lf 882806688410271800) (lf 16980353237) (lf 16980353237)) (node (lf 3408153) (lf 7748479269057321205780) (lf 3408153) (lf 3408153)))))) (node (node (node (node (node (lf 286725) (lf 3490077) (lf 9002857866071852417044) (lf 286725)) (node (lf 88521223348365) (lf 1008922877850550356) (lf 990902974870585418) (lf 88521223348365)) (node (lf 1135012671898730652) (lf 864791188308672556) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 794719) (lf 1098979471933562936) (lf 794719) (lf 794719))) (node (node (lf 84122371432581) (lf 3342667) (lf 8707836071577133973542) (lf 84122371432581)) (node (lf 96218610196615) (lf 7084369458605781860368) (lf 96218610196615) (lf 96218610196615)) (node (lf 15906611341) (lf 8043735274921919152174) (lf 15906611341) (lf 15906611341)) (node (lf 15503777959) (lf 630578719991365640) (lf 15503777959) (lf 15503777959))) (node (node (lf 44531361882121) (lf 3252619) (lf 1062947375842721842) (lf 44531361882121)) (node (lf 96218677297294) (lf 8855220865286147522584) (lf 96218677297294) (lf 96218677297294)) (node (lf 51133264076869) (lf 9298239982621621616704) (lf 51133264076869) (lf 51133264076869)) (node (lf 8255348851) (lf 9002920909869565952008) (lf 8255348851) (lf 8255348851))) (node (node (lf 14429642899) (lf 927848736896958504) (lf 8707755018878469062716) (lf 14429642899)) (node (lf 100617260679318) (lf 7822284264148849655836) (lf 100617260679318) (lf 100617260679318)) (node (lf 12691900403601495457816) (lf 9298276029010826690656) (lf 12691900403601495457816) (lf 12691900403601495457816)) (node (lf 68727329235005) (lf 945832893065330700) (lf 68727329235005) (lf 68727329235005)))) (node (node (node (lf 873778601320824964) (lf 3309867) (lf 8560199058696801173524) (lf 873778601320824964)) (node (lf 221207) (lf 684626311150501904) (lf 1062970465587003472) (lf 221207)) (node (lf 1630403) (lf 981890277923356716) (lf 1630403) (lf 1630403)) (node (lf 827459) (lf 1062957271447494724) (lf 827459) (lf 827459))) (node (node (lf 5033517067) (lf 3408215) (lf 8117450191423830261802) (lf 5033517067)) (node (lf 57727112241161) (lf 116557896908816) (lf 57727112241161) (lf 57727112241161)) (node (lf 13893189830) (lf 8043645207327418089526) (lf 13893189830) (lf 13893189830)) (node (lf 136904835899561) (lf 8707529810309797806088) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 5570207763) (lf 3383707) (lf 7453331383668640809016) (lf 5570207763)) (node (lf 7583670289) (lf 9150449835259330035736) (lf 7583670289) (lf 7583670289)) (node (lf 121510330785941) (lf 123159664394326) (lf 121510330785941) (lf 121510330785941)) (node (lf 112434676557187077582389332) (lf 6124985642184786214924) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 119307280507029) (lf 131954482479148) (lf 8560235109484052758588) (lf 119307280507029)) (node (lf 12416639129) (lf 8855392004271011168284) (lf 12416639129) (lf 12416639129)) (node (lf 1117015867454554264) (lf 1098953083654496264) (lf 1117015867454554264) (lf 1117015867454554264)) (node (lf 1007711) (lf 6936723450620822208532) (lf 1007711) (lf 1007711)))) (node (node (node (lf 13221666949) (lf 3309881) (lf 8560280123490093989908) (lf 13221666949)) (node (lf 4362346525) (lf 8264843985735028801552) (lf 9003074085033454960744) (lf 4362346525)) (node (lf 12027736550504384708614) (lf 963886874261880876) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1892547) (lf 1062960569982378058) (lf 1892547) (lf 1892547))) (node (node (lf 9887652997285959254020) (lf 3375457) (lf 7969822200036403380274) (lf 9887652997285959254020)) (node (lf 1400875) (lf 9298140877041540218896) (lf 1400875) (lf 1400875)) (node (lf 63228026216531) (lf 7600923351756606799930) (lf 63228026216531) (lf 63228026216531)) (node (lf 15772246187) (lf 7748434226463977652232) (lf 15772246187) (lf 15772246187))) (node (node (lf 15944596496403) (lf 878287699444989976) (lf 7969903268128231079992) (lf 15944596496403)) (node (lf 133602945163411) (lf 9298140881439586730008) (lf 133602945163411) (lf 133602945163411)) (node (lf 9003002017000365523092) (lf 8265105228598277226574) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 7986798647) (lf 7969741114352389636108) (lf 7986798647) (lf 7986798647))) (node (node (lf 7969822190145161560200) (lf 927848737836482614) (lf 9002902928456405270596) (lf 7969822190145161560200)) (node (lf 67624059232307) (lf 864783491727196200) (lf 67624059232307) (lf 67624059232307)) (node (lf 1810525) (lf 846758100181942292) (lf 1810525) (lf 1810525)) (node (lf 3219847) (lf 9002776801278559600660) (lf 3219847) (lf 3219847)))) (node (node (node (lf 13355901063) (lf 3178821) (lf 8560118003799113007142) (lf 13355901063)) (node (lf 15100813457) (lf 963849490866208784) (lf 15100813457) (lf 15100813457)) (node (lf 15772278987) (lf 100067235512366) (lf 15772278987) (lf 15772278987)) (node (lf 16443613413) (lf 990910671653404760) (lf 16443613413) (lf 16443613413))) (node (node (lf 81605370723237347941498886) (lf 3342697) (lf 7748515314347014651954) (lf 81605370723237347941498886)) (node (lf 59927477723179) (lf 756688303235072024) (lf 59927477723179) (lf 59927477723179)) (node (lf 8929206034056162730178) (lf 116561118134336) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 7449960527) (lf 7453331357280361742344) (lf 7449960527) (lf 7449960527))) (node (node (lf 10268876933) (lf 107212853051420) (lf 9003002001051137835064) (lf 10268876933)) (node (lf 16443187349) (lf 1134992876326191132) (lf 16443187349) (lf 16443187349)) (node (lf 118761685827734) (lf 9150593983432754987092) (lf 118761685827734) (lf 118761685827734)) (node (lf 16712016057) (lf 8560117989505461846028) (lf 16712016057) (lf 16712016057))) (node (node (lf 1286173) (lf 13087801408) (lf 8707836088069808390212) (lf 1286173)) (node (lf 68723570860077) (lf 116559507521576) (lf 68723570860077) (lf 68723570860077)) (node (lf 15101305051) (lf 91265841102886) (lf 15101305051) (lf 15101305051)) (node (lf 3260685) (lf 828743700665794580) (lf 3260685) (lf 3260685))))) (node (node (node (node (lf 155659) (lf 3440927) (lf 7748515297854340235284) (lf 155659)) (node (lf 121506572181645) (lf 1080981571400237142) (lf 9002983996548232970314) (lf 121506572181645)) (node (lf 516143) (lf 1116992771199516716) (lf 516143) (lf 516143)) (node (lf 1843297) (lf 1062952873400721468) (lf 1843297) (lf 1843297))) (node (node (lf 6198790635083801870468) (lf 3244369) (lf 9002812842170206535722) (lf 6198790635083801870468)) (node (lf 100617059360903) (lf 7084387473004291375120) (lf 100617059360903) (lf 100617059360903)) (node (lf 129757137682572) (lf 9150548926545760272430) (lf 129757137682572) (lf 129757137682572)) (node (lf 66527500754985) (lf 8559919828922833928200) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 79724190736521) (lf 3449251) (lf 9002956961756329164850) (lf 79724190736521)) (node (lf 7583686701) (lf 100065759117336) (lf 7583686701) (lf 7583686701)) (node (lf 48933972254741) (lf 119860592590926) (lf 48933972254741) (lf 48933972254741)) (node (lf 8255332403) (lf 1044909887320621064) (lf 8255332403) (lf 8255332403))) (node (node (lf 7896026202252887867526) (lf 1080971124227833896) (lf 8117477222917199183932) (lf 7896026202252887867526)) (node (lf 66524816023607) (lf 9150449837458353291292) (lf 66524816023607) (lf 66524816023607)) (node (lf 119311441764505) (lf 747672311309844488) (lf 119311441764505) (lf 119311441764505)) (node (lf 14020088513050675216444) (lf 1062926485121794060) (lf 14020088513050675216444) (lf 14020088513050675216444)))) (node (node (node (lf 4630585349) (lf 3326257) (lf 990873288056635412) (lf 4630585349)) (node (lf 778263) (lf 83572547584016) (lf 1099008059235991632) (lf 778263)) (node (lf 1459221260487139394) (lf 1135012667535654956) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 942187) (lf 945864779774967878) (lf 942187) (lf 942187))) (node (node (lf 11476770955) (lf 3211609) (lf 972870983906623530) (lf 11476770955)) (node (lf 57728185999369) (lf 136349106503696) (lf 57728185999369) (lf 57728185999369)) (node (lf 113813011087502) (lf 116560447045686) (lf 113813011087502) (lf 113813011087502)) (node (lf 1080992019110461608) (lf 7231871349203642138632) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 5570453523) (lf 3539327) (lf 8117414170323392626744) (lf 5570453523)) (node (lf 7583834129) (lf 117657945423896) (lf 7583834129) (lf 7583834129)) (node (lf 134705007239381) (lf 136354072559706) (lf 134705007239381) (lf 134705007239381)) (node (lf 13724936101522781798484) (lf 6936642381429482881036) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 119307817394325) (lf 878301994572759086) (lf 8560262131081817030716) (lf 119307817394325)) (node (lf 101717107875993) (lf 8265123215508996046876) (lf 101717107875993) (lf 101717107875993)) (node (lf 50033349713947) (lf 891789698409218060) (lf 50033349713947) (lf 50033349713947)) (node (lf 2072817) (lf 8560036929110215540756) (lf 2072817) (lf 2072817)))) (node (node (node (lf 1543577607) (lf 3440955) (lf 9003056024455457079316) (lf 1543577607)) (node (lf 6509830169) (lf 756683905188560912) (lf 6509830169) (lf 6509830169)) (node (lf 1035945575865442498) (lf 1135023662652096556) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 1089999768121016514) (lf 118753631862864) (lf 1089999768121016514) (lf 1089999768121016514))) (node (node (lf 10537246859) (lf 3514795) (lf 9002839868166017318962) (lf 10537246859)) (node (lf 102816082649227) (lf 9150666003643397701648) (lf 102816082649227) (lf 102816082649227)) (node (lf 102158438020455122562727954) (lf 117660227125306) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 13429788193594314408036) (lf 8707664918298619166728) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 10182981046451145187346) (lf 878301993096364056) (lf 1044936275599687736) (lf 10182981046451145187346)) (node (lf 12416606357) (lf 9298239960631389061144) (lf 12416606357) (lf 12416606357)) (node (lf 65426781003847) (lf 8265123242996786741326) (lf 65426781003847) (lf 65426781003847)) (node (lf 66528306077785) (lf 7969759128750899150860) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 3959644171) (lf 1008913531129298998) (lf 8707773037675025088580) (lf 3959644171)) (node (lf 103916399648939) (lf 1080956277062205480) (lf 103916399648939) (lf 103916399648939)) (node (lf 68725718605909) (lf 909808494965243924) (lf 68725718605909) (lf 68725718605909)) (node (lf 3350935) (lf 7453286327881157722132) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13745036271623) (lf 3293509) (lf 846767994779959334) (lf 13745036271623)) (node (lf 417827) (lf 1116971880478507024) (lf 417827) (lf 417827)) (node (lf 15772246155) (lf 7084387489496965791790) (lf 15772246155) (lf 15772246155)) (node (lf 2007269) (lf 1044956066809110620) (lf 2007269) (lf 2007269))) (node (node (lf 13892722831) (lf 3260781) (lf 8707746006181656166450) (lf 13892722831)) (node (lf 7315234829) (lf 864774695634173976) (lf 7315234829) (lf 7315234829)) (node (lf 8929206034056095482002) (lf 136352327729216) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 1974385) (lf 8117414143935113560072) (lf 1974385) (lf 1974385))) (node (node (lf 7822122132367603810436) (lf 13087506460) (lf 7305793462074738245692) (lf 7822122132367603810436)) (node (lf 2007189) (lf 8855220867485170778140) (lf 2007189) (lf 2007189)) (node (lf 66526426882133) (lf 9150566962934502342742) (lf 66526426882133) (lf 66526426882133)) (node (lf 8389615731) (lf 7453331359479384997900) (lf 8389615731) (lf 8389615731))) (node (node (lf 33537319477269) (lf 14362894422) (lf 9003002007648207601732) (lf 33537319477269)) (node (lf 68723839311901) (lf 138549740404776) (lf 68723839311901) (lf 68723839311901)) (node (lf 121510733455517) (lf 93464864358442) (lf 121510733455517) (lf 121510733455517)) (node (lf 3178773) (lf 8560117993903508357140) (lf 3178773) (lf 3178773))))) (node (node (node (node (lf 1204357) (lf 3162407) (lf 8707745989688981749780) (lf 1204357)) (node (lf 8117288054694580748428) (lf 1080983770423492698) (lf 9003074068540780544074) (lf 8117288054694580748428)) (node (lf 12953559225) (lf 1008908577555300396) (lf 12953559225) (lf 12953559225)) (node (lf 12986944728738600517664) (lf 909834883244310596) (lf 12986944728738600517664) (lf 12986944728738600517664))) (node (node (lf 756688309946753158) (lf 3162451) (lf 8117396148228301717546) (lf 756688309946753158)) (node (lf 1035927981128999046) (lf 105562780467216) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 44535523139655) (lf 9150666020136072118318) (lf 44535523139655) (lf 44535523139655)) (node (lf 108807751488355205487820840) (lf 6567707497755597504520) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 79724123619464) (lf 3219847) (lf 8560280139982768406578) (lf 79724123619464)) (node (lf 4362461201) (lf 8043618169236979400728) (lf 4362461201) (lf 4362461201)) (node (lf 64327672045589) (lf 138552290541646) (lf 64327672045589) (lf 64327672045589)) (node (lf 16443662515) (lf 9002956938666584981512) (lf 16443662515) (lf 16443662515))) (node (node (lf 18143619751945) (lf 107214597963820) (lf 945859281344397372) (lf 18143619751945)) (node (lf 35737953443865) (lf 123155772080156) (lf 35737953443865) (lf 35737953443865)) (node (lf 136904298930389) (lf 891787499385962504) (lf 136904298930389) (lf 136904298930389)) (node (lf 16980549853) (lf 8117540246923703418892) (lf 16980549853) (lf 16980549853)))) (node (node (node (lf 9463472261) (lf 3309875) (lf 7969939277134040809492) (lf 9463472261)) (node (lf 1319055) (lf 9150269686876188377104) (lf 9003056058540317540434) (lf 1319055)) (node (lf 11953940565910645915652) (lf 14630469676) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 942115) (lf 1062958370959122502) (lf 942115) (lf 942115))) (node (node (lf 13624369291) (lf 3391835) (lf 8707836073776157229098) (lf 13624369291)) (node (lf 101716168335497) (lf 9298086833846011674640) (lf 101716168335497) (lf 101716168335497)) (node (lf 62128917192721) (lf 136351656640566) (lf 62128917192721) (lf 62128917192721)) (node (lf 1925227) (lf 6789167505832317108232) (lf 1925227) (lf 1925227))) (node (node (lf 14161191059) (lf 878285499884830736) (lf 882806687403638840) (lf 14161191059)) (node (lf 11289920813158002606098) (lf 136349643374616) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 134704738771093) (lf 138553498501216) (lf 134704738771093) (lf 134704738771093)) (node (lf 16712114405) (lf 7748299120674179547148) (lf 16712114405) (lf 16712114405))) (node (node (lf 101715631349897) (lf 954870335063883822) (lf 8707854098070271393852) (lf 101715631349897)) (node (lf 12416524441) (lf 9150593952646429409308) (lf 12416524441) (lf 12416524441)) (node (lf 121510733439179) (lf 972854491702034444) (lf 121510733439179) (lf 121510733439179)) (node (lf 2040033) (lf 6936741465019331723284) (lf 2040033) (lf 2040033)))) (node (node (node (lf 4765048839) (lf 3326269) (lf 7969795171841569341478) (lf 4765048839)) (node (lf 10805813401) (lf 7822176171160722800656) (lf 10805813401) (lf 10805813401)) (node (lf 8486466157489704943750) (lf 1080983764853276716) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7047258181) (lf 134148203872319) (lf 7047258181) (lf 7047258181))) (node (node (lf 10537246853) (lf 3228003) (lf 7748479285549995622450) (lf 10537246853)) (node (lf 128655344124075) (lf 6715317487938654404632) (lf 128655344124075) (lf 128655344124075)) (node (lf 118211795902611) (lf 136351925076026) (lf 118211795902611) (lf 118211795902611)) (node (lf 13429788191944845590572) (lf 828737103596027912) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 86321931657363) (lf 927848735823216664) (lf 8117513249515194957880) (lf 86321931657363)) (node (lf 1466517) (lf 783712100156801052) (lf 1466517) (lf 1466517)) (node (lf 103367511432038939215052822) (lf 9298239990318203011150) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 13872496543863466164312) (lf 7231925394598193938444) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 12550643867) (lf 13087752250) (lf 1044942872669454404) (lf 12550643867)) (node (lf 103366643826842) (lf 95668786282536) (lf 103366643826842) (lf 103366643826842)) (node (lf 53332555767837) (lf 990873288056496148) (lf 53332555767837) (lf 53332555767837)) (node (lf 3260681) (lf 8117369114535909539860) (lf 3260681) (lf 3260681)))) (node (node (node (lf 9739988966106397196292) (lf 3227975) (lf 9002857875967457067046) (lf 9739988966106397196292)) (node (lf 1368103) (lf 7084333429808762830864) (lf 1368103) (lf 1368103)) (node (lf 15906463941) (lf 8855301942174068244526) (lf 15906463941) (lf 15906463941)) (node (lf 7986815079) (lf 1099005860212703327) (lf 7986815079) (lf 7986815079))) (node (node (lf 13892706439) (lf 3482023) (lf 9002902918560800620594) (lf 13892706439)) (node (lf 3154468879) (lf 1008889885857513496) (lf 3154468879) (lf 3154468879)) (node (lf 64327403610195) (lf 9298086860234290741312) (lf 64327403610195) (lf 64327403610195)) (node (lf 62129722695761) (lf 7305793433487435923464) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 3691192343) (lf 981891931620196380) (lf 7969876248729490063420) (lf 3691192343)) (node (lf 65424767508519) (lf 9150404801462079504412) (lf 65424767508519) (lf 65424767508519)) (node (lf 66526426882073) (lf 9298167937122211463254) (lf 66526426882073) (lf 66526426882073)) (node (lf 8255266907) (lf 8707709956493916209164) (lf 8255266907) (lf 8255266907))) (node (node (lf 51131384569877) (lf 16644595832) (lf 9002920943954426413126) (lf 51131384569877)) (node (lf 11658900736126696652828) (lf 864786790262095916) (lf 11658900736126696652828) (lf 11658900736126696652828)) (node (lf 15101305045) (lf 1044932977064665138) (lf 15101305045) (lf 15101305045)) (node (lf 3293461) (lf 7305757411287486660628) (lf 3293461) (lf 3293461))))) (node (node (node (node (lf 1597575) (lf 3326247) (lf 9002902902068126203924) (lf 1597575)) (node (lf 8117414157133615890572) (lf 1117015865977405536) (lf 1044953867785797712) (lf 8117414157133615890572)) (node (lf 581699) (lf 12885426220) (lf 581699) (lf 581699)) (node (lf 123709823844512) (lf 972885278027612228) (lf 123709823844512) (lf 123709823844512))) (node (node (lf 1812045835) (lf 3293523) (lf 8707709972986590625834) (lf 1812045835)) (node (lf 2751782921) (lf 8855301925681393827856) (lf 2751782921) (lf 2751782921)) (node (lf 61028197556295) (lf 8043618185729653817398) (lf 61028197556295) (lf 61028197556295)) (node (lf 13282196226605860028456) (lf 666607517010395144) (lf 13282196226605860028456) (lf 13282196226605860028456))) (node (node (lf 1204243) (lf 3441021) (lf 9003056040948131495986) (lf 1204243)) (node (lf 3020234769) (lf 105563317338136) (lf 3020234769) (lf 3020234769)) (node (lf 119311307530437) (lf 131955623329876) (lf 119311307530437) (lf 119311307530437)) (node (lf 68727597867123) (lf 9003001974662858768392) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 48932092846089) (lf 117660831105068) (lf 1062952873400860732) (lf 48932092846089)) (node (lf 11511056563710617518104) (lf 8265069172313467502620) (lf 11511056563710617518104) (lf 11511056563710617518104)) (node (lf 1008925627905638552) (lf 972852292678778888) (lf 1008925627905638552) (lf 1008925627905638552)) (node (lf 139104664527069) (lf 8707908114877520871436) (lf 139104664527069) (lf 139104664527069)))) (node (node (node (lf 10000375941) (lf 3506487) (lf 8117540251321749930004) (lf 10000375941)) (node (lf 87971266216078) (lf 7084252365015470014480) (lf 9003074076237361938520) (lf 87971266216078)) (node (lf 1630279) (lf 16912449580) (lf 1630279) (lf 1630279)) (node (lf 1990885) (lf 945866978798223434) (lf 1990885) (lf 1990885))) (node (node (lf 24740957921293) (lf 3244381) (lf 9003056036550084984874) (lf 24740957921293)) (node (lf 15637881001) (lf 8265105194513416765456) (lf 15637881001) (lf 15637881001)) (node (lf 12396716473473078771728) (lf 8855446061760190873654) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 7315742763) (lf 6789203534629336137736) (lf 7315742763) (lf 7315742763))) (node (node (lf 14161240211) (lf 954870333050617872) (lf 8560172056890246201400) (lf 14161240211)) (node (lf 16308953267) (lf 8855392002071987912728) (lf 16308953267) (lf 16308953267)) (node (lf 9003002018649834406084) (lf 7896161339924160348238) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 9298276040563618513108) (lf 8707529812508821061644) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 7969714099905612644488) (lf 1080971124630487086) (lf 9003074060844199149628) (lf 7969714099905612644488)) (node (lf 9150449853405433495704) (lf 9298275991627431346204) (lf 9150449853405433495704) (lf 9150449853405433495704)) (node (lf 990912328639266970) (lf 1098955282677751820) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 1843393) (lf 7969759133148945661972) (lf 1843393) (lf 1843393)))) (node (node (node (lf 13355786375) (lf 3440961) (lf 7231952430489609371686) (lf 13355786375)) (node (lf 10805780625) (lf 837748699420786704) (lf 10805780625) (lf 10805780625)) (node (lf 12175328513094792527882) (lf 1117015860944044076) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 15906709733) (lf 1044950569250971730) (lf 15906709733) (lf 15906709733))) (node (node (lf 5301739535) (lf 3178857) (lf 9002857882564526833714) (lf 5301739535)) (node (lf 4094009387) (lf 8264843990133075312664) (lf 4094009387) (lf 4094009387)) (node (lf 133605361377491) (lf 9150593969139103825978) (lf 133605361377491) (lf 133605361377491)) (node (lf 16980517101) (lf 8560117987306438590472) (lf 16980517101) (lf 16980517101))) (node (node (lf 14295408787) (lf 1080971123154092056) (lf 8560262128882793775160) (lf 14295408787)) (node (lf 12685090965) (lf 981870486713892892) (lf 12685090965) (lf 12685090965)) (node (lf 118211661586583) (lf 8265123246295321624660) (lf 118211661586583) (lf 118211661586583)) (node (lf 16712114361) (lf 6936804511016068513804) (lf 16712114361) (lf 16712114361))) (node (node (lf 12550627467) (lf 1008913531397734458) (lf 8560235113882099269700) (lf 12550627467)) (node (lf 35738222026797) (lf 105564391079976) (lf 35738222026797) (lf 35738222026797)) (node (lf 12839366271999406669852) (lf 1098959680724262932) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 3457291) (lf 6936804515414115024916) (lf 3457291) (lf 3457291)))) (node (node (node (lf 9740061028098951421956) (lf 3162443) (lf 8707745999584586399782) (lf 9740061028098951421956)) (node (lf 88859811120685952419553314) (lf 8264925050528321617936) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 15906463885) (lf 123156980039726) (lf 15906463885) (lf 15906463885)) (node (lf 7986798663) (lf 6567671468958578475016) (lf 7986798663) (lf 7986798663))) (node (node (lf 1140973581) (lf 3228021) (lf 945853783786258482) (lf 1140973581)) (node (lf 96218677297294) (lf 6715398552731947221016) (lf 96218677297294) (lf 96218677297294)) (node (lf 51132995624981) (lf 9150566950839874437184) (lf 51132995624981) (lf 51132995624981)) (node (lf 16175177961) (lf 8560172030501967134728) (lf 16175177961) (lf 16175177961))) (node (node (lf 10268893319) (lf 1135014318951071772) (lf 9002893916859104002108) (lf 10268893319)) (node (lf 828762948696850582) (lf 8855274910680699322396) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 66526963769369) (lf 9298167939321234718810) (lf 66526963769369) (lf 66526963769369)) (node (lf 68727732019293) (lf 7969876222341210996748) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 85837127663781805736280076) (lf 1008919579315667022) (lf 9003002008747719229510) (lf 85837127663781805736280076)) (node (lf 16980091067) (lf 1008901980485435436) (lf 16980091067) (lf 16980091067)) (node (lf 14832803997) (lf 891813887665029176) (lf 14832803997) (lf 14832803997)) (node (lf 3424537) (lf 7969840197942238478356) (lf 3424537) (lf 3424537)))))))
set_option maxRecDepth 524288 in
private def p32705 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4254337916310fe18bc95f92c78cd619bc8b1887f0e16431c317916105c6194496446378cde458c43f870b218e18dc31a862f0c5619ac9639160a5931b5c3c292e6a58f00cc974835105e244b2960c6410c7e13c428092c690ff4b24410866f22c61944338913b2576219c3e2887f228e02e405890951ec600cc17492c0a5771074219842f006613c47b180ad257521fe35e88210ce244ec20e809b003619bc8b1865110fe234c22f849525ee451433c8639257e09b497a9095225a1e1405786d705e23d8a97bc6410c76114a97ac26f06a2431a95fc41d0136008432886410c7e23a447687c50f9221fc4358461085e16a42788501257d4bce31c92f191d2245446952ef88421af431c52ed8e121c2c8aa8141218d4bae3c185170e5d4a6607d8090a4eb1bdc439c6bd0da5208641086410076009c338913b0cde458c32888731ec600cc93a9299083a4ae421b8feb0a0204dc8aa52998cd64584320803b004e047c8b186510c7a219c43587c50f9220c4476929906a2431c137870b06720f0416d909525bf1afc17486d2a53319ac8b09163225a4a64968c7850da949d633586f922c1227613081c090e72084320803b004e19ac8b08873225a4a6437c866b22c219bc8b187850ce244ec3289275113a1b5294cd12d0cd60bb48b0489d8ce244ec20e803b0cde458c32888eb11da1f1c3e488e110d6227495c808f02b23faa93ad1610f0a1074087811102620bb47f5803525a24b923fac86d0f9a1fd40a9487380762084320802710e63fac08f86712276107433591610cde458c328863d2572219c43586f90f8a1f2441888ed06a24b4486386d304de1c2c19c82e307820b6c84a489d85360acc34c867b20c521ce96e820d0262043c06c482190e619ac8b08821225a19c489d803506d23faa410c05d20c60a84328866f22c6012c02e906300be451433c801d10e6227484a82e70d7e1e1441087c524e9208617386bf000609ac31f8817104220c414182cd24f60dcc1e08349218d2276439805d20c6016c02c80130cde458c31e86710cd644ec8b08033006a3d8c7f582d905e64a6406c8201040e08fa439c05d20c6016c02c80130cde458c328863d0ce244ec335916125be42544398f6305b20b6c179889d225a4bac11f81d701324a6607d82a125314bae3c2805f228a0174831826b0cf2107c02580130222036410384331fd6219c435886d0a321f143e487cd25a2205c47689010d9e0a043498730913b016c02c801325ba0f4411f487380ba418c338913b0cd6458402f91450cf2107c02586510866219c3e28873088a125417786510cd64584219886b0f9223b4135866f22c6190431e92e90c5e1af48a38473113a44b43c286d50dee452a44ec86d0f9a19ac8b0865106d22272974c6510866219c3e288d30cd6458431c92e50e161e1486392e786a244b296fc671227619ac8b086bf00be451420f866f22c6194496f912d05ce1e14972c4330dae4b8e43592e1920e23b296fc05d20c619c489d866b22c21afc02f914504d6107c32882e325be3d8c050843310ce1f1441082f505954b7e02e906300b6016400e80130c824b7411f820501b249741508bc8a5bb082c08880d8a5b719c489d52d985ea425244ec89d1fd54b5e3c2872ea5ab1be434c52c3a586208244ec89d0a2e14148ae85b722a9227644e890125621cbc969c78322b94b4635e91470a3218c4317847d257245744368783259f1f34480872ea59b06341c152cb85d24b263359160a58f45542db84eca58b21fc961c91510cd4b0633591610d7e19c489d841d0cca457c219886b0f9223b495e52bf89da455295ec6f90da54aee20e92b91fd6008400a842f0866144c019802f22ba3d8c76d820f015605bc0d6c1ad034a08fa95cc65d006a146421b52b78a0a049c0a952b5831a1592959c2490462185c4058927118d4ac62d485b722aa108c3848127099d4abe47a87f4a55b21fc48a87e0a55705e43a192a983461d6c953c801119e2442952c2370609242620681770e8a0dec3ad883b124e242204cc0af01b1025e04c8013012d1b663b286aa8dab1b6431186d4a5471af436b52a1a542401c1b28fdea5430dac1ae8ff2a53f0dac1a88fdca5331be432982ed0f0a0cc4415882d0f8e1f2447588e30da218a434c4133800e001494c4131826604c411f529d9062245447d5291a522205a94dc4ab172149e6004800324f14a663858336903f06041d381bc8f9f1f3c40f487b918a21ea937d26f10414a5e48a887ea52b1f144395293800e000433d8280a4f7001c002927aa523245446f528f922a2082946c87511014a2e00380030d7e0b2a944c7850dad4a1e0c1823e90931f3c42452858d7e1af485152838f9a2272940c009000249fe33c8444a4fb1f1c470527b87861c2c19c48358f9a20d243ac7c710e949e635e845ea4ef220c483889aa4eb23a436b52738dae49c643f926f922a23a2936c6650ce219ac8f8526b8a6a499a934c915102d499e212843c904b20cc48388248317061c0c58026a4cb06240c28026a4c705fc0be8026a4c301a414b525f9096249c48c525d81060224013525b85de0b8484f52598dfa1bec8b45257846a08e410d5255884e10a4257525383ae0f5a928c6fb0dfa46ea927c6fb0dfa4472032c06100ca08fa926c4f50a0e40e2925c41d0a1e10c2924c2550829) (ReplayFast.packedGroup 6 0x225a3d5c92f0f55236e49487aa91b324b43d548d792561eaa46ac9250f551c4e47c87128c73236431c48d391ae18e240ac8d50c71204e46986389023237431c480f91b618e2118c8130461202e40882308fdb205411847df901e08c23eec80b0461039e3f680e681531f7405447cb8fbe02a2008c7cb00211f0e3e180108797102c1e543cd88160f322d9c6090b65155630585548aa7182c2a945578c16155a251c60d09451176210845c88c31084230445b8842116a267c423099d184e30386128c2b181c30a524d8a1e49329b8c2550c2d4d3e159934e887b109421e532988564ca296dc68725b54c163609304a5e31c6497852b9883a4ae23e3c41f0f8d4dbe331926a88e710a423944e78856139a277c42b09dd13a621584e888ab109c22a4457884e115a229c42708a5113e213844e88a3109c22844ed885613b29b6c66b25814bde092833725ee054a9b5c1a126d3232c3ffc90f0ffd4d9e1818290901b20341185365806a10d29b1c15326c34c0421a48ab919e22aa41ec90f10794d7e12f811aa6bb1cb421a935b90de240a9acc12526454d5e3fb8902a6ab03d40788026886b107421a53538032190413a51dd83020e0a30bc6070c2d40de18f8321153d3eb67d684f70a2214348074fad9f5a141428090109f5b40dc28c91dc89d710ac2754fa99f5241ec28c8fac9f5314442868fa8a6a303b4182534f80764c9c31d8274a69b091c1f0934b839607f29a4c5190a0a477a453c1e101d208fa111c60b268a131445a88b7124e247446388a725fa088c2aa5347849223440fe880990ca20229a2c1d10ef213142d9534384be06f230dc6070c3510f601e843ca6831a14358533f83020dfa99ec8cb121b243c486533b8c0e09242eb8616a6733bc474781f31d494cde99b933903ee07e473d53399d4607cc74653379d363a0c0fa8eeea5ff19c497f51e1a03247a427c91e0a66b412c8f7850324654c8e20e803502a24c0421a44eb8e3213aa5c7c42b084a15125c0d323171e2e041ef8b64a667401c8d5850322fd13ae0a084ea97db2fb459b8073155d4cc621486c70c9d4c8e9918c2d07c2306a997c647003e0a5a996c233047206f2995c6bf014218e416588dd105321644145329826e13b2993c05d052d0cde1378336a64b095c0de532387ca0fac6665321885604dc275531f885613aa98ec67900a61a6c03d931b91ca1f6646287d8a633109c3418452a62f471c8e8849723b54c5636380b905b53d4e12d84189e973d4c7a582e31eed3d4e17682df1ea5496e175925aa627195c34d4431883a10c2961c2e925854c462bb85751a694c3e987819f03363cb2987cf6303323ce2986c65708694c2e084810d1d013ade75b8fb503364252984c1830ac94c1e0198436a60b09b405382cc886f196c21b52c38cb61afc20e826d014200cc16692c3086d21be462886e8fef23143fb5303883a07d495c87c9260321c43fcc8590ff14bfe0248274a4c31a1c93052fd8af2185a97dc41d0cb610ca97cc0a10c6d4a2632c9288a5ef04743f752f584ce2612418c19b0a2205420e3c70b0a220494397929d0671047648a8830822f047411b81168387070c11a81c6a5e305042774379881a0de2977c02f086601dc976c7c510d14ba63328274a5cf00bc21952db86fa49821a3c02724ca0d1c1c152cb8cca4b060208274a57f135c2708d40a5772324401c91d100545562bf89089a3f09944c2c0ed023523b60e685b491c303e425548cd90c2205e46788cc8fa700fc0988026843f03b41328112843b0874119821e8f9b18e497886d68f93146409281528f8f1a0402b84468f8b245c3e946358c6a19948af46358c6a3b6c68f87cd228e108433786510ce219ac89d91610866219c43487c50f8e205c46987d311c21f2413988ed20c6455495d91450cf24bbc1568984a577190431d806908a9455633891630c8218fc384870b25da455486384ef09d60d5c2f5854891db09ac33d82a700a20a0403c831b0d311f2633791630c6a3b6c68f87cd228e1084338913b0ca219ac8b08433257e21ac3e488ed0d7a0d44896878525754afe31a8edb0ce244ec68f87cd228e1084328866b22c210cc43587c911da219c3e288d30d7a19bc8b186410c76431c966826f0e164bbc33c867b228a418c03482990df21b4c171909505fa12ac22952bb8df21b3a68fc02f25b51f363e6841d25b51f363e692da90ff18bc39747cd90fe19bc8b192bf085a1f342a4866b22ba458c8b0878322961bdc69187af1a3d1f3643f915d0cde458c95f92bb10da1f34480866f22c6194433591610f064b02963c2ad1db54b061ab872f0e16431a958c8a5124e1fea43fc66f22c64afc95d88690f8e223443387c5112e21fc2d485b7256245547f58709099e04bc1ab90c690ff21fc31a8edb0c8218f4239847b08fa12548b0914b1ec6041c37b84bca57f146428985011fd645748aa813725814aee328843290ff19bc8b186510ce244ec95d886b0f921f9431a8edb01623d8c05c90952596026c31b914a90431e0c36b46378056041c0614635a5b619bc8b1887f0c6a208432892bf22ba144c217886b0f9223b431b8f63015e4b1c84a52bf8cde458c43f86350c5e20840108651257e451c05c80b1258242547b192cb229619ac217916110d61bdc3e488ed0da54b2694a8866a57f208431b8f63015e)) (q (ReplayFast.packedGroup 6 0x509c8b48753248d509e3a7875522d94c4659993111a4d079610f80ed060a01741328303286e079420c83b328695086a108b36882f07dc0fc8f3883cb0994a14842b00ba10041fc841703ca509c043802708da229c2f58183030250fc98f5427a62a50a402e9427012a005416d86430c921b1414b84910bd616e498f818d047d0796a14805d2876025400a82db03ca190c324823f052e0634277543ba8520174a1d823f03060604277943f8c8a4c9aa1bc21f01da0c1402e8265060650dc1d98087083210041fc942500ba50ec11f8181269d50f6a1e8c5b0b9a2d9aa1ec5cb0bb22d7aa1dc0b505b60794321813d23ba0a5aa12d3150b8a02d40ee82db0c96009a66eccdd287630dc5ad8c130ee607341e64cdd99aa3374a128b98a8771b34a0987910eea3342a1cc6cd25c950de182805d286b00ec04a5433831a15a29b4c24f26d150c62e58ae4a85f093c0d1542da85a34a42bf8b2ea85b15cc2ba8b36a8571d0c3ac541d82ee5072a14c13f027608faa13c03d012950960e583cca84715ec69054218af22cb2a0fc01500360252a0ec24f0afe4da266ec7750ee63372a0dd3271a3d50661d981bca82f1664933541583b211ac2e154138d9a1dcc2e58790a78b4f1416c4d518962345255acab51b062b3c2598d54956b2ad425b84b51aa12ad656584b11569504607c84aca81f02bc9f3c6c505b116d63bc85b48d6b072c3bc85cd079a4f9c0ff46b38d6618ec35a428f81ea0a3c182540d806e0362a05c4d30ac950260288282a80f1dcc3c847fd909a1ff2a02c18506fd05760e9815d042d4ffe2ea824f27fd500e0c68566a803060c2b353ff8af64ff630b92dd0f1d4fee42087aaa7f34d5418253f7885610a42df53f581f20c129f9c8e1262a4f5a236c46d03c2170a9f7c46527dd4fc60ee823ea7df170c9f6c23b09554fae1d593a0a7d3248c0ff53e7900e21429cad39503f94f9632b8432a7c700fc04c53e192461e3a9efc03f01b14f76205884b0fba0f2c0b8833507054f6e93e8814904f1fdc41353d98d0e01a422a53d781f20c0a9eac03308664f4e06187eb10e14f4693e8868a79f01b413b868b05894f3601c92ab004d4f2e955808ea7934b7430b53c78476046a9e2c6c709554f0e0c081c0a78314f493353bf916e23220bac8a5118e186a0b9c1d303aa4972008c17502e60cdc41a8010a75b072c9d653bd83a6075401353ad87d24eb29ddc7eb11e54ee643093b7902e186a9dac033018d4ece02f80908dd709149d883e90dd54ec62ec8618a75f072c9d6c77507994eae36282d6a75319b493353a78f224e9647a885ca74705840ab8026a7430a141c2939f847a0c129bec4db004d08a606d822926f94e1e0ec9386a6d3186c9b481a2a73b49f4475539b811a097c9cc9345847a06f281bc415268a068a251c0e509451bae3ba81cb081617641248607118e2324425880311ea0f341e581fd03fe1e443c7903701421afc38581250da623a4947811d10260b2c19b87470dd623529ccc08d272f097c089539590062032491c80912454e4e13380ef023516d60e885b4a72308dc11e81bea5cb4b9430c538f8d0a0a529c6c1d90b854e2e37184a0a71308ec08a538788ca170a0b2c25702ca085a9c2c46511c14e0e06a8118a703078c2e1537f829607f29bec3cd058e0c0a9bdd2bb03fd4de60768302a6ef233430c53758cc21ac29b9c1cb03fd4d7640187fca68b2004430532ba556024a986c63f0bce139a981c0ed01254be633186830d614bbe941886ca5d71dcc2d952e791ea236a972c79125bb23d446452b391aa231a955c05900b608fa94fc23111b149fe01b80d90036023a925c65d26b923b63b988eca493176430b51e18132036407882fea2ab214c46850378f1e19643c8492f84da4caa496c607256524ae20e92e484471d0c11141c784de071a494c41d25dd249e2bb92aa924b3eb48f04831805a20c2484c3951211247632c92ea90431964410491b872a455248bc31d206d24563049344921f00bc9864437883a10da483c41d25cd240601a930291f30ba497c48ed8c1223b247bc41f24fd233e01b92dc8f9300d43e448c586d24a7a166c26d05990b2e13682ca88c7108423146198c0e1862220c41f0881111e20f844686f710341bd428384d60a0a13fc26b04fd0a06135828084fb09ac13e445f8842117a1e4c40b07910ce6137833891731024924441588121052219c41d0865219601a924a885f107421744cd88461332221c41f0885111620f84448893107c22444c988461322268c42309a1132e21184ca8b6b18242da44a18c1a12823f6c8650fd9218e432886290a72194429484190ca2102118c8cf0461228e46788a2900f233c4034859919e22e2400c8cf1001215e42c8856905f216441747eb90b21faa3edc8590fb520e642c8838918723144614893918a224a3f4c8c50fd1227e462889e8f9723dc3e548a9921e22a2054c91d015123d648e891a916f247445b484d923a213246ac92711a91f7649387dc916b249c45a48a5924e2292444c9271111212e493884a9077249c41d48dd91ea2402460c8f5118122ce47a88b2908b23d442240e7920e039a45fc907117d223e483888e9107241c4414855920e2152416c90710591f9648387e4915f245c457488d922e2232415c9171055204e48a88128f8724543e14897922a) (ReplayFast.packedGroup 6 0xba4410551f81721b1c239551da55e546e4368430a9bf00d4a6f92b881c7006c06c40e181c2038c3e1472791ba1c9aa8cc90d0eb52d2e9d2878c968f4d5c3974b4587060e1419f828d0c9d2b7656e8b4b168a17645a34b4b8b9a174c5a554dfa9be21c2a8bc583115f22bc434551580ee0304a89c7e50fa9544602e8094aa1f0bd4140550d8dde1b82978c42b25e1532634c94c900f1542e02f845097472ea42e58ba2aa13078c1ec54b78cb652daa83c70f0eea0ce2a82c6070baa1c9497e933d0eb150c61ff83d695bb2b74a188ade875f0ebc1c25503a7a21a62a80c755054a1a6a9c4c2ad25a92b061199388957f2afc56054ff87820b6aa7ec057050153ee3b586b0a9f3054ca7bd2af0fcd53d644b87eea9e7534444fc89f106d0f3e1e782daa9e31d3c2c054ef83e64adaa76c74f0d2953ae08380c8a9d3028c061412d884604b404f87c2a9cf1ed42d354e583b21712a70c0a329c1538e33c80530889538635e845ea94319e4a50437d86fa0a5aa04c67b2811537e3fc8150a4e7028c35e927308bd20661408331105a2062a6ec5b72651536e0df82c30381536619c87c929af0fa439754d5882a530c3ac485b8fba216aa69c75b121a213a402c90d100953460978711099d533ea3788d8a99b066c03d54cb801e0ce2a64c31b0501531e1db85a6a98b1afc36b54c390c6244aa60c8e510de10baa5fc8dd11dd52f6312843490230ce441c8810a97716ac26754b5a96a23c436b54ad85be52b2a5cc6bf0da552de21a92e30da552d643792b8a96701440cc8074a9631afc36b83e926094b5e282870925ad52be17a8bf8a95b0bd42098bf695ff0e3c1cd8afea9571d4439648218d7e2082a50c053294152a633c94a78dee1a62a51c6792945529603c931b0d31528e37e8698a943125c222549f833a0542a4ec105018549e624b9279251a4a02a4dc30d064631daa4cc2ef0da5525e33c8698a92b5254478539d8ca619e437b8699273a1b4aa4ac7e928f1524e3c48b9ca9232f7c18b8bd6a91f0e3452e548d994a0e54677548b805e10d4976807890f74c7c277851d0b85203e43d880ea9134b3c43c54878fb601eaa42c3950736301aa34c2d728d20b52a41c83d0fbd52060bc942b28ff4a9c0d0479f8cce1e7c39f547d91ba1cb2a3dc5b709cd4d6628c9358a8f30284061547790de241aa3ac6c108bd4ede9db883ea8e70494a2e9471a6ae20c2a2ec65528b92afe2bb857f157d2b065608a370aea2b2aa37c60d01ca08c2515ca2b071e28b2a2ec70b28b951b60cd874f166d51ae3438069053151a6321801b0531519e0cf807aa8cb19e422054638ab2518602f8454a8bf028c31b545d8e9e1444396545b907e20040d054598e2a1cfaa2bc1410e320d229b7c04726dd341697086d6995734141ca8caaa8ab0124a29c67124cd51460cc8a26a89f0124933544d985a0e34607544b8e160494a258337106e04743fb88fb02a20e6c396544b871e0e34a24c15126ae1cb295ec6532579511e05080c6a783011c9e054458cc6499aa21c0af05a9510633c943f80a6111a990c559264150ee388812f099950e6336853308794f0633693c0a84b011c933541d8e161cb2a0dc6630879504e0b481c0852301741484b738aee2dca9d7c40b0eea235241dc83b10b5344e68993af1a2212d455553af896e12c45524d13955a344c2598d32a6fb191422984e30ad14dee3ba8790a65f08dc255529b81aa096410d4d6984c210626a8c051005e01ec66fd2ed086133760f185c099a703a40758026997b07540e98ca3810e020401343cb83961dd41e54c598e9205ec1bd4c1b87e20b249d741e581da07941814b798bb207fa5b9c1790e8615525b2c0af05b6210631e92c0851f50a4013421f908223420f2c26503ca02bc10f83a3051e10641fc82db0c96034c58dd265004e0cf41c1421f843e079405780ed16360c149978d1f006e017499380270c860b6c0ed8b2f86820f5a58dc21f03ca02bc07683f9060a0b6c321941a843f087c68f47d3815e1f4a35ac5d30ba235a210fc1e5015e09941d8841907f20b6c32580ed060a0a1c144840107ba1ef43dc87bf058e02f43d98037011a49749f9942908a6509435a8c39043e2cbc5b98b5a843f306c5b2821f18b11ad613283b101da0c1414381e5006e10641fc80af05b6192c92e9429284a0a249f9845327d6023420083dd0f7a1ee43df80bd0f661ad458d8b519a6a354469c46b5811a01b498a82c70d6a334c69b8775172e072c9d788511096201c48c8b510f2207fc366824316911ad635a8b2f16e64a6c2588b98965f15ac2bf85730ac22cba5b9c249163a34c42ec8617118e232442588f519b92c7612481cd0b9a2b969bd86168d6b1ad4127857f19ae186c46388c91096200c47a8ae5163a32f410f8ca2963b17649d781ff039a327a572cb7916e6504c5ba46b58d6a2b6c12485d92762231c464884b10064ebc0ff81cd162d1ad65a38ae5163a087e12486b483cb03b410f81e527d64d3c1824cd7872a50725a8c5c70ba634ac98a8089010650942e1842b285202d492e4b1b8112020c1638b1b19be360c6c38bb7143e1dd49d786cd109624643c885c70ba6176c6be8d67284a11b49be4b1b99ae2c6c5718b4d16a21dd412485d92871335e1638d3d1736093c9d888c710964ebc66b5437872a05dc3a2837aa84f))) (q (q (ReplayFast.packedGroup 6 0x7349f49406844f089c0fe56418b8e1242b0bc74b0d6557a6b208bc8ab7b2964b0b8bcf14da0c4c6004917922e57a45e795bd14d95306a609312ac7b00042194d799b062d342ba8d78ac3733bc1928d38a4b3169c2d2851d0ad12b3e64b830d159d3dae7b582ef22d9419e8a882e321252a7e54f8325064e0c3c53b4edfa4b2454437c914e9d57419c76f82a11d55419e156829f20cd40de1269036abe332641868ad0a93758f4a4d4be3815a586a52cca59064e0c3c1908a50922f57c448b8325064e294a5edcbe3064a0c3c6394bd597b60c94187832117a92faeb248beb06123202b24c30f06422f5ab22c1e518ef5914192832117bd2f8e640830b19d92f6e63b8be306162f6ab23c069052959165f5831d19d94bb6976807eac8734e42bf8d32ac830c9c52a560581e25812948c67b2a7e4a4434c483b849a20eab1fc41529861d6ab1ec327064a2a5a9edc67b27b558ee3a29504ac7308ec1824a59ac7229641848a80ac730c3418f8bdaac6f28d41868b06ac6b2ab4b19c30d190158c65f5831f1559526e556832319d95086a119420953f526c54f830b150131de18e830918ed57c6af8891714b1575e01695d6ac5f1f4403c56278df24762b12d6272c4958b62bf8b1cac57487c37c9220ac534054ac3904eac4f1bf437d904cac4b40cc37c9030ac471d140bb929eac43093cb0fc57f0c35038e00980e295e72bdc2b98af2ac3b15fc2bb8c5098a72bec62f857518a5586e10280d8ac2f585c18a832d14b55866575831515cd585e527831b17814ee612a93b8ab13562453155db802a576ab0acbc9065a298ab09c593280158460349318ac1f30f41cd8c1e907750dc41d8414ac1b0e3c576560b821a522ab04c3d105b5581e1c78bc6905b20b44355605815e0bfab01c2130a914dae9b5861aac03580418c832b178158065e3831517ed57fe11e8112919b4dc446688b8a7734ee445c531ba63601e2afecc1f06322fe2afdc751247d4ace3bc92b2abf3008406c55f7abee0c6c18c8a60abef2fdc1978a5aabeb0cbc53855198e8a1d6a064c7452a31031606480030189579e01795e6abe7017c98c55f186460c7c5f155efa592241aaf6c4b3188957a6af48a610656293aaf5cc1f06562f22af4c32d065e2f1aaf3c0792bcb4bb448355e381da096406a8112abc303b417f55df862e3002aeecbc717a60f8c5e255db80360242aecc02f2baf0144a9f955100f1575601a85190e16492aae9c6fd1875574602f8452a52719ec34c88df11ca49a443792930865573e3858125067157360199503aa0610caae5c67b0d31572637c8beaab8f23c443795b6ab8b0d341eb55c382a6003c06355c184b2044a1bec37d06e64374adfc1252ae156f61948c2aa9930144433887110d249a43ed927d299156ee7b895b985de467aaa2ca3b14be0fa45385533862a30ea211c4232a8952062829532925f15dca4042e985d224ba1a3c64d068d24ae32d892aa9571954a5549158b922452a59c2a32965529e32994a6ab6f00cc21954eb805653aa9c4c65327112de61248b78844715cc111557f849255fa0bac57302e952ee27f94baa6cb195c9b254ef806253baadac033086952a632994a8ab67196c95152758ca649d2a37c40f28dd1ad62e686b4a8330984a0c54238afe508a97ec60725f956ae17495aaab470aecad1558f8312563aa04c2a728110ebe0c083ae87970fa41e553218a424c82a0ac5f328294ec612493b0a70f17cc9c35307883a4c1a487c41d121d566601d9598ab6303bc25655af846608ec08c55ad8cae241aad5c0a10d7e0b2aad4c65d0869569e18282d4ab4b11a407984a8ab4719843b09340aa0b15e4a82559f8bde567a1bcc74506f1568605780ab0605567e2699596ab3b1c042428116ab3734ac55484b31a1d566616092e8ab2f07642e0559584ba187a033c06708a1564e11c8235042d4df600e818726f956461618096ab1f0a2c1c2558dab1a04340848e8aab1b3c2c0828f88ab170964075823eab130c9c1978c1eab0f144c28c9046ab0b0af404b434f8cf60a021a5c34f06960862ac1c0ef047d560612681a0aaff173430b495992b2193aa15c573285555f645f889aaaf7179c9f753f1815e0b6a453c25f114e4fc4651557984ce04629dfd263037924562b68915277e1852abbc24903f955d612481feaae7037c07087e1018555c6385833682eb093c0ba8b72aadf125c220556d89e63562a5dc12729752e960fa80c097472e8c5d2556b8566024aab4c4970b56343aab3c2bd012955960008434aac713c4a27556189e25152aafc20d27bd557601d8274a93f049c27c949eaab70474137881306721adca7f5559824a0cdaaabc035086a219c08e8125066e50dc991555590d64b843675553856e4c9aaa8d2690fa1553e05782d8aa9b1f6c43e53dba7b61a62aa5c8df0d29552635e8812aa8f4f6c34b5545825e1c4440853d1a7a24c4a40cc2f51031550e0978338aa83125ca9a553f8cf601441538280aa7b1b1416d553b8d8a1b82a9cc5ab29a11fd63fa84308eaf1d5ca9bc90d11ad54d602b86810889216e42d8414aa671c245a392b69a0b341447f5531849e185c99e875aaa5f05e412785752a5b4dac30b552b8d7a226c941888310da11840018436aa5301443e155278d7a16ac22d55258c7e499aa91d2cf10d9548628f843c9043) (ReplayFast.packedGroup 6 0x27a2a11c1cd0b9a55daa10d42128462cca4a9d6dd0736254a64fc1cd0396327a60bc57f19d52df660b8b7d07be2d82b7cc3eb07c2306260bc3eb07c2305ab2fc0cd2cbd2d161d28b44ad470f54b5183d6a76330e42bf8af095bf563c126824715bd338667083e307de2df2670cce107c22ee25bbc5a709ae1692571cb77071a2b8a8aad3b122aa4eb2b3dc56b2cf527a64f48960adef08e411e80bb24c55bd639285790baa4ff2b79cf61020a3b5ab78c05705055a6e0b6969aa6ff176c9bf56ef8afe492263ccc79275959eeb3d9310addb1bf437d9246a29f453c3a79152add7452c90fd2230ea2487ab74c5cb17115b9e47a878aadcb0bd47da56e3828213b2b70d6c90ad15b7e0b19324ad7f120c9134aa186765afc1eb4a8d8e8a0e3cb1f444980ae1122543c037012128ae5468a2b07360e545434a8d954228dc1c68a8ca8470644a1094230afa3472647c575191d32362bf857719192afe0c88abe9e8f3d1c17a8f4eabff3c2caff914aaa870cfc38d4b158a561c6a48dc6fd12352b66385954295af2b641c78ad6961b2c541c78b0cadbb254c1c7894e93d327a41c689d2abaf575c59956db828250ca9e4c5d927915b6615e82b3070935e637d92409a072e2c66483e91a0535ce09b816e968735e46b98b43169135ce2bf85771ae52d0e2b98b42adaf467c37c919cadab5b5437e86f91e215b5678786fb1e4112a607784a8998303ac0354b1396260e3c5924cab998232aab69c4d70ac958aeb1586fd0df648eaac7c2550492093c56c50b7ab1e2c6a843d08705ea42dab68c5cd0bae346aaffc199205950b611a95fea62350b4988567ba90a59eab50c2352d415b3e591824317155b364fb89f30ae627bab65c65b2bcd58c605680ab047d57a6af49630a1733e6c17090b8ad93018c22956c781da2f52b62c0b5047d5aa693196a9004d5b0e1a883daa44342bc1719220ad832c041858b1ea78f08cc9e356bf84720e0ab5ec30b19dd508ea118d34ad7700840b7561f872a587ab5cc5eb0b794f3e11a93cea7ff1dd41f393fe844f0e6c11353738bb2306cb5c885105de201c9b956b987e2306c63cd25f26f5089e2be822695075ae4541832318f15ae6186830b15414ace30392b32afd5ade2e681cd12595ad62f58cdca57710ac66e8a1a96f3176495d8b78ad670b8c7a856b181ea0c12b0fc2430afa052c39296a6a5cf1dcc9734b27969a0c9459355d789622caa9dbc041013142669db82ed05be42629dbd09105c644ca92dc24f2c3e232c486857f02ee4edcaeb8cd69e97496c7a556af87fa4cf61a1925289b317bc26c49c3872a4cf24a9c953072a270a2bdc57b15e15ab60b496ab876e070ab3bd677183d5aa60ac81bcad3b5a740e154c384a612cc30d4861848e0fbc20a94c32d25089e0a5824d07de176c20a885f10c21ffc4038226ad4f05dc3a28a50ad4b08d42b24295a58209d401d811683130e0c1c0818905295a8e0ef82d8ad4308f408d4fab9f7a0bd47d5415d81aa17fc08b81192b5e057410b803919a54f3e11e8118a67b093cb0f933d279d59f6b3e8c2ca79f15fc9e741fd8bb607f2b4fc6df0e015a760c1859caa0b093ca82569b8bfe0872113c22703415a669d7877507d224643c748b7916e236ab4bc31916ad16c619f92cc894316c4250569586860f5ab49c7250eb1136626c9596ad23075ca18568f850e01aa4cfc42b084e267ca198996ab8b0d74ae2568d807e05bab45cc1f071a3022a42c42b084e1582a26d4852899575eaeb9518ad1310ac38c864ead0f15d461a5685987212c461853cfabee335c9e795189297252c32756839352193a4d1c9a30c9d5a0619f8382acff00dc04a45b38ef207442d9567b8316159a53cd67b061629e2b3eca6f062e300a529ca5314d559deb3b8bf8acf729e41868a96acf3076410b5677862e298a53ccc73064629e2abac6dd0cca1c0230ad5750c29248e05982d883fb1e3c49181fc87931dd41e4549187da0e6c20a53c9a7924dea5ebcbd7063a0c246394bd797ae0c2c5ef547f87462f0a2fac5f5271929de575831715dd294e614831717fd2946a3f8758949f52445278a51063a0c2453b4a5194c20c4452d4a4fa922293c528830b14a55246a48831f06520c4c5fb5619831a0e1a3c9c2430bb215fc9e4879295d35864190830f15d105ee0bd8554aceb01cc66b55d7abae4daa9a3d3470c3159ce25b84b114c94aee95d8616aaeb4aecaba554d80a65104aa68078ac2b3e343a88f90abd3585419095e8ace30c3c1938a82acdf0c3c1938a72a7f70c3c1938a7898b310343a493fb18b159b61938aaaa70709649c1566b946a0c8c592564984661702660c39b071a3302b00d2b103454dde2ec83ef11990de60bb8378a6e709241f2937291734ddc45c45578e86155aafbc24f276f50dc2bf93b6abbf2a7cafb8a6d2bbe30aa5ead64917aa58046158311180159a65ed95fdabfa30eab33caef15d60c6457c5665966a0c9458f5663a636525ab30c131031d597e0699264acbb1d141ca875a827b04f411f565b8f121e148b353bf8c824efa224c681089159660f181db09d9595e0d192a70eb159560c68384aca704345315651803a0242ac4d49b2b1153f634094fcab13562461d561dac3a314ab27c2472c9b0fbc20a55ebabd630eab25c8b710b905962ff8164ac932f54b008bcea7d3)) (q (ReplayFast.packedGroup 6 0x39dc37b8e7908fe1b8472586b708b55dee30586072efa38ec34185590d56349c2cb8d18a8c304d46ef97771cca1834304860b0c0e51844338869252a4a5c44684b90dde5dec73c86f71cee5df471d85591a4e179c692577d8c1a182c22084430f8e19cc0298deb0d5e0aec6d3577b8c1a182423d84871c9636fcbbcc0a308b9518609a8ddf2eee399401a860d0c12182c30392fb086639e431186210cae39dc23d84871c9636fc22d888110ea223422084bb1c76041c341855928c2369abbbc0350a0610c4bbad2ef1c255dc6304860724ce5dd4278851f0a5a5dc46df57759af639e4306860924ce11e4278851f1c96399435e845b24ee384abb8ce731cca07d47099767aafa177aab6c1f50bbd384e304860b024e132a6bdc60d0c12181c334848524ce36fc240847709e239cc72581f50146177c59ec45d06a74a5c45d413586a639e409a8e29167a392c6bd888b0c1a181c25d8485021236fa1a9c1351c5255b473b8663167a392c02392670c1a182435e845b110a4a0c6bd88bb0c0e13c429d852b1ce639942ee95390f1237ec1a98e12ac931bdc25c556d826a38a459e8e4b1af6222ca92c60d0c0e534637e84b89af71834304929708b6117435e80a31aab39e42428dbe967b04d4714847529a25dc430686071af6119459e8d1099eb181c3068d10967b39e409a8e29008e1834305952526de39dc37b8b3d0b26343259ed5250ad61efc0a287a90c1a089411787bb19ea2cf43db8d5507362942a92d7672b2a187c6b996489af7534473981351c52011c304860b1af6549473697672b2a187c6b982351cca1594ab655259af65dc473c81351c524dbc73b86f70c125dd26bdd4d12ee239e473981351c5218243038d5f2a4a4dbc73b86f70e0235eaa92c0471cda13cc732952526515dd63dd8d2ca9a304d4714852b1cca13c4bb88e790c1a181c23c8dbf29a21bec25fc109097d5346304888b112e53441ab8dfaaee7014c2215771826a11dc71453e58c1a182c025805f088638ea940d753097504d630686090c16181c02293e51b7e5dcc73b86572ee2369c37e84b91116223494a9297112e21a42198003000a4a0422e8e3b1c96109c02f80b1004e04dc09a8e651bf61c442685771aee639dc1569770aee70114974959905365dc46d353e5aeea369c01980450c1a181c08484bb2ee62234160886927ca39dabb9c0330c1a181cbb957758066011430686072ee2041c14d97738976223443492fb2e2e39e2bb8c045005e1834303810d2ee201e40288deb0976223443495ad1cee0ad497457718c1a181c3ea888f09755dbe3888336aedb1af4230576b805601e245cc255117155ae01d805d2ad55d8e0349762aed34cbc30f576784c6187abb2c06505315d8e3438452aec310ac26b9354aebf2d540398adaaebb092c0398926aeb70c0418180f5052d5d66061882b0fc55d5e0dd9590a4bf4c6434196c900d20c121e6d25f07995d562609753911e21aaba8c2b9268102fe12283f1017e07faba7c70b025e55c444f84ccae9b1dcc2e7878aae97056c0b59354ae930fbca1157478cbe1aaaba2c3bb076e1aca956d4e9255a53822abc1790aee155aba1c253096e186aba0c6d52776031203fc4e50b8901f603f800100f95116021944481af05ac06b821cae7f1b0c23941d5a7b20c120b0c16102ae4d5411f81d527455cf6013935500ba0c12b47c0852d1d5cee4cd830f13655ce60c081bcae6f0354ac457358852109432586410dc21222b99c6e511a95cc63df9588ae335c648f9572f9336009ab96c63b0c861b82b95c09300b2017c256572988aa018c255572180be024ab31c24507e202fc9f44d038bfa1e8a0aac1452699053e0aa8005029d33de34186ae8d5b197c32187670d59331e02986f90ca60ab4b314b85970a331c1f48cf699c333846814b898bae17245c457019a6e33ac1f78b96adc70a741559072ac8f195cadb54b3805a52ca96bc65925ad088e2e48222ac3b083cb804379872a0de2251c6ed094555ce3439646a9630274ab9481184de2042a09c2e7296100460bb80109a535c84b718d350ada34a2629d3cf28252bce629961d15e55c9e971842eae4b005c00e8094ae4700ecb8b56e3ae4215e4b7157219a3a34842b98d18ae3f24947d6850f09ea40f2b8ec5dd2e3722fc4354f7d8a0a3df2b8cd2370a06413ab8bc66b04e95c563f588f30da94b1e963915ead0b5a1461d5713978e2f441c78bc297172f1c573839b17a12df65be8b8aa8eb029ca3a571196fe30aa60acc2316ba0f8460a4ba581422e92b87c2f52bb15c369319342ae173f847f985011fd10e4e1cc8393180d4c8e093850326455c26017924aae0f14846b955d9854e5762b82d7050a32140c8ad5705a286141489c4ec78e121c2c7635703801a01dab80c03f0a4e35cab7fc8dd2df71c24397563f848e1d0c1cc963e8c2b092430a56e38ade349ab67d6a1278e046cac196c8a98f169c2ce81830ad14bb6483802f25d933261dc94c68e331c64b714b8b99922e2a662d6fb1706307c1f28cc495bf2b7cb6756fda89a2bba664ccc907ca30a2b7dd6fb07d60f8460956fb96b60f7c5bd56f984e2009ab4ed69d03795836a26960d15f55b761ff83d895c70e54b534ad795ae2b8ab67d58f2d9d583ea1484e896ff5be45b183df16fd2b5e1cd8ad6aaef583c57849e992a6) (ReplayFast.packedGroup 6 0x47c97757798c12182c384850509a2372c09783571be5165601d805f0ce619ec22a94631bca387415985950129357602f97711bfa357470e97778e1239e444b88fb29555dc60dd95669abb182c30385591ab61eec6ae55678076559aba8d4631b6d5cae35e8dfb24e21b3a1a9cdfb06a6377ab24c6290d9d564630686071bf612e4abec88d1101552e6df8877111e183430384b8a9e3182c30394f0aa4b19e46df874f252a552a6b9c6090c0e17cc2fd8d2a8a4f19c43358d730a4e18343038e272a4a55f44459460aafb4a5c6fd955988fa385aa92c5271b5a19947128e270dee1c041778c3aa9bb182c303874f0b0213c428884f71b96537470e4d738a4e35cc3328e249ae7149c6b98134a9a313f428b8e1d2642372aa29c8b1111e5342940c8751bd736fc70a4d738c7e38846b9866b1c4d35ce30686070dee39b425c8e1d1116224494a88c11b7e377c70a85170a12372c9908e1e8a4f04d432885271ae619ac6f580352502144c722842f10ce514c44b8e78a50318fc3288e711bb24f2c722888b111a399c94a88691b7e10bc7198501264239726f5c66b0ca24a046f5843328a7219c4349295111a36fc9e58e611c6e39ac2ac8e5f283712242328dbaa797183430396489bd7182c303850d0e9e37ac21a4e5f8c12182c6924dbb8c1a182c6864d738a4e04d431f86510c1a181c6b980331c8a4a04219886710d24a5494b888d1b7e16e425c86f70cd6398471b8e471cd616dc2ac851d09cd35ce09a86511ae6140473c928310da10ba6b9c1350a4e36ec2438d729c6b21dc94a888310ce117400184329ae704d42938dbb0b8e18fc328860d0c16181c71a8dbf1c8a35cc28c92b910d2223425c86f71cc239ac71b85590a3a139c2f38d5a9c8b182c303850d0e9e10bc6f5c8af0b0135ce31f86510c1a181c6b9842f10d222346f54e358ca21834304860710ee4a54447888310ce12e421986f7000611749f24d738c7e18343038d731bd712e437b8e611bba39ac9908e369ae718fc328860d0c12222c446929710d210cc001845d1ae6514c23e8e3f264238aa6ddc63f0ca21834303866b1b7a1bdc25c888b111a4a544348dbf257210bc28685011acd16e630686092ef1149e09a85b90cca149a6b9c47d1b9d359e6da8da91b5e4c846db45278ca2368c2938e6f0a26043473b45278ca200bc9408e5f0c7e182c3038d670a4e376c28c843528ca21b428e88b31bd639a26b3c60d0c1216dc722890710ce4a5c6fd845d1cea028c2438dba8b7304d431f86511ace38d4332803b283613c428685130a3214047348e6f1bb6397c0d993291ae616e413982092795506e3068607283610baa32c6091a35149e2939328a8a713c428685131cce396ca6e8e40a83721a44469460a5df0dd4ab84ddf8c12181c6ef52818a024bba71ac6650cd639d26b3c0fb1ace012c02f860d0c16181c25d888b252a110c3328e349acf03ec328860d0c0e359c9408432a5df10d49778e78a7cb39c46de847d1c8d39e6304860b0e1213226b3c6651acd39de306860709765d4c2174d67806a00cc01486411b76376c088810f0262033401345958c0e06cc0dd85950b1e164c6e58dfd0a0a1d446b34e6d8c12182c38484fd1cda55f42644e6d8c12181c3c184fd0bb938a605880269c0f099c0484cf78c12182c280870919ee10da6efc7830bb9369e28985191c6637346bdc1b32c3933de97784c890cb225c456413599ee381c09a8e770556514a09ac8651c524f946d3803d19ee381c09a8ddf0c1a182c303866328365dc42788d7b1cda39e40ce85831162223ca30c6fb0971514e4328e2927ca369c01e8cf71c0e04d46ef860d0c0e35ec73c86f70ca612e444988e50d3e1d5433897711cd94f9630686071c7633dc70381351bbe066444a87db021a0aa403e4d55815602c42554cf790ca38a46aa8cf725fd37ee30686090d7a116a6f5c19b0b0535566fd95251ced33de14d8cf7056237aa67bcdfb1cee224c47288950fb604d46ef8cf71b4e00b44328e2900a219ec03c94a7020e35526fdc1351bbe33dc6d3802d0c1a181c6fd829b057237ac0868051097601e43ed88949bf733dc6d3860d0c0e37ec96dc877111e38ee08684ba9bf72194714866319ee369c09a8ddf0c1a182c3038dfb0dde12e444888b325b65d443588deb0d061f1c71d52db8c16181c3a5876b1cda066c2c44dfbaefa1abc3418e3a99ef219471481351bbe182c303803d19ee222c448929511664f946fd8e770cc6506c161977109e2025473681910b0537ee67b888b252a4f9444988e5112222cc08e88651c5200f409a8ddf0c16181c6df8e3b1af639e437b86531bf61a6414d8095032206ec736858309e2514a6fdc62b0cf637ac15b926125b60dccaac8dfa9b7f1834305946499ef2194714803d0c1a182c30384b909761bbc07d95251cee198cbab82c32b221acc67b81a90f6e159cb958d4690cb04d46ef80350c1a181c4328e6d1b7e19442198869111a12e4a308e770cbe1bec73c54618c0e183409a8ddf006a21947368dbf0ca239ce2198e6590d2392e44694d090cb04d46ef860d0c16181c287886510da21a4459888d0b0612ec0c8819d033603ec70395851b4d36fe09a8ddf2eee399401a860d0c12181ca308e730a2a10c4433886d10d24a5494b88c1111a177c2ee84b903ea1dec3778dbf2ef6)))) (q (q (q (ReplayFast.packedGroup 6 0x359c6bd8429016212947188dd51b3e148472d44a5885e14042898907094a17d423e8e5c8beb02c4214842f0a26241c95c847d1bb23684290c13700be009a252c5011c5e369c6cb4063826a195468c80631c4e391473584a50a2614642808e711bba398429085591c6e36fc94a811510ce391c219803327c9148609b84f10c16181c27485e71a4d129632a8e271c8a39ac3058607085e219c94a88971b7e39e471b8e610ab2397ca0d85e70a3a356a031c063090e346445884a51c4211fc70b81350c1a182429085f50d6e192422d94d1250222022facd191162018c2528135090e388429084fd1c3a145c6e5813709e211fc70b85270c1a181cbc98ded08c6220443a888d1b7e12ec25c8e1501f61bbc2ac86e109d217d423693de8a43346403188b1094a11fc24385270a42388470b860d0c12181cbc98ded08c6221444088c1111a177425c877b2a19148623f8e170c1a182430386b71c96116a252c47f090e04d432a86090c0e12942178e7710ce21b407d9295112e23046df8e790a42390c7158e3f0bbe15640f38e5f08da2ace02080d88a4339cc09a44a58a2639cc72141158c1a182471a40639162346409a86550c1a1824031848b094a148455981151b7e21dc94a888310ce10cc001803308ba36c2559c1350caa140455985190ad61834303843f0ab234fc37784b9111a21a421989070066359a69fc1350caa14045598e73026a146427885272ea2373c37081370be213a2559cdb52ef238fa290c4f11b5a385c2dc888110ea22346de85211b29129668c8063091622c409a84a51b5a385c2dc888511024a0c43a888d1cf236f470e8d950a3a14866ae8dea894b04d432a977b085d04566d797791c55018e4588d19026a1954306860700c60454732842e822b04d468c88b100c611ec30686090c16181c6d68e2125de385408a8d951b7a222c4488897118239e42ef8e1d03ea15646e5852128ca119469f411588f638843048607022a387473c889b117e177c0fc81f51c120da46e5411580be182430586070ab2518ca85864508ca12946ac8d6d09de50a42cc80171c0d018e23d8d451c4213f470e85171b9604dc6d684f10c1a182c30381090976222c94a8dbf1c2a156499084e90c8a1194a318ab31a8e099c08a806308ad351632a860d0c0e144c28c8db91bb200cc219886710d24a544468dbf1a8a12ec71981b30072017c94c48b19a3204d46cc8d8b08f622c46d28e1f0a26399a6d2c6551c8a14247104d8b8caa183430586071b161d3c7228dad1c2e16e44428881116621d444694f10b1236fc6de84bb0a22064470a8d9501f6372c01c93b29b331954243847f1b32391471085092f11366670f8e731c8122c668c81350caa22c470f8db7021239da458cd19026a195472294f11b5a37cc4584d8b9c3e36dcbbc8e409a33149c09a86090c0e514c6d28485090211dc68c8db71cce39042dc888511024a0c460888d1b7a367c21e84f10bbe39e40fa8e5b0a56375268cc527026a34642788d9911164a5c6d485b91b72145c6c54da989e2390c28b94251b9d36662938d1909e210f409a8d450a2e362c6de8dd29b1750946d44d459b7236f46d04d198a4e04d46a2843d1a3239e444c889b111a220c6c58dbd0b7236626c5c60d0c0e38ec6c54d19887a183430586071be236d46c58d191b5e4b6c6df4df1887a182c6f885b91c7e36646de888b252a510468c8e2a9be310f44428881118222346de8da1087a182430385df03ea374ea128d8c9b7b1834303977e9a8b182430385350a3e351444d8e791b6a397471f8dd30b7207d44428dab9182177a6a2c60d0c12182c30388831b7a36c422e8463013636ac9f3953d11c24e046a7858b1a8936f645f88830c12181c2dc8e432ada373a6d2d453026a18243038e6b2f1e37c46de978d0b72391c23a8e711b4a14d428f8ddd1cc207d4bb38e789b4b37c46de978f28a639ac29381350c1a182c303843d1b4a041c25d888b252a225ca208e791c6e398468cc5591a315e366f88dbd2f1e514c7358527026a1834303888511024a0c4468e791cc2147cbc64df1af1e514c7358527026a010c6f88885250639e4730851f24cd37c624184791c8e118c6f8860d0c12116c35b97938c1a18249f8954f27022384687578f8a4e13c4bc78dbd2f23010c933578f8a4e13c421e8da5026a183430381070976222c94b85b91c8e11d49338e71008e145c6ee54538a4e04d4306860728a65e2c27885091ce2120c23a8dbd1c8e16e4440888d2f1b12ec083843d1b49514e09a860d0c0e121424084772f1a13c4a29578d8a4e04d430686072f1614246dc8e430b72220444684bb020e10f46d0578b826a5e26306860728a7514ca784d4b8c1a182c3038d4b0f6e351abc3c88f11615e167338e5d29e221964328e78af07142428b8dd4af031b0c327577f820e12ea9f2c45927c939ce32a860d0c0e39cc30686090c0e000c22e8e4b9c962202bbec88d09715dee30686071cc95de601985b9258a10caba8c50d0a321404bbc4d679b6a359c6d78d8b0c8a5d426bdcdb11c8638fc6cc8e411af6373abbcc6490d8638fc7158e412642373a977cdbf10ee37ce447860d0c0e1bf425f44638c1a182405386c108c5357602f86550dfa5dc46fe8751055635742ca869711be047444b97791c3a518c2ac86450d0e13ac98f8de51be6) (ReplayFast.packedGroup 6 0x8dc11e80f30ab24c8431d8d5b175a16846ba8d77263e518c00b93bf28320e244308cfc8e7b55ec22545218df62d2c20a447184ca1062225c6090c0e34ac304860b1a4a1eec3048d2d0f6214843a587170052112c2c5873f0cce198437d86fd1ce9112e38b80290c12112c33686670df611c439e8d1a889752143d885210e961c5c014873f0bee5da430f8467046e112c32745218a421edc3048d2e8e2f182468c8d270f6e34bc693890b00521c7438b8d190f6e1ec43df856b1682164c3048b5f07124b34588cb2107360e3c5884b2196420e546534b5f9a4e1ec43db802912161c7438b8d190f7e15ac5a0858b28ca182467486091a621ea438e87591226218c112841507ba182443083ed07c62eac99e8b5e975718246684b418f521824112860b1ae233ec6b78bab29aa182c3048cfb071232c45a0490b9a32242c72f4cb1871e477465d4bab8c12182c1ee83ef07c62eac9298cda96631e3c9d284149217349c3d887bb0f6e346401487150c7e19142b292b526121aac11a861f0b8e17dc014871d0f521e9c3048d1b1a5e34b46988cb116620e542be87591cd2242c37b96e69a4f148468cc0290e2a11944324b418c12182c67d839b168117961c788608a4f1c54acb41e383c60f5a27bc8e9297112fe2ed93e126fd1296330873e8897112c256447189e2389c735850f09ea37749948e60826b10a43339780808f19bc014c4a508e2179c01484bf094a11c469f85e51a4e04d4306861f0466170c27b8d0a805312fc25284711a7e179469380290a4e04d430692670bce004c023861f046a159c98c8d191a1517962f2940b046a187a69fc60d0c163434693c4712af6129268cce690a22376a45ec1dd004d13de45e850d0a1213dc71085b71c3922f670f85010a26396c2db8e6688e3183430384711a21222e23596b888e3129425f8527026a181c445842b1162134c26f8d1d117a112c327847111c212ac63f80ef1556346418d8d329a33181c3d787b51a6e1c9469a48bd895a08f42b3488b894a11942528865a7da1712252c5210c1618242528d248bc34e9c20a44a5897e17842b282350f6e187c3d881350c1212922fac2350acd178629084bf0a4e21942fa85f70c3e08d4215860d0c12182c6928d0f09aa159c2f084aa8beb148409a86090f6e17d22f0c44b0bc1219625f81350c1208dc30f87b70f6212962fb84a48bc3119c32744bf897e18243038d2b097e182c3038d270bc2222c43248b18c16181c69348658c1a181c25f8d108be3078c2e245b18be216f225fc7b7097e04d42d885e70c12182c6b785f70bf235643928d708b6312fc72f93ef1b7612fe09a8591097e149c01485e10b161ec445885b1117a183443248bd894e112c3dd86aa916304d42c585910f6218242f384a491231824687488b894e12ac2ac823b0b8921964328d14897f00a42b5858b0b2616443df8d210c1a342c5968ce7073612fc036810d27262a9a2f0c60b0c1a17842328d0d0bc21194306888b1122164468a48918c1a181c2f084651a21222e2f0846519ea1784232860d0b16342c3d881350c1a21963928d168bc3397c2f085210b1604d430485f58f6212922f0ce5f0c12181c2c88d2a8b6339bc28985171c4a50946ed45958d561a0c25645218c12181c69544bf8f52089411792a8894b346c69887251a5d0d7e30686090c0e353c2c58d4080c70054b5d40298a4212fc09a806300520d7c6d695590dee56421afc521094a0d7c09a806300521bdc32a860d0c0e12e4446889311d623942ca8d95271218a4a4c45958caa017c2ca97710d2a1d446fe4521897e0d7c293852d289d12fe1af84bf00c61bdc09a860d0c0e14842d884f10a3e397473c977d113116c625f8527289d148603186f7026a149c30686070972224446095631bbd12fe09a80630052388409a806300521e0c37b86550a4e183430384b91122223444988c111d623946ef86cf0a2e18a46e58699008a0a6c13a44a5826a018c01486f70c1a181c25284bf1c29129603186f72b22129409a860d0c12181c25c888b11224a544608dbf1c6638ac3c18ddf0a2e11e42f08dcd1b5e07e41b48e0a894b04d403180290dee56442d880630dee552a1afc13500c600a437b860d0c0e0d7cac88521094a16c425fcdbf097e21da2d8ce1508ea38aa290c6f70c1a181c25c888b11224a544608dbf1bbe142471844a58caa399ca928e3286bf04d403180290dee1834305860706be16c429084a51cda396c3a7850909725e1c2c045b18c16181c70f8e1d0e9e13dc43285808a430d7c03186f72b22148423a8e408a43018c37b9591026a5e2c27b84751c7d12fe44784b8894b399c72e84f72f090d7e09a806300521bdc32a860d0c0e12943a79591097222444468893116623ac47286950d3e18a433d829b0d9e1e1497f94f10a2214242788e171c42372c6f28e0929ba16dc09b926106be16c427444a5826a018c0148e1f094a36dc25f84831ccd12fe09a80630052387c37b86550f065cac23c8e40894b129409a80630052387c37b85270c1a181c2908d9f087a13c42918e671bbe22f444684be8a4304d403180291c3e1bdc6de959111223904460852108ea399a290d7831bbd129609a80630052387c29380470a56499a014c6f70caa4f2cac88e451116223494a88691b7e4ae421792fb120e144c28080290066)) (q (ReplayFast.packedGroup 6 0x263450f8a1d12ba2834349975c9cbf1094215816d0a810d2e72e825b003e191c1a58297175710045d5434b84b6008c325834b08320fec72f434b80460c1411d825b0c9610041a592531cbf0b6c1804e5d84b60ec420084189c87008c00c80d91c8539167228a209cb7109421587390a7d392e25984b71401391e4b5943312e9373e1f48dce9c8b173450d4e43885210942454e41885210ac2de4e3f9c7e174c2ec8a149c7f25e42e589769c7738ec2ed85d9140d38ee4b985d512f138de0c185629c6b0b1c8aa4e3382da151a718c73b0a7d38be1f4937a8b6310a421585b09c43109c2148e209c57035410e41d983b24fda714c7bb2e69389e213842b02ee05e44e44e2181f212ba4e4c9c9286628120e9c1d302b6086270fc25b0802086210fc24f2dde087c1bc4dcd9716373270bca5506462f7a70aca630652307a51dcb59065228ea703c2572cf137c61f196f48e6f1bec8aa40ef8e6e03ba58dc5fd0a8d1cde01d972101da0c1402f803b012a5c8407681d504be4a1c213976324c24f5c1d380b51635199e3338ddc88ab5d4c25e43098e6e1db2147d5bd0f7a293a077c05f01de00ec04940ef80be50d414780ef06120c845fc43099c0e3204147c0ef06120c547038c3a81df017c0778e1508a903be0c1825f1c2e03bc08c808700be109c6f89631051e097c94381c90f7e060c08c80bd261215ac0dd858f08e20f741028be916aa229cb6880469c3b474c91185192059385e02f84531c2b18ec04382749c1709242e693469be355cc7038df09c1303bc08c4e078f525c8c3804dfd8bb209249724df19be22f526f9c57f02ee0e54a174df1a6a2245a6f6c605121537ae1f58a4c9bbb193c36283029163199c38a88b09bb74ef412c823f0232032c9324dd984ce187c24381189bab16dc3024dd38d8a4de26e7c5d918f137365738bcd178e2d4c5e88bd30afe4dda6deca6d2bda31726ddc2d326f10506b0c8141256936e611b83029b6f36dc37e96269b6f475c37d91f09b6b57ec91d455382f215d40d192b10aa536c692896d69b5f0dacb014dada03214248094da99b52410c28690509b53143c28c923e9b4f0f5c16a4da585c60bd435f834f00160b2a6ccc2ef1f31365e31783389ae30d448654c7585da4b4254cd7270da929ee08481f301890c4e1898a9914f60d948af850f1fdd2a662868519208129ee827850f24790c4e1b1836f1ae10c4653d831306222a6253dcc75065229ea6adc6c51ab5362e44f83389af700d42194d7788023d4a6bad2d920c535c68af850d22d535be38583389adb195c9494d678cae19eca814d5d8786532c1664d5baa7a0b5c05983049ab3042401980a101861f843f5928f10e20b2c31184329a9f15dc0bc96010aad353601d80909a9703bc2554d498d8a4fc230dc2530c350a0e38582829a8f4d840a74d459792298c0398af09a834f44ad647198b6e1c6269fc67b2a010a8e02882a328cd349e2928d269047208c41583309a5b19bc13a455f8056157a693c7150b6e13b2692c285060934660bb948306f1343e1de8d689a1b0b9c36b926f2609342e0e583e903fd33f62e993e8889b11342564cfb8a72515267ac5132b6933ce17a95aa84f70474135870b024a204c3e1827b2ae13386322863f0d61336e26996b499771c2409394489963096410c4b4d99562d32653c40d02ee1fb25d6c2a3054e1d6a5d5c3a308312d7e1d884189697195ca454b4185aa02ccb624b3bae0a5c2a590c71928652b96097976e8d4f3e7c3a88fa28d471a8c353864e94a3598411f490b89165cfc24947a78f4e5bf245ec65b0cae1974923489da302466424b918c9123190c31e86aa90cb0cf41bf4861a77a08523d4c6830582199435787b50d611e9e208960c8ebf1d849ba475d849a0944519473d885e4d6ca5542838cf60dd4152869b11be49a408e8283001a0cda38bc04525d117a613680a10f851646a7b81508abf04146634527892e15346864521a7a6241a131c709099d08be0ee8142844f0ef444e4225aae603e4bb141fd8bb209249fe404784922b92014c60d0052011c44840298c1a011c0fe87bf19ca07f4113855f0b22179c3df8521005208943dd87b10a4e1cfc33686672e6e124a112c1fd044e157c2c98521008e18341178263044a2e42131c0470c1a342a117c0470c1a2caa112c1fd044e157c2c88029008e1c743d4860d044a08bc1318d148abf011c6dd4521844e07f4023860d0c16162c68644658d06113a131c39b08c9089e023860d0c12343c0fe87bf008e18343d8855f0bd208cc13187170b821edc29084d31a16345c6728d15044e2caa38bc5e703f917a60fe85e70c3d157e023860d03fa157c5c8452183fa1ec43df804700521c743d3860d044a182c6798d4d16760fbc6a587bb073614846a4455f8bd256520f0c1e1117912fe01b8e2888cb052c2be8a5088975c6c2ef436d86d60d641eb422ba52a11020feccf5008f011c430873d08961c5c014860727de11949c387970bd6129c25588650e7e157c11d82370f721d7c68e8d370c0e1cf45cb80290e3a1e9c1158225097e05141ad836d03fa0f5c67044bf8c0e1cf43ae8b9703822ccc39e80290e3a1e9c11582250c0e5c0425f48b18f6a1ebc39f48618e7a22c23aec73d08961c5c01487a90c16181c2b5875d27de11949c387970a5e129c25588650e7e) (ReplayFast.packedGroup 6 0x13cc33f83dd0f7a06544b0895b128e25344af87732afe0fa420786e5118e23543a187450f4a253a0cac7bd07ba10ac21485bd0c0e13cc32686410c96191c1278617118e1e041f481eb2d0613cc1278617119624340ca942b0eb21d144e287a5884e10aca1983a31542276a3c6c427085626bca1989b8832b0e241ca81950f1a26c455089ae8f1b13cc207892d01b6039492a89d91542271a3c0c97d12d225dc4bd8575081e1dccb994575884e10ac3a187451c8d15b638e80230c961e042ba817513ce0dac1ac82d90cfe0f542b647818c1e10a421584228edf1bb4a67467f884a10a4215856f0eea1dcc3b785bd13ba28644bb895b07f21e4c0a39179231e4694a9584ce8aeb13cc214842b04aa0fb49b893fd119223443b988f510c616f42ba895a8ae307ec38e85ff028a13cc212842903b215c42e587811432256c127867f07da52441cd885f10ba243447a84890eb21b2c3d2878c8cff1e040ec85cb02ea279c4dd8401043a035418689408ae30514279899b0ae24dc430b89e704a6093c2008e2b126d15c60ec88c911a223d44318571049e15d44f38e1f03ae4a6436692930f1e0f9c3de89e08aeb0fb4a488e77143115c60ec895b0ee61e3c1f383ed12a2279c0eb8e1e83f70d540fd816d0ae219fc2ba878183b2172c4d0467f83b21c74011864b0aea172c50c895b049e19fc1cd817513ce26ec2008e1f03ae277416482d91f6d19fe2798427085624bcb53867d941650cc4e6457586d640022b8c1d90e3a13cc011864b0ae20f9c1f6817513ce0b6470f81d713ba25443b985cb049e3f0430b82e72dce23222b8c35903b2193432080230c96191c214842b129626a44d085cb06ca40e48128fd71fda1c44412839b1f8205d416c435589e614bc44e41fb8e3a183c278842b0a8214dc0fd83dd06aa390412d90391fae04bc2b7877329e6541a2b7c4f303fa4ff4127894683f7183c214842b03f64004211c5bd1c7d07ee38e860f0c0e13cc2128427085210ac720825b2072404c812901d03f60f042b7894712ee093c3b98617118e232447a84230f1515be213901d085240942129013085640e438e860709e609241f88617118e232447a84230f161dcc4d044239bae1e0435e865b06b23f5c13784230cfa19fc46a41fb884a183c12d90130e3a13cc011864b0ade25444b689dd049e07341f7957f02ea232416e880311ea3f040fd92c3253115be307825b0046192c1f1817505ba3f041e183591fad15b61f883e712d9150644e84f38ad652142b684f30f6e27ca279c4f30a8215bc4f7456d8c1e5b344f7856d09e615ac7394541885615ac8e98b8e89e7474c2b5864d0c82192c32385750ae2256450684f30f6e397c508857d140913ce8e9856b084a10ac279853f06de1502279c57112ea192c32386410c9a25648e98025084a00642158a0502de052c926901309e6403a2b8d1d30ad64aa472d8570a55325542bb89f68aeb15d44f74e739ce627b291dc427085212c425489ea8adf27dc2b789eca4471c4441251d3a3a648ec30796cd255248ec2b58e73244615d62ba8954a55348ec2b5948513de15b44f648af915e10c291dc9f32476488a94cc78b25271dd43b989dca50310242078175137949be50a85f113bd48fe4ff8e21137948ee2fb89ed0ade1edc4fb457192aa15c44f6522393de474e2b59484a31b0cbc18d918c9ce7109421587391ce546360ba89b8a30338844db4a0f8f7a283a865c5fb128d28063728a009cef1dcc3c74e758062512a412c12f07860ce441293049ce705a42a24e71adfe23ba737c60b0c1213424c7c3dd131d2e3e21281690a81263e2098d6913cd22764cd898f171e279c213842906460c2c49e89b31a9603b44f5889d27060fac4b74b8f9cde24f44c78b8f08e139be012801f00460064b97830d064639ae0ba89b29cc30cec1c04e4b8cf235024c7c42508560dac1b48545131e27b25c7c36306ca263c5c789ec9c8b10a421587b3144716f450d4a1fa59210d250ed5e500f5264634096f0931f10942158fad23d2262682285032461261ea198a1093072754a198a1292cb12cc4a4c56313d525062e385d90b96250230cc5b10046109430180d5121516be2b5971e8ac7109c21484a68697060c2b1425b9c7e39144bf417582ea07944f3417593ce0d2c730825b0f7a24f44a48965127a171c20087b902ee092c0c8840d06e6388400f8647084e10a421587bf1ea60e241d8829729ca4e7c182856901b6287c3038e4b0c32231c44487dd02ea263cb3a8a2282eb0cb44c38989131626449c585af02e9252649e8965080239ac4af8f5307620cb44a4496592f60c9c4b3425b9cc2279c49e825b1c42109c215898328664fac1d187bd12ca263c50787b900e605e451187bf0aee0e7450e8e4b26d125961968d7712c9260e4b584011ea60ec44c1832d0f7a274212dc9e71cc2096c4b5894f1cd710041d98f5284b7279c9f58e61127a096c4b287bd065a25ea12dc25b13cd39864f38e431cc10eb61d691dc9c6f109c21586070c1618344ff895713fa164c71b4563884e10ac2c985629ccf009400f802300325cba730c7bd1cc139964ad85f112a1275e214842b13ae17c44f84e6183ce008c00c80d90c82192c370842508521232721c7b313cd2eae4e794331419096e12d8baa928324e40ec89408697279c1a58e42943f))) (q (q (ReplayFast.packedGroup 6 0x1b8c372918113f505c6304918d09e65d0c4688253084e10ac0bc856902e21fb406e80df0ada38843c6417989e65d0c463874511aa1b944d9832f02e9052637186ed137d007e21384290856408c81584972035001e4fb8179000e15d400f4007884e10ac17d9433039e27cc003801f0bda10a42538149032a03ec2f684f308365884309895b0b9a18644a3441b918e2224465890d09e625544e289eb02ee0e543a295f72cba335c20d8bad005a496caa684a28293181c68984c7127a231c129895513ea27c40a489c513d622240bb87450dc6037c3ee84a111a9131e27996210c3624da20dc24f26d50bee0e7801f084a10ac2d285fd1c61073e3d8801e832b48ec4fa4007800e05e600f842508561cec0b48b1a800f255400f80070bda27c2003c01f02f217bc30584f305f6001c0ca85711c860e6c0d187fb0f6225e49408943039a073c3ee4195800e007c33e867f02f21d0c305877b09e213cc12681a32cae353c49387fb0ffe19544528b73098e5bec47d86790812106c19a893310261ddc46b86e713d5001e3a1860b003e1dec27884f308361ba43fd8801114a24445b98557098e014c0ca80fb0cfa19fc20487590eb60ab432a86790c021cbc47d890311fa1f6493e8079292e001c37188130eee23620cac8a516e6131c2ab84f30e861dec2788e4307361d643ad82ad0caa1cbc47e927d032a525a374c4f3003e1cec0bc8425085619f433f9581028a2c6a33fce43003d0bee2a582fa8cfb0e6c72146018caa522447b45ed8bda39022f7c01f0c021094215873b1c6515d621284290dbe17f424445718486092c49c425b884e10ac3a1825a8adf10a421588d5275e1dcc93744a98c9a19043258647084e10ac3a1874512b250cc4a740ff81da349200fc0ff26a612a400f8e67064624f404680ed26bd007e012801f00460064b97830b136512a64f387bd02ea5cec4fa4423811a4d0a20ac74513950de6213842b0e861d145d543558f7e279a0a4c409081e39aa07fc0ff029227ca19ac427085212a20e7c0df01ba48fa0cac32f127905262fb8e28828f10a42158e6481ff25544fc81cf032a03fc0a3817513ce13cc2ec82490c2e231c4258149143226ec1aa8145066a277460d89a0866b13cc2ec82490c2e232c486883d0ffe0fe41bc89cd043e50dc6f9965d066a0a9c1b883b113150de61fc83a306760dc21aac4f30bb2092430b88c91006232c3ff8427085605544ee8355034254bc0bb867c86ab0fe4011864b0712106416c823307b105561f4934a829310a421596b8828f13cc2ec82490c2e23244018425085210ac9bb839b143217c42f589e302aa151a07fc4f30bb2092430b88c911ea231c45a841b0ee607344768355028e05241bc89e708120fbc9bb8b790f220e6c1778935082a52c407f92ac86f307343b984f30bb2092430b88c911ea0de41f88b7905de1e421bcc773084613cc2ec82490c2e205c30383788adb109c21589c7286627f21bcc41102ea0de43de89a688471934320864b0c8e5a0a20ac4f30492185c4688607084e10ac4968ca702f2261c4e943558bb2073427982490c2e2324401974902ea508c1f889e707ba0d5427982490c2e23443038995081e03744968ca702f2267a1aac35512750de64ca840f0dca23643a18745133d0d5613284f30c2e232c3ff8427085610641c483a3034254bc0b881770ad2272a0e7c195084a10ac0e78415128d073e0ca84250856073c20a897c839f093c4fc81950c1e13cc21284290856073c3ff88cb0c2e171c2a3816d0845073e4fc8195084e10ac0e7943305f7183c27985a51139073e0e78389072a27a46bb896a839f093c279842508560bec2a385c70c2e232c48681cf1be617fc4b542fb89e605140b681a102ee25aa0e7c24f0c0e13cc20d8425085620f40e782fb0ada05dc3a283792cba50dc0d0875904de049432a82a70cf601440a2802d256e151c3f785c724d204744098617069e0d5446386e9275d15b6212842b12d610560b685ff0a8d0bee386871f0eb1073e41e84f3049e073c0d081771389073e279824f0c0e13c4212842b028a00b42a385c70c2e231c46882fb0246054c3f7811d039e27c40e889c506ab1d141bc8d6f0eb1073e20d8429085617c42f7896d126225ac0e79529286d0bee45a85c7005a13c4279842908564bac4f885f10bde25b42ba896b275e1d6c1bc8ca7286e0bec33a8125009a0a9c14081530fee20720fdc427085605e40bb8982832b13cc21284290e3a06544b18a2503f617fc1aa848b01aa25142b194c314050d56465890d082a0e241cd8d7713cd07ee0ca8a2512c61c744bf835509e6109c21581fb02ea279c4e0840f0ada244420a839513aa50cc50981791c8a5adc06d80e524aa280a2b6c4f3085210ac40b957f144510562798427085610520fdc24f09e6109c215839b03f610563ac942b04b71d144c141fb89e62444489881710c655fc20a92bb07c227920cac71d09e207ec2b883550ada06540ba825b12ce13cc214842b07de4ddc2ec856f07361dcc2de895a84b710a4215897d07de17642b787730b7a28620cac1fb0ae20d5438e860f09e610a421585bd04b606544f3958f26e2232c46488d1121a23d4431867f12fa28641f78e768cff13cc33f89470aea0e6c3ac467f87de593473b839b12b5065621584290b7a13c42b6871d0c0e) (ReplayFast.packedGroup 6 0x150400380bf884e10aca63402582e227dc00f80bf02f1007e0b880190c9a1904003873f004627dc21589f9039e1c9490e4019800e27b43268641000e1cfc01189f70192083400f8221028e030400c8497036900662818023000e009400c842703fe407a060c0c1003e001c01181490c09051e21382210c9a1904003873f085647f40648497028d030610680c90c9a1904003873f02aa03020a3c42903f50306213842b0182144c28091fa8183109c2158146803f007c71480c0828f47f427d91fe8183007c0a380c103b203243268641000e1cfc4fb8425084e10a421581a12502285424485cf0d9648cc16e81fb894e27aa0d0c01f028e0304064864d0c82001c39f84270baa47fc0aac4971291051e21284290916035411440c1803e008c4fb87250592279200fc20d13ee171c2fd80c10e4a140428c8a21028e258c0b1801f0ac6280a0a3c25b09e6109c215824f03f64bf446587ff115206842aa8395130503062fd820d0192193432080070e7e27dc2798427085210ac108923123fa125c0a380c10b42152c253856d140627fc0aa8956818300d40a28427085647f424b84f32462079c320864b084a10a40c882fb1e2e06ec59d83351f2a1234051810901821f8c44686e10dde12f219ac42b0426263c8d542fb884e10ac8fe805305f63e5424392390cb6043449442fb8146041ca8a4147841a109c3268641000e1cfc215821123fa398c279923103ce17cc2fd85c701921094214903d041e3e5424680a300661b2c0a3819103663c5c08380532a2908462f9820d0192193432080070e7e27dc28189490bf6171c21284270852125c71c901f041e084424691890d960b7450d8a150962285c3de89e707da268216ec4990b5a13144fc802909e6109c215974d1242246440b88d50e8a0de4258937113ce1ef4507943313a108364fb820d0c9a1904003873f084a10a4213931712910b260eb89f70e4a0ff494d82299c5225144b28a20836b073c0bcc4270852152c253834b0ada280c4b8961f12ad03263268641000e1cfc4fb84250852032410691d08193193432080070e7e10a421581790442483427d80c90be6193432080070e7e10ac2148221241a13ec06481790bf6193432080070e7e10a411081790856483427d80c90a0640a41089195041e109c8fb8e4909e6483c212848d0d96051c0da898f2291051e01489f7000e109c214842b0b4250cc2538229028e0de450a82c913fd051e4fb8147129e2734127974d25ba4bf20a3c9f70052008c3a2815512ae051c164c49b25ce5d320aac74502a908a62798a2112c627541278ae2844308344fb417993ee05e4106c72513f105e60bc864d0c82001c39f8023004a0064214842b241a13ec28180c9205218140ffc16f0696073e4f784c513ad05e601181498b52275a064c425085210ac8e5920b0a02484a050c4292411008e0648023014202fe2fd8e28814302844b74023804602844fb80bf12f2001c4b987251c761dd40a4896707ce5bd43c782210799052605089f7017e25e40038973039e05d44b482c912cd008e4f98149000e27b44fb80bf0c9a190400380c90e7e0f0401280230c961094214842b0e4a17540e7933502f205d41a482dd223642ec1e191b9041a122a0aac3952a09052600389ed02aa05e44fb80bf084e10ac39289f302921d142b4818309524ffc4cb41498b8e05240e789e70c0e1c943ba840b09e61094213842911b223543ab88171232184c3c7878b07ce1b2c37b84a7091a1ef406a8dbc8293073c0ba8427085210ac0ff8149095e08f42b44149829228044da41ff839e1ef44f341cf8eea09546f84179884e10aca198155800e13cc2ce889c817f03244fc40a1819227e400380a10bb627b2050c1cf000e0284124824706aa281a050c0bf0ac638dc0e7800713f605e41f489f70eea072c20582fb136e05d419a86e30dce055442980a104521fb20aac007039e282427988d10c2e1eec50340a187d2072c404885303fe05549d680a10062048417082cb104e054219ac3e90eea072c20587ab2d32202443188530e4607fc0aa964f1cea0f2a17dc3e90eea072c205842508521bb43d588db101223d40ff8e2f017a1b2c24642238c1a1dba05fc1cf0782001c011864b05b6267405f89b702ea0c8c9bc893e817f389c12181cb18362144403946f017e27ec19a893e839f0fa44fb877503ce1934320800701921cfc1e084f3004a109400c842b0e4a1e3c0fe89191096073c0b782232665073e003864d0c82032439f89f7039e10941f4872508564ccc27987750f1e246442581fd03ce0f04111c2230822101a111c17513ce1efc32686410c96191c4de8c1b1345073e3ba89f707d21c943c78921100e05149a689e707660da46b440c98b6203220cac00709e6168c44e40c98f6203220bcc9f7000e109c215819481931ebc0644171800e27b2064c9f50192390c19289a0819327cc4fb800709e605c449e833502f21b8c37289fb136a088c2e481750ada0e3c9b888cb0dea03220bcc00702f227b20cac7430e8a27220bcc171127a05e425887790c12102c4fb84f3084e10ac11185c90c26231c46a8745138a50cc4f74179866a102c4fb800709e627ec111856d0e8a4acc30c897082e307443bc8609081627dc00384f304a612dcba188c702e21d0c48a817882e305c44fb417991aa)) (q (ReplayFast.packedGroup 6 0x240c1be439f80fa3bcca1c91bf0ce210f428f91a90e1214b48db84f108f2464ca5d889711f60df6a55959923750b6601881f5256d01f603e87ef0fe61fc444b87e50f8a515427885330a3e14b48df91a9236e049c38484cf099a52ec2d4854b232611e48cf8f77020e20eca59909f20ea1b1c05c951f27b209f6a0882d880fb00b40cc945509e2147c0a881272351000697f829b000246ecacc82bf056a3bcc899907500a201f440e881b0fb2211430c8843200a1d4c1b791be80fb4bfc14d80012376566477982b520ea014415f9133033e19c403e837306ea43741ac8357237e40143a98511005a18643eb92af108a22cca4f83a10b0e46a4185854b28ae0a0427592f12a1219cc29193810d8e5a2203ec05104fa0c34185807d108e0e7a000c8a525fe19c434d88df11ca239c934811d0fee1f64424837d2266210c77982b320ea22d4802819d07420c2c1a7800109e210f245ac36f06ae46fc86e88a78caa0a0a421c19f00fa0c8c1d0437da5fe0af41b183651de640148df837d0c311a6e45292ff0c361bbc34d9133057a0d8c1db83b107723bcc802819b164d1a6e452861b108646fc32a869b0cf641d41598ef3064e0c940cf807d0742211e42287d6908722941b78359200a43740ce88a71086211c93487d9116a3bcc15990750cf60dd4187827e916b0674193807c914f0c941d048a58eaa1d3c8998365237d227601d8d2c86fb012c0298051230e41d434382b106fa0a5a444c5190f924c04ad44865840208fa431ccb3072a2cca430c4ab11c2248a300c7330c01217e2bf965d254e37ca0fec77507d207f22b7c3a50add057612c815c90bb003c00280c290973d141598e82907700b40838ba488bf18a422f482785764b2a412c6f725bd208e1ca89909033017415d938e901f0fbc45c48098d02204a0e6c1cd1c15201eb4a849e900719749ac48018df2051a3ffc52d28a91fd615087f48ff70ab432647f5a992243a3f6ca33146215cc51b47dda572219c08e81250e1656fc32e92b929be21b41ca947c8fa754740a847ab853e582a3d2c6850d5d1e3e01a8d468f1b00d43fa478baeda003c13147818e5e18bc94447778f0634ea3b7ca4d148a172c523475d8ff223ca3abc5d50b92316a3a4cab90baa2b1a39fc01b01251cee2bc933a82f71d240bd46dd8db61b7424f472384160262218c03508611c7638586590f0a1afc39788fb251e04746ae470d857e4bfa37ac037150e009c08896308dd3049c28184cc8dcf197428987832a4610da333c5d30ccd1a8e32f86e08d3f174cb3141d581721b1c16c40f981f2075234ec257265a085207bc0f7004d19fe1d393c28cfb094cb7a4667839a4bacb25964e8c9f55cc47097628c9b014c086931b29450006000800d02a1192e17088232b55191e4078444899f049c26746418ee6172c46a88c70c2d186e34f86210d39186601694cc800f001c6ee4613800e376a300c0070ccd17ce00393f88be3001c35144bf800e12fa0f0c00703c117be00388608bdb001cb9e45d1800e4ef22d8c0072e95058600381608b5f001cb8645ad800e597a2d0c0072ded15d60038b448ae3001cb7c4173800e05ca2b7c007216d15b600396a882bb001c0ae4563800e229a2abc007194515060038cbc89f7001c66944f3800e4e8a263c0070fa5131600393cc8953001c93244a3800e498a0c5c00703151286003925c804f001c013449f800e193a24dd671159d12663c186d4885710ac41b444d8cb624a2215c893097910a6092870b1021109e12493c8884b09245bc441b81ea5a3a20ac58d2da50f3607b844c8797197467a41dd84aa1d720c2c18510c901fe0ee807e86f300a46e843558052386a1a5c0291b350d260148e52867700a472843358052379a17dc0291be90be60148e0085bb00a46f742c9805236ca12dc0291ca908a60148e3c844300a4726421180523962106c0291c5907fe0148e4e83f7001c9aa401184de00420ecc41115ad073e3058c58836b090cb7741a1871a20ea0cac0291c1906363a28177081e18240e882312c4620fc17c837a82f309945af4175ac32168a0b8c0ad02310556003808d2e1905262ac93d8828f0b8c40c40c98c525552060cd37172e174c69540bf9f5a24942d7898881433b1c76887111e2d00962e885db0bae35fa011cf71233607d47fd401f831a4964a014007800e007c4f383251ccd001e00387b513e9007e3dc8006803300bc50e400781821ec44fc800702e2173c0644007803e051c011864d0c82001c39f801902e227dc3928e57014200940a4849f0c1a109c215878f123223543a2819528662712011c64d0c82001c39f801902e227dc39280bf1cae02840128149093e18341a580c90ee61e3c011891911aa1d0c20a4023817e193432080070e7e00640b889f70e4a395c05080250292127c306878f123223541d3834b004627dc3a191dd0676276a0a4c42723f102fe0b889f70e4a02fc012860d004613cc214842b13be4a041bc85f1142a1dcc3c7891f123224342b796930dda0e244de8175071e0e6c1cc89cf12ba263419d8285267d007e05f89f306aa05241f7801f069610444fb895302e21c9400c864d0c82001c39f84f3084a10ac91491db243a432c281824d2d4e17ec4b54149884e10aca19801e828f1dcc064c02313ad02fe00385410c1e02fa012c0250183) (q (ReplayFast.packedGroup 6 0xb7c4ab497586ae2c524abc7cf12ea2a445558ab11b9e290216fc96f28aa5a6c4cf86df13460ac43de82b305be255a499c28905fa0a1c2e29315133e268c1588285056625bc4d482b10f7a0a1415982770f5e12ac3dd97630916171c3e78975155e2a5c5448a9115562ac412a838f0eea2334598874f22611f3e3e78933154926a617587bd0f763314b4d89a702c61a724d3c5a7284256345158f6293470acc4b78116933f09c44be82b1133e1ecc20c88b11b7126869bc949a933f25bc4cd9588933b58547b0499b8566045a4b7c27112de4d4418285f31336253a4b7d5a104e20a24143896f0ae24de418180d9133708dc24381d2932f0c14180823b07ae356a4cac10d2d9526462418ee120d245044479150931f3fc4770819b22c1260e89a91310e9e44b24b2ca8f07ce2a8a453c751114d1a7e191830d18de0f9c63d461592c602f406c809907b211b484c8983131a0434186832719322dbc6388c93160e072c2ec857f0c2911b605e89630d96121c236898912ca1a7a4c6c987061e28a41ca8a72931715c459782d49313258c4c3830f12ca1b34542498794922a4c5648ad126e62a0234fc30d19322dbc34f8c9092c7258c4c3830d19320fc45b7498794920fc456849839de60b8c75c494f8082478234cc94f061e1a624bfc0af1b4d02b605680d892fb0c142f9823b060222c46ad8341286125eeb02940c92f33ae41708e828507212c141497792ee2ca459b83e7161925c6353897092ef0bb41758f3f03323a424bac109020a3ba24b9ccad072a2ca24b8cccd07ce34224add615021a3a3c3a88e92916319aca9d484b85de041477947cf909618060868f708b8b0d3c4ad857086430c84191830d18f60fc45b442df8f7a0acc16f82eb08260c842e28e7d021a3d322e2c28705121eec3da87010f7a0bf44b7834f017202d49f98b7d17022e1425996150c0222c43e785c5171218147c5496f92d615c24abc2eb1ec24c2c190c95706411a9e17682eb0d4d01f61ac836d070651a2000d1bb00fa00024b0c96105da0bac7b4493192623dd24b6c7ad0dc1257e4af82df05d63d224b5d53d12b7076c4ad496792ce0c94b354969833e06648214967945a0c9c5924965864e0c3c51e8a8519fa29f24b1c327061e28f41f88a8492c33d7c177913292bf3d7c17090908c3344a476991312266449c8929279198d000600091b085073bcc8dd913322fa0a0c32b8619200925760ed823e92b70b44403c273100d2076a7e947710390c7618e8e16928700742f64219847608dc10c464d805e195c32643eb87d6250c5c143eb87da0fac5ce47cf8f9e0fb41f58ba892b308dc0e9495787da37aa447c10d053e0a023e7ccf907e22e1a190ca3f07e22a8a18fc4972a8221f443b87cf111e53f418f83210979255655883271a75254e22a95ac92a31e54370494f8d320c9caec431d863a0c7c54b494d99ce0c8c553442b885655c24a5d2a508312526b988d12928f04344a2c2f50503014401780790fa21f6c934887105021884483494387e233c24a0c6572a0524e649c80c0927f06dc0d4823e8d33014433d82ad005e195c34c493d8caa193249dc6572b9924e63748c85061633c234cd2910d320c3498d493784ca046249ac0510cf652920dcc1ab037208fa499cf6f1eda125c7b849318ea23de2497cc7316020e6c64149298f725d1a493cd0f14f1184e2388b1f291a184c7308cc4924b174411f4921aaea0a52293cfeb1fd23fb47f185271fc9247eaeb8add244a1be49134919ac0a577a48ad5db01b1076648a8b1d03b124565888d2e92272a24557838f152d24465308a5d071e29ba47ed4010f2123de00e84ee91db1ee43de86b291a7234c53148e780621fdc3f495c283b307645c148e599562c4c5a648d3986212cc61c48d19e5a120c7f6453b8a763fa42918fec8a7714ec295915690474dbc28f8fe88a4f125c29345418f9e208c59545278a4e18442a08d10916b1bec24c48a5871e2c7a445c03129f20312424c6bf1a19211e90c9101215e46649119204908b05a41b848439562345c2598d36907719643c18e710931206e1828a4e901b19643c18499297e1cc23c5c6590d7a10842d5870911a618e444192830f151646018859129d11f5e08c95af028613ea3c8cc3d186a15cc61c46e98bb2172c5ca469b83be187e0ed80268c33066415492ec8beb00aca4e45e98f665b7466245418bea187a279c2570102150411f80e9021e13cc10b4587846e4d12275c181047d05860c1825702c24a1c0de808b0ba1134e0ac816703f5133e12f80ed047d0e8699886c509190e7e269888a869f0b3c1814283a2660dbc8df87510caa0d5c86e870b069e45f4b8482830a1a140483a91b123520e7c0a49186873f1d441578e4a869f44cc8df87510d1601f48d8876d000230f203ec0490ce201f4935900480fb0e7c8df865525fe0a6c03e9133069a0ac415e90dd20ea3bcc385812500a219ec016834f11be467c34592510d310d3e1379269023a0d3c19c82f305ea0f0484f931505aa464c04d84210f850e7e1b78365226601f480240558cba00cc385841f024a146495c88031112219c436824303d2047446e95bf06721cbc0bb87750f2231e447a85e900aa20321bec7090dd10b66291945480fb19c403e8ef3087a50e4278851f0a5a46fc8d491b70e120e7c7bb82d90fee) (ReplayFast.packedGroup 6 0x2a2230ac70b0e7917a61d895888b8b2abc1938d3888472a2c51a95f715910dd61e880b52a790cf648d95f686432104aa74179807617cc182801d26050006000817917ae1ef40008bea82f300040bc892104831ef418e41d7855a25020bcc0012c8a57a2000c1d70f7a05e453c832104823d2c00082bf12c205e40eb86a90f7a0ad4acc8271060a17cc11b80b301ea06142b689568483075c0bc824105db1ef453c4241848205e400081d70d520afc3de82b52b3209c41798305129e17cc11b85b10b0e06140e98957090641748948ed3111e448a120c2ed02f200040eb86a9057e1ef419082b52b3209c44a482f3060a253c2f98237047a5b7c0c281d312ae26420bcc0012b32045c00082bf064205e484c81d700020ad49a886a9057e1ef4acc82712d420e14236935f0846056427d417982f2075c00082b526a203ec35486a1057e1ef41909599053602bc0ea82d51a963984b5093c712fe18543dd87af06ae012cac58cc1084609042274283872a2c8a120d59908da44cc76996cb224651542418cdb050505e6190824100020afc84c81d7056a4d443de86a92b325a849e385e92b1605e2120c1d700020ad49a887bd2b325a849e386150f5e562c1f541d78642000415f827303ae09047a5833d2bbe07543df841910961ee411b86ab0d0612bc68995ba86db08dc11e84d3037909060eb83210002566419e82412bbd0cf60eb833c8643000415a832106da1ef43508a7904e20c0418285f3016625aa1b6c32100020db4aef87b32e5a24a21b6c321067b000415a86192b1105e60bc8001057e0ad4acc80cb2dbe15c40c2846c8643000437f81d685bf0dd4ba7428388da17120ebc001056a05e403ed35117b5000613882df067a000415e807d1e9625840ea81d7050629e43df8d0f08321ef4aed80910f7208cc11b82d500be126c1b684af1262344cadc41d780020af419e807d12c20b7c141884b153e1ebc190869f03ae1ed41b686a715050a0e03e833d00020af414189608d3314b424740bb894213ec05d464d971a0f9466546139306184c8de8753235d184e3a887552365180612b821487b30c2c57f8c6d071a2c2203ec001057a0cf416f827100fa257c3008a790f7e397468787b308321ef4aed87b9046615bc1ec849b131a0c341938c808c030cf403e8001057a257c141c2df02f22f6c000808d057a0acc19e93cf0f6a0e14236407d80020b7c9f3801b00fa249c6a6407d85be4f9c05a86c505ae201c0bc8bdb01660cf4abc81d51a960004046867305660af4730801b00fa0a6c3da811904b21b7c344836d08a211b48988f5f050651542408cdb0b8b24e4897446d925e0c2c499428397b61bbc49d912322fe24bc3a896bc80fb000415e82b3067a0b7c138894902f20234041807d17b6257c2098179163e1ed4309948d030a13ea03ec2df27ce02cc19e817917b6046412c87af07d5000616f846d14f20b7c19e85c51e9611b41d884190f7a212c16289610f7208cc11a807d093624c4177800105051716236833d05be09c41398a790f7e397468783b10f6610643de884b0dc21ee4119823711620f64361849b12f2257c05d856f131a0414300446d822e0cf616f827108da0cf42e28a788c2b02bc4c545c59cba343c48a433d88da0cf416f8a79048309c413987bf1cba343c1d887b308321ef404c80d9015a1ee4120823501621b2424d85750c2911b60bc833d05be1c045ed433d85be0cf453c940f04e21efc72e83b10f6610643de80d9015a09041ec846c867b0cf4041808d057a0acc0bc82df281e17141388bdb0f6a1eec3d7864d02e607842438939225e427483882f5125d193606a811117b6043c11f87af0f7611fc06684870316170c2d29311127246b219ec0d502f20b7c24285c517b61a64162833d08fe1ebc3dd93c70536121c2e189391dde46d48cd91790c9a460a34cc2df02f2171415880d5090a2f6c3d787bb278e11fc24385c312723bbc8da90710d3245e22e2c2df0b8a252234fc69f12ca0c2c1ef8a7492c72d1c0a945c582f2171219ec2b128d64f64bb18069259a355419e8570929329e4425ce5d0f661ef44b145e98bd20faa2e2c2df17b61ebc06a83ea85bf171416f87008d3b114c22886430ab21a722e2c5c50c321f3e9a895888d3b0b6c1a081428c330ec44a545c585be1c0416f86190d3a3d2c17e8289050e171498a899b056609dc2558db12ec62ab442587ce91cb067c59a428385063dda34ec2df0c323d2c17e8289050e17141588961050a0acc20988e50f6a1ebc3de897106de25dc34e8cc491cb0b7c30c8f4b05fa0a2414385c5262a0bb417582b311ca12ac4a48f8e91cb079408982591989186616f87012b4209c44cf896f050e0a1414482b305620b7c13882fd0b8a186472e958904e20a1c16f82b105660a24142896f05fa171406a861985fa02640f28099262a1862192c8e5064a24ca30cc0fb095636c49af976319da2cd465a838d0c3125bead0827112de267e9bc80d91cba56224b7c2fd05120a1c2e2827112de3974b9b496f8132079466242df84e20b7c18283010be608ec5978d5a85bf267c4b7827105620acc142828713460b7c181823701e215b44af87bd0f6a255e51583231267523458f42df933e268c1438289056609dc4b786cb058e0bf436285c5262a1ed4499945510c21b7cb4d97630f76)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x10041b4856d0b622554353969d038602c42ec856b008e2c740e584890bd633422e2c07f0cfa2964000859f08020d7455987bf058a02c4055946b095e1ee42e24773864e0c3c53f8989049228f2211c77308460c346498c6b2bee2c1a3b9c327061e29fc51495f714e519f6000859f080619f2353cc7f061e34ca302c0bf0c091a76154829d1d6119f62cf800106ba01041b480cd0b5e1efc03f83f906a209943dc80d52d424f1c08d84fb02862ddc33e82c517d519f603f946b2eca59ecb9685b12c56320469d8cd526e634ca302c84b061e32245b68b1d190d17960098be300c916c65b5830f1731167e03f8bda89b31e740cc82ef1e31122e75b82e3131d09063a285e4840b3d8c177916080ff0814245937900fe0902102c07f2bd2079410244d5ae5a5d6a048c01b0121122e245807f0f7a57a40f2848b840a1c04000807f2e2e0054a9e83ff116224841fc831c840b31dc03fc2050f7a081403f870083b31a9c922407f80fe181410286df00020d44102807f06060db40ec830100c203c411e823b080e16c4158827106d615c40a1848b0f7601fc9eb83012ec60a1418180f126f20a6c3b6967b12ae3fac76d915f228a458c8a5802d1279122e3dd87b516ed0dd61a083da86db0edc1b641d980fe0c0c11d96c300010246009894280ff000403f82b3040a00ec2f98021060a08f411b801d2c724fd43da82bd06d20d440a1809103821a740ec870082c300041ee894d02c20c8c6758cf119de33a43b9867c82c3244c0b041d98f76076434486dc812301fc159803b0be600749a8809085fb47a489d90e923ca229c83d416592e6342203fc2050f7a08143d7820500fe1c020b0caab12522a5a03fc20500021eec3da807f0cd60da41ae8587058a0a24003828703860dac138835106ea1ed49af859f0e360524a0881d90ae20b3c203816102ca16720ecd37d09ba167203fc2050e020004138807f03b219ac1ae82c505fa0a24003828727420dac1a883690d9608143dd871b10c64c5420393f32ec6122ca2a84810a3e135426c93112b1a255c5558ab11552172c8ae448b80020f7424585c70bfe169ca1089a712ae24c617c9163218e45147f58e0300aa44ea431c3fd059e09a4a14857083b335241fe809880ff19ac000835d058a0bf41448007050e4e841b5835106ea0da410283dd0f764e0c03f959d080e045c16780bd08fe15c438d88e10b864df426e931112d224c40ec88631a690a0e65482831a0125a65c98d291a3a2c7468d4929919a1d263a485c90b962af230cc24f14590b4e38d942909aa063a102c2050c0a0b4c72e89a08c0b0acc18042d3840a24a4000836906a209c41ae836b26f20c0c11d823d01e2161c0fd80d9028626843df87b916ee18144b482ef05c63d3c7948f551cfa51b47a84205800208142008205125200041b4835104e609c40f283b107f2026498a861904c20b4cb1c82c50be605f40e081432a421232169c2050c3209843dc800107f24c541d887bf03ca09c404c836b04e60d441b4892905660a2414381c30ada0b4c24f871b091a147cb4e496ba45e1d4491549698eda210459b891b92d23a9c0ce8f189083509c6da479da61e39ec0ce8e8a8c3308141d8800106d618643b683f90f7e07949f593f30b8b344c2e24619800208141fc931503ca09c404c89290c321a64a2a86188c2b195430a4619800208141fc931503ca09c404c8929091917162e2891b0c32270cb368d32864b16dca8f4205925200041b4835104e609c41ae820507fe101498a8325056658e42f9830526a25ac44bd8237047a050c04881c12a421e72192c3252b111e76000879d09211f3e28185191f291c8e7988f410a023cda192c00106ba0b1417e827106d20c949cc95a102a90c9610287ad00020d741628277274224a4192460585a22cdc271c4e305de263a271d30f1d010b467b582d105de2102168cf630e9e3d9a102c20505661f3a102c00106ba0b14144828705fa138cac4807f84e60d441b4807f1582044ca1695c104ce101c16882cf093e15c40a184dd09ca181203fc27306a20da4ad08213040a15c420382d12d424bd424f814309ba01fa2cfd5a10e4615b2271d58900020d7416282fd050e0a241b5827306a20da44b5939b1582044ca1695c104ce101c16882cf093e15c40a184dd09c6167c3b687c092d700041ae82c5050e0a241b5827304e20d441b489292b4215c40aa896b0eda08144b7897109ba147c998848892e35a840a1496f800208141ae836b0eda0d441b4945512de1edc2cf496f8316050c2ac84e109120f46a08951e840b0f44102496ba5ea1f02102c205080d25866ea848c9083509c8b0407f842611f4302840700fe2102498c93112c2145428b914292c344f428c916692634a847f085131fd924a60008369125224c44b593d712c20b143df8d1f06060a1cbb18d13047608f407885870f7200041a882710ae259ec0a18b772bfe246a4b5c7b311612586158830092bf3efc1708f389293143c288850b23dd24ce84a82e11ec524c649793792b1124be000879b116124a601d82b312f9249e5a183270fdb2afc3f6491b945e0c9c59a488f83c2170a420c2d1093d0c9600083dd064a5994b0d8edf1081212e6b58ba7167e3594b168d60908332d40d08cec900f227c56c46a78a32145c8f6469f9ab60c0230cccb5064e) (ReplayFast.packedGroup 6 0x352ca8582d12702059449c915c85a31b2c03f800107ba171c240846d12623d8a0a0c0bb02e61eec11780610112023403f82591c121ef49e7811901d24f9c16985670aca5d8c27d814109ae508415e82d085a701fc12c811901d24f9c05d81730f7608bc030808d26220af4b6c82d188da24ca0b9c0610112020c05d807f000205cc380940f0f7a1ebc1ba417381761ebc0b9428395be0184036807f00020f7414181c882e702ec38080bb00c20af43de8001056615ac117808d00da01fc1ee86cb02e6075436293ab10c20ff43dd8adf279e169c2d2838509e2336c1af8165039224e4168828399de33c46398ca519d233946758b8310be1e4c3a6840f0dda19020b2cadf07b20b4c0b282830bb25ba2169c00107ba0f640b282830c2e232447a9407162233fa0b9c35106d20224041808d279e17143dd84af0b4e09640b9851d0fad0b4618588cd18fd08be3da80ba839301fcb6040bb817601fc05f418f8b8a101a0b9c173042d02fe3dc8bda8177018405d808d017d02ee05d80bf80fe4fec0c740bb80c2022405f80bb00fe000433e859f080610041fc87bf03920acc1b5835107020b8411782d52c860b4442082d31b310b863df93cf126e58ac27d94212da64c4216acd831776338c6c49373192d0b4e3a88395197e330c5ba81fd1941072603080bf0112167c3df800106a20da40e4422f95c22c645838b4926e62d3a0e4c265279e24dc3eb8b7709f5063e03f9634817f01fc03080bf011a577c3df83bd000200dc5f1849b01761004a0680ab03720dac000807f00c200dcaef83fb1aaa344c833896b243e0b8c3aa90b2822342541719160817f044405f80010806167a088c061006e00045f195db150e233c95540bf80c20af42cf87bf05aa00041b582b3021e044404180bb00fe0d44139836908020e040e4822f017e11f46a586c92a161a2424f871b2852063c37a40bf8f7e16949888381021e044416984bf08f250a42a480bf191635ac65c8b2d072a35d2169c10f022200dc6a586c92a161a2424f888f0e36583ca1482d30de908be05d806101060af4159800106d60b542cf87bf06a209cc1b48401070207241fc810f022200dc11782e1044e1592170d42905bf03342b8422f80c20b8438d85a7017a01fc00083dd061e11f4364849f0d12157437a822f05bd0c3e05e807f00020f742a384790b7a0b7e2f2807f0d4e16c469d937319a9072603f830f1dbe589416f962b0392169216fc19d160107262a58061061e043c08885a709e20b8438d81c908f2120c6a585bd123e0b7c030806d00fe1a9c6338cd719050b7eb7686fb0dfa493c84482df2469072603082e10b4e13c42b59625061e02f403f800107ba36dc45e80350a8e171c23e86c9093e1a242ae86f5047e047c0e4843510e21fe40a98151008e32541ca8c6885c32ddc2ad86f485ab01fc00080af05aa0fe45ed4227819a062a05dc07f000202ecaef840305c201fc05d95df0d960184000860501161efc04283690cd622c42e286e108021dcc361856b0b42089a302c07f0176577c3658001040a1efc20083f90ee64fecb2142e180021e6c05d800100c200dc5f18485090e01fcaef86cb0f7e0da4335836b06a2212c2008773281a15acaed80ab0a9209849438d28817700043cd867d0c0a0184044808d00025cb41b4866b11620dac1a886e10d86167c13287bf01764f3c49b8d4b0fae03a4b6495212cf624cc85c87dd16a21d4485a82e11f311f7685782e11f1102ee030866b0b3e00041a8867d056622c437086c306d60da4b9686050f7e09940308089011a56bc9e789371a9602ec3eb80e92d922ddcb3d893312be42e417e92b90a32219c3ee9295220243cc82b954121f1212ea9d83da8c0b01840448083011a000405e8111021e12142cf87bf0f665cb4243847f01aa03346a580272ba204c4a14967b0b7a0dac03f800107ba151ca6386048cfb0ec42cf43fb813202bc1fd82d48b8b0d441ed81df03b615c21bac0cd01aa009c20381db06e9018603087bd00fe29e408b80d5000201fc0308701022e4f1ca0786df2d8612be3de84068847108c549830d18e1108e193830f14e90eb6b37884a875757c4193830f150901862cf80010802167c000840300c10816b1b8327061e28a2030c07f0b8a29641d5859f00020fe41d883510f7e0dac03087b9075a4b3424d89270b4a1dcc36582ef040a3e643a88f9a80c3167c3dc807f0b8a29642cf83b1058a00041fc946904ee0dac3df836904e60eac24d80610cfa12bc21181c30ad61dcc177899c895f00042cf807f14b20dac1d887bf07f20eac37e8987261604244ad4061893651ac13b86cb2e5a1b843b982990d8615ac03084af0386344c211484b95160c34635477380020f743b98987061a324c64c8b6f084e31c23b9c00107ba0c9c1878a3d150a29d42138a7e8cfb19f4b598f9e8cfb0b8417790bc8b8b045c1d5c59f0002100433e8ab3015602c4000859f0b8a01fc33e8a5906d60eac3df83510f720eb4966849b124e12ac2d28d132dd519f62e2807f019a034c2b78bea8b8b171402180010cfa2f8c03f80bd0b3e100c1fc840108f21efc24185c30ee658cc4c3415586d203340aa45e599262dbc6488c972c5a2c1a2e2c59f0002100c02080010cfa2f8c03f8a59017a167c1ee85c5077a1efc13087b9058a1794bb2972d07f2)) (q (ReplayFast.packedGroup 6 0x307c9dc8c38861f173c62a430d8caa0b82030c0372cfe018401340c181821ba45ce85cd1a61025604a869b037107860f085be861745ec8de90db2baa400a17ecef51dca3a6caea8ec085df17245d942ed826250a42a242e3aeaa56da00fc01f0b490b86153893485af11cc2dd849285ab115497d42b9892e12f4abe9474840b15fca98406b80d607820c2c4a3004e04c40e04055920201520b2d1bf22fa401440190dc80fb0d441ae838280af097c0aa9342808f011c59b88a5161d011ea46838d073632da008c3b704e215b2000c001008e0594af44001830a004415a8301008e0594aef80010022015c3dc807c830b015c0b2892e82e705dca2d943682cb015c37f801082c302d4b04405780ae058402395e882c31ef402b80470639015e02b87b902c102fe28f945480ff123424985e72a3d015e02b87bf02c1015e02b807f076202fa0b0c07f017f011ca4d40578002015c00882b5017e0c14078830100fe0fe444882da817f0044acc800106d2015c15a83050b0e01fc0238967017e05cc02b8165002102fe023801100020ad44a784050f81015e03f80472bbe1efc008959900fe02fc023807f2bbe0ec403f80472bbe0584000836900ae070a0b0c07f008e08140b095df00020da40b980578ad6100402395df00020fe4201877305de015a0b0c04700fe577c1d880bd008e01fc24d95df02c215ac3d98057808e0eacaef800107ba10041fc877308461b344c3830d00ae072c5b74161808e01fc0008161040a0da40e1416180220ad4023807f2bbe00040b0804107f50586023807f00020da41a8848b07020e541d6407f8022566403f41118a32537a03fc7bb0f7a004415f811102c201fc0088587056a0c120b0c0110d52058403f816580020ad41829639047a03c407a816482c30004008807f02c20da415c416180220afc0b08001030a0da40b942b983860ae41828237047a536a0c2c047163e0c8c51741618002011c00886a900fe5684aaf82f30d420d7415a804115660c149fa96390be60c041a883fd080a084c11e836d2d92061498a8143271a02ec0b094552ec24c444ab9063228e451418f914a82c3011cad080011566557c6d7942102c105ce0b984e285a71b2424f407f8f7a29e4023c04700fd0b4605a82da8507161c9cb422f960a323464a41c9a6820e1a023c047259600420bdc4fb26bd04461b4800080af324c64c842516dd011e000836900ae011c08883bd273505ce3ce82ef1235044602b81730f7e04420b9c2bf0021044602b80110f7205ec023800100fa224413281e507f20b5c3329599056a0d4413886ab285a2b0408984fb0d0603a405d967b0222257c0b984d9160105ee3de8056808f015c023808d077a059e06980cd0b5d011e02383b100ad011e02b81e5008d05064a4904a808f0044acc80470002015c3df82650f724f1cb50811b2c6203ac0b240478002015c00883f9056a0d441c0840100821ecc13287bd0f724f1cb50811b2b0658c407584fb0286130ca2187bf0022000498c807d2cf6159c08885b124422d440a084db008d050605e800107ba1a9c58e8d31084a072c64f8395162d011e05e800107ba1a9c0238b2d072a32ba023c5d70e76011c46581cb115232740bd8cce80af015c0468141022d05560b3856c8283015c000835d0082055203ed7470f365cb202bc01100ae0ad403e40578f76000400886a500fe0da41a886a9056a4d44acc836b06ba02f4350829b01f65a849e3837f08da015c2d285a70dfe152c27881c90f5e1564b67871b04b2033424f84af02ca0e7c1e083db009624e40ea814109060a0c4684141845e050416895e72d9619748b642d1a186450c56c889f287505068ac96cb2271015e00886a9056a4d44000807f06a20d74acc96a106fe11b4b60836906d603543d784af00ae11e4a2a84830a864e0426189390a7645740cd8edc80af0044354800100fe0ad49a883512b324f1c16980cd06ba5a841bf846d00820a6c07d81412cf64514831805705a10b4e06a940f0dbe0f6c25741418022566435096cf046e01fc06680d50d520ad49a8800106a20d74b50837f08da4f1cb6080bd053603ec1ee87af095e0f6c9e29319089e012c16894210282502c1858c7d18fe320cb168b6a85a3458476d96cb22750a0e14190cf2292459c8ad81252a721c446c542838506049c38484cd1142225c41c88fb1ade433448e90c8850745648629157024a1c2c48e929d1add08be76a8e991d7e3b64771880706f9072615a95990d520334b5093c71982059203fc07f022d05ce84382ef1e8d05961a883690ae202ee5bb814280ff5664008406189462572008c01100fe2fac38080112e460182008c011017601fc17640118002018405d80110e021ebc3de807f281e02240418374802302ec3d780bb0e0202ec3de8061011a1eec117801100fe07240a0830b18fe15fc6414141982e33ba008c0bb0002050425793cf02e60b442b3806100fe020c3de85c503aa352cae8867327ce026cb6c835106d20dac15982bd011a1eec365822f00da0f740ff82d3270205948a3915d1ec6458c7f590c708420a0c56e80310e16004481b42d3817605cc1178061011a1bbc14d807f090211b417e8f631276457a168c22f00c2023405d81730f764c4400081410f7a12bc9e786cb010601fc15e836b06d20d44b6c85c503aa) (ReplayFast.packedGroup 6 0x321418c8d3a91a32344283850922fd23468d9851322ed23268d691b90a1a45e2452cbb90b9e2eba398c73107a522863208a47096a2e7a44fc3a70bc9223e41286d291130f941f88cd88f9f5c649a4903b0a024052391c7230f9e3df47c248639852317c1c78c0a817700d40178e9a808b02ec444804502b217cc43148898176161c18288638f7a0344430c0012ced212e5fb838f17e5210625193249077005cafc45f7834e58c49ef43eb8bee168a1d6c3eb075902ee3dd80ba9073000453b46358c6a289a3a1d65b22da1e1c8b24635a91e298229dd68b15e108e65ad83e9182502ee3da80bb00021ef4abb40bb817608e2257c00114c502ee37f80bb04730b14755831e80d708e411d806a8317289c5378a6b1386297205dc0bb0d1603441c2800114de289c53584930b8e08143a1874514ce595452e40bb800218d429d85a709e2169406886ef107602ec46991371dae454441c9092817716942d3804101a235541e68ab30316009c2e885ff02da2ddc05d848906b212ba41dd3b70bfe567c24481d527ea547a41cc02f0d7e52da412d2e30865201e5308a6f0736289a3cec96507da2a8c1ef8a94819310cc06489408e6b174c6be469d8cb6555497d46358ad60c2416286a9080d11b60b4846c8a7714ec76d906300a218d229dc69d0a7518d689d9161132a452a236c66328491196b948464872f13f441d437f808a5c5a184c37f00020c243df95ea86eb0dd4b89437f8f760c22033d76300cd0c26184831f80022f22184c30903860dfc18f879c86ff0c240e1835723ba0c240e183691ad2011413a816900020dd41ec8634863f0c2438b81c2861300045e4846d06fe1db439a8309104a0004960836b06b20dbc3dc92c7063e0e0c11c8235042a0e5c578446d80022f24412846d06fe0004403873d22bd20961bf8001080e1db439c83fa88db1ed423680d100021ef41af8d451db5201e578839d187911b600087b506450dfe1bf846d11da199435786850e7d11b61bf846d0d650dfe3da866506fe00040688d451db64d0434e8bc888db1ee448b4397983e0e5c236437f80020dfc19187b90f6a4b2c33286af0d06159ca168916870b4c2cb794067acaa019c1c247dd87f20794a2147d78cca1e922d0c00d0b411f4e00a92668f5700bc03b479d86de1db2398c23b060d1cae39886250e551e4e2d08871001a521a3b9c5d315851a6e59980731555187e07689228b3f0f541eb82cf0c3d0bbe01285d505dd05060a0859e8c93192434d475183ee3cf225fc5f709250fbe1f784be896712cc3a88acd096a354a3a8c4b1096e2ada39fc0d126a22f52259cad11b0a12cc6ab413d806a4d8a09cc139027919365bf864d2e211cf65e48c3d0d2630ea39dc6052bc1185eb14873b0c2d13a62db84e88e7758a4ac3851524851bd62b3837e8ddb466c7c581f3205d0e2e7cb81f3207d0c7e1c5831e8743190c31e83a08dd3170406043918f1207e4ba0438b8716301c1c88aee8da347948208519247905e60bc8bd48bdb017cab345e580765c94a0f85e50bda192a366d02d1f1207cc8cc46a783c611ca192c48d064a124a34dc63f0dc10eb61d68c1e8cfb0794325c00117f254cc5e44641974229242598bb48c2f47cc28b91ea8c0b017414880ed26cd179606880968bc3194c41245c980a21eaa2dfc3a5274110c601a888888371454218441580024af2199c00106650cc60008330869f092492440f181e20d3a0bfc17f0835061e0c38414831b1de40c645bb8cba1cf2290c02f0a41088e20782228a0b141465d45b1881a34622a9c24f0aa50bae1758a7a8b5f0f0c214435f86be2e2a2d6c7bd077d050628381408b3f167c4a48dac8b4300d43e9459fa3c647a428b9010828314340a043118622167a1d0c6490741167e5f08a57062e2f6216bc2d7091915ee24684730bd6124a2b2c0150e7d12a625483828abb52fc36845439dde0ab48da453ba0c60a7c76d44eba9d24eec43944e396aa2fbc1f78bde828f014433d814689b705640e044d9a0ba0a8489844bf848e178222ac2f50c95108e0c58564851730f460f838f1811034606889210516023412f8155a6be03a407581550b0d0e7e9af96a1084603a402b428b8f5e1eec3da87bd000255dc3da839f05161ef4000846d01aa0d1eacc8116851b270c604428b88aa034438084bf12420a3436e828b2d425a02145c70108aa12fc490828d0dba0a2c0688089068e03349e7968088ab034422a84bf8f7a000460f87b50f7600043de87a7073e12fc12687bd000230fc61e8c09187211b4b1d815d186512fe0008af0884701749e3806481a303442118001076e2f22257c47908fa151a068c0d1057e2482245c48b15ed0346b4f80d08937103c0bb81cb0e8a1dd4111442787d2109a068c0d1022e0e24000892107720ec41cf80d50f7611b2245caef15fa4ddc56a446d96b630fc61c9377183d034615e89208197032c068802688ab0e142d693ce88470a6c490440780020c8a1c5c39707162bb21fdcc330af630e21edc3e918210f666198c390af230f21d6cc3f07de2d6a1d5d49525bd0e7e00087bb06450e6628c850522e90e4ea1484ec870f076c2ab437f95e25a1c61c437d8ad623f205bc4eb016e155a1bac393185a0e2c607435f86be30b41cb8afa86bf0e641ce8aee86474ec461e431f978e2b9c1c68bc2863b))) (q (q (ReplayFast.packedGroup 6 0x1860008c2318964d4418c8bfa80af018406a8057010e018404081a502ae059c279408184be034402b808d0102018404385ef08025b1c08c405782aa015a0b3c4fb0405055606a8060827f05f426d406184be04fc040816701da021c0308155030a05c40b3825f027e0204076808700c205540c2808d0cfe03b439d81191b760b3c9f8417182e206b20aac13f03520e9c0b380ed099e077c0aa4167836204fa0aac2d1060904fe08b813f007e05640bd413f80c2097c2e94139800230ca075c76d07ce184c4648d2081d330e460f83d9277102de9139225028e420a04acb5517361a4c5cc406181a203a4046806100021ee4af5406181d2023406880b70f7e5b1c074808d01a21acc000873d016e1efc2c981b3010e02042b58061012a03ac44e92ff052a1f3c986861681d7313460a8bcb18462d74b1f8c46816f0344074808d0d6606cc0d581bb00c2167405b80010e7a1cfc3d98c3301d6043c44e972325fe185c4b087ce81d703a40d5825f126e06e4b18808d0aae04fc0778568816f023404380b701da13ec11282912db60e0a05bc08d0102158c05b829724c219140aa8568816f0234030825f259a03ac09c80b70c9d0556030825f0ac60e4a075cb21259903a612f805702aa046c07480eb0776161c01f856c82ab097c0aa83b301a210e412080d10cca1aac3418057056a059c0d3815919820b7a0b3c057076e059a176d69716c509061db82c504be0e7a02bc97704be044c07580e9285a015a0bcc1790bae17545b341bd9866302460f8c3d16b6090461f4181a25e436483891b9114e46d2034c069004d05e663085db16c10336b9c932d2ec901860de825f02f201840c09631019a0204043810f004e04e41c181bb06ca0bb2066c16900c2097c40f406182f20334087808d010e020412f864b015e018425182d12b4d192e06680d1011a1cec3254605917a15162a291f30cb247c22a2c6530a8915ee0df857b29162d2c32d91ba8af73ab47788eb91de619ec40041bf837e45f22a2c65523e9070632c94b4837f45ec772906d028e426a066c16902f2070412f80cd037d10e600095ea87cf0f5c66240cd819a034c25141cd800207320e0c17902d2059c1d983b703820d940bc80412e2e166c2cc80d11a061f020e0c16908720f9c04680d10cf9060e2c78183038110e61f3808d269e1cfa1f3c35d02ce05e2141c02f19be1eaa11cc23911122e741f38b7a847308e461f4179850605e412f8c5285070a0c04695af037a097c0d581b92b0603a4b91857b0c7a5572141c17902d20a0a0d8c08d01a2192a0bcc977035205e4267808d076603445ea417992ee06c40de81bb06ca151409f8557016a023406883b3074e18140bc41cd96b630e40e68c36870f173461b41c58cba548a0dec1bd011a021c21c8274837b097c1c396a1038a14d40de438782d20e1a4bcccdd262a16f21c3c3b701a20e1c1d981bb2d8e4d7a4bbc3b701a20eccb63939692eb07d42f1438784be0e1c2e9d39102350e1e04692fe85a3023414893270c0a133c32182d084a750f42e941df83be0e1a0eec1dd04a525be0ee896f04962a724b8cbd30bb22f323a8c23d028603ca07bc0f71595150e3a8854292df07741298b2292d72a6c54e85cb15450fb61ef83ed17b9199e3338c5492d3309c18b8bfc92cf3e3c81981f3233d25960198e7a89af466c914922722061c7485844238042135c2114619800259f2129c2530c31174601385d101b1257e77481f31d0d25760dd85e492b729a453585cb14e1255e6028b5717ea109c5ff4955883a107c8e0494f9e2604147c8482d905a10d23fac6570fe924f60828f34924724f449145d18ba2050a0a3c29f028d1fd601787f4914b0a846d241418ad6050238ec2e70e3917b60dd85ec913f0e9444f418d872a0632323c41f0c8d051e37c814686fb0df419140b784be02da29ec53d12e91e2e27e878a8feb19ec3fa44d9adc613620ebc02f03ad0bbe5d182ef11490d0e1a1859e8ba7318462a85d316c1253647084b48e6b1cd45db8bbf0b962ec247ecc2f2bea3192104c20907e2184a450c3b1265e106225acdbd2ce629ac25a8c428ea34cdc15688fd0ea23dd2320c001180a29c418d8c648413190445084b7041125264a081f903ee3cb2104c641041222824a1c8d12bbd001eb968649000d1cd639a85d90b9a3602376c00116ae0c6c5b1402380461bb24a0cfdf225e07d47af493d821a042474649398d3e577a49ac6c52d464eaa0c4c645031124ceb75914f0ea61d5491640dd81ba16c2229c4ab08a5249e8cc919d0e9e468248dc8e12ae6129a011c92700451d26bb188e11235173e3a485ce92630b0cba285e4925f07cc7c647ed802e59422f3c657298108be11787ed06362d0a2e4c1051d3d17063b5892880d7179c03585c08ae719742e4422f845e24bc2b98b08925f08bc6468c8e92530afc35944d3860a134c9c8492783ee07e479a48fd83ea07e480142ff83f60bfa2e7c5cf15751cd639a8d868a87150c99b82ad11f9173e56685cf1585248e7c581051e1915ce2b9857f1605248637e8aac8a43002c290491f8e9e1ca248dd3d9256a51aa480cfb71fea400c74d970f1f4d23460fd830289631b9446c40f78bb22b4a079c0f301ed08262588a4284070824101823e82eb05d41df48c991a2232247ed04711eb07cc7ce48ed99e2) (ReplayFast.packedGroup 6 0x124617a908e881306dc768912106c60d747ee90df08123d7424890f1094a126c88a44a59fba437c7ae81f322425154296911b043a1e8ca49449b83e60bc4016819b2212041ca7587e70fc64abc3e29703029912461b18fdd06ba437c2048f5d03e6448417881b71da2196c48388710fd653ac884448b8336143c3c744578cca0afc34194fa887f196c44744098812447c20bc2bf259510260db8ed106c63f7401691210d160ab432986f922121c0408682e120b60ac4ae441d78df2194c00081d70c52223a1edcd7b1fb906de15e85e5036e015c01d932b04760af42f280572ad60ecc40d43a7857a5c8a1cfc0012ba50e4e87e81d5211d0e360688c3a87170af40b543878d961e243d18c1c870700dc5f18565119e4caa11bc37d2b7a245c458830309aa08dc11e83a300fa10621bec0570bca4db408b436d8eea0fa46fe43278ec214bc3cb84a4859f10cc4838964849b196c37b8a9882fb0afc0be4225a7e2058410b41fb80ce50ca0e9d447277653120d4cecf1d821e14768417b843a06a45ad41578dee223a0a1d3f524bd04fe0008a6317920cb41948c3b0f7a307a07ac69f01ea00ec024813f06ba0ffc02288b1060104fe07a8271009200ec09f80451296245a09fc34d00c21cc207ac301059e4fd400385f3060a076c0ab823d286222c407a836907fa050c09f86dd09ca13743dd94551bd904fe2f9866b0602055c0ed8305047a5c5c07a83690286130ca1888b10d8a1ed41fc83fd06ba0f742ba8237059e4fd400386a10f760b140368689087e07ec112890b1bda171c28e9761027e00045ad87a715e6074c245855302f50896270950a83f7548409f87ec83a7318461488630ccd03d62f9801d0b3d001e335936d0082001c1be8d490d8a02bc1ff81d326a22acc24380f483a70a1c1448343093d001e020936d2b42001c068847f1566121c72e87bb0f6a03d41598289050a1b74b578d4906060db411240f58d3e17cc18283fd12b1001e33595a100824db437080072a761b0c6e988e1090e036c11d823703f603d41808ab30b86074c2e282b3050a39741ee836d064e07462048001049a29b457c8c451832303462b825102ee18341c681d0849b0004204832f144e299452e8a690c6a297c0bb824d0c1a07460e8885a864f307c54b832719d90df69bc84870082568418188d1156608dc20281d286331c2c092896285db179408b411b80ae179408d42df8afe093ca9642d180ae1792166c6bf05990a5635686a28523015c16085e48113022427d84a1015e55e2134c26914a1097e32c8833106a0474970863911f61b3c34687288357034452a40938bca015c049417d856a0b04022406183561ed40309717002a54f40d5836326da5c8c1a680d10dfe078c3de87af0f76494cae2823b060a0e2400081df02fa193c930847b074e150c6e6417d86fa05f20d5c0610cd606ac0309717002a54f41a6866b2a7650c4b91936d158106aea9d87b3122d018612f82bd057e0d8c1b28061035509e6301821c84bf0af415f8363008235241b2834d00c2494c04c4225800209dc4308c39181230f457888e111a657da0d5c22504be0ec4ac483b9076e000419183b107121b7c61c8c1f14c630fc9bb958d16b6169c2d285ff2b3e06ac491425f8f7617a2120cc3b14c612dc61c4225876e56120bec3ad02f9086e00b801d012508561d983b1012d077e00081de8407165c2cc83be83bf28ec5a941bfa85a044c0768b40837715148fa91cf202e43bc85584210d8216ba0d8c6030f4506ae2e58c36834f14c429a849082d70d8c0d3416784b2086c0ad816b02cd06a60d48417071506a67ff8f7303ea46b20d3c2bf00c1068624a84ba830b121424187a281ab03540c2418d8d3212320c2c259158208520bec15d18720e1c5ad417b984a2334628415d9872233460f415780420d04a9e40cb8002032a07cc0f908ad032e02b80d1181230f461c8af1067a30ea05bc6f9066101861588117016e0e941dc83b106ba0d34030815d090a4d449e383d7017a11fc6a584870a9215ac2e184f10d960344000817102fa090c06587b1198a23b40a3ccfd186d032e0be82430002032c5c0864d02ae2fdc6038c111842309c072818c8197000406581470dfa317458e8c56828f46f48bd8ef10ae641ca065d19d22e641bc3fa8ee880c3045c05b835d069a0ac41d880d5090a4d449e383d7281e121c06880fb000201840b8817d0c2e052c480864d02ae1bf47d58bf6816f045c158829b06ba0e941dc83b1069a4f1cb5081a7028e05ec05b8cb12b16148c0a180ca816f05c400093c707ae25fc06880fb08f205f46a58d03090606146d8962503ee02da0c2c243180230346318c1918ca126c622417b82ba13c49e383d712fe0344000817102fa340c0c2971102ae05ea0c2c00101a203ec6d881850af630046068c6304f206820a3c11706ba0d349e381a712fe51540a341a785624d420a3c34d07620d7408b82b101aa4f1c1e995e101a203ec000806102e205f40a3814b2c4a5c420d2c3b10759051e48081bf0a3241dc8df8ef52142051c8de40b7adaa069405b90b0834b1bf46bc41859b6224040df8333006a22f4416417d80020bb45ac406181a201820bdc3db185d05c6000805701a2599a0abc00106322d5c1f08bf482ab07cc7c1408d8c62189c36b40878d7a1052040c8f708ad)) (q (ReplayFast.packedGroup 6 0x1848678a6d0df6036c1b488c5296602cc3e887d50b0e4a3c3f2830519e653a41c940db8002433c86f841314c21efc3dc83811ad2062a06cc09b1eba0084890911f0df2000406c8a6d0212442206cc02122421be432980010536026c7ae8061219e03ec02b8af901b2231401881991da20acc82d935108aa423c0ea84eb21f90366000818f219d026e010912100c2433c04d80d100ae036406d82b50566447c76880010df22be40cc88c5031f437c23884131855036e04d80d10371036606c88c520b6026c0688061219e4d4406d81991da2566488f839f2211036e000805702e22bac3ee849081b3416c04d805701a200848908061219e437c06c827308e200042098aef26a230ac06686f9211e447caa782910c863b4436c819f22290366068804100c2063c867409b808200848908061219e026c06c8233041e3f741b88be30802082caef80db056a0acc032911f1da2000437c81992b42004457c40db81360364030820f06e21004aef8301041e3f7403090cf046e3b440cc80d906e2082c20083fd04260f74119809b0082510c0578225282a5ac4ad393f50be6000400880db280a07445774237a0b609ac06c8061041e0dc4109911b0416100420283fd00822f8c1ee82330536026c0109121219e5664955911f0002577c32986f90cf60c14b0285bf060226946328c2b1832303411e85d1058e08943bf83c906ee0e3c26186b710a61c4caa3420f81b2026c010912106d2083c86f911b0f461e2411b800111f908de0308d7681b30364119c09b037301848678021224201040c7d2e9223e058e15595c881b34edc847883b013600848908061219e063c76880d9118a437c173841302c6043488440d980c205141b880212242026c9db883b031e3b4402080d9016243f4210908f04da00045ad95a12bbe0fe420187bf0c8206e437d9108837300045368c1918ba0434375418fa11e0104acc82b305fe447c82d80010df202d617a8c008137018404d8fdd06e202d49db80e303721ebc3de818e8373010406c80b101c620ec5f18061219e4b0497f863b0ca218fc87883831da20c240228199052e4c8c966887b221d02d601080b51da20586acc8700816b026c0308371008244240678401219e1ed4000810d0952244204dc04100c2026c100820702b605b40678027098a0194a2a804481371ef4010912106d2437c9f1908f05ce2d6c9ef809b008202b41e9802122420da486f82e7016a120c0c2911b0f120e1c1f08c2e816b008489090df05ce1afc37790f10cb61b4c474928f059a0fa41f087af185d008603080211eba4db405a90df06e205843de84850dbe0eb4100820702b6033c2b884c500ca01120b0c161016a437c0108f5d00c2001caef893507aa1ecc6bb823882c3018405a90df00423d749b690cf02c20ad4238911f0002104c61586fd2211058603080b520b64d4449a908f019b437c8678471295902d60108f5d26da02d476882b320b6001ca07908f05ea00045fc40b580423d7405a848521e102d64628061219e06640108f5d090e446c9b6829b0a2a00b43c9841a8043000401040758b420a0a010c161016a01d4010908f0d96018486780cd21be104c0b181051da20acc82d80f505ea577c6b487bf0f720f543d98d770646255a0b1ca6107aa1ecc6bb9544819b01d40b080b50042423c03090cf06d223140b18ed1020a02cc2c383032bbe296c201826105ea5cb4066905a82c71b2cacc82b3223e416c07a82f52bbe300452d83f9080610043df86fd0dda2fd4320836d17fd058605a8021211e4de40b082b3295e416a0b0c0bd022d02d603a8061219e5c8c1bf8ed11fba0dc40cc80b500ae0aa457340b5922e100c11b407580c201d405a972305660e0205ac7bd00ea034403090cf1da20414530841321be23148ee80b280eb1ef403a40b3820a514203ac7b501a200848478061219e0dd448881051da20acc82d82f501ea212c30c402180c2433c000816104e208cc04d8021016a02cc0b182890f7a0344377829b00c2433c03a8ed12b320acc88f83810f6a1e9c30c81b901871d5488a407580c2433c015810501861f8c3e2882b0666104c86f88c5033252cc03a8a2720b6014c8ee946b21ed0a26377829b05e617cc1598ed100560414bac833082c70004335953b02c6231420287a116b607d488d4163846602d4335953b28624eac03090cf0002058405c802104e20dc40b185fd0c060a2402b816e82c701841b890df0cd654ec867800102c21b1405e911b03f22d6c0b192570f6615d44b687a6851317e44a691088467000405e866b27ce54f4144953b2d2250c41ff8b5b046608ec86f81f9223611ec2fc910902322532144d53d27ce0184867800102c209c4362866b01a203d41598289050a0a1c768849f0f6a04141a183f912210586362866b2e2e0dfc00a83712a7a05841fc94310dc21ed41ba91dd06bd0186204835d21be0e9488f82bf26da3d7414a82e52e2e423c00a8060852b0d7486f83631fba10241d2911f057e4db47ae81f30936034414a827916b5126e20483a5223e0afc9b68f5d14c60e9c76881072211018603093e6874b10241d2936d1eba0e9c76882ad020a045c52a43a586ba437c20483a71da20e2c1db82b107620e941dc80f522121864aef8001021a1ebc3dd8a2714c229c452e8a53043e2d6c1f1925314bd) (q (ReplayFast.packedGroup 6 0x1860f095991d52060433186ab0d06407c02986b30536121423b8f4100c240a2107c1e103021702105d03503c256640c0820b00ae198c0249455282e166c68986b30b2a0afc2c3420b83c256640c09745038507860f0820981223aa2030c0a30056041c030962e840f0abc3aa819f26390806822806d03023fcc0e188e483c30784086903483c3413c0f08f41090a414437c8001071a060455641e1a09e02f4082806d030240d408b8920839b1484af341ad8cb60eaa0d3c1d72031060600080911d520344b29903482df03445314091807605bc2f281630122024a0b7c00105663ecc0b78fc7060252ba0b7c16f057a3fcc1598001030230ec3de87b510c24e8414541818002298cacc904f0df20c6c82880f517f105be15980012b32413c06893512bfa30ec3d986f9116241420b6c5e500ae293c2f28057007655ac10d85f282b740d403682b51f6600040868a27022e4d44a078aeb05ea3f1a075cb0b062e28e2071d0ed23e6573c80a40ad820e0c32055c3eb0b490196a2a817c80c34a5c94a8053092e117c22240458bb21dca01fc03f06de0da41b1835700ca4edc056883b27be038c1e980ab01620114030970702de13c4298853503c203ac2cb858d02b64f643dc838104d1056e05895a50eca1eb411c80c102b606048d240eb80ca4f7c05880e3007e01140309707107605bc29881e10a6a02b41ab836306d20dbc07587bf02da1c5c0be82b5123105b63df858b09e202c49db83d301c633146aa845102b605b40d381ad22ea44ac86b8615235506b62d58180834f449c86991710c2a46520c0d179237244bc38485ba82db000461b415ba36a46748c291912ad2469a075c0eb00ca4f7c01f804500c220ec0b785310a6a0d5c1b4836302b602c407180ad276e0f4c41d85a5259a05b4244936d058a069c3d9893882db122446882992bbe1eccb96415b80ca4f7c05593b7030103ae0228065007e018448a404580ca00fc02287bb0f7e4edc41d8942808b0d8c032836906de0d5c022884502b605b401f93b7107603ac3b6817d0f72250a075c06527be02ac9db80eb03030c0c3de886081d703ac003818081d705b4075806527be02c4244418186c601941b4836f06ae0114422815b04e605b49ef80b1007e02b49db83d301c620ec07584890a7e170c0c081858f66577a0c0c6492e5a13bc35592cd018208e414c818081d70d8c032836906de0d5c022884502b609cc0b6803f015a4edc1e993df028a587424385eb0bfa03aa0add27f061103ae05880ab276e4b041058d5501d60c1c0ad80012bbe12d40d696a5083103ae15a870101d608e40e6416d86de0da41ab806527be02ac058804506c6211424292ff0ce214ac9db820b2bb605b40c280e306020b14103859526320802103c6710d4214f416942019a26158400081ad845e211a0c2d3b70f7e1eec18395de82db121403293b706de0d5c9ef80b106c64bfc022852b0416038c01f848303c20da40c284f1056a1d2438095a502da06b43df95de835b344c499873509ad05b603295a127bd0116a2a804481d712cc55a82090969011603293df00c608041308363015600fc05681ad06120d5c1b493b710760dbc02282b511a2577c075848702d9011603293df00c608041308363015600fc05681ad276e0c0402295de84030da41b1841900ca4f7c055803f015a018c0d68201000e2182100d3b710762344aef816d861205860be870080cb0da41078363042605b403294551ea6577c0adc1610089019601f820102b6081c032421386c608cc01f936d02b6081c1008223058a0196032821284670d8c1b48f5304020d5c1eb936d056a1bfc49c42258f3a29c2111c20102b6081c06784c4841f081c100815b007e083c109c0cf004d083e03296b083af00bc0eb420b8eda1b2438d85f083a30b0c2f241bf8e8644d48978783226506e63ab830f18c106be299944480b706cc3f68a870b4e5a3402d805904ba21920d3c65f2e5a1b620c7c65d0e5d062e0cd850482ab055480b41898d7e4bcca5c417187da57720b3c33f0311058e02b828e81cb18340bb8745044603941e385b0825b0ad43d240f9856e179206dc50b03ee053a066c89f2aa5030e029976a816700dc049409b80ba024a030c1af00c101f64558231025a1552030c0570bed0086059802125fe43c2010c0cd01363d7403e8ed10042448403090cf020a030a06cc10711f2544cbb540cd80fa3b4405980610096014c02890f720b64984ab98687259a03e2061c2a92d9501f603e9599223d01f6010912100fa02cc0308163219d01f60009599007602cc13a80c30f7a0084890911f0ca601841b886ef007602cc04d8f5d219e19c487883db10ce21a4435926924fa4b8443992df0da643f484786290172075417985e50946033482d807d269d0336152827f2c0e1a5a061c0cd0cca1ef406140cd807602cc13a40c3a23e0da486f80b300c2433c2f287b508260aac0d980c317c902ce05980d101363d740108061219e44240b08ed1020e1c0435482b500020e043de89108167008404d8061219e0364acc82b51da2416c0598057285a2b049a880db06e211c4066816702e2423c0cf81d51b4e44540d3806281b7015c76880010136018486788c5033205c4575826507f20bd40df908e8167026c7ae80d92b323b44082802b056a416c00080212242) (ReplayFast.packedGroup 6 0x17b47e6405f8f0a196435f94c511d24a3c08e805e81770f0c424408d803a0d941b18019001e1e14000865906ba0d341c480bb0dae23c4477886f11ba040c7ec90150e161cbc1898907011a3a92081c00106ca0d8c00c8659001e1e1436b88eb24fa0d34081862b0e163f4403f86f70e421a52081c6590dae23bc46e89ad13561b2c3e687290d1e1a345e9816118c902ee35b86bd0d7e409c8108fbb0dee02bc9f88c6501a2494c559409780020d941b18019001e1e141ae86cb0205017e3858d5c803b00741b283630032003c3c280010d960d741a6847d08f21e8c02f8fd71f96144c627405f86ca11f423c804106c6017c04b8617057e4ba204bc05f06ca0d8c00c870b06ba1b2c23e87a308f2003c3c28001069a025c809900d0dee1b54474928f023a02ec7dc86bf1ab902ee36393f118ca078c3dd81b8812f11e41b2836308fa017c0a08019001e1e140008513205e40fc37b86d511e221bcad68ea3011b0af44ae405f86ba1b2c1b2847d0f4600741b18019001e1e140008c4e803b02c41b283630032003c3c280010cb20d34278847d08f2017c03f870b0e3a1cbc47d88ff25c21b5404686d70dee18a47de902f003a403203fcfcb049a3f4202fc363069a017c20b8fd880bf0d941b18019001e1e1400086590e161c7439788fb11fe4b8404686d70c52105c8238fc3202a007637380052ab5006e32c855d0e5d003e007835d06c600747fc801b06ca00641a68fc90e1611e47fa80bb0dce01fa02cc6fb087d007635e84210036003c1b2836300320d741a68fc90e1609bc0008659003a0a6c15882bf1f4e400c37c93da803b1af4020865925fe4ba47fa90030176055c7fd401b857a003c020836506c600641ae834d0002024c113804b0036007402f805d1fea3fdc7d3868100b101fe23e900080b310747fb8fc90e1609bc32c8ffb00b2204c40a87cd0c8e219c43a8783092e10bc22390011ff213c4280854b09d23ff202cc6b70d7a1afc7fc8fb706424fc4a0886a6801f0d941b1801906ba0d347e4870b04de19643658f2f001e0af401d822f1fea00cc049804b0036016402f805d1fee3e9c3408ffb0866219c94a8129088a1adc35f84951f6e01fc16b815b127e025a117c00f044f0af4095c6712ab904a620f8808801f0d8c1ae812906ba0d8c797800f1f6e1afc74d802b06ca00641a68fc90e1609bc0008659083a04140eb9479035a400c3f086ef057e199440986730d5d003e1b2836300320d7474d800f00023cbc015810502564c547fc412b8cb204aa007c36306ba0f0400781299fea3a6c797802b06ca006400081050cb204a480084751ff204ae27586fb1ff504a61b1835d06ca006400086cb0b8e1e0c081c7a3187d003e1ae83631e5e3a6c015836500320d347e4870b1b8a371c00086590dce0b3c4338871023a1fac19c800f0252217409593b501fa040c9ca406b864201aa111cea71d9e3c942188f00843735bc19c8711246d08660008e151791084e15985e500ae55aa107c12728e24b5a105c65b10e5005e00b84228413104408d41dd92de183c0ee4201884225520f0c2912ead022606880888193194c0644173872a05ca0e6c655123d067e341846483030bc41c841798396103c213892d0df60bdc8aa411b90c20344b344089839a0224362861f1bb102260f081cd04ce067c076818100ae54ec334957925ea046c04487b70c3a352406981db285204c411f854702f2168a0f0c7b1039b073408b8007033d0736458819f00ae17940768305050a09dc3d680ca81031564040419f833e22c20d3c94912823d940f98fec833f1eccb3441818f2a22c20bcc227279d056e06880012d0902465ad8179189e1764624406b80ae0bb2030c5ff04310066104806b20a200648278061034d00660c095991d52006414d829f0fae3eca00cd5991d520004030901900d6414432d80191e8204140e640198cca0244030901900d6414432d843310e21f6c96095991d5200648228091056a0afc7d982a31fe502460309019005e082200cc06b20a2018480c818101223aa400c815b1f6500660488ea9053e018480c806b20a215ac0488ea90032413c3328051033e196c0c095e701f604147a093b725820afc6bb95888033014432d95ad054e19ec43395e700323504934824b15c650220cfcfc7033e3ecc17a806b20a2024475480612032075c82781810cca196c7d9829f103a407c34186d8833f0244754806b20a2018480c818102b7075c827812d8cca04b2035c18100d6056c9b6800707620e2caef415b81223aa40008f41020a045c531406b81223aa47f982a9063e056c7a0806b012200040c082b5033e3f1c458879b0f32401c13c904b03f22d6a0cfcfb31d523d040828ff3055201844a2901882b701ac0488ea91fe60aa4030901926da0ad40038fb3281e3f1c4a3903481b3195c0e6406b80c240640488ea9209e195c7f982a92b5a21c4434882f24fa40d437e810d0666186c1cd92ec80c30184822820b206a0784acc8ea925fe0afc0358ff320a2067c0ad406bab323aa415f86fb040101860f08765206a083c7f9820b03c25664754866303021acc355889105361a0c342901f1f66014c0309051042611e47a081072ed603643e88fc7252a02e4a9a87c7092a152c23985a5009202fc0354213a03e40d481484a72a82125c43e85411a29))))) (q (q (q (ReplayFast.packedGroup 6 0xae0e295a8801f5d7c520400386c600ac00180771d4e01fc80b802f001e41348198365003219543808001055a589408682e11f620ac45e7407f80060d8c03b903300fe00ac753800f209a1c041569625021a120c1b1800306ba40141b2801920921e8c3c38ad107162fc203fc3630006003c03b802b1d4e3cfc08280010e02045cb128a6c80ef01dc15883b100fe03d408d407f86ca0e2a03bc37d027d00ae15e812b057a257415e800f00060d941b1801906ba0d341d390431fb6401482690170c0a1c2c3a78da9283a492c47d80050066047419c8f3f24f60f045b28fc4801f003c01586ff125100ae00782bf06ba0d341da86ff025a265c5ea400f8056000c1b2836300320d347ed870b0e1a405c007874b077601dc0e88ea6801f0d8c0018665057e1acc9a080d1001e3a9c10a816c80ef36a4b84400f9f62034415f829f14aa0414007402b86c6000c3b581e10cca0afc3599341005600040b781090b9100ae15f800f26da39ec7938f35021a0a7c0d5400f882e3cfa001c36506c6006432c8001001e1e140158003006601dc41286d480ef01dc36583632c4901de377836506c60064015800f0f0a023400180330cb20afc219886d11ba585c394401d8cb21cbc9ad9306800700ac046801d06ca0d8c00c800f0f0a000432c8f3500061cbc126890311fe3cf443792e1120e1b5473d86ef1261000e0018363003a0d9400c8001001e0d34795802b00be3ca405c86c7085a1e1432c86cb0e4614341928f3900ee1b54478886f120e39ec2f6827c80ef0d8c00e86fb1e6900ae0158363003a01dc79c8f3106ca0064000800f011a000c3c286591e6a1bec23a86d51e7623bc28492ce80ef0d8c015801d1e620d9400c8001000611d479d8f350df60e5c05f8f368057000c0158475011a00741b283630032003c3c280010cb20d7403b84f10e5e240c48288ff0fd2215c970807f0f0a40bc0118499018a0cbc1fb4077a8aa00ae04b856b011a000c22c801d06ca0d8c00c800f0f0a000432c86cb069a0e247e58099202a403437b86d511d223c447988ef023a1fa446e87290926171c06490090bda3a74015810729d601dc186885d03e205ccab840c98cb21bdc36a88ef11ba1ca43a6872f11d649f44748897023a09bc6e58dc9083e19e4a5487cd0d721aec46c88591146146c0978ad915ca16d426882a1039d02661b1809703c23a7422b868b0ad602341b28019001e1e14000834d2012014c7e58659201a032404c8728819b4c540ea81e307a10266083802b0df61b5447488f111e604743ec87e900ee01e442e829f121255c204bc363012e089c04c9599202902661b18365001e00643c28097044e40440468001039a23fc97086f90da9025e1b180971d3a0d8c00780031d3e042437d847503023a8a04bc08d003a0d941b18019001e1e1400086590d960d3404c9011201a041c04b80c90e5e1ca47d6857d0af201dc1928895034101de083802b0fb61fac03b800b0c6d032606488fe8133000c00e836506c6006400787850d960d7423a821d0f46045c04c8023020a293204cc10715610236001801d06ca0d8c00c800f0f0a000432c834d0c5e18ac38587091e563f4c36b88e911e223bc94a87d90fd221bc46e808d0e564c1c3a58fcb0ce202647ea874f1fb20afcacc92f91d2e3f340158053088e15dc08280768133147c21e84751d2e3f5c7e881f929d502361b2836300320d3438584f1011a51547e5408d8c5e00041b28363003219640078785069a00743858f2b2b8e1b5a001c01d06ca0d8c00c800f0f0a000432c834d011a000c317870b0dae3cacae38fca80070d8c00e808d06ca0064007878500021964001872f120623fc43792e10dae1af479993072015000e1b1801d06ca006400787850002196404c80031e664084adb886b01934b8403fc6fb0da9000e04c836306ca0064365800f0f0a0074046964100021964ad988f110de0324167836506c60064007878500021af41bc801d011a078403f892b000600cc79e40c9ab6623c443780190a1a1964adb8f3881330d8c1b28019001e1e1400e808d000219641a68f311f96402c806927304de108435e92a3092e1f3447890090ce61fa4a2f8e9d0bda1ea40668fa90cf6405204bcfcb00be3ee2046c36506c6006400787850002023438580970d7a006432c945509e23414397409786ca0d8c00c8001001e023438587850cb2025c47f92e10daa1bec810408d8ce200741b283630032003c3c280010cb20d347958fcf0d7a028c36b88f111de23ac3f488dd24fa02347ec86f9013218ac3848fd30bea3a5ca9094ed1fa9026632c8097aac21cba046c0a32b323a5c31b8fd0803b025c2418417012e0074020836506c6006400780010d960d7404681b10bf201fc02f80c920623f0c04c8d4b02b503261b2836300320004007801d00fe017c385826f0d960d7404681b10f5e01043c286590192402c7dc900d08421af404c92750dee1f341c588ef179e2374347872881930d941b180190002003c00e809700fe02343d783790b8e000c81086f71875000e20e870b04de1e1432c86bd2b66097c3e688e911de19d433b929711ba1cbc39485010d1e1a340648003000a04cc2308d6f081a0f1c45b85b280ff0d941b18019001e1e140008659069a3f3c7ec8fcb1fa201fc35e81570a1a00bc93c8fd51d2e) (ReplayFast.packedGroup 6 0x35ec43688dd10ce225c28c80750322066c0eb81cd00aa46c4a0e874b0156152c2ac943b235100ae01582fd1d063bd47798ec10e9e07b42f085190e16200cadf95cf031e05dc0d187fd275900ae01a81f300563a447498519025106ee4af81d712cd062e99c818b125e46720c5c605120e219c438886d023a1fe43f588dd031607cc7ac8fa103571464064418ba37a436c8dd8f750616146438581252b7e573c47c8745031e20c4a6993ac8047003c0db807700060d741b2836328aa13c4011818b267206ac3ff84750a4606ec0c6919c837707cc7c98f9f1f42083c7cc418d80060d741a690db1eea46448d78125020e066c00085908317003c03b800306ba0d341b284790906062c00d81f7237a436c8dd8db10376464200dd1172486484492081bd00021bec38586bd0035062e8ce81f72449008ea2a807700060d741b180ad0046062c8cf896703ee5afa0c5c4f1001e06dc03b800306ba0d341b283630ca6062c241818d2316466c86a91a11b6206ee35e81ba831b194c0fb922922061be40e7418b891e063429186cd031607cc7c88e87041e3e1a0c5d1971ee23ba48d089270062062a011c47908ea008a0e7c7850e161cbc47d81e111fd06ee3c1870b0002006a0aac26f0e12049c32a88fb023a225c40995bf2b9e1334131867b0cea1de40e7413fa1ae3baca3991a2815b01dc007807b8e020e7a027c00f036e01dc00183650c0a02b40ef81f7009e47bc8ed91f323ea3c0c7c2847d005a474403d90810562193c3fd91c680f71bdc0f382e10cf60a9c07d94a7276e237c47190ad251e4b84a09404f8006079c05681df03ee01dc1b2800f0c0a06dc1a6804f21d63d5c87290ed1d8643bc23e86f70f0a438c35e86cf11d223c44759295252e224c93e94a121c201ec24a976320aa0a9cae5407ba8ea12f484680fb276d013e00180ad03be07dc03b8365001e18141b1826f0e1606ec0e3802d009e47648f691f102aa41fc23e82b10c9e1fec8e2404f815a077c0dd800303ee003c3c2804f23d63e0483e91d708fa0ac4327891b239a470c24b8d170f5e1ecc21c404f815a077c3c2800303ee09bc38581bb038e00b41aa807706ca003c3028389027e18a431686770cea097cadf95cf081a0f941e3928911e223bc3ec88dd29ae1ca40a5868f11ae01ec41e804f06f504fe05681df0f0a000c0fb826f0e1606ec0e3835d040204fc15681f08403000c0ef81f700ee0d94007860506ba080423e87a323aa1bdc10ac7011a750806001812503ce06dc1ae834d044e0854210820120f208be158864e844f1adc942954f276e347c9e383e6842b09bc10a41c780ee0d940078605036e3bf477d8f011dfe3a14757847d0dee1e14158864f1df23bdc10086bd0cf2071a0ddc70b04de000c0fb807706ca003c30281b703763bf477d8f011dfe3a1423e86f70f0a19ec77c84210d7a071e40988e90d9d06ee3858003024a07dc03b8365001e18140f3834d06c600b402881c723da47c40aa847d0cf60a9c8e781bb084202bc9db955b01f658ba0e3c00303ee01dc1b2800f0c0a079c0db835d069a0d8c3c2822723d63e0423e91cd08421af405d90a9015e4edc0b592c100d618ec31e863f11c20b6c1e081e301c610a40e3811d0d02479447d91c325ae02048ef42278f0a1c2c092826f03ee19ec15381f1027e475423e91c908421af410ac81107ca1f320f8c7850dee529c46f88e303c3047497095cf07ca1b520efc07706ca003c0db800306ba45cc772917d22fe45ec01686f703be41b4086830c83bf003c1ae917b22e601dc8be86f706ca45fc1a690d1000604940db8ee5005a181415887fb22de04340ef40ad80ee0d9400781b700060d741a680bd006207cc09f8ee521a245f48bf917b020e049437b80ad20da0ac40ef855f22dd077e930976306e6125421541d1892a5d8a0e6d0dd03e63d6a0e4cef50383075c8df41bda36a490c3c2924083730cac5c141ab835607dc0fa8f74835723d48da41a1860a046a0a1c8e711e1003e00782bf0cca1a0c35883a924c20ed40a1811a82eb1c2c97b417383b21e348f6401f8d7e0162007c2bf0cca4b0400740159dda3c6c3c28f18801f1c3403b8173001e12fc15f81a1035603442498015003e16b200ac2bf07660862007c1ab057e05cc0d0800f0f7603442d38be7154e0ecc1948ce6801f003c0f381ab0ad60d8c1b2834d06ba000c03b82bf0cca05cc0d080150372156c0ba81c10f46169c0e48001076606f20e0c36306ca0d740018077002a079c3d7896082eb06ac1a682bf0cca05cc0d0961326821ef40ba41b9802a124c2468ce128f5005639181f307324cca007c1730f760d8c1ae82bf002a05cc068800f076618040ef400f83560d341ae82bf0cca05cc0d080d10d16169c2d293412d36586400741ab869a06dc15f866502e606843de81aa801f2dc45cd8adb172e003c42f41aba68206ac08d84d3077d06ae9a081c9273e046a0d0c0d1076a08620a0c29f2d9501568be91871eee383c86e8e1100a9005615f8141002a4ba20b9c7671251050603b823b0cca0afc25682d70c861d9c358413f9ef607cc8b941338be60c42094c7850cb21e02081c01d0c5e0702064c65d024a1c2ca6c40999d0a39fc2188e92812f3aec75e84311d6900ae0f983f11d0a39fc74985190e1600aa046c3b5076602aa03fc0d1027d)) (q (ReplayFast.packedGroup 6 0x13c40db807700060d34380802b1e22000437e8c6480571c0432a802d0632441c9278d3a803700a4011800f036e01dc001835d069a0d94015922b23e244748dd8f2124da5154092802d09e2340c0a987ef0fe604743f295cf07820bac0868f9f08f2120c960801b076205ac3c38224805700a400781b706ba0d3432c802b1dfe3b347878ef128aa1c2c3c284f10e5e23fc97086fb18e900ae32c800f069200a4011800306ba0d341b28363071200b401584f10a2e1444a2a91eb22f6388c87691d70f0a09bc092870b009e3e0423e91cd08421af405d90a900aa1ca447d890311fe047440987f725c2038cadf8747029a1b3c1e083c7078a064c0cb86f328864a7c179810101c2013405280e680ab00ac2789455001e00a41c4836306ca0d340018023069214441ae917b23ae013c7c086590f0a145c8f591e5005a1d2c02a847d239a1af487681250d9e23c43fb814d0322169c3dd85fb0bf22ef202ac0771b6d013e876870b0f0a388c32c82f129d61f843f387eb023a237447980e32b7e1ca494483c70e8a1d6c35c95368057000c01686590046003c1ae834d005646748828785063100ae001802d0cb200a4011800f00ee0d741a6836500560c643c18785037a45ec24187ff08ea0632015c02d0cb243b486d94550f0a340ca40910b017e148c88891170c2234dcaca8b9c8053008c00781b700ee000c1ae834d06ca0e2401a88bd0052146495c887110da1fe446e87c905f600ac86d8ecd223a37dc882848b0f0a1cbc39580750e0e1c143ad86f32a6d00ae1a680030052008c95c88710ff21f2417d8519006a054c0918121029e4adc43688dd10ce4a54007807706ca22f40db802b220e3b3c6fc910d0916065c889807920b2052487a944129c612743ef88a916e61554382872c805700ac0018029257221ac970886d11ba1464035402b800600a401192b910e21fe43e48077036e0d741a68ec103ae4372014c00f00ee0d940db835d005207248de402980060d341b28021024a00d4011800f00ee22f421681b71af621c43fc814d03221fac433811d252a4a3c09e85030a1e13c41b180290056088c6d4923900aa480ca20854b009d01562ac804f8ed2168a015c023001e01dc1b288bd085a000c1a68021024a04f42878d7b10ce4a3c94a811d10e21fac014800100060d341b28021024a00d46bd886b25c221a493e8867023a04f42878211036e0e2401581d71e2500ae37b81570daa18a431786b90d761a5419c83370e8a5a4c2059536805313c4011800f036e01dc1b28363248e3c8c91686170da21f3c0148fa105e253aa014c00f06ca01dc9238003069a008409281b706ba11f490a802b217e00a41d8816b02c25622015c2e70786029c1664029a42a48b401083212582238431d863d0c7e4fc41e081e30672139c040862b0a9655bc9004023801e06dc03b800306ba0d341b283630712079c0118605009e00ac0148055004246f492381251af607dc433886b24864a3c08e92e108fa4854a0990bf276e05ac96083210c7a18fc0f293f1075a0f9c1e081e31a06076c276821a80ab00a41c4836306ca0d341ae800300ee06dc0078023009e00ac05e86050a324ae4436886b11ba4b8402a90db223a01ae000812880ab4ae443688dd10e21fe4433811d0a32049438595bf2b9e06aca0e8111031e46ec778824303361e0ca8c88051a1500a61c4836306ca0d341ae800300ee06dc0078023009e00ac05e8605005201547748f131d8a3c443c2851925721c2c0e240559af6219c438886d023a1fe446e80551de63c940d58ece80ab35ec43592e110da2374433811d006a1bdc02a80211dea04940f040558dee00d428c80750f0606a440195bf2b9e5174121817703464d74685402987120d8c1b2834d06ba000c03b81b7001e008c027802b006a1814ad6886710e221b494a811d0ff2237402a8519031600a403581f703d607bc0648079039e01dc1a6911908fa43eca5090f5045e416203cd5ad10e21f6c43392690cf60a9c028953f2812179c6a880dd00f101ae011807706ca003c302804f07120d8c1a6835d000606dc015805503161464ad6886d11ba219c08e80bd0376437470781652b9e5174385941d0486064c0e5818f084a36c401495ad10d2223401a806b09721304aab80df290506ee01181d7009d062e03b835d0316075c8cf418b80061464ad6886d11ba21c43fc8867023a01dc1a680c903ae441a02ac023009e0d9403b805503ae48ba02ac023009e0d941ae800300ee01540fb81c080ab008c027836506ba01dc02a81c080d70a9c6b3405580060d341b28021024a008c02795ad10ce0474947838906c60d7403b81b7001e00ac01a860503ce0154922847d242e062c19c870f03760fbc1f8930521824edc60f816b03ca01aa0ddc36500ee0d340108003024a008c02795ad10ce04741c4836306ba06dc007802b03160ce438892390e0621c442b81e700020fcc2088c3f18260f9c68196588317079c1e083e507c20f0c86093b72886079460f4055ab5a21ac9708867023a07b2015c0350c0a124c0c581bb1af6219c438886d10d604743fc88dd25c200ac02a81f3039a00847d1812503db1bdc0f0c1e10d3a1b5431783e5067107861f883e91b2e055a0e6c0350a3203240e681cf8dee1e1403ac87f0d390156302805503ae3dda02ac1c1020e) (ReplayFast.packedGroup 6 0xa620784b080470344b424021856a4b2a00ec0fb05c612f4307849502b5003e082829f001e5544061401b820a04347c740158a3200d420e870b024a00749838111027a1df4433886d048607a408e88dd2b7e573ca0e8177275a1d144278851109a20f411888db06f6027435c827a801f014c340829f2a1d0026086894e8007003c0db807706ba0d940118029001200547818f231e263bd479294550dee13c468180031d26120c3808f1f00021e24632400386ca01dc0db8f2506ba3bd4001834d00420494178810911150056001834d06ca002401081250052008c00781b700ee0d740168015245a476c8d0922f28aa13c40a987f325c2006c7c882f1129e222a00dc479010e482200ac003005a0d341b28009004204940148023001e01dc1ae80ad23e646f4923945509e2054c3f987e525c20004b7682eb0daa3e843c4848324850026011807700060d741a68365003619540158009005a0054a2a84f11a0601343c294810632013c05690ff017e4402027c74f033634f41dd8b38809b0d9403b835d002a5154681802b001e1c046d8877706ba01dc0078db10e020054a2a800900462e641ae8077001e36c438081b706c603542ff8001233604345364015802a00a40ef401580060024016802b003619540148023069a0d941b18785002a0134872826f0e160c6427885170a2238748ea847d2392108435e80bb04be4294ae783c127e218f4960838b199217ec9db404d8056006c37b8c750006008c00d802b00121e140db807706ba0d941b188f310ae013c02683c100020fd2027c8eb24fa23bc46e88f10fee171c28b891d0f46053c3158b9d294e03540398ab0809b23bc46e88f10fee23a494a8029069a000c004802d0046006c32a802b0f0a52041aa8015009e439c875847d21c65284870804d029e1cac0c8819b0e9643a42ac80aa809b0d3401480030046006c015800906aa005402790eb005a19543c2948121ce1bdc03b835d06ca13c428890e9009a15640a48d3b011a41540b08cf1054e05c2027c6f7017a1e140168655024a1c2c18c8517009e01540a6819718ea23a447888f311de0474449882f11ba573cadf84bd0e520f1415680e5016d01563c287ef0fe6047497095cf07820f0c36786b70d7a4fc4851847d214d013e09286f70f0a00b432a81010216013c0a6819300e601bc02a88df11d25924a5340558e16049413787850caa0474ae795bf08160f0c1e28231101620fc02a86cf11de23ac46e927d0e52572ca1b40558c621af43e587c2809f0404385812504de1bdc3c2802d0caa1fbc3f987f10fee0474970927d1206573c367872908160f1c1e183c50c5218c435e86b90e9a529c46d807101521f0a00ac02b0f0a000c004802d003619540148023001e01dc1ae834d06ca124c00a8f571ef60c6437b84f10a223dfc0268214802b123401686550f0a0d5417881d3002a386487290a5024a1c2c1d0804f106e20cc08e87f70fd2215497088fb029a031406383f50daa1ca40c9819701fa027c1e386f10e9a4a7a027c0b929fe573a00ac6f72e2a53aa004c02b003619540148023036e01dc001835d069a0d9400a8ee51df61e1437b8009009e23c43f4805505d6026202ac1b70052006c32a802b002a0d7477287851df61bdc1b2834d000601dc0118009009e23a42e38ec30e1609bc05e847d038e3be433d84212a91013e36a86cf05e21af4742847d1df10026761870b024a1e1424984891dfa02c428b891d06321c7447d88ff0012025c97096492ab5005601581b706ba005402787830f0a3bba027d45509e200ac00d8655036e0d741a6804f1d823ba438586f70e5e23fc97080010da9013e00a836500ee0d74a2a8d0309e200ac00d8023036e0d3403580bf009e1d3c395890300aa230c7628ecb0c22178a035c655036e0d341b280a10e5e23fc97080551d8a1bdc63a405591fe4b8447d811d001e06dc03b80032b9e5b5400780770daa0f7c97f83b10e02341a027c655036e0d347648f0b0e161bdc39788ff25c231d200ac36500ee0d74a2a8d0309e200ac00d8023036e000c1a683890ffe11d429185ff173a1e140d480151dce04fca2e84210d7a0552015c01b036e01dc001835d069a0d94015804f28aa01547678ef30f0e3c7424187ff0a463a4400a8f1528ba4d5ca774055809e003c0db807706ba0d8c02a80d50e0217a497f4055800600b4027945509e200ac3bd801b004601dc1ae834d06ca015486e919f024a1c2c0ba815306e61fbc3fb8897120651748d887ff017e46dc8d494bb04c6464c2d4847901823ddc3df810704060e2c5204055809e00ac3bd81a525fd013e015877b0052008c0db807700060d741a6836522fa3c048778787005a04940b9804f09e217fc0a987ef023a573c1e08238809f00a403b81b71e0247641ae802306c6013c5c980d5021a2a9a027c1b7005201dc780801b00560d748be87870ef6008c00185110e4a013c5cd83b507720ab4271404f80ee00a48f38365000606dc7808023069a43bc0928173001e0d741b180d50bf633240278701122d013e1da83b317d900ae00d86550052008c0db807700060d741a6836506c600ac8ec8f0121de00b418c84f10a2e14440ec91e7009a2e7406a810d156101360d885f90f5e33245cc809516aa0ed40dc402b8036008c007807706ba0d94a2a8d0328aa))) (q (q (ReplayFast.packedGroup 6 0xde2049c2c9012600cc304860701be096c05d833b0a2a037421b40bb8126037c12d865b00be038c11082c90c12149406381ff0a1e02ec0668228818f037c12d80e70692031c106805f01c6088429280930e2a10b42ac947b0919031e16480930066031a073c05f01c6088429280930cc2039c28781ff0ec21e5ca2c40e780be198407182210a4a0b2404980df04b6196c38a860d0c1202ec1148d2728f604ec95f8467093e0c9c341856681bf017c07182210e2a024c164860b0c0e039c1a480f50a4a11ec3cf82290e961d843b185b903fe0be4442850f01bd03d6164809300661824303833b0a2a07d42ef88c12a35039e04982c90c12181c32b80e7067614540fa844b2b69039e0498657059211ecbbc822881c70b2404985031c26226c9418883117e21b4983825b0c12181c2dc822908f655b419d40d589fe384a049c0b905920d541bc809301aa0cec0fa860d0c12181c5c88b972af62e5206accfb00bd024e6b9805f06d6087201cc60d0c16038404584431bca365402582bb0072024a064c621045622b2061c711025e39ba05cc36f00bd02c632b8434815b02b49b240a9833601ce457858280df183430586070b0622b4459929510da038a02fc05f04220b2403780730152088405883550a320de4b0e8057007d02c602f82c9090601ba054c501015101ce037805f059201cc054c48306a901ce037805f059202a412d821100e60d2c0178659016210d2039c05f059201bc10880a904b601cc1bc92b90163219c94b8dfb08fa08a2039c05f059201bc108803f00ae0a44168961d06920af4110977705f101be10880a904b6196402f82c9067601bc03983551cda377c11088bb11824a5c4368dfb086a4ae4114802f06f202c41a5803f026e1284168407380be0b2419d806f0152096c108847906a608a2037c0a904b608443c1865900be0b2428985090a2e0d540ff837926de0d2423c82290df25caa02fc0a90422096c073822100be0cec3c180c306aa01bc28480bf03fd01be10880a904b6039c110805f06761e0c061835500de0de4295860d0c120da40ca87a303f2350c6b19387175101be28b80c904521e0c3038975118223bc41082dd01721b1c461890303ea00c432c891d063218bc17d806f079e065202fc2110152096c073822100e607fc28e805f01aa51541aa40d581ce088403981ff0a3a02f4304842d0a320354066c5b71a35017e10880a904b6039c110807303fe147432c860d06f204dc1b4819505e21e1493982290e3213a417d855900be033416e40738cb2182c30380f506aa00cc286843510da22cc07d8581032a1d4c178807305f20d8c1bc40fb8a1a182c30385810ea60d7417c40f581ce0b6411040e781ce0d5407a82291cda11d419d40f581ce0d5430694e1110a4a0cab08e7881cf00cc67b40e18c1a182c22440c9814618343048b3d01c1031e05692fa815303241aa80c704221974bbc80a905910396306860b11024a5c43a886701c7559422140c7818e08a2070c6090c0e55b206fc19d1166161206ec86d03ea36aa06ac2c904520d5432e85190175032606380a9042219a416482290192120419d40c98c12181c2dc88852506230406483790a2e55b2064d4250a5613c473c8220818f02a410882c9018e11dc1aa40c7818e182430383cb0a26030c4368787118206542ef81f506d20de2063c47b0675030e30486070796144cb8e40bb8b724b14ada40b786ae0bea056d2c91b7d02a610880a90c12181c23f8487090a0b7411483550676118c2898885252e230443385dd25721e1c1bc83690329029e23f800105ba08a423180a70d82221c41482cb05e60612055c47f045102a6000940f0c1a182423f88e1188235242439380814b37ec938820a8143194c00a92d4811718343059772810b0bcc10440778116021403b409f8cb25bea04ccb5b048e0914530409780725442012c2ef0d6a00946b185d91abd025629993a8811b00045fc8a63063630ea043c23d2dc1020615980f480f30aa414e8e9480ef095c4924075a2aa1c7c3a082e880e3176440740298afe0d3c465890d0dca205c46385d90c0e0e5410f874502ee0cf4b2e93af0eb200a416f867b0d221dc4214403b80e2566401d40718a721bfc247843b0a661eec9e080d10d421aa43318733093e119c23787bd0ade5664ac696ad145600040bd88d306c2452a01dc5330f761aa4b568406802b000c14d8071025601c401d80150536179402b8075053a41f403b8faf03660da41b7816902b242146b4908b0a1a04ca03bc015053601c403a829d20fa00ec2f281911a5a058c2f9908b023e044203ac015053601c4b91807700ea00ec2f2913f1ece34b40b185f322d605647f7801500020a6c03885e5032214640888073024a35c426c4077a2d20a748444075853601d40384015853601c415582a1002a000c7a180758bca015c0b683831ad1005600a829b00e217940018d6902d90056038829b2e460a84155829b00e203bc000836b000641ac83490611bc6378432a86f900ea4bfc1b4835120be3e9400a905280eb19e420f836b20d61954136836b20d60d44829870b031101ce3c2810280e301cc03a8eb3053a01c203ac2ab00e101ce154807180063aaa037c2f1251101a69ec818700d101ae94792691149015635b954e809f01440a0404d80023562015c19f094d) (ReplayFast.packedGroup 6 0xafc8a9819912d22384000825312d22bd412b80cf0022497c0bf400988f20022018c073006211e435297910a3e01142e385bd0582034478b8f131e0e16ac3de87bb2b36238408d404580021bfc1608025006211e435297910a3e01143c182bf09e21ebc37783971e123b6440682b5057e1aa406887bd0f76210c01588e10b1e595402e8972808b171c2de80d11e223c1478a80010b561ef43dd959b11c225a2018c02505821bfc0188e9102123c42018c073004a4dbc16086ef008a00c4a2a80bf09e23c5c7508001093207d40a14031a6de016c9b7807d0061016e0848e9e8063049c01881f502a61fdc481805b0f06027a02dc1091e2501167498001017e0e5c7444025804a4dbc2b586a50d521bfc350868b057e515415a85330f5e022c3dd85c701a21ef402281bf000224441d78806808b1ef42e380d107ba0d4438d8381093e016c02280d1011e171c4b5876f010200dc0ee8a8d00022972047c5c701ee2b2c52585cb2b2e2b12045c0d10f5e2ac2041c48f00df11a40354025a6de1aa428f94450f5e01bc2e386a50d521bfc35087bb091e1674012846b09be127a040c0010b8e034423c85bd0f76256a022c045158e1734566407d89fa13fc00c406f8b8e03443dd85a71c0e173a035c7bb26de0b04354806f0a3e539c2ce855900d612b2037c6ff26de0b0435286a90d4201cc0374077a0ca3d948b28455212d01be3d787bd0f760344037848f27de119c24f871b2a860d1403b8351000208745ad8253034e248c488407799920edc21d85a5079a009a037c52d08ea01ba039c53300c901be25594e700d733242c3405f95e230f460495f718710176075839b15a60c5c64d405b88d616f2002c00500f9012e00293dc807f001446c4039800a235201bc257042e564c11d8077265900d62b586f480470204b91400d8046234a002c05f012600340028039035e0d52002c03503fe10b4006800500be198434187610d5605f43af4005800a0832006c00d006a07fc02580050126017c1a480b9006e14bc1068379007e088438a855928f608a402d848704b500de02580b9069200dc02f836b05f2065419d83790cae066428a81f70f1d012e1a4834b0096024c19a805d056602ca025c037012609dc025936d058a024c23f936d000a01ac321806f021e020c229820c80df0004049805f08fe001c9b6836b0c1a181c03795df0f7e2284621406f8db601ae0498001000e503c02f866f0c0e01ac03787bd0f76294a037c093014e1b82035c05f01a22542025c27700be024c1b5804b015e0d6412d805b04524c540ea86c703c64fd4239405b80021be4052404b85ba096c000865700d61be427b403f8a065dd4487403983fe00d601a803786ca017a01ac037028a00e42b581c3001a143c01a805f06d600fc6c88d93033a2cb40258d9d1c2653d4a4f404b807200dc006850f00be182430385251b42036c0fb87f3117e177a01fc037001a143c01a860b0c0e02a201cc03700be00e41a48365007e067417c403f806e003428780350c16181ca8b80b080731ea40028037001a143c01a805f0c16181c1b28dff033a01ca006c355006e024c241833b0c1a121423c800d04b608a4a93927701a900de05c8378800b00dc02580050072017c0ff8349069600fc32b802f040e0de41b382f8809700dc1a4803900b6012c02f860b0c0e195c33c8dbf10f24a5445988df06f20d9c17c87551a7e4c4c2c483350536064404b405b800a07fa025c00503fe00fe01c803700be183430586070a1e02b41b28e05033a160c064806e807300e41aa40378116001401c80930c1a182c1aa81ff04b6196c02d803f006e0a44114847d0676141c217806f10ce064494a80e108860cd402582bb011d022e002803901261834304860b090e11fc1aa81ff067608a4283808b0c46188422d928d0881022e30686090c16045407284430016117202dc03906aa0d2c32d95ef011500fe306860b0cb637ec08a92970886219cb1e400580720d54002834b005e0252002c005044200e41aa8093006e016c94a8867007e015c087938305225c1c1a480c706f100fe02d929510ce00fa02dc05f01c236fc06e403f80720d54049956b007e0cd41bc80e1006a21dc441805a812b022c43b92951106219c02dc0930c1a182421986230cb6116c055825a80730014006c05f0cda024cbc885290441001600681ff01260014021809500bd00160028354801b003427c83790072030c05b400d800a0d54006889b1106024c241833b0c1a121423c805b04b500e644d8883113221d400280930c1a00e4242848304b60cec23c805baa4e08a201ccdbf00723892006c00500be384c1bc93c106a9001630686090c16016c27a80bb09961324002800c817718343058899250621d4436844108861884ab2405b83fe033428180bb0186226443a805a8177017c05d8378819b037c4339295112e022c0708dbf1c26033206fc6090c16037c26584c9000a52f206fc89910ea022c07080df1b7e0336066805b9b7e0384049805f01c60d243b095a30522370429b805a81c7022c05c8d8c81bf226443a80e1011610b402f80ad019a037c6d18d8f0cc21d84342934102fa1aaa06fc0ad113221d4070805f01bb0cd4ad18348819b024c6cf8de9104e39a2006c00d0c4a287c22140c78cae35ea05dc35b05f5024e02f809306de)) (q (ReplayFast.packedGroup 6 0x3cb438484851fe21af432c8783002a16f400d86ef00121b3c35888ef0e961c9a00dc6ab0f5a34c200ac00b000e3cb40028fe10ce61a1401b826b1f49003e0028fe1000e120c796400b800a00c47f04007800a3f8401880072b323a62003c0051fc2002c23b800b020e00147f08ff10df611d47f6818125421bec083800b000a3f8423a8fed0002001c7f780bd068e1e0c53687af14e1002e7f280071fde00147f0801b0002028c2fa87e30f8a001c7f7810700da04b47d2802b00a25daa003c0051fc21a2c0124005800a001c37e8fee800f002c7f880231d32003c01080071f4a00aca07810d2dca0a02007c00100163fc40118e991e5a041c1a38a6280171bec002c0051d32002c7f8842d005a566415980151fdd00160058ff1000a3cb408681d7009e3fbc0108fa48017002c7da80051e5a001ca07400b80163a640118ff10cb61afc00086d311d24a3c0078fef087e4a2c17982f510323e92007c0231fe210b4109801480170004017800b003e3fc2005c0051e5a043423f936d000e3f9415c8fe300163fbc0108009016a3e92005c0051e5a4db4086806d0d16254c0e882c4800b001474c8107003a3fbc01980bd022e002c7f1803d1f6a003c7f882d5009e1254b088fa4807b013417982f51f4a0ad4ab9400f800200f2005c0051d3200747f780bd022e0004083800b1fe2003c7da803d807e1ebc536400f800a3a6400e8fef00a6002c7f8803d0cba0064083804d001e0ae41798fa51fca1a1415a813502ce0a4a01fc8b1001200b201ec1072bce00ee14d802c8017001474c80530002041c01980bd085a1b2c32d92fb00b2113424982e310ce18a42e392952a5e50fa002c01d1fde00cc05e842d1b86008c7f8865b000204240d68fb52b6e10fc17182d527aa219c43886290c661ae435d84950016027494a87eb2be60c940628fe31fd20924223854f007e15442a68004803b00ec011801d1fe100ee74c810700020ab406c401dac8e1b2c434888d0cae1a2c00e8701007500567f086f70d163e9433d803d1e5a005449d403d9f4a19ec7f086f70d1600540508d6d11c60bcc17a92e11f6a015420a4037890611e47f6878b1fc9008e01682c11fce3fbc1cf80d10f7a008c08d4031804a3a6401e80310536026c00a4031804a3a647f78fe70dfa00c401b8701008611e401d8f2c80873fc43298fe70dfa00047f286bd24ea4e744758fe324fa03bcae582b31f4900ee0848aac806f3fbc7f386fd00021214796810902de2ab2018cfef01a20e7c7f340259fde3f9c03d8fef1fce043415686fd0002121423b8f2d1fca028c2fa87e310560092016c02d0f7200045e4803b008a00dc01d802d0002015c13285e50086106418487b30ad600c45748047062a300c349839d000230144c98bff07ba10041fc8b5b17ea255c0e584250bb207f437d865900ea0812023c057007600c457485e500860c242b5802d04ca10641ee87b3006e00044c08bd1179a2f045e9824f08020fe45ad8bc50052072c4b881b50eea2f0c0bc88c7045a012a021c057006e00ec016800103ca2ba4023827700920c545ff8c03067a010a024c02d03ca011c13b805700762ba401b800117a22f3419e947e808f00045e4803b0dde1acc00a4045865a12ba01dc07f0075010e1d18bf28077000461d40378f7e00b2018c1e5005b08640688438805701e474c829f1f49006e00492fe802f02249bc4013800222d2008c53b02b900263de8009056a05f4024945502be17cc08d40098022002435480d100021eec03287bd02fa10ecacc82bf0026006c23c801711a600ac8a595ff0f4e16fc41c401b80260afc0be959900ca10ec35487bd0f760004008800901a2563400d8475002e00ae40388d32295006e009800902fa5664ac682bf0d521ef43d780650002004437f80d10076201c538916325a6458200bc4ab0056005c07940138d521eec0008323002356640be846d2d5600260be86a500120044241852d0fa601aa008c00926de1a9406880132f22010c23c8d550a3e12ac11d875100222aca009c0090dfe020a004c7ff002600249b782c10d4a00c40d797910a3e00b400d8f0c805b0afc35284792f2213c43778001003640bc90d9229229a481c01681270cb2066435e86d30eba054200dc0d1003500c616080090ffe1bfc24786a90d420afca2a80bf056a00dc3dd8030806f25e4a8f403192460a6c06886ef00ee00dc01885a50f7a0ebc489403181a250cc018403781a2113c03380318b1e1ef451540138d4a1aa405f80310a5a499c00993190f76531a018c0090dfe000406887bb11a6489a012c331010a0cca00dc0010f76234a004c7bb26de002435297910a3e006c15a82bf00861ebc16086a90d42009406788410f7a169404381a0804b171c23c85bd0181006e35280092f22147c2e384790b7a1ebc3dd80c10d4a0024bc8851f00864dbc23c84ab04761d44008c35100c1002600480110a2e1bfc3d78031004a006c3c180370a3e348a01bc6ff004a171c247806f0f5e4dbc16086a9057e1eec1c285c7008a00dc99686e8808b16940fd87bd008d0046018802526de011428f94450021011637f8009006200949b786ef00020434815839720650046086893c80134dbc00480730031002603282c1004a00c4299851f0dfe171c004848f0b7a1ebc000810d243a48243de87bb0b56) (q (ReplayFast.packedGroup 5 0xc8c0688c3b13320f741a78029118e30241fc8c130eea00340e582f70095001e00380090059001eac480070059003639b8dce80131ebc3dd8001000e046c2df801100121b2c61f8b5b075a026453187b5001e00340849385028d00260048700802300440038001183e30e461f80170002001c08d85bf18120ff407887b524a60a2c61e83412c76005461985ff01ad0046003811b0b7e0004008801b183e30fc60983e31872307c3da828b11720c7407485cb0f22567c61b401b800e046c000801a8023001c08d80010022006e9f9800c8023001c08d87b50b7e0004007c28b001d001e3de800700021efc61c40078f7200443078d13000e00040468af1187a000c9f5828c80231efc0038001011a09049fa87b90035001e0008d0f077a1efc3d980071aee0fe45ad808d048230e461f8c131c6a4f5a003c7b30f7e0ef41308d0f0f7200041fc8007011a30ec6188c3914c630fc61e8c1327d61b8cba1840b0eea0044604400f801e2d6a00dc277005a0004046828500bd00463a28010803339745ad400b8016004a00bc25104aa29aa00ac027050e17ca009c0050235004601c88c6801f30fc61c8071183d001601680ff26a209dc002800f019500163d68004801f1ec4002c1e5000a00b49a8827701fe032c97a80050002003c01680ff289a4d4400b805701a20a4407c8edf1875003e000800e800b0004002800f80ae2bc2002c7b7001e2614002800f04b2004411a802d0f724d4407f8057022e5684000804100d200d429d83ad063900469a88001022e568406896852b62034c034400f80ae4d4407c802d05221ee407f80170002003c1c64005805a4d44143937901da00140088259098e0462008c02d01fe03b49bc9351050e001402b80630026099c000809100ae1ee41fd83ad0021004e09884c70942044a002c139005a4d4407f80170026578c0008b5b02961ee402b8001000614ec00240138f72015c0688001052203e461d800f8a763b7a005c00308e1001e1ec879102d2060a002cfe7000a3f840038f2d001611e47f2400b800a3f840058663000e3cb4bc880051fc200547f485290032003c7f680071e5a12147f887830016198c411801b1fd6184400984971fc61a0c35587b70f5a34da009c0051fc200547f485290032003c7f680071e5a12147f8801d111a23ac009401d800a3f840038f2d001e3fb4005801510463fac308848528c23fc200ac00f000e3cb40028fe10016005400c81af0986198c00d801d0d061ce4355401d801e1164253852680373fb47f586110016034400487bb2b323a640e1869b17d100560078fed0b56130c2788459000a3f840058663000e) (ReplayFast.packedGroup 1 0x3b000e002c003801300022f2400c800700ae000457880030f7e30e4127800517f21ee461e87b3187e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32705 : (runProg 6 (evenMask 217) (s32705,get4 s32705 0) p32705).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1.H3 := by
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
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
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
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
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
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
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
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
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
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
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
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
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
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
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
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
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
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
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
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
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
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
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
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
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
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
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 32] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [50, 32] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2519 := (m.upC 48 0 [52, 32] (by decide))
  have Z2520 := (m.upC 48 0 [52, 16] (by decide))
  have Z2521 := (m.upC 48 0 [56, 32] (by decide))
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
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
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
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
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
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3902 := (m.poolC true [13] [16, 32] 0 1 (by decide))
  have Z3934 := (m.poolC true [35] [16, 32] 0 1 (by decide))
  have Z3966 := (m.poolC true [59] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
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
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4191 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4213 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4255 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4275 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4303 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4309 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4311 := (m.poolC true [21, 61] [32] 0 0 (by decide))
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
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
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
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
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
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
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
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5967 := (m.poolC false [3, 18] [46] 0 0 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6121 := (m.poolC false [9, 27] [30] 0 0 (by decide))
  have Z6125 := (m.poolC false [9, 29] [30] 0 0 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6129 := (m.poolC false [9, 33] [30] 0 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6153 := (m.poolC false [9, 45] [30] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6245 := (m.poolC false [18, 27] [30] 0 0 (by decide))
  have Z6247 := (m.poolC false [18, 27] [46] 0 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6267 := (m.poolC false [18, 39] [46] 0 0 (by decide))
  have Z6275 := (m.poolC false [18, 43] [46] 0 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6437 := (m.poolC false [24, 51] [30] 0 0 (by decide))
  have Z6441 := (m.poolC false [24, 53] [30] 0 0 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6473 := (m.poolC false [27, 43] [30] 0 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6499 := (m.poolC false [29, 34] [46] 0 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6525 := (m.poolC false [29, 53] [30] 0 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6541 := (m.poolC false [33, 39] [30] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6557 := (m.poolC false [33, 51] [30] 0 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6597 := (m.poolC false [34, 57] [30] 0 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6625 := (m.poolC false [36, 57] [30] 0 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6649 := (m.poolC false [39, 57] [30] 0 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6669 := (m.poolC false [40, 57] [30] 0 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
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
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [18, 24, 43] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [24, 27, 40] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [24, 29, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [24, 29, 40] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [24, 36, 43] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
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
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h24 h36 h82 h86 h88 h90 h100 h102 h104 h128
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u26 := (R u90 Z1288 90)
  have u38 := (R u102 Z1924 102)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u128 (R u127 Z3248 127) 128)
  have u123 := (R u128 (R u127 Z3249 127) 128)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u95 := (R u128 (R u127 Z3252 127) 128)
  have u64 := (R u128 Z3264 128)
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have good : Claims4 f s32705 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3437,Z7124,(R u1 Z3 1)⟩,⟨Z702,Z4640,Z7795,Z702⟩,⟨(R u90 Z1538 90),(R Z5324 u86 86),(R u90 Z1538 90),(R u90 Z1538 90)⟩,⟨Z2393,(R Z6467 u104 104),Z2393,Z2393⟩⟩,⟨⟨Z172,Z3663,Z7361,Z172⟩,⟨Z940,Z4810,Z940,Z940⟩,⟨(R u102 Z1967 102),(R (R Z5470 u36 36) u100 100),(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨(R u49 Z2610 49),Z6719,(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨Z360,Z3847,(R Z7613 u104 104),Z360⟩,⟨(R (R (R Z1177 u88 88) u95 95) u119 119),(R (R Z4956 u36 36) u100 100),(R (R (R Z1177 u88 88) u95 95) u119 119),(R (R (R Z1177 u88 88) u95 95) u119 119)⟩,⟨Z2144,Z5748,Z2144,Z2144⟩,⟨(R (R (R Z2908 u88 88) u104 104) u119 119),Z6846,(R (R (R Z2908 u88 88) u104 104) u119 119),(R (R (R Z2908 u88 88) u104 104) u119 119)⟩⟩,⟨⟨(R u79 Z544 79),(R Z4191 u86 86),Z7700,(R u79 Z544 79)⟩,⟨(R (R Z1389 u95 95) u123 123),Z5136,(R (R Z1389 u95 95) u123 123),(R (R Z1389 u95 95) u123 123)⟩,⟨(R Z2263 u36 36),Z5868,(R Z2263 u36 36),(R Z2263 u36 36)⟩,⟨Z3186,Z6998,Z3186,Z3186⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3517,(R Z7145 u104 104),(R u65 Z28 65)⟩,⟨(R u15 Z726 15),Z4720,(R Z7825 u104 104),(R u15 Z726 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5365 u86 86),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2509 49),Z6555,(R u49 Z2509 49),(R u49 Z2509 49)⟩⟩,⟨⟨(R u1 Z200 1),Z3706,Z7443,(R u1 Z200 1)⟩,⟨(R u24 Z977 24),Z4857,(R u24 Z977 24),(R u24 Z977 24)⟩,⟨Z2001,Z5595,Z2001,Z2001⟩,⟨Z2680,Z6742,Z2680,Z2680⟩⟩,⟨⟨(R u1 Z408 1),Z3878,Z7632,(R u1 Z408 1)⟩,⟨(R u24 Z1195 24),Z5007,(R u24 Z1195 24),(R u24 Z1195 24)⟩,⟨Z2166,(R (R Z5772 u36 36) u100 100),Z2166,Z2166⟩,⟨Z2968,Z6881,Z2968,Z2968⟩⟩,⟨⟨Z588,(R Z4296 u86 86),(R Z7717 u104 104),Z588⟩,⟨(R Z1420 u26 26),Z5169,(R Z1420 u26 26),(R Z1420 u26 26)⟩,⟨Z2291,Z6015,Z2291,Z2291⟩,⟨Z3223,Z7035,Z3223,Z3223⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),Z3579,Z7164,(R u82 (R u65 Z67 65) 82)⟩,⟨Z758,(R (R Z4758 u36 36) u100 100),Z7849,Z758⟩,⟨(R Z1786 u36 36),(R Z5392 u86 86),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u113 Z2528 113),Z6611,(R u113 Z2528 113),(R u113 Z2528 113)⟩⟩,⟨⟨(R Z269 u38 38),Z3746,Z7488,(R Z269 u38 38)⟩,⟨(R u82 Z1012 82),Z4892,(R u82 Z1012 82),(R u82 Z1012 82)⟩,⟨(R (R Z2056 u36 36) u38 38),Z5650,(R (R Z2056 u36 36) u38 38),(R (R Z2056 u36 36) u38 38)⟩,⟨(R u49 Z2719 49),Z6807,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u65 Z452 65),Z4032,Z7650,(R u65 Z452 65)⟩,⟨(R u90 Z1267 90),Z5042,(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨Z2184,Z5818,Z2184,Z2184⟩,⟨(R u63 Z3023 63),Z6900,(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨Z614,Z4368,Z7733,Z614⟩,⟨Z1447,(R Z5193 u86 86),Z1447,Z1447⟩,⟨(R (R Z2344 u111 111) u125 125),Z6107,(R (R Z2344 u111 111) u125 125),(R (R Z2344 u111 111) u125 125)⟩,⟨(R u128 Z3316 128),Z7078,(R u128 Z3316 128),(R u128 Z3316 128)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3618,Z7334,(R u65 Z126 65)⟩,⟨(R u79 Z790 79),(R Z4788 u86 86),(R u79 Z790 79),(R u79 Z790 79)⟩,⟨(R Z1896 u38 38),(R Z5414 u86 86),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u113 Z2569 113),Z6667,(R u113 Z2569 113),(R u113 Z2569 113)⟩⟩,⟨⟨(R u15 Z315 15),Z3794,Z7588,(R u15 Z315 15)⟩,⟨(R u24 Z1079 24),Z4918,(R u24 Z1079 24),(R u24 Z1079 24)⟩,⟨Z2122,Z5704,Z2122,Z2122⟩,⟨(R Z2801 u86 86),Z6827,(R Z2801 u86 86),(R Z2801 u86 86)⟩⟩,⟨⟨Z496,Z4116,Z7680,Z496⟩,⟨(R u90 Z1327 90),(R Z5084 u86 86),(R u90 Z1327 90),(R u90 Z1327 90)⟩,⟨(R (R Z2236 u111 111) u123 123),Z5844,(R (R Z2236 u111 111) u123 123),(R (R Z2236 u111 111) u123 123)⟩,⟨Z3111,(R Z6975 u104 104),Z3111,Z3111⟩⟩,⟨⟨(R u79 Z659 79),Z4504,Z7758,(R u79 Z659 79)⟩,⟨Z1503,Z5261,Z1503,Z1503⟩,⟨(R Z2372 u38 38),Z6245,(R Z2372 u38 38),(R Z2372 u38 38)⟩,⟨Z3372,Z7108,Z3372,Z3372⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3458,Z7128,(R u1 Z7 1)⟩,⟨Z710,Z4664,(R Z7802 u104 104),Z710⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R (R Z5342 u36 36) u86 86) u100 100),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6495,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩⟩,⟨⟨Z179,Z3680,Z7395,Z179⟩,⟨Z950,(R (R Z4828 u36 36) u100 100),Z950,Z950⟩,⟨(R (R u102 Z1971 102) u104 104),Z5490,(R (R u102 Z1971 102) u104 104),(R (R u102 Z1971 102) u104 104)⟩,⟨(R (R Z2645 u119 119) u123 123),Z6725,(R (R Z2645 u119 119) u123 123),(R (R Z2645 u119 119) u123 123)⟩⟩,⟨⟨(R u24 Z369 24),Z3858,(R Z7617 u104 104),(R u24 Z369 24)⟩,⟨(R u24 Z1183 24),Z4964,(R u24 Z1183 24),(R u24 Z1183 24)⟩,⟨Z2148,Z5752,Z2148,Z2148⟩,⟨(R u49 Z2920 49),(R Z6863 u104 104),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u79 Z555 79),Z4232,Z7704,(R u79 Z555 79)⟩,⟨Z1394,Z5143,Z1394,Z1394⟩,⟨(R Z2267 u36 36),Z5872,(R Z2267 u36 36),(R Z2267 u36 36)⟩,⟨Z3197,(R Z7017 u104 104),Z3197,Z3197⟩⟩⟩,⟨⟨⟨Z35,Z3525,Z7151,Z35⟩,⟨(R u15 Z732 15),Z4736,(R Z7829 u104 104),(R u15 Z732 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5369 u86 86),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2514 49),Z6567,(R u49 Z2514 49),(R u49 Z2514 49)⟩⟩,⟨⟨Z218,Z3719,Z7450,Z218⟩,⟨(R u24 Z987 24),(R (R Z4863 u36 36) u100 100),(R u24 Z987 24),(R u24 Z987 24)⟩,⟨(R (R Z2025 u104 104) u111 111),Z5604,(R (R Z2025 u104 104) u111 111),(R (R Z2025 u104 104) u111 111)⟩,⟨Z2691,Z6747,Z2691,Z2691⟩⟩,⟨⟨(R u1 Z420 1),Z3882,(R Z7636 u104 104),(R u1 Z420 1)⟩,⟨(R u24 Z1199 24),Z5011,(R u24 Z1199 24),(R u24 Z1199 24)⟩,⟨Z2170,(R (R Z5777 u36 36) u100 100),Z2170,Z2170⟩,⟨(R Z2987 u26 26),Z6886,(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨Z599,(R Z4308 u86 86),Z7721,Z599⟩,⟨(R u90 Z1424 90),Z5177,(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨Z2295,Z6031,Z2295,Z2295⟩,⟨(R u63 Z3242 63),Z7058,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z3587,Z7168,(R u82 (R u65 Z71 65) 82)⟩,⟨(R u15 Z762 15),Z4765,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1791,(R Z5399 u86 86),Z1791,Z1791⟩,⟨(R u113 Z2534 113),Z6625,(R u113 Z2534 113),(R u113 Z2534 113)⟩⟩,⟨⟨(R Z273 u38 38),Z3759,Z7574,(R Z273 u38 38)⟩,⟨Z1025,Z4898,Z1025,Z1025⟩,⟨Z2104,Z5659,Z2104,Z2104⟩,⟨(R (R Z2750 u119 119) u125 125),Z6813,(R (R Z2750 u119 119) u125 125),(R (R Z2750 u119 119) u125 125)⟩⟩,⟨⟨Z470,Z4056,Z7666,Z470⟩,⟨(R Z1287 u81 81),Z5051,(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨Z2188,Z5825,Z2188,Z2188⟩,⟨(R u63 Z3037 63),Z6934,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z618,Z4444,(R Z7741 u104 104),Z618⟩,⟨Z1469,(R (R (R Z5198 u36 36) u86 86) u100 100),Z1469,Z1469⟩,⟨Z2349,Z6129,Z2349,Z2349⟩,⟨Z3322,Z7096,Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3633,Z7341,(R u65 Z130 65)⟩,⟨Z810,(R Z4794 u86 86),Z810,Z810⟩,⟨(R u102 Z1901 102),Z5439,(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R u113 Z2573 113),Z6679,(R u113 Z2573 113),(R u113 Z2573 113)⟩⟩,⟨⟨(R u79 Z328 79),Z3810,Z7592,(R u79 Z328 79)⟩,⟨Z1086,Z4922,Z1086,Z1086⟩,⟨Z2131,(R (R Z5712 u36 36) u100 100),Z2131,Z2131⟩,⟨(R u63 Z2821 63),(R Z6832 u104 104),(R u63 Z2821 63),(R u63 Z2821 63)⟩⟩,⟨⟨(R u90 Z501 90),Z4132,Z7685,(R u90 Z501 90)⟩,⟨(R u90 (R u82 Z1331 82) 90),Z5091,(R u90 (R u82 Z1331 82) 90),(R u90 (R u82 Z1331 82) 90)⟩,⟨(R (R Z2241 u111 111) u123 123),Z5849,(R (R Z2241 u111 111) u123 123),(R (R Z2241 u111 111) u123 123)⟩,⟨(R u128 Z3116 128),Z6980,(R u128 Z3116 128),(R u128 Z3116 128)⟩⟩,⟨⟨Z676,Z4548,Z7762,Z676⟩,⟨Z1510,(R (R Z5273 u36 36) u100 100),Z1510,Z1510⟩,⟨Z2378,Z6275,Z2378,Z2378⟩,⟨Z3378,Z7112,Z3378,Z3378⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3464,Z7132,(R u1 Z18 1)⟩,⟨Z716,Z4688,Z7812,Z716⟩,⟨Z1606,(R Z5352 u86 86),Z1606,Z1606⟩,⟨Z2465,Z6527,Z2465,Z2465⟩⟩,⟨⟨(R Z189 u100 100),Z3692,Z7423,(R Z189 u100 100)⟩,⟨(R Z964 u81 81),(R (R Z4839 u36 36) u100 100),(R Z964 u81 81),(R Z964 u81 81)⟩,⟨(R u102 Z1975 102),Z5500,(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨Z2658,Z6729,Z2658,Z2658⟩⟩,⟨⟨Z390,Z3863,Z7624,Z390⟩,⟨(R u24 Z1187 24),Z4986,(R u24 Z1187 24),(R u24 Z1187 24)⟩,⟨Z2152,(R (R Z5764 u36 36) u100 100),Z2152,Z2152⟩,⟨(R u49 Z2932 49),(R Z6867 u104 104),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z565,Z4248,Z7709,Z565⟩,⟨Z1402,(R (R Z5149 u36 36) u100 100),Z1402,Z1402⟩,⟨Z2274,Z5983,Z2274,Z2274⟩,⟨(R Z3201 u64 64),(R Z7021 u104 104),(R Z3201 u64 64),(R Z3201 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3553,(R Z7155 u104 104),(R u1 Z40 1)⟩,⟨(R u15 Z741 15),Z4745,Z7836,(R u15 Z741 15)⟩,⟨(R (R Z1734 u36 36) u38 38),(R (R (R Z5374 u36 36) u86 86) u100 100),(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨(R u49 Z2519 49),Z6583,(R u49 Z2519 49),(R u49 Z2519 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3727,(R Z7470 u104 104),(R u65 Z227 65)⟩,⟨(R u82 Z998 82),(R (R Z4867 u36 36) u100 100),(R u82 Z998 82),(R u82 Z998 82)⟩,⟨Z2038,(R (R Z5612 u36 36) u100 100),Z2038,Z2038⟩,⟨(R Z2697 u100 100),Z6774,(R Z2697 u100 100),(R Z2697 u100 100)⟩⟩,⟨⟨(R u65 Z434 65),Z3902,Z7640,(R u65 Z434 65)⟩,⟨(R u24 Z1205 24),(R (R Z5016 u36 36) u100 100),(R u24 Z1205 24),(R u24 Z1205 24)⟩,⟨Z2175,(R (R Z5782 u36 36) u100 100),Z2175,Z2175⟩,⟨(R Z2991 u26 26),Z6891,(R Z2991 u26 26),(R Z2991 u26 26)⟩⟩,⟨⟨Z605,Z4324,Z7725,Z605⟩,⟨(R u90 Z1431 90),Z5185,(R u90 Z1431 90),(R u90 Z1431 90)⟩,⟨Z2315,Z6071,Z2315,Z2315⟩,⟨(R u128 (R u127 Z3293 127) 128),Z7066,(R u128 (R u127 Z3293 127) 128),(R u128 (R u127 Z3293 127) 128)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3595,Z7172,(R u1 Z91 1)⟩,⟨(R u15 Z766 15),Z4769,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R Z1813 u100 100),(R Z5404 u86 86),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2541,(R Z6639 u104 104),Z2541,Z2541⟩⟩,⟨⟨Z284,Z3764,Z7578,Z284⟩,⟨Z1064,Z4902,Z1064,Z1064⟩,⟨Z2109,(R (R Z5667 u36 36) u100 100),Z2109,Z2109⟩,⟨Z2775,Z6817,Z2775,Z2775⟩⟩,⟨⟨(R Z483 u26 26),Z4076,(R Z7671 u104 104),(R Z483 u26 26)⟩,⟨(R u90 (R u82 Z1319 82) 90),Z5056,(R u90 (R u82 Z1319 82) 90),(R u90 (R u82 Z1319 82) 90)⟩,⟨Z2204,Z5833,Z2204,Z2204⟩,⟨Z3086,Z6943,Z3086,Z3086⟩⟩,⟨⟨(R u15 Z634 15),Z4460,Z7747,(R u15 Z634 15)⟩,⟨Z1481,(R Z5206 u86 86),Z1481,Z1481⟩,⟨Z2355,(R Z6143 u104 104),Z2355,Z2355⟩,⟨Z3351,(R Z7100 u104 104),Z3351,Z3351⟩⟩⟩,⟨⟨⟨Z147,Z3641,Z7349,Z147⟩,⟨(R u90 (R u82 Z904 82) 90),(R Z4798 u86 86),(R u90 (R u82 Z904 82) 90),(R u90 (R u82 Z904 82) 90)⟩,⟨Z1911,Z5451,Z1911,Z1911⟩,⟨(R u113 (R u82 Z2577 82) 113),Z6695,(R u113 (R u82 Z2577 82) 113),(R u113 (R u82 Z2577 82) 113)⟩⟩,⟨⟨(R u79 Z340 79),Z3816,Z7596,(R u79 Z340 79)⟩,⟨Z1096,(R (R (R Z4942 u36 36) u86 86) u100 100),Z1096,Z1096⟩,⟨Z2136,(R (R Z5716 u36 36) u100 100),Z2136,Z2136⟩,⟨Z2860,Z6836,Z2860,Z2860⟩⟩,⟨⟨Z512,Z4160,Z7689,Z512⟩,⟨(R u90 Z1337 90),(R (R Z5117 u36 36) u100 100),(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨Z2246,Z5856,Z2246,Z2246⟩,⟨(R u63 Z3126 63),(R Z6985 u104 104),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨Z685,(R (R Z4572 u36 36) u100 100),Z7766,Z685⟩,⟨Z1520,Z5311,Z1520,Z1520⟩,⟨(R u102 Z2382 102),Z6343,(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨Z3413,Z7116,Z3413,Z3413⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3501,Z7136,(R u65 Z23 65)⟩,⟨Z720,Z4704,(R Z7818 u104 104),Z720⟩,⟨(R (R Z1653 u88 88) u95 95),(R Z5360 u86 86),(R (R Z1653 u88 88) u95 95),(R (R Z1653 u88 88) u95 95)⟩,⟨(R Z2478 u64 64),(R Z6541 u104 104),(R Z2478 u64 64),(R Z2478 u64 64)⟩⟩,⟨⟨(R Z193 u100 100),Z3699,Z7432,(R Z193 u100 100)⟩,⟨(R Z969 u81 81),Z4852,(R Z969 u81 81),(R Z969 u81 81)⟩,⟨Z1980,Z5507,Z1980,Z1980⟩,⟨(R Z2670 u36 36),Z6736,(R Z2670 u36 36),(R Z2670 u36 36)⟩⟩,⟨⟨(R (R Z403 u88 88) u104 104),Z3873,Z7628,(R (R Z403 u88 88) u104 104)⟩,⟨(R u24 Z1191 24),Z4999,(R u24 Z1191 24),(R u24 Z1191 24)⟩,⟨Z2156,(R (R Z5768 u36 36) u100 100),Z2156,Z2156⟩,⟨(R u113 Z2958 113),Z6876,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z579,(R (R (R Z4275 u36 36) u86 86) u100 100),(R Z7713 u104 104),Z579⟩,⟨Z1412,(R (R Z5154 u36 36) u100 100),Z1412,Z1412⟩,⟨Z2281,Z5999,Z2281,Z2281⟩,⟨(R u128 Z3217 128),Z7028,(R u128 Z3217 128),(R u128 Z3217 128)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3561,Z7159,(R u65 Z63 65)⟩,⟨(R u79 Z747 79),Z4750,Z7842,(R u79 Z747 79)⟩,⟨(R u102 Z1755 102),(R (R (R Z5378 u36 36) u86 86) u100 100),(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨(R u49 Z2524 49),Z6597,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u65 Z239 65),Z3739,Z7482,(R u65 Z239 65)⟩,⟨Z1005,Z4884,Z1005,Z1005⟩,⟨(R (R Z2051 u36 36) u38 38),Z5635,(R (R Z2051 u36 36) u38 38),(R (R Z2051 u36 36) u38 38)⟩,⟨(R u49 Z2701 49),Z6782,(R u49 Z2701 49),(R u49 Z2701 49)⟩⟩,⟨⟨(R u65 Z446 65),Z3980,Z7646,(R u65 Z446 65)⟩,⟨(R Z1260 u26 26),(R (R Z5020 u36 36) u100 100),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2179,(R (R Z5786 u36 36) u100 100),Z2179,Z2179⟩,⟨(R u90 Z3007 90),Z6896,(R u90 Z3007 90),(R u90 Z3007 90)⟩⟩,⟨⟨Z609,Z4348,Z7729,Z609⟩,⟨(R u90 Z1435 90),Z5189,(R u90 Z1435 90),(R u90 Z1435 90)⟩,⟨Z2328,Z6087,Z2328,Z2328⟩,⟨(R u128 (R u127 Z3297 127) 128),Z7072,(R u128 (R u127 Z3297 127) 128),(R u128 (R u127 Z3297 127) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3613,Z7330,(R u65 Z115 65)⟩,⟨(R u79 Z786 79),Z4781,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1871,(R Z5410 u86 86),Z1871,Z1871⟩,⟨(R u49 Z2546 49),(R Z6651 u104 104),(R u49 Z2546 49),(R u49 Z2546 49)⟩⟩,⟨⟨(R Z294 u86 86),Z3771,Z7584,(R Z294 u86 86)⟩,⟨(R (R Z1072 u81 81) u86 86),Z4910,(R (R Z1072 u81 81) u86 86),(R (R Z1072 u81 81) u86 86)⟩,⟨Z2115,(R (R Z5671 u36 36) u100 100),Z2115,Z2115⟩,⟨(R Z2779 u38 38),Z6823,(R Z2779 u38 38),(R Z2779 u38 38)⟩⟩,⟨⟨(R u90 Z488 90),Z4100,Z7676,(R u90 Z488 90)⟩,⟨(R u90 (R u82 Z1323 82) 90),(R Z5077 u86 86),(R u90 (R u82 Z1323 82) 90),(R u90 (R u82 Z1323 82) 90)⟩,⟨Z2217,Z5838,Z2217,Z2217⟩,⟨(R Z3094 u64 64),Z6968,(R Z3094 u64 64),(R Z3094 u64 64)⟩⟩,⟨⟨(R u79 Z648 79),Z4484,(R Z7752 u104 104),(R u79 Z648 79)⟩,⟨(R (R Z1497 u95 95) u125 125),Z5215,(R (R Z1497 u95 95) u125 125),(R (R Z1497 u95 95) u125 125)⟩,⟨Z2364,Z6155,Z2364,Z2364⟩,⟨Z3357,Z7104,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3647,Z7354,(R Z164 u36 36)⟩,⟨Z934,(R (R Z4803 u36 36) u100 100),Z934,Z934⟩,⟨(R u102 Z1957 102),Z5462,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u49 Z2597 49),Z6711,(R u49 Z2597 49),(R u49 Z2597 49)⟩⟩,⟨⟨(R u79 Z346 79),Z3841,Z7607,(R u79 Z346 79)⟩,⟨(R u24 Z1136 24),(R Z4949 u86 86),(R u24 Z1136 24),(R u24 Z1136 24)⟩,⟨Z2140,Z5737,Z2140,Z2140⟩,⟨(R u24 Z2872 24),Z6840,(R u24 Z2872 24),(R u24 Z2872 24)⟩⟩,⟨⟨(R u15 Z519 15),Z4176,Z7693,(R u15 Z519 15)⟩,⟨Z1364,Z5126,Z1364,Z1364⟩,⟨Z2254,Z5860,Z2254,Z2254⟩,⟨(R u63 Z3140 63),Z6991,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z691,(R (R Z4588 u36 36) u100 100),(R Z7781 u104 104),Z691⟩,⟨(R u90 Z1527 90),(R (R (R Z5317 u36 36) u86 86) u100 100),(R u90 Z1527 90),(R u90 Z1527 90)⟩,⟨(R u102 Z2388 102),Z6441,(R u102 Z2388 102),(R u102 Z2388 102)⟩,⟨Z3420,Z7120,Z3420,Z3420⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3452,Z7125,(R u1 Z4 1)⟩,⟨Z704,Z4648,Z7796,Z704⟩,⟨(R u90 Z1539 90),(R Z5325 u86 86),(R u90 Z1539 90),(R u90 Z1539 90)⟩,⟨(R u102 Z2394 102),Z6473,(R u102 Z2394 102),(R u102 Z2394 102)⟩⟩,⟨⟨Z173,Z3665,(R Z7379 u104 104),Z173⟩,⟨Z941,Z4811,Z941,Z941⟩,⟨(R u102 Z1968 102),(R (R Z5471 u36 36) u100 100),(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R u113 Z2623 113),Z6720,(R u113 Z2623 113),(R u113 Z2623 113)⟩⟩,⟨⟨Z364,Z3848,(R Z7614 u104 104),Z364⟩,⟨(R (R (R Z1179 u88 88) u95 95) u119 119),Z4960,(R (R (R Z1179 u88 88) u95 95) u119 119),(R (R (R Z1179 u88 88) u95 95) u119 119)⟩,⟨Z2145,Z5749,Z2145,Z2145⟩,⟨Z2912,Z6847,Z2912,Z2912⟩⟩,⟨⟨(R u79 Z545 79),Z4204,Z7701,(R u79 Z545 79)⟩,⟨(R (R Z1390 u95 95) u123 123),(R (R Z5138 u36 36) u100 100),(R (R Z1390 u95 95) u123 123),(R (R Z1390 u95 95) u123 123)⟩,⟨(R Z2264 u36 36),Z5869,(R Z2264 u36 36),(R Z2264 u36 36)⟩,⟨Z3194,Z6999,Z3194,Z3194⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3519,Z7146,(R u65 Z30 65)⟩,⟨(R u15 Z727 15),Z4724,(R Z7826 u104 104),(R u15 Z727 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5366 u86 86),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2510 49),Z6557,(R u49 Z2510 49),(R u49 Z2510 49)⟩⟩,⟨⟨(R u1 Z201 1),Z3713,Z7445,(R u1 Z201 1)⟩,⟨Z978,Z4858,Z978,Z978⟩,⟨Z2002,Z5597,Z2002,Z2002⟩,⟨Z2682,Z6744,Z2682,Z2682⟩⟩,⟨⟨(R u1 Z411 1),Z3879,Z7633,(R u1 Z411 1)⟩,⟨(R u24 Z1196 24),Z5008,(R u24 Z1196 24),(R u24 Z1196 24)⟩,⟨Z2167,(R (R Z5773 u36 36) u100 100),Z2167,Z2167⟩,⟨Z2976,Z6882,Z2976,Z2976⟩⟩,⟨⟨Z590,(R Z4300 u86 86),Z7718,Z590⟩,⟨(R u90 Z1421 90),Z5173,(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨(R Z2292 u100 100),Z6019,(R Z2292 u100 100),(R Z2292 u100 100)⟩,⟨(R Z3228 u125 125),Z7036,(R Z3228 u125 125),(R Z3228 u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3581,Z7165,(R u65 Z68 65)⟩,⟨(R u15 Z759 15),Z4760,Z7850,(R u15 Z759 15)⟩,⟨(R Z1787 u36 36),(R Z5393 u86 86),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u113 Z2530 113),Z6615,(R u113 Z2530 113),(R u113 Z2530 113)⟩⟩,⟨⟨(R Z270 u38 38),Z3747,Z7568,(R Z270 u38 38)⟩,⟨Z1016,Z4894,Z1016,Z1016⟩,⟨Z2083,Z5651,Z2083,Z2083⟩,⟨(R u113 Z2732 113),Z6808,(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨Z455,Z4036,Z7651,Z455⟩,⟨(R u90 Z1268 90),Z5044,(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨Z2185,Z5822,Z2185,Z2185⟩,⟨(R u63 Z3024 63),Z6920,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z615,Z4428,Z7738,Z615⟩,⟨Z1452,(R Z5195 u86 86),Z1452,Z1452⟩,⟨(R (R Z2345 u111 111) u125 125),Z6121,(R (R Z2345 u111 111) u125 125),(R (R Z2345 u111 111) u125 125)⟩,⟨Z3317,Z7079,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3619,Z7338,(R u65 Z127 65)⟩,⟨(R u79 Z791 79),(R (R (R Z4789 u36 36) u86 86) u100 100),(R u79 Z791 79),(R u79 Z791 79)⟩,⟨Z1897,(R Z5415 u86 86),Z1897,Z1897⟩,⟨(R u113 Z2570 113),Z6669,(R u113 Z2570 113),(R u113 Z2570 113)⟩⟩,⟨⟨(R u15 Z318 15),Z3795,Z7589,(R u15 Z318 15)⟩,⟨(R u24 Z1080 24),Z4919,(R u24 Z1080 24),(R u24 Z1080 24)⟩,⟨Z2125,Z5705,Z2125,Z2125⟩,⟨(R u63 Z2814 63),Z6828,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u90 Z497 90),Z4120,Z7681,(R u90 Z497 90)⟩,⟨(R u90 (R u82 Z1328 82) 90),(R Z5085 u86 86),(R u90 (R u82 Z1328 82) 90),(R u90 (R u82 Z1328 82) 90)⟩,⟨(R Z2237 u111 111),Z5846,(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨Z3112,Z6977,Z3112,Z3112⟩⟩,⟨⟨(R u79 Z660 79),Z4508,Z7759,(R u79 Z660 79)⟩,⟨Z1504,Z5265,Z1504,Z1504⟩,⟨(R Z2374 u38 38),Z6247,(R Z2374 u38 38),(R Z2374 u38 38)⟩,⟨Z3373,Z7109,Z3373,Z3373⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3460,Z7129,(R u1 Z8 1)⟩,⟨Z711,Z4676,Z7804,Z711⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5348 u86 86),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6499,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩⟩,⟨⟨Z181,Z3689,Z7396,Z181⟩,⟨Z951,Z4835,Z951,Z951⟩,⟨(R (R u102 Z1972 102) u104 104),Z5491,(R (R u102 Z1972 102) u104 104),(R (R u102 Z1972 102) u104 104)⟩,⟨Z2647,Z6726,Z2647,Z2647⟩⟩,⟨⟨Z371,Z3859,Z7620,Z371⟩,⟨(R u24 Z1184 24),Z4965,(R u24 Z1184 24),(R u24 Z1184 24)⟩,⟨Z2149,(R (R Z5761 u36 36) u100 100),Z2149,Z2149⟩,⟨(R u49 Z2921 49),(R Z6864 u104 104),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u79 Z556 79),Z4236,(R Z7705 u104 104),(R u79 Z556 79)⟩,⟨Z1399,Z5144,Z1399,Z1399⟩,⟨Z2269,Z5955,Z2269,Z2269⟩,⟨(R Z3198 u64 64),(R Z7018 u104 104),(R Z3198 u64 64),(R Z3198 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3546,(R Z7152 u104 104),(R u1 Z36 1)⟩,⟨(R u15 Z734 15),Z4738,(R Z7830 u104 104),(R u15 Z734 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5370 u86 86),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2515 49),Z6571,(R u49 Z2515 49),(R u49 Z2515 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3722,Z7451,(R u65 Z221 65)⟩,⟨(R u24 Z988 24),(R (R Z4864 u36 36) u100 100),(R u24 Z988 24),(R u24 Z988 24)⟩,⟨(R (R (R Z2027 u104 104) u111 111) u119 119),Z5605,(R (R (R Z2027 u104 104) u111 111) u119 119),(R (R (R Z2027 u104 104) u111 111) u119 119)⟩,⟨(R Z2694 u100 100),Z6767,(R Z2694 u100 100),(R Z2694 u100 100)⟩⟩,⟨⟨(R u1 Z423 1),Z3883,Z7637,(R u1 Z423 1)⟩,⟨(R u24 Z1200 24),(R (R Z5013 u36 36) u100 100),(R u24 Z1200 24),(R u24 Z1200 24)⟩,⟨Z2171,(R (R Z5779 u36 36) u100 100),Z2171,Z2171⟩,⟨(R Z2988 u26 26),Z6888,(R Z2988 u26 26),(R Z2988 u26 26)⟩⟩,⟨⟨Z600,(R Z4309 u86 86),Z7722,Z600⟩,⟨Z1425,Z5178,Z1425,Z1425⟩,⟨Z2300,Z6043,Z2300,Z2300⟩,⟨(R (R u63 Z3247 63) u64 64),(R Z7061 u104 104),(R (R u63 Z3247 63) u64 64),(R (R u63 Z3247 63) u64 64)⟩⟩⟩,⟨⟨⟨Z88,Z3589,Z7169,Z88⟩,⟨(R u15 Z763 15),Z4766,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1808,(R Z5400 u86 86),Z1808,Z1808⟩,⟨(R u113 Z2535 113),Z6627,(R u113 Z2535 113),(R u113 Z2535 113)⟩⟩,⟨⟨Z275,Z3760,Z7575,Z275⟩,⟨Z1046,Z4899,Z1046,Z1046⟩,⟨Z2105,Z5660,Z2105,Z2105⟩,⟨Z2753,Z6814,Z2753,Z2753⟩⟩,⟨⟨Z472,(R Z4060 u86 86),(R Z7668 u104 104),Z472⟩,⟨(R u90 Z1315 90),Z5053,(R u90 Z1315 90),(R u90 Z1315 90)⟩,⟨Z2189,Z5826,Z2189,Z2189⟩,⟨Z3071,Z6935,Z3071,Z3071⟩⟩,⟨⟨(R u15 Z621 15),Z4448,Z7744,(R u15 Z621 15)⟩,⟨Z1470,(R Z5201 u86 86),Z1470,Z1470⟩,⟨Z2351,Z6131,Z2351,Z2351⟩,⟨Z3323,Z7097,Z3323,Z3323⟩⟩⟩,⟨⟨⟨Z139,Z3635,Z7342,Z139⟩,⟨(R u49 (R u1 Z827 1) 49),(R Z4795 u86 86),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u102 Z1905 102),Z5440,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u113 (R u82 Z2574 82) 113),Z6683,(R u113 (R u82 Z2574 82) 113),(R u113 (R u82 Z2574 82) 113)⟩⟩,⟨⟨(R u79 Z331 79),Z3811,Z7593,(R u79 Z331 79)⟩,⟨(R u24 Z1090 24),(R Z4937 u86 86),(R u24 Z1090 24),(R u24 Z1090 24)⟩,⟨Z2133,(R (R Z5713 u36 36) u100 100),Z2133,Z2133⟩,⟨(R u63 Z2824 63),Z6833,(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨(R u90 Z502 90),Z4140,Z7686,(R u90 Z502 90)⟩,⟨(R u90 (R u82 Z1332 82) 90),(R (R Z5092 u36 36) u100 100),(R u90 (R u82 Z1332 82) 90),(R u90 (R u82 Z1332 82) 90)⟩,⟨Z2242,Z5850,Z2242,Z2242⟩,⟨Z3117,Z6981,Z3117,Z3117⟩⟩,⟨⟨Z677,(R (R Z4560 u36 36) u100 100),Z7763,Z677⟩,⟨Z1514,(R (R Z5274 u36 36) u100 100),Z1514,Z1514⟩,⟨(R u102 Z2379 102),Z6291,(R u102 Z2379 102),(R u102 Z2379 102)⟩,⟨Z3380,Z7113,Z3380,Z3380⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3465,Z7133,(R u65 Z19 65)⟩,⟨Z717,Z4692,Z7814,Z717⟩,⟨(R u24 Z1617 24),(R (R (R Z5353 u36 36) u86 86) u100 100),(R u24 Z1617 24),(R u24 Z1617 24)⟩,⟨(R Z2475 u64 64),Z6531,(R Z2475 u64 64),(R Z2475 u64 64)⟩⟩,⟨⟨(R Z190 u100 100),Z3694,(R Z7427 u104 104),(R Z190 u100 100)⟩,⟨(R Z965 u81 81),Z4846,(R Z965 u81 81),(R Z965 u81 81)⟩,⟨(R (R u102 Z1976 102) u104 104),Z5503,(R (R u102 Z1976 102) u104 104),(R (R u102 Z1976 102) u104 104)⟩,⟨Z2665,Z6730,Z2665,Z2665⟩⟩,⟨⟨(R Z400 u88 88),Z3864,Z7625,(R Z400 u88 88)⟩,⟨(R u24 Z1188 24),Z4988,(R u24 Z1188 24),(R u24 Z1188 24)⟩,⟨Z2153,(R (R Z5765 u36 36) u100 100),Z2153,Z2153⟩,⟨Z2935,(R Z6868 u104 104),Z2935,Z2935⟩⟩,⟨⟨Z567,(R Z4255 u86 86),Z7710,Z567⟩,⟨Z1403,(R (R Z5150 u36 36) u100 100),Z1403,Z1403⟩,⟨Z2275,Z5987,Z2275,Z2275⟩,⟨(R Z3203 u64 64),Z7024,(R Z3203 u64 64),(R Z3203 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3557,(R Z7156 u104 104),(R u1 Z42 1)⟩,⟨(R u79 Z742 79),Z4747,Z7839,(R u79 Z742 79)⟩,⟨(R (R Z1735 u36 36) u38 38),(R (R (R Z5375 u36 36) u86 86) u100 100),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R u49 Z2520 49),Z6587,(R u49 Z2520 49),(R u49 Z2520 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3729,(R Z7471 u104 104),(R u65 Z232 65)⟩,⟨(R u82 Z999 82),Z4877,(R u82 Z999 82),(R u82 Z999 82)⟩,⟨Z2039,(R (R Z5613 u36 36) u100 100),Z2039,Z2039⟩,⟨(R Z2698 u100 100),Z6776,(R Z2698 u100 100),(R Z2698 u100 100)⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z3934 u36 36) u100 100),Z7641,(R u65 Z437 65)⟩,⟨(R u24 Z1208 24),(R (R Z5017 u36 36) u100 100),(R u24 Z1208 24),(R u24 Z1208 24)⟩,⟨Z2176,(R (R Z5783 u36 36) u100 100),Z2176,Z2176⟩,⟨(R u90 Z3001 90),Z6893,(R u90 Z3001 90),(R u90 Z3001 90)⟩⟩,⟨⟨Z606,(R (R Z4332 u36 36) u100 100),Z7726,Z606⟩,⟨(R u90 Z1432 90),Z5186,(R u90 Z1432 90),(R u90 Z1432 90)⟩,⟨Z2318,(R Z6075 u104 104),Z2318,Z2318⟩,⟨(R u128 (R u127 Z3294 127) 128),Z7067,(R u128 (R u127 Z3294 127) 128),(R u128 (R u127 Z3294 127) 128)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3596,Z7320,(R u1 Z92 1)⟩,⟨(R u15 Z767 15),Z4773,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R Z1814 u100 100),(R Z5406 u86 86),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u49 Z2542 49),(R Z6643 u104 104),(R u49 Z2542 49),(R u49 Z2542 49)⟩⟩,⟨⟨(R u102 Z286 102),Z3765,Z7580,(R u102 Z286 102)⟩,⟨Z1065,Z4903,Z1065,Z1065⟩,⟨Z2110,(R (R Z5668 u36 36) u100 100),Z2110,Z2110⟩,⟨(R Z2776 u38 38),Z6818,(R Z2776 u38 38),(R Z2776 u38 38)⟩⟩,⟨⟨(R Z484 u26 26),Z4080,(R Z7672 u104 104),(R Z484 u26 26)⟩,⟨(R u90 Z1320 90),(R Z5057 u86 86),(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨Z2211,Z5834,Z2211,Z2211⟩,⟨Z3087,Z6944,Z3087,Z3087⟩⟩,⟨⟨(R u79 Z645 79),Z4464,(R Z7749 u104 104),(R u79 Z645 79)⟩,⟨(R Z1494 u95 95),(R Z5207 u86 86),(R Z1494 u95 95),(R Z1494 u95 95)⟩,⟨Z2358,Z6147,Z2358,Z2358⟩,⟨Z3352,Z7101,Z3352,Z3352⟩⟩⟩,⟨⟨⟨Z158,Z3642,Z7350,Z158⟩,⟨(R u90 (R u82 Z905 82) 90),Z4800,(R u90 (R u82 Z905 82) 90),(R u90 (R u82 Z905 82) 90)⟩,⟨Z1923,(R (R Z5454 u36 36) u100 100),Z1923,Z1923⟩,⟨Z2594,Z6699,Z2594,Z2594⟩⟩,⟨⟨(R u79 Z341 79),Z3817,Z7600,(R u79 Z341 79)⟩,⟨Z1129,(R Z4946 u86 86),Z1129,Z1129⟩,⟨Z2137,Z5726,Z2137,Z2137⟩,⟨Z2862,Z6837,Z2862,Z2862⟩⟩,⟨⟨(R u15 Z513 15),Z4164,(R Z7690 u104 104),(R u15 Z513 15)⟩,⟨Z1341,Z5122,Z1341,Z1341⟩,⟨Z2248,Z5857,Z2248,Z2248⟩,⟨(R u63 Z3127 63),Z6987,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z688,(R (R Z4576 u36 36) u100 100),Z7767,Z688⟩,⟨(R Z1522 u26 26),(R Z5314 u86 86),(R Z1522 u26 26),(R Z1522 u26 26)⟩,⟨(R u102 Z2383 102),Z6411,(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨Z3415,Z7117,Z3415,Z3415⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3503,Z7139,(R u65 Z24 65)⟩,⟨Z721,Z4708,(R Z7819 u104 104),Z721⟩,⟨Z1659,(R Z5361 u86 86),Z1659,Z1659⟩,⟨(R Z2479 u64 64),(R Z6543 u104 104),(R Z2479 u64 64),(R Z2479 u64 64)⟩⟩,⟨⟨Z194,Z3701,Z7434,Z194⟩,⟨Z970,Z4854,Z970,Z970⟩,⟨Z1983,Z5508,Z1983,Z1983⟩,⟨(R Z2671 u36 36),Z6737,(R Z2671 u36 36),(R Z2671 u36 36)⟩⟩,⟨⟨(R (R Z404 u88 88) u104 104),Z3874,Z7629,(R (R Z404 u88 88) u104 104)⟩,⟨(R u24 Z1192 24),Z5000,(R u24 Z1192 24),(R u24 Z1192 24)⟩,⟨Z2158,(R (R Z5769 u36 36) u100 100),Z2158,Z2158⟩,⟨(R (R Z2961 u123 123) u125 125),Z6877,(R (R Z2961 u123 123) u125 125),(R (R Z2961 u123 123) u125 125)⟩⟩,⟨⟨Z580,(R (R (R Z4276 u36 36) u86 86) u100 100),(R Z7714 u104 104),Z580⟩,⟨Z1413,(R (R Z5155 u36 36) u100 100),Z1413,Z1413⟩,⟨Z2284,(R Z6003 u104 104),Z2284,Z2284⟩,⟨(R u128 Z3218 128),Z7030,(R u128 Z3218 128),(R u128 Z3218 128)⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z3572,Z7160,(R u82 (R u65 Z64 65) 82)⟩,⟨(R u79 Z748 79),(R Z4752 u86 86),Z7846,(R u79 Z748 79)⟩,⟨(R u102 Z1756 102),(R (R (R Z5379 u36 36) u86 86) u100 100),(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨(R u113 Z2525 113),Z6599,(R u113 Z2525 113),(R u113 Z2525 113)⟩⟩,⟨⟨Z244,Z3742,Z7485,Z244⟩,⟨Z1006,Z4885,Z1006,Z1006⟩,⟨(R (R Z2052 u36 36) u38 38),Z5638,(R (R Z2052 u36 36) u38 38),(R (R Z2052 u36 36) u38 38)⟩,⟨(R u49 Z2705 49),Z6783,(R u49 Z2705 49),(R u49 Z2705 49)⟩⟩,⟨⟨(R u65 Z447 65),(R Z3988 u86 86),Z7647,(R u65 Z447 65)⟩,⟨(R u90 Z1262 90),Z5030,(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨Z2180,(R (R Z5787 u36 36) u100 100),Z2180,Z2180⟩,⟨(R u90 Z3010 90),Z6897,(R u90 Z3010 90),(R u90 Z3010 90)⟩⟩,⟨⟨Z611,Z4352,Z7730,Z611⟩,⟨(R u90 Z1436 90),Z5190,(R u90 Z1436 90),(R u90 Z1436 90)⟩,⟨Z2330,Z6091,Z2330,Z2330⟩,⟨(R u128 (R u127 Z3298 127) 128),Z7074,(R u128 (R u127 Z3298 127) 128),(R u128 (R u127 Z3298 127) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3614,Z7331,(R u65 Z116 65)⟩,⟨(R u79 Z787 79),(R Z4784 u86 86),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R Z1892 u38 38),(R Z5411 u86 86),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u49 Z2547 49),Z6655,(R u49 Z2547 49),(R u49 Z2547 49)⟩⟩,⟨⟨Z300,Z3773,Z7585,Z300⟩,⟨(R (R Z1074 u81 81) u86 86),(R (R Z4911 u36 36) u100 100),(R (R Z1074 u81 81) u86 86),(R (R Z1074 u81 81) u86 86)⟩,⟨Z2116,Z5693,Z2116,Z2116⟩,⟨(R u102 Z2782 102),Z6824,(R u102 Z2782 102),(R u102 Z2782 102)⟩⟩,⟨⟨(R u90 Z491 90),Z4104,Z7677,(R u90 Z491 90)⟩,⟨(R u90 Z1324 90),(R (R (R Z5078 u36 36) u86 86) u100 100),(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨Z2219,Z5839,Z2219,Z2219⟩,⟨(R Z3096 u64 64),Z6969,(R Z3096 u64 64),(R Z3096 u64 64)⟩⟩,⟨⟨(R u79 Z656 79),Z4492,(R Z7753 u104 104),(R u79 Z656 79)⟩,⟨(R (R Z1499 u95 95) u125 125),Z5219,(R (R Z1499 u95 95) u125 125),(R (R Z1499 u95 95) u125 125)⟩,⟨Z2367,Z6159,Z2367,Z2367⟩,⟨Z3359,Z7105,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R Z165 u36 36),Z3649,Z7357,(R Z165 u36 36)⟩,⟨Z937,Z4806,Z937,Z937⟩,⟨(R u102 Z1958 102),Z5463,(R u102 Z1958 102),(R u102 Z1958 102)⟩,⟨(R u49 Z2598 49),Z6713,(R u49 Z2598 49),(R u49 Z2598 49)⟩⟩,⟨⟨Z353,Z3842,Z7610,Z353⟩,⟨Z1148,(R Z4950 u86 86),Z1148,Z1148⟩,⟨Z2141,Z5738,Z2141,Z2141⟩,⟨(R u24 Z2875 24),(R Z6841 u104 104),(R u24 Z2875 24),(R u24 Z2875 24)⟩⟩,⟨⟨(R u15 Z531 15),Z4180,Z7694,(R u15 Z531 15)⟩,⟨Z1366,(R (R Z5128 u36 36) u100 100),Z1366,Z1366⟩,⟨Z2255,Z5863,Z2255,Z2255⟩,⟨Z3177,(R Z6994 u104 104),Z3177,Z3177⟩⟩,⟨⟨Z693,Z4624,Z7783,Z693⟩,⟨Z1529,(R Z5320 u86 86),Z1529,Z1529⟩,⟨(R u102 Z2389 102),Z6447,(R u102 Z2389 102),(R u102 Z2389 102)⟩,⟨Z3432,(R Z7121 u104 104),Z3432,Z3432⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3454,Z7126,(R u1 Z5 1)⟩,⟨Z705,Z4652,(R Z7798 u104 104),Z705⟩,⟨(R u90 Z1545 90),(R Z5326 u86 86),(R u90 Z1545 90),(R u90 Z1545 90)⟩,⟨Z2397,Z6483,Z2397,Z2397⟩⟩,⟨⟨Z175,Z3666,Z7389,Z175⟩,⟨Z948,Z4812,Z948,Z948⟩,⟨(R u102 Z1969 102),(R (R Z5472 u36 36) u100 100),(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R u113 Z2624 113),Z6721,(R u113 Z2624 113),(R u113 Z2624 113)⟩⟩,⟨⟨(R u24 Z365 24),Z3849,(R Z7615 u104 104),(R u24 Z365 24)⟩,⟨(R (R (R Z1180 u88 88) u95 95) u119 119),Z4962,(R (R (R Z1180 u88 88) u95 95) u119 119),(R (R (R Z1180 u88 88) u95 95) u119 119)⟩,⟨Z2146,Z5750,Z2146,Z2146⟩,⟨(R u49 Z2914 49),Z6861,(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨(R u79 Z550 79),(R (R Z4213 u36 36) u100 100),Z7702,(R u79 Z550 79)⟩,⟨(R (R Z1392 u95 95) u123 123),Z5140,(R (R Z1392 u95 95) u123 123),(R (R Z1392 u95 95) u123 123)⟩,⟨Z2265,Z5870,Z2265,Z2265⟩,⟨Z3195,Z7000,Z3195,Z3195⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3521,Z7148,(R u65 Z32 65)⟩,⟨(R u15 Z730 15),Z4732,(R Z7827 u104 104),(R u15 Z730 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5367 u86 86),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2511 49),Z6559,(R u49 Z2511 49),(R u49 Z2511 49)⟩⟩,⟨⟨(R u1 Z207 1),Z3716,(R Z7446 u104 104),(R u1 Z207 1)⟩,⟨Z979,(R (R Z4860 u36 36) u100 100),Z979,Z979⟩,⟨Z2016,(R (R Z5598 u36 36) u100 100),Z2016,Z2016⟩,⟨Z2686,Z6745,Z2686,Z2686⟩⟩,⟨⟨(R u1 Z414 1),Z3880,Z7634,(R u1 Z414 1)⟩,⟨(R u24 Z1197 24),Z5009,(R u24 Z1197 24),(R u24 Z1197 24)⟩,⟨Z2168,(R (R Z5774 u36 36) u100 100),Z2168,Z2168⟩,⟨Z2977,Z6883,Z2977,Z2977⟩⟩,⟨⟨Z593,(R Z4303 u86 86),Z7719,Z593⟩,⟨(R u90 Z1422 90),Z5174,(R u90 Z1422 90),(R u90 Z1422 90)⟩,⟨(R Z2293 u100 100),Z6023,(R Z2293 u100 100),(R Z2293 u100 100)⟩,⟨(R u63 Z3237 63),Z7056,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z3585,Z7166,(R u82 (R u65 Z69 65) 82)⟩,⟨(R u15 Z760 15),Z4763,Z7851,(R u15 Z760 15)⟩,⟨(R Z1788 u36 36),(R Z5394 u86 86),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u113 Z2531 113),Z6619,(R u113 Z2531 113),(R u113 Z2531 113)⟩⟩,⟨⟨(R Z271 u38 38),Z3756,Z7572,(R Z271 u38 38)⟩,⟨(R Z1021 u88 88),Z4896,(R Z1021 u88 88),(R Z1021 u88 88)⟩,⟨Z2084,(R (R Z5653 u36 36) u100 100),Z2084,Z2084⟩,⟨(R u113 Z2733 113),(R Z6811 u104 104),(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨Z459,Z4048,Z7655,Z459⟩,⟨(R u90 Z1271 90),Z5047,(R u90 Z1271 90),(R u90 Z1271 90)⟩,⟨Z2186,Z5823,Z2186,Z2186⟩,⟨(R u63 Z3025 63),Z6921,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z616,(R (R Z4432 u36 36) u100 100),Z7739,Z616⟩,⟨Z1453,(R Z5196 u86 86),Z1453,Z1453⟩,⟨(R (R Z2347 u111 111) u125 125),Z6125,(R (R Z2347 u111 111) u125 125),(R (R Z2347 u111 111) u125 125)⟩,⟨Z3318,Z7080,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3620,Z7339,(R u65 Z128 65)⟩,⟨(R u79 Z792 79),(R Z4791 u86 86),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R u102 Z1899 102),(R Z5416 u86 86),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u113 (R u82 Z2571 82) 113),Z6671,(R u113 (R u82 Z2571 82) 113),(R u113 (R u82 Z2571 82) 113)⟩⟩,⟨⟨(R u15 Z320 15),Z3799,(R Z7590 u104 104),(R u15 Z320 15)⟩,⟨Z1084,Z4920,Z1084,Z1084⟩,⟨Z2128,(R (R Z5709 u36 36) u100 100),Z2128,Z2128⟩,⟨(R u63 Z2815 63),Z6829,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨Z498,Z4124,Z7683,Z498⟩,⟨(R u90 (R u82 Z1329 82) 90),(R Z5086 u86 86),(R u90 (R u82 Z1329 82) 90),(R u90 (R u82 Z1329 82) 90)⟩,⟨(R (R Z2238 u111 111) u123 123),Z5847,(R (R Z2238 u111 111) u123 123),(R (R Z2238 u111 111) u123 123)⟩,⟨(R u128 Z3114 128),Z6978,(R u128 Z3114 128),(R u128 Z3114 128)⟩⟩,⟨⟨Z669,Z4512,Z7760,Z669⟩,⟨Z1508,Z5266,Z1508,Z1508⟩,⟨Z2375,Z6255,Z2375,Z2375⟩,⟨Z3375,Z7110,Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3462,(R Z7130 u104 104),(R u1 Z9 1)⟩,⟨Z714,Z4680,Z7807,Z714⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5349 u86 86),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6507 u104 104),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩⟩,⟨⟨Z184,Z3690,Z7413,Z184⟩,⟨Z952,Z4836,Z952,Z952⟩,⟨(R (R u102 Z1973 102) u104 104),Z5495,(R (R u102 Z1973 102) u104 104),(R (R u102 Z1973 102) u104 104)⟩,⟨Z2652,Z6727,Z2652,Z2652⟩⟩,⟨⟨(R u24 Z372 24),Z3860,Z7621,(R u24 Z372 24)⟩,⟨(R u24 Z1185 24),Z4979,(R u24 Z1185 24),(R u24 Z1185 24)⟩,⟨Z2150,(R (R Z5762 u36 36) u100 100),Z2150,Z2150⟩,⟨(R u49 Z2926 49),(R Z6865 u104 104),(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R u79 Z557 79),Z4240,Z7707,(R u79 Z557 79)⟩,⟨Z1400,Z5145,Z1400,Z1400⟩,⟨Z2271,Z5959,Z2271,Z2271⟩,⟨(R Z3199 u64 64),(R Z7019 u104 104),(R Z3199 u64 64),(R Z3199 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3547,(R Z7153 u104 104),(R u1 Z37 1)⟩,⟨(R u15 Z735 15),Z4740,(R Z7831 u104 104),(R u15 Z735 15)⟩,⟨Z1712,(R Z5371 u86 86),Z1712,Z1712⟩,⟨(R u49 Z2516 49),(R Z6575 u104 104),(R u49 Z2516 49),(R u49 Z2516 49)⟩⟩,⟨⟨(R u65 Z225 65),Z3725,Z7452,(R u65 Z225 65)⟩,⟨(R u24 Z989 24),(R (R Z4865 u36 36) u100 100),(R u24 Z989 24),(R u24 Z989 24)⟩,⟨(R (R (R Z2028 u104 104) u111 111) u119 119),Z5607,(R (R (R Z2028 u104 104) u111 111) u119 119),(R (R (R Z2028 u104 104) u111 111) u119 119)⟩,⟨Z2695,Z6768,Z2695,Z2695⟩⟩,⟨⟨(R u1 Z424 1),Z3885,Z7638,(R u1 Z424 1)⟩,⟨(R u24 Z1201 24),(R (R Z5014 u36 36) u100 100),(R u24 Z1201 24),(R u24 Z1201 24)⟩,⟨Z2173,(R (R Z5780 u36 36) u100 100),Z2173,Z2173⟩,⟨(R Z2989 u26 26),Z6889,(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨Z602,(R Z4311 u86 86),Z7723,Z602⟩,⟨Z1426,Z5179,Z1426,Z1426⟩,⟨Z2312,Z6063,Z2312,Z2312⟩,⟨(R u128 (R u127 Z3291 127) 128),Z7063,(R u128 (R u127 Z3291 127) 128),(R u128 (R u127 Z3291 127) 128)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3591,Z7170,(R u1 Z89 1)⟩,⟨(R u15 Z764 15),Z4767,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1809,(R Z5401 u86 86),Z1809,Z1809⟩,⟨(R u113 Z2537 113),(R Z6631 u104 104),(R u113 Z2537 113),(R u113 Z2537 113)⟩⟩,⟨⟨(R u102 Z277 102),Z3762,Z7576,(R u102 Z277 102)⟩,⟨Z1048,Z4900,Z1048,Z1048⟩,⟨Z2107,Z5661,Z2107,Z2107⟩,⟨Z2768,Z6815,Z2768,Z2768⟩⟩,⟨⟨(R Z480 u26 26),Z4064,(R Z7669 u104 104),(R Z480 u26 26)⟩,⟨(R u90 (R u82 Z1316 82) 90),Z5054,(R u90 (R u82 Z1316 82) 90),(R u90 (R u82 Z1316 82) 90)⟩,⟨Z2191,Z5827,Z2191,Z2191⟩,⟨Z3073,(R Z6939 u104 104),Z3073,Z3073⟩⟩,⟨⟨(R u15 Z622 15),Z4452,Z7745,(R u15 Z622 15)⟩,⟨Z1471,(R Z5204 u86 86),Z1471,Z1471⟩,⟨Z2352,Z6135,Z2352,Z2352⟩,⟨Z3324,Z7098,Z3324,Z3324⟩⟩⟩,⟨⟨⟨Z141,Z3637,Z7343,Z141⟩,⟨(R u49 (R u1 Z830 1) 49),(R Z4796 u86 86),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u102 Z1906 102),Z5441,(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u113 Z2575 113),Z6687,(R u113 Z2575 113),(R u113 Z2575 113)⟩⟩,⟨⟨(R u79 Z334 79),Z3813,Z7594,(R u79 Z334 79)⟩,⟨(R u24 Z1091 24),(R Z4939 u86 86),(R u24 Z1091 24),(R u24 Z1091 24)⟩,⟨Z2134,(R (R Z5714 u36 36) u100 100),Z2134,Z2134⟩,⟨(R u63 Z2826 63),Z6834,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u90 Z504 90),Z4144,Z7687,(R u90 Z504 90)⟩,⟨(R u90 Z1333 90),Z5095,(R u90 Z1333 90),(R u90 Z1333 90)⟩,⟨Z2243,Z5853,Z2243,Z2243⟩,⟨(R Z3121 u123 123),Z6983,(R Z3121 u123 123),(R Z3121 u123 123)⟩⟩,⟨⟨Z682,(R (R Z4564 u36 36) u100 100),Z7764,Z682⟩,⟨Z1515,(R (R Z5275 u36 36) u100 100),Z1515,Z1515⟩,⟨Z2380,Z6311,Z2380,Z2380⟩,⟨Z3385,Z7114,Z3385,Z3385⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3467,Z7134,(R u65 Z20 65)⟩,⟨Z718,Z4696,Z7816,Z718⟩,⟨(R Z1629 u64 64),(R Z5356 u86 86),(R Z1629 u64 64),(R Z1629 u64 64)⟩,⟨Z2476,Z6535,Z2476,Z2476⟩⟩,⟨⟨(R Z191 u100 100),Z3696,Z7429,(R Z191 u100 100)⟩,⟨(R Z966 u81 81),Z4848,(R Z966 u81 81),(R Z966 u81 81)⟩,⟨Z1977,Z5504,Z1977,Z1977⟩,⟨(R Z2668 u36 36),Z6732,(R Z2668 u36 36),(R Z2668 u36 36)⟩⟩,⟨⟨(R Z401 u104 104),Z3866,Z7626,(R Z401 u104 104)⟩,⟨(R u24 Z1189 24),Z4991,(R u24 Z1189 24),(R u24 Z1189 24)⟩,⟨Z2154,(R (R Z5766 u36 36) u100 100),Z2154,Z2154⟩,⟨(R u113 Z2946 113),Z6872,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z568,(R Z4256 u86 86),Z7711,Z568⟩,⟨Z1404,(R (R Z5152 u36 36) u100 100),Z1404,Z1404⟩,⟨Z2278,Z5991,Z2278,Z2278⟩,⟨(R u128 Z3214 128),Z7026,(R u128 Z3214 128),(R u128 Z3214 128)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3559,(R Z7157 u104 104),(R u1 Z44 1)⟩,⟨(R u79 Z743 79),Z4748,Z7840,(R u79 Z743 79)⟩,⟨(R Z1736 u36 36),(R (R (R Z5376 u36 36) u86 86) u100 100),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u49 Z2521 49),Z6591,(R u49 Z2521 49),(R u49 Z2521 49)⟩⟩,⟨⟨(R u65 Z237 65),Z3733,Z7480,(R u65 Z237 65)⟩,⟨(R u82 Z1000 82),Z4881,(R u82 Z1000 82),(R u82 Z1000 82)⟩,⟨Z2040,(R (R Z5614 u36 36) u100 100),Z2040,Z2040⟩,⟨(R Z2699 u100 100),Z6780,(R Z2699 u100 100),(R Z2699 u100 100)⟩⟩,⟨⟨(R u65 Z440 65),Z3966,Z7642,(R u65 Z440 65)⟩,⟨Z1235,(R (R Z5018 u36 36) u100 100),Z1235,Z1235⟩,⟨Z2177,(R (R Z5784 u36 36) u100 100),Z2177,Z2177⟩,⟨(R u90 Z3004 90),(R Z6894 u104 104),(R u90 Z3004 90),(R u90 Z3004 90)⟩⟩,⟨⟨Z607,Z4340,Z7727,Z607⟩,⟨(R u90 Z1433 90),Z5187,(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨Z2319,Z6079,Z2319,Z2319⟩,⟨(R u128 (R u127 Z3295 127) 128),Z7070,(R u128 (R u127 Z3295 127) 128),(R u128 (R u127 Z3295 127) 128)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3601,Z7322,(R u1 Z101 1)⟩,⟨(R u15 Z768 15),(R (R Z4774 u36 36) u100 100),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R Z1815 u100 100),(R Z5408 u86 86),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u49 Z2543 49),(R Z6647 u104 104),(R u49 Z2543 49),(R u49 Z2543 49)⟩⟩,⟨⟨(R u102 Z288 102),Z3767,(R Z7581 u104 104),(R u102 Z288 102)⟩,⟨(R (R Z1070 u81 81) u86 86),(R Z4905 u86 86),(R (R Z1070 u81 81) u86 86),(R (R Z1070 u81 81) u86 86)⟩,⟨Z2112,(R (R Z5669 u36 36) u100 100),Z2112,Z2112⟩,⟨(R Z2777 u38 38),Z6819,(R Z2777 u38 38),(R Z2777 u38 38)⟩⟩,⟨⟨(R Z485 u26 26),(R (R Z4084 u36 36) u100 100),Z7673,(R Z485 u26 26)⟩,⟨(R u90 Z1321 90),(R (R Z5063 u36 36) u100 100),(R u90 Z1321 90),(R u90 Z1321 90)⟩,⟨Z2212,Z5835,Z2212,Z2212⟩,⟨Z3091,Z6945,Z3091,Z3091⟩⟩,⟨⟨(R u79 Z646 79),Z4468,(R Z7750 u104 104),(R u79 Z646 79)⟩,⟨(R (R Z1495 u95 95) u125 125),Z5211,(R (R Z1495 u95 95) u125 125),(R (R Z1495 u95 95) u125 125)⟩,⟨Z2360,Z6151,Z2360,Z2360⟩,⟨Z3353,Z7102,Z3353,Z3353⟩⟩⟩,⟨⟨⟨Z162,Z3644,Z7351,Z162⟩,⟨(R (R u82 (R Z913 u81 81) 82) u86 86),Z4801,(R (R u82 (R Z913 u81 81) 82) u86 86),(R (R u82 (R Z913 u81 81) 82) u86 86)⟩,⟨(R u102 Z1955 102),Z5457,(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R u49 Z2595 49),Z6703,(R u49 Z2595 49),(R u49 Z2595 49)⟩⟩,⟨⟨(R u79 Z343 79),Z3823,Z7603,(R u79 Z343 79)⟩,⟨(R u24 Z1130 24),(R Z4947 u86 86),(R u24 Z1130 24),(R u24 Z1130 24)⟩,⟨Z2138,Z5729,Z2138,Z2138⟩,⟨(R u24 Z2866 24),Z6838,(R u24 Z2866 24),(R u24 Z2866 24)⟩⟩,⟨⟨(R u15 Z517 15),Z4168,Z7691,(R u15 Z517 15)⟩,⟨Z1343,Z5124,Z1343,Z1343⟩,⟨Z2249,Z5858,Z2249,Z2249⟩,⟨(R u63 Z3128 63),Z6989,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z689,(R (R Z4580 u36 36) u100 100),Z7768,Z689⟩,⟨(R Z1525 u26 26),(R Z5315 u86 86),(R Z1525 u26 26),(R Z1525 u26 26)⟩,⟨Z2384,(R Z6423 u104 104),Z2384,Z2384⟩,⟨Z3417,Z7118,Z3417,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3505,Z7141,(R u65 Z25 65)⟩,⟨Z722,Z4712,(R Z7822 u104 104),Z722⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5362 u86 86),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u128 Z2492 128),Z6547,(R u128 Z2492 128),(R u128 Z2492 128)⟩⟩,⟨⟨(R u1 Z195 1),Z3703,Z7440,(R u1 Z195 1)⟩,⟨(R u24 Z975 24),Z4855,(R u24 Z975 24),(R u24 Z975 24)⟩,⟨Z1984,(R (R Z5588 u36 36) u100 100),Z1984,Z1984⟩,⟨(R Z2672 u36 36),Z6738,(R Z2672 u36 36),(R Z2672 u36 36)⟩⟩,⟨⟨(R (R Z405 u88 88) u104 104),Z3875,Z7630,(R (R Z405 u88 88) u104 104)⟩,⟨(R u24 Z1193 24),Z5001,(R u24 Z1193 24),(R u24 Z1193 24)⟩,⟨Z2163,(R (R Z5770 u36 36) u100 100),Z2163,Z2163⟩,⟨Z2965,Z6879,Z2965,Z2965⟩⟩,⟨⟨Z581,(R Z4288 u86 86),(R Z7715 u104 104),Z581⟩,⟨Z1414,(R (R Z5156 u36 36) u100 100),Z1414,Z1414⟩,⟨(R Z2289 u100 100),Z6007,(R Z2289 u100 100),(R Z2289 u100 100)⟩,⟨(R u128 Z3219 128),Z7031,(R u128 Z3219 128),(R u128 Z3219 128)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3575,Z7162,(R u65 Z65 65)⟩,⟨(R u79 Z751 79),Z4753,Z7847,(R u79 Z751 79)⟩,⟨(R Z1762 u100 100),(R (R (R Z5380 u36 36) u86 86) u100 100),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u113 Z2526 113),(R Z6603 u104 104),(R u113 Z2526 113),(R u113 Z2526 113)⟩⟩,⟨⟨Z247,Z3743,Z7486,Z247⟩,⟨(R u82 Z1010 82),Z4888,(R u82 Z1010 82),(R u82 Z1010 82)⟩,⟨(R (R Z2053 u36 36) u38 38),Z5646,(R (R Z2053 u36 36) u38 38),(R (R Z2053 u36 36) u38 38)⟩,⟨(R u49 Z2706 49),Z6792,(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z4012 u36 36) u100 100),Z7648,(R u65 Z449 65)⟩,⟨(R u90 Z1264 90),Z5033,(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨Z2182,(R (R Z5788 u36 36) u100 100),Z2182,Z2182⟩,⟨(R u90 Z3011 90),Z6898,(R u90 Z3011 90),(R u90 Z3011 90)⟩⟩,⟨⟨Z612,Z4356,Z7731,Z612⟩,⟨Z1437,Z5191,Z1437,Z1437⟩,⟨(R (R Z2342 u111 111) u125 125),Z6095,(R (R Z2342 u111 111) u125 125),(R (R Z2342 u111 111) u125 125)⟩,⟨(R u128 (R u127 Z3299 127) 128),(R Z7075 u104 104),(R u128 (R u127 Z3299 127) 128),(R u128 (R u127 Z3299 127) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3615,Z7332,(R u65 Z117 65)⟩,⟨(R u79 Z788 79),(R Z4786 u86 86),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R Z1893 u38 38),(R Z5412 u86 86),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u49 Z2549 49),Z6659,(R u49 Z2549 49),(R u49 Z2549 49)⟩⟩,⟨⟨(R u15 Z308 15),Z3774,Z7586,(R u15 Z308 15)⟩,⟨(R Z1075 u81 81),Z4916,(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨Z2119,Z5699,Z2119,Z2119⟩,⟨(R u102 Z2791 102),Z6825,(R u102 Z2791 102),(R u102 Z2791 102)⟩⟩,⟨⟨Z492,Z4108,Z7678,Z492⟩,⟨(R u90 (R u82 Z1325 82) 90),(R Z5081 u86 86),(R u90 (R u82 Z1325 82) 90),(R u90 (R u82 Z1325 82) 90)⟩,⟨Z2224,Z5840,Z2224,Z2224⟩,⟨(R u128 Z3109 128),Z6970,(R u128 Z3109 128),(R u128 Z3109 128)⟩⟩,⟨⟨(R u79 Z657 79),Z4496,Z7754,(R u79 Z657 79)⟩,⟨Z1500,Z5257,Z1500,Z1500⟩,⟨(R Z2369 u38 38),Z6163,(R Z2369 u38 38),(R Z2369 u38 38)⟩,⟨Z3363,Z7106,Z3363,Z3363⟩⟩⟩,⟨⟨⟨(R Z166 u36 36),Z3651,Z7359,(R Z166 u36 36)⟩,⟨Z938,Z4808,Z938,Z938⟩,⟨(R u102 Z1959 102),(R (R Z5468 u36 36) u100 100),(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R u49 Z2606 49),Z6716,(R u49 Z2606 49),(R u49 Z2606 49)⟩⟩,⟨⟨Z354,Z3843,Z7611,Z354⟩,⟨Z1167,(R Z4951 u86 86),Z1167,Z1167⟩,⟨Z2142,Z5739,Z2142,Z2142⟩,⟨(R u24 Z2878 24),Z6844,(R u24 Z2878 24),(R u24 Z2878 24)⟩⟩,⟨⟨(R u79 Z539 79),Z4184,Z7695,(R u79 Z539 79)⟩,⟨Z1369,Z5134,Z1369,Z1369⟩,⟨Z2258,Z5864,Z2258,Z2258⟩,⟨Z3182,Z6995,Z3182,Z3182⟩⟩,⟨⟨Z694,Z4628,Z7786,Z694⟩,⟨(R u90 Z1532 90),(R Z5322 u86 86),(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨(R u102 Z2391 102),Z6455,(R u102 Z2391 102),(R u102 Z2391 102)⟩,⟨Z3433,Z7122,Z3433,Z3433⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3456,Z7127,(R u1 Z6 1)⟩,⟨Z708,Z4660,(R Z7799 u104 104),Z708⟩,⟨(R Z1550 u86 86),(R Z5341 u86 86),(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6491,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩⟩,⟨⟨Z178,Z3670,Z7390,Z178⟩,⟨Z949,Z4827,Z949,Z949⟩,⟨(R u102 Z1970 102),Z5489,(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨(R u113 Z2636 113),(R Z6724 u104 104),(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨Z366,Z3854,(R Z7616 u104 104),Z366⟩,⟨(R (R Z1181 u95 95) u119 119),Z4963,(R (R Z1181 u95 95) u119 119),(R (R Z1181 u95 95) u119 119)⟩,⟨Z2147,Z5751,Z2147,Z2147⟩,⟨(R u49 Z2917 49),Z6862,(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨(R u79 Z551 79),Z4224,Z7703,(R u79 Z551 79)⟩,⟨(R (R Z1393 u95 95) u123 123),Z5141,(R (R Z1393 u95 95) u123 123),(R (R Z1393 u95 95) u123 123)⟩,⟨(R Z2266 u36 36),Z5871,(R Z2266 u36 36),(R Z2266 u36 36)⟩,⟨Z3196,(R Z7016 u104 104),Z3196,Z3196⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u81 81),Z3524,Z7149,(R (R u65 Z34 65) u81 81)⟩,⟨(R u15 Z731 15),(R Z4735 u86 86),(R Z7828 u104 104),(R u15 Z731 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5368 u86 86),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2512 49),Z6563,(R u49 Z2512 49),(R u49 Z2512 49)⟩⟩,⟨⟨(R u1 Z213 1),Z3718,Z7449,(R u1 Z213 1)⟩,⟨Z980,(R (R Z4861 u36 36) u100 100),Z980,Z980⟩,⟨(R (R (R Z2024 u104 104) u111 111) u119 119),Z5603,(R (R (R Z2024 u104 104) u111 111) u119 119),(R (R (R Z2024 u104 104) u111 111) u119 119)⟩,⟨Z2688,Z6746,Z2688,Z2688⟩⟩,⟨⟨(R u1 Z415 1),Z3881,Z7635,(R u1 Z415 1)⟩,⟨(R u24 Z1198 24),Z5010,(R u24 Z1198 24),(R u24 Z1198 24)⟩,⟨Z2169,(R (R Z5775 u36 36) u100 100),Z2169,Z2169⟩,⟨Z2986,Z6885,Z2986,Z2986⟩⟩,⟨⟨Z595,(R Z4304 u86 86),Z7720,Z595⟩,⟨(R u90 Z1423 90),Z5175,(R u90 Z1423 90),(R u90 Z1423 90)⟩,⟨(R Z2294 u100 100),Z6027,(R Z2294 u100 100),(R Z2294 u100 100)⟩,⟨(R u63 Z3239 63),Z7057,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3586,Z7167,(R u65 Z70 65)⟩,⟨(R u15 Z761 15),Z4764,Z7852,(R u15 Z761 15)⟩,⟨(R Z1789 u36 36),(R Z5397 u86 86),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u113 Z2532 113),Z6623,(R u113 Z2532 113),(R u113 Z2532 113)⟩⟩,⟨⟨(R Z272 u38 38),Z3758,Z7573,(R Z272 u38 38)⟩,⟨Z1023,Z4897,Z1023,Z1023⟩,⟨Z2095,Z5655,Z2095,Z2095⟩,⟨(R u113 Z2745 113),Z6812,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨Z460,Z4052,Z7662,Z460⟩,⟨Z1277,Z5050,Z1277,Z1277⟩,⟨Z2187,Z5824,Z2187,Z2187⟩,⟨(R u63 Z3036 63),Z6927,(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨Z617,Z4440,Z7740,Z617⟩,⟨Z1454,(R Z5197 u86 86),Z1454,Z1454⟩,⟨Z2348,Z6127,Z2348,Z2348⟩,⟨Z3320,Z7081,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3632,Z7340,(R u65 Z129 65)⟩,⟨(R u79 Z793 79),(R Z4793 u86 86),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R u102 Z1900 102),(R (R Z5433 u36 36) u100 100),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u113 Z2572 113),Z6675,(R u113 Z2572 113),(R u113 Z2572 113)⟩⟩,⟨⟨Z323,Z3800,Z7591,Z323⟩,⟨Z1085,(R Z4921 u86 86),Z1085,Z1085⟩,⟨Z2130,(R (R Z5710 u36 36) u100 100),Z2130,Z2130⟩,⟨(R u63 Z2820 63),Z6831,(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨(R u90 Z499 90),(R Z4128 u86 86),Z7684,(R u90 Z499 90)⟩,⟨(R u90 Z1330 90),(R Z5087 u86 86),(R u90 Z1330 90),(R u90 Z1330 90)⟩,⟨(R (R Z2240 u111 111) u123 123),Z5848,(R (R Z2240 u111 111) u123 123),(R (R Z2240 u111 111) u123 123)⟩,⟨(R u128 Z3115 128),Z6979,(R u128 Z3115 128),(R u128 Z3115 128)⟩⟩,⟨⟨Z671,(R (R Z4516 u36 36) u100 100),Z7761,Z671⟩,⟨Z1509,(R (R Z5270 u36 36) u100 100),Z1509,Z1509⟩,⟨(R u102 Z2376 102),(R Z6267 u104 104),(R u102 Z2376 102),(R u102 Z2376 102)⟩,⟨Z3376,(R Z7111 u104 104),Z3376,Z3376⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3463,Z7131,(R u1 Z12 1)⟩,⟨Z715,Z4684,Z7811,Z715⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5350 u86 86),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2454,Z6525,Z2454,Z2454⟩⟩,⟨⟨Z188,Z3691,Z7422,Z188⟩,⟨Z960,Z4838,Z960,Z960⟩,⟨(R (R u102 Z1974 102) u104 104),Z5497,(R (R u102 Z1974 102) u104 104),(R (R u102 Z1974 102) u104 104)⟩,⟨Z2656,Z6728,Z2656,Z2656⟩⟩,⟨⟨Z380,Z3861,Z7622,Z380⟩,⟨(R u24 Z1186 24),(R (R Z4981 u36 36) u100 100),(R u24 Z1186 24),(R u24 Z1186 24)⟩,⟨Z2151,(R (R Z5763 u36 36) u100 100),Z2151,Z2151⟩,⟨(R u49 Z2930 49),(R Z6866 u104 104),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨Z562,Z4244,Z7708,Z562⟩,⟨Z1401,Z5146,Z1401,Z1401⟩,⟨Z2272,Z5967,Z2272,Z2272⟩,⟨(R Z3200 u64 64),(R Z7020 u104 104),(R Z3200 u64 64),(R Z3200 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3551,(R Z7154 u104 104),(R u1 Z39 1)⟩,⟨(R u15 Z737 15),(R (R Z4741 u36 36) u100 100),(R Z7832 u104 104),(R u15 Z737 15)⟩,⟨(R (R Z1733 u36 36) u38 38),(R Z5372 u86 86),(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨(R u49 Z2518 49),Z6579,(R u49 Z2518 49),(R u49 Z2518 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3726,(R Z7469 u104 104),(R u65 Z226 65)⟩,⟨Z990,(R (R Z4866 u36 36) u100 100),Z990,Z990⟩,⟨(R (R Z2029 u111 111) u119 119),(R (R Z5610 u36 36) u100 100),(R (R Z2029 u111 111) u119 119),(R (R Z2029 u111 111) u119 119)⟩,⟨(R Z2696 u100 100),Z6769,(R Z2696 u100 100),(R Z2696 u100 100)⟩⟩,⟨⟨(R u1 Z426 1),Z3886,Z7639,(R u1 Z426 1)⟩,⟨(R u24 Z1202 24),(R (R Z5015 u36 36) u100 100),(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨Z2174,(R (R Z5781 u36 36) u100 100),Z2174,Z2174⟩,⟨(R Z2990 u26 26),Z6890,(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨Z604,Z4320,Z7724,Z604⟩,⟨Z1428,Z5183,Z1428,Z1428⟩,⟨Z2313,Z6067,Z2313,Z2313⟩,⟨(R u128 (R u127 Z3292 127) 128),Z7065,(R u128 (R u127 Z3292 127) 128),(R u128 (R u127 Z3292 127) 128)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3593,Z7171,(R u1 Z90 1)⟩,⟨(R u15 Z765 15),(R Z4768 u86 86),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R Z1812 u100 100),(R Z5402 u86 86),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u113 (R Z2540 u81 81) 113),(R Z6635 u104 104),(R u113 (R Z2540 u81 81) 113),(R u113 (R Z2540 u81 81) 113)⟩⟩,⟨⟨(R u102 Z282 102),Z3763,Z7577,(R u102 Z282 102)⟩,⟨Z1063,Z4901,Z1063,Z1063⟩,⟨Z2108,(R (R Z5666 u36 36) u100 100),Z2108,Z2108⟩,⟨(R Z2774 u38 38),Z6816,(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨(R Z482 u26 26),Z4072,(R Z7670 u104 104),(R Z482 u26 26)⟩,⟨(R u90 Z1317 90),Z5055,(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨Z2203,Z5828,Z2203,Z2203⟩,⟨Z3085,Z6941,Z3085,Z3085⟩⟩,⟨⟨(R u15 Z632 15),Z4456,Z7746,(R u15 Z632 15)⟩,⟨Z1478,(R Z5205 u86 86),Z1478,Z1478⟩,⟨Z2354,Z6139,Z2354,Z2354⟩,⟨Z3328,Z7099,Z3328,Z3328⟩⟩⟩,⟨⟨⟨Z146,Z3639,(R Z7346 u104 104),Z146⟩,⟨(R u49 (R u1 Z831 1) 49),(R Z4797 u86 86),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u102 Z1907 102),Z5443,(R u102 Z1907 102),(R u102 Z1907 102)⟩,⟨(R u113 (R u82 Z2576 82) 113),Z6691,(R u113 (R u82 Z2576 82) 113),(R u113 (R u82 Z2576 82) 113)⟩⟩,⟨⟨(R u79 Z335 79),Z3814,Z7595,(R u79 Z335 79)⟩,⟨(R u24 Z1092 24),(R Z4941 u86 86),(R u24 Z1092 24),(R u24 Z1092 24)⟩,⟨Z2135,(R (R Z5715 u36 36) u100 100),Z2135,Z2135⟩,⟨Z2859,Z6835,Z2859,Z2859⟩⟩,⟨⟨Z507,(R (R Z4152 u36 36) u100 100),Z7688,Z507⟩,⟨(R u90 (R u82 Z1334 82) 90),Z5099,(R u90 (R u82 Z1334 82) 90),(R u90 (R u82 Z1334 82) 90)⟩,⟨Z2245,Z5855,Z2245,Z2245⟩,⟨(R u63 Z3125 63),Z6984,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨Z683,(R (R Z4568 u36 36) u100 100),Z7765,Z683⟩,⟨Z1516,(R (R Z5276 u36 36) u100 100),Z1516,Z1516⟩,⟨Z2381,(R Z6323 u104 104),Z2381,Z2381⟩,⟨Z3412,Z7115,Z3412,Z3412⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3498,Z7135,(R u65 Z21 65)⟩,⟨Z719,Z4700,Z7817,Z719⟩,⟨(R u128 Z1645 128),(R Z5359 u86 86),(R u128 Z1645 128),(R u128 Z1645 128)⟩,⟨(R Z2477 u64 64),Z6539,(R Z2477 u64 64),(R Z2477 u64 64)⟩⟩,⟨⟨(R Z192 u100 100),Z3697,Z7430,(R Z192 u100 100)⟩,⟨(R Z967 u81 81),(R (R Z4849 u36 36) u100 100),(R Z967 u81 81),(R Z967 u81 81)⟩,⟨Z1978,Z5506,Z1978,Z1978⟩,⟨Z2669,Z6735,Z2669,Z2669⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),Z3868,Z7627,(R (R Z402 u88 88) u104 104)⟩,⟨(R u24 Z1190 24),Z4997,(R u24 Z1190 24),(R u24 Z1190 24)⟩,⟨Z2155,(R (R Z5767 u36 36) u100 100),Z2155,Z2155⟩,⟨(R u113 Z2947 113),Z6873,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z576,(R Z4264 u86 86),(R Z7712 u104 104),Z576⟩,⟨Z1411,(R (R Z5153 u36 36) u100 100),Z1411,Z1411⟩,⟨Z2280,Z5995,Z2280,Z2280⟩,⟨(R u128 Z3215 128),Z7027,(R u128 Z3215 128),(R u128 Z3215 128)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3560,Z7158,(R u65 Z62 65)⟩,⟨(R u79 Z744 79),Z4749,Z7841,(R u79 Z744 79)⟩,⟨(R Z1737 u38 38),(R (R (R Z5377 u36 36) u86 86) u100 100),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u49 Z2522 49),Z6595,(R u49 Z2522 49),(R u49 Z2522 49)⟩⟩,⟨⟨(R u65 Z238 65),Z3735,Z7481,(R u65 Z238 65)⟩,⟨Z1004,Z4882,Z1004,Z1004⟩,⟨Z2050,(R (R Z5615 u36 36) u100 100),Z2050,Z2050⟩,⟨Z2700,Z6781,Z2700,Z2700⟩⟩,⟨⟨(R u65 Z441 65),Z3976,(R Z7645 u104 104),(R u65 Z441 65)⟩,⟨(R Z1259 u26 26),(R (R Z5019 u36 36) u100 100),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2178,(R (R Z5785 u36 36) u100 100),Z2178,Z2178⟩,⟨(R u90 Z3006 90),Z6895,(R u90 Z3006 90),(R u90 Z3006 90)⟩⟩,⟨⟨Z608,Z4344,Z7728,Z608⟩,⟨(R u90 Z1434 90),Z5188,(R u90 Z1434 90),(R u90 Z1434 90)⟩,⟨Z2326,Z6083,Z2326,Z2326⟩,⟨(R u128 (R u127 Z3296 127) 128),Z7071,(R u128 (R u127 Z3296 127) 128),(R u128 (R u127 Z3296 127) 128)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3604,Z7327,(R u1 Z104 1)⟩,⟨(R u79 Z785 79),Z4777,(R u79 Z785 79),(R u79 Z785 79)⟩,⟨Z1817,(R Z5409 u86 86),Z1817,Z1817⟩,⟨(R u49 Z2544 49),(R Z6649 u104 104),(R u49 Z2544 49),(R u49 Z2544 49)⟩⟩,⟨⟨(R u102 Z291 102),Z3769,Z7582,(R u102 Z291 102)⟩,⟨(R (R Z1071 u81 81) u86 86),Z4908,(R (R Z1071 u81 81) u86 86),(R (R Z1071 u81 81) u86 86)⟩,⟨Z2113,(R (R Z5670 u36 36) u100 100),Z2113,Z2113⟩,⟨(R Z2778 u38 38),(R Z6822 u104 104),(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨Z486,Z4092,Z7674,Z486⟩,⟨(R u90 (R u82 Z1322 82) 90),(R Z5073 u86 86),(R u90 (R u82 Z1322 82) 90),(R u90 (R u82 Z1322 82) 90)⟩,⟨Z2214,Z5836,Z2214,Z2214⟩,⟨(R Z3092 u64 64),Z6961,(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨(R u79 Z647 79),(R (R Z4476 u36 36) u100 100),(R Z7751 u104 104),(R u79 Z647 79)⟩,⟨(R (R Z1496 u95 95) u125 125),(R (R Z5212 u36 36) u100 100),(R (R Z1496 u95 95) u125 125),(R (R Z1496 u95 95) u125 125)⟩,⟨Z2361,Z6153,Z2361,Z2361⟩,⟨Z3355,Z7103,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3645,Z7352,(R Z163 u36 36)⟩,⟨Z917,Z4802,Z917,Z917⟩,⟨(R u102 Z1956 102),Z5461,(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R u49 Z2596 49),Z6707,(R u49 Z2596 49),(R u49 Z2596 49)⟩⟩,⟨⟨(R u79 Z344 79),Z3830,Z7604,(R u79 Z344 79)⟩,⟨(R u24 Z1132 24),(R Z4948 u86 86),(R u24 Z1132 24),(R u24 Z1132 24)⟩,⟨Z2139,Z5731,Z2139,Z2139⟩,⟨Z2871,Z6839,Z2871,Z2871⟩⟩,⟨⟨(R u15 Z518 15),Z4172,Z7692,(R u15 Z518 15)⟩,⟨Z1350,Z5125,Z1350,Z1350⟩,⟨Z2252,Z5859,Z2252,Z2252⟩,⟨(R u63 Z3138 63),Z6990,(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨Z690,(R (R Z4584 u36 36) u100 100),Z7775,Z690⟩,⟨(R Z1526 u26 26),(R Z5316 u86 86),(R Z1526 u26 26),(R Z1526 u26 26)⟩,⟨(R u102 Z2385 102),Z6437,(R u102 Z2385 102),(R u102 Z2385 102)⟩,⟨Z3418,Z7119,Z3418,Z3418⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3506,Z7144,(R u65 Z27 65)⟩,⟨Z723,Z4716,(R Z7824 u104 104),Z723⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R (R Z5363 u36 36) u86 86) u100 100),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R (R Z2502 u104 104) u111 111),Z6551,(R (R Z2502 u104 104) u111 111),(R (R Z2502 u104 104) u111 111)⟩⟩,⟨⟨(R u1 Z199 1),Z3704,Z7442,(R u1 Z199 1)⟩,⟨(R u24 Z976 24),Z4856,(R u24 Z976 24),(R u24 Z976 24)⟩,⟨Z1989,Z5593,Z1989,Z1989⟩,⟨(R Z2673 u36 36),(R Z6741 u104 104),(R Z2673 u36 36),(R Z2673 u36 36)⟩⟩,⟨⟨Z406,Z3876,Z7631,Z406⟩,⟨(R u24 Z1194 24),(R (R Z5002 u36 36) u100 100),(R u24 Z1194 24),(R u24 Z1194 24)⟩,⟨Z2164,(R (R Z5771 u36 36) u100 100),Z2164,Z2164⟩,⟨Z2966,Z6880,Z2966,Z2966⟩⟩,⟨⟨Z585,(R Z4292 u86 86),(R Z7716 u104 104),Z585⟩,⟨(R Z1415 u26 26),Z5168,(R Z1415 u26 26),(R Z1415 u26 26)⟩,⟨(R Z2290 u100 100),Z6011,(R Z2290 u100 100),(R Z2290 u100 100)⟩,⟨Z3220,Z7034,Z3220,Z3220⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3578,Z7163,(R u65 Z66 65)⟩,⟨(R (R (R u79 Z757 79) u95 95) u111 111),Z4757,Z7848,(R (R (R u79 Z757 79) u95 95) u111 111)⟩,⟨Z1765,(R (R (R Z5381 u36 36) u86 86) u100 100),Z1765,Z1765⟩,⟨(R u113 Z2527 113),Z6607,(R u113 Z2527 113),(R u113 Z2527 113)⟩⟩,⟨⟨Z261,Z3745,Z7487,Z261⟩,⟨(R u82 Z1011 82),Z4890,(R u82 Z1011 82),(R u82 Z1011 82)⟩,⟨(R Z2054 u38 38),Z5647,(R Z2054 u38 38),(R Z2054 u38 38)⟩,⟨(R u49 Z2707 49),Z6806,(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R u65 Z450 65),Z4024,Z7649,(R u65 Z450 65)⟩,⟨(R u90 Z1265 90),Z5039,(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨Z2183,Z5817,Z2183,Z2183⟩,⟨Z3012,Z6899,Z3012,Z3012⟩⟩,⟨⟨Z613,Z4360,Z7732,Z613⟩,⟨Z1445,Z5192,Z1445,Z1445⟩,⟨(R Z2343 u111 111),Z6099,(R Z2343 u111 111),(R Z2343 u111 111)⟩,⟨(R u128 (R u127 Z3300 127) 128),Z7077,(R u128 (R u127 Z3300 127) 128),(R u128 (R u127 Z3300 127) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3616,Z7333,(R u65 Z118 65)⟩,⟨(R u79 Z789 79),(R Z4787 u86 86),(R u79 Z789 79),(R u79 Z789 79)⟩,⟨(R Z1894 u38 38),(R Z5413 u86 86),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u113 Z2568 113),Z6663,(R u113 Z2568 113),(R u113 Z2568 113)⟩⟩,⟨⟨(R u15 Z309 15),Z3793,Z7587,(R u15 Z309 15)⟩,⟨(R u24 Z1078 24),Z4917,(R u24 Z1078 24),(R u24 Z1078 24)⟩,⟨Z2121,Z5703,Z2121,Z2121⟩,⟨(R u102 Z2793 102),Z6826,(R u102 Z2793 102),(R u102 Z2793 102)⟩⟩,⟨⟨(R u90 Z495 90),Z4112,Z7679,(R u90 Z495 90)⟩,⟨(R u90 Z1326 90),(R Z5083 u86 86),(R u90 Z1326 90),(R u90 Z1326 90)⟩,⟨Z2230,Z5843,Z2230,Z2230⟩,⟨(R u128 Z3110 128),Z6971,(R u128 Z3110 128),(R u128 Z3110 128)⟩⟩,⟨⟨(R u79 Z658 79),Z4500,Z7756,(R u79 Z658 79)⟩,⟨Z1502,(R (R Z5258 u36 36) u100 100),Z1502,Z1502⟩,⟨(R Z2370 u38 38),Z6167,(R Z2370 u38 38),(R Z2370 u38 38)⟩,⟨Z3366,Z7107,Z3366,Z3366⟩⟩⟩,⟨⟨⟨(R Z167 u36 36),Z3661,Z7360,(R Z167 u36 36)⟩,⟨Z939,Z4809,Z939,Z939⟩,⟨(R u102 Z1960 102),(R (R Z5469 u36 36) u100 100),(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R u49 Z2608 49),Z6718,(R u49 Z2608 49),(R u49 Z2608 49)⟩⟩,⟨⟨(R u24 Z356 24),Z3845,(R Z7612 u104 104),(R u24 Z356 24)⟩,⟨(R (R Z1176 u88 88) u95 95),Z4953,(R (R Z1176 u88 88) u95 95),(R (R Z1176 u88 88) u95 95)⟩,⟨Z2143,Z5745,Z2143,Z2143⟩,⟨(R u128 Z2896 128),Z6845,(R u128 Z2896 128),(R u128 Z2896 128)⟩⟩,⟨⟨(R u79 Z543 79),Z4188,Z7696,(R u79 Z543 79)⟩,⟨(R Z1388 u95 95),Z5135,(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨Z2261,Z5865,Z2261,Z2261⟩,⟨Z3185,Z6996,Z3185,Z3185⟩⟩,⟨⟨Z695,Z4636,Z7793,Z695⟩,⟨(R u90 Z1533 90),(R Z5323 u86 86),(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨(R u102 Z2392 102),Z6459,(R u102 Z2392 102),(R u102 Z2392 102)⟩,⟨Z3434,Z7123,Z3434,Z3434⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32705 ok32705)
