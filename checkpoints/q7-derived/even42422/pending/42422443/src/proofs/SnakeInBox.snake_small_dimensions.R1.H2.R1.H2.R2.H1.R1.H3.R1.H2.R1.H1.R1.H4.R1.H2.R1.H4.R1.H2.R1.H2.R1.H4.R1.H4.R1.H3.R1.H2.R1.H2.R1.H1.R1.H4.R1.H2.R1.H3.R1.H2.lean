import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H3_R1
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
private def s33544 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3490077) (lf 8117396131735627300876) (lf 57349)) (node (lf 319523) (lf 1080971125838446656) (lf 319523) (lf 319523)) (node (lf 4362575929) (lf 819749693805723692) (lf 4362575929) (lf 4362575929)) (node (lf 942187) (lf 122605479165972) (lf 942187) (lf 942187))) (node (node (lf 1155085) (lf 3244363) (lf 9002983966861419020308) (lf 1155085)) (node (lf 24741897609229) (lf 7600842263873569800208) (lf 24741897609229) (lf 24741897609229)) (node (lf 15772246155) (lf 8264979110216524578862) (lf 15772246155) (lf 15772246155)) (node (lf 13429788193594314358828) (lf 122606687125542) (lf 13429788193594314358828) (lf 13429788193594314358828))) (node (node (lf 29139004465157) (lf 3473785) (lf 7674611237864660615206) (lf 29139004465157)) (node (lf 102816619585683) (lf 7084324429206577840156) (lf 102816619585683) (lf 102816619585683)) (node (lf 12470512453668770955282) (lf 1135030259721961524) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 16577880279) (lf 122607895412792) (lf 16577880279) (lf 16577880279))) (node (node (lf 85837127663781805736280076) (lf 878307491996762156) (lf 846777892263657528) (lf 85837127663781805736280076)) (node (lf 136352328261814) (lf 100059182432296) (lf 136352328261814) (lf 136352328261814)) (node (lf 121510733373595) (lf 8855446079352376918102) (lf 121510733373595) (lf 121510733373595)) (node (lf 1007735) (lf 1004423676739420234) (lf 1007735) (lf 1007735)))) (node (node (node (lf 1204363) (lf 3424553) (lf 6567779561946705330196) (lf 1204363)) (node (lf 125355399856260) (lf 1117010368419266646) (lf 125355399856260) (lf 125355399856260)) (node (lf 1630403) (lf 864785691287486508) (lf 1630403) (lf 1630403)) (node (lf 8929278100447367282850) (lf 122605479493652) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 95118293082253) (lf 3293523) (lf 9002776810074652622884) (lf 95118293082253)) (node (lf 103915460059277) (lf 7084369458605781860368) (lf 103915460059277) (lf 103915460059277)) (node (lf 61028197556295) (lf 8265069182209072152622) (lf 61028197556295) (lf 61028197556295)) (node (lf 16040714415) (lf 1098969576328912934) (lf 16040714415) (lf 16040714415))) (node (node (lf 5838921751) (lf 107213926793251) (lf 936839987327434790) (lf 5838921751)) (node (lf 64324987412517) (lf 963856087936040988) (lf 64324987412517) (lf 64324987412517)) (node (lf 14832836757) (lf 1080969471201968192) (lf 14832836757) (lf 14832836757)) (node (lf 16712130745) (lf 105015977803836) (lf 16712130745) (lf 16712130745))) (node (node (lf 121508719730829) (lf 878307492130979886) (lf 103361341325372) (lf 121508719730829)) (node (lf 9224227824150620029098) (lf 102259413696552) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1567305453124927516) (lf 1004392886252634124) (lf 1567305453124927516) (lf 1567305453124927516)) (node (lf 2023615) (lf 972892974609006674) (lf 2023615) (lf 2023615)))) (node (node (node (lf 11074117765) (lf 3506487) (lf 9002776801278559600660) (lf 11074117765)) (node (lf 2751782949) (lf 774698303698042896) (lf 2751782949) (lf 2751782949)) (node (lf 98531217821735768226848834) (lf 8855364991469339918380) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 1892551) (lf 105014366863396) (lf 1892551) (lf 1892551))) (node (node (lf 11745222795) (lf 3293533) (lf 828752498637864996) (lf 11745222795)) (node (lf 8781505959233624260750) (lf 1116971880478736400) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1712209) (lf 1116992771199516724) (lf 1712209) (lf 1712209)) (node (lf 16443662547) (lf 860288695843356722) (lf 16443662547) (lf 16443662547))) (node (node (lf 14563942549) (lf 107212853280796) (lf 7674737340853250474026) (lf 14563942549)) (node (lf 31339772796967) (lf 1008892084880998428) (lf 31339772796967) (lf 31339772796967)) (node (lf 103367511432038939215052822) (lf 9150666030031676768320) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 16846315739) (lf 122610042732612) (lf 16846315739) (lf 16846315739))) (node (node (lf 1319063) (lf 107215269134388) (lf 990895279363031100) (lf 1319063)) (node (lf 68723839311917) (lf 131948912115752) (lf 68723839311917) (lf 68723839311917)) (node (lf 2072797) (lf 936825694683004940) (lf 2072797) (lf 2072797)) (node (lf 17249050865) (lf 1099000919389798492) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 1138699) (lf 3195205) (lf 7674692292762348781588) (lf 1138699)) (node (lf 129205167038635) (lf 6715389541134645952528) (lf 129205167038635) (lf 129205167038635)) (node (lf 1477229061658452038) (lf 837765192095268910) (lf 1477229061658452038) (lf 1477229061658452038)) (node (lf 7315742795) (lf 990882084351082532) (lf 7315742795) (lf 7315742795))) (node (node (lf 3422724115) (lf 3260781) (lf 7674737337554715590692) (lf 3422724115)) (node (lf 7583670289) (lf 9150666003643397701648) (lf 7583670289) (lf 7583670289)) (node (lf 15101206735) (lf 119852807815220) (lf 15101206735) (lf 15101206735)) (node (lf 16980549875) (lf 105015306715186) (lf 16980549875) (lf 16980549875))) (node (node (lf 10537361547) (lf 113262784528424) (lf 846774593728774194) (lf 10537361547)) (node (lf 9076653868811560468630) (lf 1008900880973791272) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1777879) (lf 1080987063388209224) (lf 1777879) (lf 1777879)) (node (lf 139105067245789) (lf 972886377539240006) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 4362346525) (lf 107214598111286) (lf 936857581392625734) (lf 4362346525)) (node (lf 139100905906333) (lf 1080987063388209192) (lf 139100905906333) (lf 139100905906333)) (node (lf 106390194929471084095537184) (lf 738671709124853780) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 3318163) (lf 7305649320498383061004) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 90119) (lf 3440927) (lf 936825693676273676) (lf 90119)) (node (lf 1368227) (lf 119859854393416) (lf 1368227) (lf 1368227)) (node (lf 106115557171361) (lf 1008900880973856812) (lf 106115557171361) (lf 106115557171361)) (node (lf 1990885) (lf 1004413777510744084) (lf 1990885) (lf 1990885))) (node (node (lf 9887652997286160605194) (lf 3440975) (lf 7674593222366639472676) (lf 9887652997286160605194)) (node (lf 4094009381) (lf 8855220860888101011472) (lf 4094009381) (lf 4094009381)) (node (lf 14832722061) (lf 7600923345159537033262) (lf 14832722061) (lf 14832722061)) (node (lf 7449960527) (lf 1004413778718703654) (lf 7449960527) (lf 7449960527))) (node (node (lf 10182836931262867980292) (lf 3219847) (lf 6936777503711955402790) (lf 10182836931262867980292)) (node (lf 1089973376620322978) (lf 8855211860285916020764) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 14430134419) (lf 864791188845625398) (lf 14430134419) (lf 14430134419)) (node (lf 16577650871) (lf 103360468910140) (lf 16577650871) (lf 16577650871))) (node (node (lf 121506572230805) (lf 981891932693938220) (lf 7674737348549831868472) (lf 121506572230805)) (node (lf 94905178124558541550600218) (lf 113254932578344) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 138003407855771) (lf 9150593986731289870426) (lf 138003407855771) (lf 138003407855771)) (node (lf 115457138689183988937637950) (lf 1099000918181838922) (lf 115457138689183988937637950) (lf 115457138689183988937637950)))) (node (node (node (lf 7158066364012550996100) (lf 3326251) (lf 7305649324896429572116) (lf 7158066364012550996100)) (node (lf 30239321546759) (lf 1135026965952036954) (lf 30239321546759) (lf 30239321546759)) (node (lf 1459205866317692932) (lf 8265006130714777223212) (lf 1459205866317692932) (lf 1459205866317692932)) (node (lf 7315693605) (lf 860278799299035172) (lf 7315693605) (lf 7315693605))) (node (node (lf 10537246853) (lf 3473751) (lf 7305712384087305895972) (lf 10537246853)) (node (lf 95119165653132) (lf 8855274904083629555728) (lf 95119165653132) (lf 95119165653132)) (node (lf 114912858300615) (lf 8855401021365870575662) (lf 114912858300615) (lf 114912858300615)) (node (lf 13577380161132323242064) (lf 1004403883382341674) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 1761431) (lf 774708755769425936) (lf 936839989206581286) (lf 1761431)) (node (lf 64325524332597) (lf 1116978477548339228) (lf 64325524332597) (lf 64325524332597)) (node (lf 120960776290452) (lf 8043708263219759530048) (lf 120960776290452) (lf 120960776290452)) (node (lf 17249018073) (lf 108858027065412) (lf 17249018073) (lf 17249018073))) (node (node (lf 8117414157133615939724) (lf 927848737299611694) (lf 7674755365147364638780) (lf 8117414157133615939724)) (node (lf 1548349) (lf 105557948629032) (lf 1548349) (lf 1548349)) (node (lf 1810651) (lf 1004396184787566604) (lf 1810651) (lf 1810651)) (node (lf 2105473) (lf 1098993770618060882) (lf 2105473) (lf 2105473)))) (node (node (node (lf 1171591) (lf 3440955) (lf 7305712375291212873748) (lf 1171591)) (node (lf 1333096278779019300) (lf 837748699420753936) (lf 1333096278779019300) (lf 1333096278779019300)) (node (lf 98531217821735768159698950) (lf 8265105209906579554348) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16577781959) (lf 891802892548751396) (lf 16577781959) (lf 16577781959))) (node (node (lf 13892968591) (lf 3408225) (lf 7453331372673524531236) (lf 13892968591)) (node (lf 7583686701) (lf 8265069165716397735952) (lf 7583686701) (lf 7583686701)) (node (lf 62128917192783) (lf 963872580610506804) (lf 62128917192783) (lf 62128917192783)) (node (lf 16846315731) (lf 105015306387506) (lf 16846315731) (lf 16846315731))) (node (node (lf 1515681) (lf 1135014318951071772) (lf 9002947950159027896362) (lf 1515681)) (node (lf 93696104730989123407757334) (lf 8265123215508996046876) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 9076798002144061571222) (lf 981897974504865864) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16846119099) (lf 12818677828) (lf 16846119099) (lf 16846119099))) (node (node (lf 1269911) (lf 117653515960355) (lf 972888576092618820) (lf 1269911)) (node (lf 68723570810909) (lf 1008919572671741992) (lf 68723570810909) (lf 68723570810909)) (node (lf 1826911) (lf 972882532268441612) (lf 1826911) (lf 1826911)) (node (lf 17249018081) (lf 6051198665889813790732) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 5033271307) (lf 3342661) (lf 9002857866071852417044) (lf 5033271307)) (node (lf 129205167022219) (lf 7600833256674315042832) (lf 129205167022219) (lf 129205167022219)) (node (lf 50033081278475) (lf 963865983540690990) (lf 50033081278475) (lf 50033081278475)) (node (lf 16040943787) (lf 122606553235492) (lf 16040943787) (lf 16040943787))) (node (node (lf 10134659219) (lf 3408241) (lf 7674755351953225105444) (lf 10134659219)) (node (lf 7583834129) (lf 85765396955164) (lf 7583834129) (lf 7583834129)) (node (lf 123709085573265) (lf 138546787188788) (lf 123709085573265) (lf 123709085573265)) (node (lf 16980549861) (lf 1004406083345154104) (lf 16980549861) (lf 16980549861))) (node (node (lf 14698111123) (lf 131952334995496) (lf 972875381953036338) (lf 14698111123)) (node (lf 66524279136309) (lf 95661001654312) (lf 66524279136309) (lf 66524279136309)) (node (lf 1843417) (lf 8043744299713359953998) (lf 1843417) (lf 1843417)) (node (lf 141304224719037) (lf 108858899685446) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 6510092321) (lf 1135014320695902262) (lf 9002947967751213940810) (lf 6510092321)) (node (lf 9298023808194401632412) (lf 1135039055815114792) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 141302345474265) (lf 1004393986301149204) (lf 141302345474265) (lf 141302345474265)) (node (lf 3260685) (lf 9002749775282748817420) (lf 3260685) (lf 3260685))))) (node (node (node (node (lf 1106053) (lf 3195173) (lf 7748569336651822268428) (lf 1106053)) (node (lf 29140078370853) (lf 138551552344136) (lf 29140078370853) (lf 29140078370853)) (node (lf 9445602264933595545760) (lf 819749695013699628) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 1990887) (lf 1004418175557320724) (lf 1990887) (lf 1990887))) (node (node (lf 95117487743115) (lf 3211601) (lf 6567806592340562624548) (lf 95117487743115)) (node (lf 7315365933) (lf 864770297587728400) (lf 7315365933) (lf 7315365933)) (node (lf 13960298636) (lf 8855301942174068244526) (lf 13960298636) (lf 13960298636)) (node (lf 16175194347) (lf 972868785353195558) (lf 16175194347) (lf 16175194347))) (node (node (lf 10537312403) (lf 3506557) (lf 828753595465138214) (lf 10537312403)) (node (lf 33538930286643) (lf 7084333436405832597532) (lf 33538930286643) (lf 33538930286643)) (node (lf 120410953375891) (lf 1116992771199664182) (lf 120410953375891) (lf 120410953375891)) (node (lf 13872528070710259515480) (lf 1004411581171810364) (lf 13872528070710259515480) (lf 13872528070710259515480))) (node (node (lf 103914654638229) (lf 1116987276527599660) (lf 936849884811231288) (lf 103914654638229)) (node (lf 103916399583387) (lf 136347495333928) (lf 103916399583387) (lf 103916399583387)) (node (lf 9224371956933029609626) (lf 12818571332) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 2105567) (lf 972891875097378896) (lf 2105567) (lf 2105567)))) (node (node (node (lf 4630618117) (lf 3162419) (lf 9002749779680795328532) (lf 4630618117)) (node (lf 88859811084653856798556166) (lf 702640709391581200) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1630279) (lf 927836086473392172) (lf 1630279) (lf 1630279)) (node (lf 2007269) (lf 860285396368900132) (lf 2007269) (lf 2007269))) (node (node (lf 1171471) (lf 3277145) (lf 801730900873592868) (lf 1171471)) (node (lf 3154468903) (lf 8043645186436697161744) (lf 3154468903) (lf 3154468903)) (node (lf 114912858267791) (lf 9150593962542034059310) (lf 114912858267791) (lf 114912858267791)) (node (lf 1990771) (lf 1004413778987139114) (lf 1990771) (lf 1990771))) (node (node (lf 14429642887) (lf 878307490117713936) (lf 6789203553321033809962) (lf 14429642887)) (node (lf 33538661720085) (lf 837755297430192156) (lf 33538661720085) (lf 33538661720085)) (node (lf 1761367) (lf 8265105220901695832128) (lf 1761367) (lf 1761367)) (node (lf 2056315) (lf 122609103093828) (lf 2056315) (lf 2056315))) (node (node (lf 270359) (lf 1008901984982138926) (lf 8117504244514963456060) (lf 270359)) (node (lf 33539064504365) (lf 1008911876090232872) (lf 33539064504365) (lf 33539064504365)) (node (lf 14832853149) (lf 105012756250636) (lf 14832853149) (lf 14832853149)) (node (lf 8658067521) (lf 990910671653404760) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 11208351879) (lf 3350935) (lf 9002812830075578630164) (lf 11208351879)) (node (lf 58827831877675) (lf 963849490866176016) (lf 58827831877675) (lf 58827831877675)) (node (lf 963883583311200390) (lf 8855419034664868462636) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 16712081637) (lf 1004413778584485924) (lf 16712081637) (lf 16712081637))) (node (node (lf 10035389081661512728588) (lf 3514795) (lf 846766897147379748) (lf 10035389081661512728588)) (node (lf 4362461201) (lf 8043744265628499492880) (lf 4362461201) (lf 4362461201)) (node (lf 53331750363153) (lf 105557948629044) (lf 53331750363153) (lf 53331750363153)) (node (lf 2007157) (lf 1004413779524010034) (lf 2007157) (lf 2007157))) (node (node (lf 972878685320429716) (lf 95668450738216) (lf 6936804531906789441586) (lf 972878685320429716)) (node (lf 101717107859607) (lf 94561490010152) (lf 101717107859607) (lf 101717107859607)) (node (lf 53332287348809) (lf 1135020364117164104) (lf 53332287348809) (lf 53332287348809)) (node (lf 70926889558125) (lf 134148203995204) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 1237135) (lf 123151745187875) (lf 972892974139195460) (lf 1237135)) (node (lf 106115557187741) (lf 981902372551442472) (lf 106115557187741) (lf 106115557187741)) (node (lf 778319) (lf 1004423672578670604) (lf 778319) (lf 778319)) (node (lf 17248821441) (lf 7674512144379207122956) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 11476770955) (lf 3260743) (lf 7969885233938512265236) (lf 11476770955)) (node (lf 8633913990596238000266) (lf 8855211853688846254096) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 12175328513094792527882) (lf 1135002771930906670) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 1126030764498567338) (lf 860280998456541222) (lf 1126030764498567338) (lf 1126030764498567338))) (node (node (lf 12013723795) (lf 3277173) (lf 8117504231320823922724) (lf 12013723795)) (node (lf 11216124835161132335120) (lf 981870486713860124) (lf 11216124835161132335120) (lf 11216124835161132335120)) (node (lf 16174948497) (lf 1117005965339246644) (lf 16174948497) (lf 16174948497)) (node (lf 8121147447) (lf 1004411580903374904) (lf 8121147447) (lf 8121147447))) (node (node (lf 8043618171440365453450) (lf 136350381572136) (lf 9002902918560800620594) (lf 8043618171440365453450)) (node (lf 35737953542185) (lf 95662343831592) (lf 35737953542185) (lf 35737953542185)) (node (lf 67626072694859) (lf 8265123242996786741326) (lf 67626072694859) (lf 67626072694859)) (node (lf 1153060609606975676) (lf 936859779543466058) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 15100813469) (lf 1135009371618508858) (lf 972891875969794128) (lf 15100813469)) (node (lf 516155) (lf 7084333445201925619756) (lf 516155) (lf 516155)) (node (lf 9445746397716005191840) (lf 1004400583371014164) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 3490065) (lf 7674611223571009454092) (lf 3490065) (lf 3490065))))) (node (node (node (node (lf 1138823) (lf 3326245) (lf 972854492574449676) (lf 1138823)) (node (lf 88255274414891845003001860) (lf 981902379597906006) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 565315) (lf 9150404810258172526636) (lf 565315) (lf 565315)) (node (lf 1925315) (lf 990873288258060308) (lf 1925315) (lf 1925315))) (node (node (lf 11610988683) (lf 3162451) (lf 7305676355290286866468) (lf 11610988683)) (node (lf 59926403915789) (lf 1008885487811067920) (lf 59926403915789) (lf 59926403915789)) (node (lf 44535523139655) (lf 981880382318772270) (lf 44535523139655) (lf 44535523139655)) (node (lf 16040943823) (lf 105014501408806) (lf 16040943823) (lf 16040943823))) (node (node (lf 10537312389) (lf 3408255) (lf 9002839861568947552294) (lf 10537312389)) (node (lf 33538661834789) (lf 837755296490618908) (lf 33538661834789) (lf 33538661834789)) (node (lf 16443482323) (lf 8265123232001670463546) (lf 16443482323) (lf 16443482323)) (node (lf 13872528070710259286072) (lf 972882535489667132) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 121508719763613) (lf 819750800632234030) (lf 972878681830260792) (lf 121508719763613)) (node (lf 138001260109995) (lf 1008906378532012072) (lf 138001260109995) (lf 138001260109995)) (node (lf 53332555816989) (lf 666609717040283660) (lf 53332555816989) (lf 53332555816989)) (node (lf 2056415) (lf 114356457824336) (lf 2056415) (lf 2056415)))) (node (node (node (lf 1155205) (lf 3424565) (lf 9002758786880050085908) (lf 1155205)) (node (lf 819750800901554310) (lf 7084252365015470014480) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 56630687899719) (lf 1080958476085690412) (lf 56630687899719) (lf 56630687899719)) (node (lf 7986798631) (lf 846766894127480868) (lf 7986798631) (lf 7986798631))) (node (node (lf 9731956875) (lf 3539291) (lf 7305739405685070168100) (lf 9731956875)) (node (lf 855780147877691534) (lf 9298023783451228373008) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 8191291231262545068174) (lf 837769590141796404) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 8255332435) (lf 1004423674591936554) (lf 8255332435) (lf 8255332435))) (node (node (lf 1777815) (lf 878296495806578716) (lf 828755797172748330) (lf 1777815)) (node (lf 93091568025198314593337380) (lf 8265006121918684200988) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 65426915254343) (lf 9298140903429819285568) (lf 65426915254343) (lf 65426915254343)) (node (lf 16980599027) (lf 115461539381316) (lf 16980599027) (lf 16980599027))) (node (node (lf 778267) (lf 1116988376039227438) (lf 945859283089244220) (lf 778267)) (node (lf 68723570860061) (lf 113254932742184) (lf 68723570860061) (lf 68723570860061)) (node (lf 15101304989) (lf 1004411577950584844) (lf 15101304989) (lf 15101304989)) (node (lf 8657969249) (lf 1098997064119607384) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 13356032135) (lf 3506497) (lf 8117396136133673811988) (lf 13356032135)) (node (lf 102816082665643) (lf 1116971880478474256) (lf 102816082665643) (lf 102816082665643)) (node (lf 44535120453701) (lf 9298167914032467279916) (lf 44535120453701) (lf 44535120453701)) (node (lf 16644882660) (lf 972882533879054372) (lf 16644882660) (lf 16644882660))) (node (node (lf 14026940557) (lf 3342691) (lf 972867685371641892) (lf 14026940557)) (node (lf 3020234769) (lf 8265123208911926280208) (lf 3020234769) (lf 3020234769)) (node (lf 12396644407632502259728) (lf 1116998268757737524) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 13724918087124272316468) (lf 972882534818578482) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 3959660571) (lf 107214597963816) (lf 9002839868166017318962) (lf 3959660571)) (node (lf 7010591510958326464662) (lf 94562832187432) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1549291054346977352) (lf 1135024762163740744) (lf 1549291054346977352) (lf 1549291054346977352)) (node (lf 68726792364093) (lf 936857580520210502) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 1826959) (lf 136352529055796) (lf 134148204101700) (lf 1826959)) (node (lf 139100906021021) (lf 1135024762163740712) (lf 139100906021021) (lf 139100906021021)) (node (lf 1827023) (lf 1098983321835044876) (lf 1827023) (lf 1827023)) (node (lf 3219847) (lf 6567779557548658819084) (lf 3219847) (lf 3219847)))) (node (node (node (lf 11476885643) (lf 3457353) (lf 936830093601931284) (lf 11476885643)) (node (lf 4094009387) (lf 6715398548333900709904) (lf 4094009387) (lf 4094009387)) (node (lf 15772278987) (lf 8855256906177794457646) (lf 15772278987) (lf 15772278987)) (node (lf 110016824881924623630630956) (lf 1004403883113906214) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 14161436819) (lf 3375481) (lf 972867686713983012) (lf 14161436819)) (node (lf 63225878454323) (lf 1134992876326158364) (lf 63225878454323) (lf 63225878454323)) (node (lf 63228026216531) (lf 1008926169741606964) (lf 63228026216531) (lf 63228026216531)) (node (lf 16712130803) (lf 972882535221231672) (lf 16712130803) (lf 16712130803))) (node (node (lf 51131384569877) (lf 94568939159596) (lf 1098976173398786098) (lf 51131384569877)) (node (lf 12953526455) (lf 1008901980485435432) (lf 12953526455) (lf 12953526455)) (node (lf 121510733439179) (lf 9298167932724164952142) (lf 121510733439179) (lf 121510733439179)) (node (lf 1056891) (lf 972888576562495562) (lf 1056891) (lf 1056891))) (node (node (lf 12953329809) (lf 963877535526600768) (lf 8117540285406610391122) (lf 12953329809)) (node (lf 1564859) (lf 8264925065921484406828) (lf 1564859) (lf 1564859)) (node (lf 876645) (lf 860290892853379092) (lf 876645) (lf 876645)) (node (lf 3326229) (lf 9002812825677532119052) (lf 3326229) (lf 3326229)))))) (node (node (node (node (node (lf 90117) (lf 3522845) (lf 828739304498331660) (lf 90117)) (node (lf 352291) (lf 1116999922857476160) (lf 352291) (lf 352291)) (node (lf 4362543137) (lf 864785690750517292) (lf 4362543137) (lf 4362543137)) (node (lf 106994141370981130044981282) (lf 891794096455729172) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 15944059559947) (lf 3260747) (lf 1098959680724369428) (lf 15944059559947)) (node (lf 59926403964965) (lf 7895990169053459496976) (lf 59926403964965) (lf 59926403964965)) (node (lf 8634058124478159274122) (lf 8855274920576303972398) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1957999) (lf 891803992060379174) (lf 1957999) (lf 1957999))) (node (node (lf 1243008891726479364) (lf 3506553) (lf 765703203366191142) (lf 1243008891726479364)) (node (lf 133603213631667) (lf 774704902646890524) (lf 133603213631667) (lf 133603213631667)) (node (lf 102158438020456222074355730) (lf 1117024657037197364) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 16577880247) (lf 1098979471933562936) (lf 16577880247) (lf 16577880247))) (node (node (lf 85837127663780156267462668) (lf 94568939323436) (lf 9002857885863061717048) (lf 85837127663780156267462668)) (node (lf 1531963) (lf 102258474123304) (lf 1531963) (lf 1531963)) (node (lf 138003542139035) (lf 9298167937122211463254) (lf 138003542139035) (lf 138003542139035)) (node (lf 1007711) (lf 111057922941002) (lf 1007711) (lf 1007711)))) (node (node (node (lf 1597579) (lf 3506473) (lf 6789140490831622602772) (lf 1597579)) (node (lf 1026915284114751620) (lf 1135024766928781398) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1663171) (lf 7600923344060025405484) (lf 1663171) (lf 1663171)) (node (lf 1876069) (lf 1098983322371915796) (lf 1876069) (lf 1876069))) (node (node (lf 10537279629) (lf 3342675) (lf 6789203550022498926628) (lf 10537279629)) (node (lf 103915460010125) (lf 8855256889685120040976) (lf 103915460010125) (lf 103915460010125)) (node (lf 43435743043599) (lf 9150512897748741242926) (lf 43435743043599) (lf 43435743043599)) (node (lf 8855513644349823500462) (lf 1099000915765919782) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 1237139) (lf 95668450910254) (lf 972868784883269670) (lf 1237139)) (node (lf 64324987412501) (lf 981870486713958428) (lf 64324987412501) (lf 64324987412501)) (node (lf 16443449493) (lf 1116998268757803072) (lf 16443449493) (lf 16443449493)) (node (lf 17249018101) (lf 1098983325056270396) (lf 17249018101) (lf 17249018101))) (node (node (lf 6936696433977169445004) (lf 95668450951214) (lf 1098981670956597308) (lf 6936696433977169445004)) (node (lf 9224227824150620029082) (lf 1008908577555300392) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 15101305051) (lf 860278797688422412) (lf 15101305051) (lf 15101305051)) (node (lf 1958111) (lf 990907373118521426) (lf 1958111) (lf 1958111)))) (node (node (node (lf 11074183301) (lf 3522871) (lf 6789203541226405904404) (lf 11074183301)) (node (lf 31338833174565) (lf 783705503087001616) (lf 31338833174565) (lf 31338833174565)) (node (lf 98530627489893313900199942) (lf 9150512896649229615148) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1892519) (lf 90166329376804) (lf 1892519) (lf 1892519))) (node (node (lf 13892706443) (lf 3342685) (lf 9002839860469435924516) (lf 13892706443)) (node (lf 3154485289) (lf 1134986279256653840) (lf 3154485289) (lf 3154485289)) (node (lf 53331750412361) (lf 1135007169977434164) (lf 53331750412361) (lf 53331750412361)) (node (lf 16443662515) (lf 1004403883919212594) (lf 16443662515) (lf 16443662515))) (node (node (lf 1515669) (lf 963877533110681628) (lf 891806191956049962) (lf 1515669)) (node (lf 93694038668630720082395158) (lf 1116978477548503068) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 119311441748167) (lf 9298239982621621616704) (lf 119311441748167) (lf 119311441748167)) (node (lf 16846315707) (lf 120959097602116) (lf 16846315707) (lf 16846315707))) (node (node (lf 1319055) (lf 4832264227) (lf 1098981670956924988) (lf 1319055)) (node (lf 68723839311901) (lf 136347495497768) (lf 68723839311901) (lf 68723839311901)) (node (lf 1810589) (lf 945860934504169484) (lf 1810589) (lf 1810589)) (node (lf 17249050849) (lf 134153237332076) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 1006739467) (lf 3227973) (lf 7748479269057321205780) (lf 1006739467)) (node (lf 102816082649227) (lf 6862963493724590800912) (lf 102816082649227) (lf 102816082649227)) (node (lf 1477229061658452036) (lf 864786790262145070) (lf 1477229061658452036) (lf 1477229061658452036)) (node (lf 7315742763) (lf 1004423674189283364) (lf 7315742763) (lf 7315742763))) (node (node (lf 5570207763) (lf 3309933) (lf 7969885242734605287460) (lf 5570207763)) (node (lf 4362412049) (lf 9298239956233342550032) (lf 4362412049) (lf 4362412049)) (node (lf 16174948559) (lf 123151745351732) (lf 16174948559) (lf 16174948559)) (node (lf 139104933028069) (lf 122607492759602) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 12550643867) (lf 117660831105064) (lf 9002857882564526833714) (lf 12550643867)) (node (lf 1515577) (lf 1080958476085461032) (lf 1515577) (lf 1515577)) (node (lf 15101272279) (lf 1117015860944044104) (lf 15101272279) (lf 15101272279)) (node (lf 139105067245757) (lf 1004421477447696454) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 6509830173) (lf 963877534855512118) (lf 8117540278809540624454) (lf 6509830173)) (node (lf 864795044787617948) (lf 1117015860944044072) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 106390194929471084095471648) (lf 1004392886789505044) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 3326211) (lf 7674584201973245181964) (lf 3326211) (lf 3326211))))) (node (node (node (node (lf 155655) (lf 3490079) (lf 76973062258700) (lf 155655)) (node (lf 1400995) (lf 123158389325896) (lf 1400995) (lf 1400995)) (node (lf 141300197728441) (lf 1080958476085526572) (lf 141300197728441) (lf 141300197728441)) (node (lf 1876163) (lf 936830092729516052) (lf 1876163) (lf 1876163))) (node (node (lf 9887652997285959254020) (lf 3457359) (lf 7969741127546529169444) (lf 9887652997285959254020)) (node (lf 3020201997) (lf 9150368766067990708240) (lf 3020201997) (lf 3020201997)) (node (lf 14832771213) (lf 7896071250339426730030) (lf 14832771213) (lf 14832771213)) (node (lf 7449927759) (lf 945860936248999974) (lf 7449927759) (lf 7449927759))) (node (node (lf 1243022086335799300) (lf 3375485) (lf 8117369124431514189862) (lf 1243022086335799300)) (node (lf 1089971177395601554) (lf 9150359765465805717532) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 16309248211) (lf 8855301946572114755638) (lf 16309248211) (lf 16309248211)) (node (lf 9150697582724241866934) (lf 122608163520572) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 103914386186381) (lf 1008900885470511148) (lf 7969885253729721565240) (lf 103914386186381)) (node (lf 103916399648939) (lf 117653515960360) (lf 103916399648939) (lf 103916399648939)) (node (lf 9224371956933029675210) (lf 9298167939321234718810) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 2105595) (lf 945870277333106768) (lf 2105595) (lf 2105595)))) (node (node (node (lf 1089541) (lf 3211569) (lf 7674584206371291693076) (lf 1089541)) (node (lf 56628540153895) (lf 1080987068958376032) (lf 56628540153895) (lf 56628540153895)) (node (lf 11953940559313576148996) (lf 8855301941074556616748) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 7852564549) (lf 1004393987374891044) (lf 7852564549) (lf 7852564549))) (node (node (lf 11610988677) (lf 3490135) (lf 7674647265562168016932) (lf 11610988677)) (node (lf 103365704237196) (lf 864770298124697616) (lf 103365704237196) (lf 103365704237196)) (node (lf 131405666967755) (lf 9150548926545760272430) (lf 131405666967755) (lf 131405666967755)) (node (lf 16175194321) (lf 105014769516586) (lf 16175194321) (lf 16175194321))) (node (node (lf 12282159251) (lf 783715955024183312) (lf 9002947947960004640806) (lf 12282159251)) (node (lf 31339638464533) (lf 1134992876326256668) (lf 31339638464533) (lf 31339638464533)) (node (lf 134154915823764) (lf 8265069192104676802624) (lf 134154915823764) (lf 134154915823764)) (node (lf 17249018041) (lf 122608834625604) (lf 17249018041) (lf 17249018041))) (node (node (lf 8117414155484147122316) (lf 963865988708352046) (lf 7969903270327254335548) (lf 8117414155484147122316)) (node (lf 35738222026805) (lf 927847081589604392) (lf 35738222026805) (lf 35738222026805)) (node (lf 16980353243) (lf 860285394758287372) (lf 16980353243) (lf 16980353243)) (node (lf 8658067577) (lf 1098993765584724050) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 1237127) (lf 3506491) (lf 7674647256766074994708) (lf 1237127)) (node (lf 1400875) (lf 864770297587630096) (lf 1400875) (lf 1400875)) (node (lf 127008023109831) (lf 8855401020266358947884) (lf 127008023109831) (lf 127008023109831)) (node (lf 16577781927) (lf 1004411579561197604) (lf 16577781927) (lf 16577781927))) (node (node (lf 7600842263877932630150) (lf 3440993) (lf 7674692301558441803812) (lf 7600842263877932630150)) (node (lf 4362461225) (lf 8855364976076177129488) (lf 4362461225) (lf 4362461225)) (node (lf 53331750412305) (lf 1008908577555300404) (lf 53331750412305) (lf 53331750412305)) (node (lf 16846315699) (lf 97862910771250) (lf 16846315699) (lf 16846315699))) (node (node (lf 1777825) (lf 94568939094056) (lf 8117540263416377835562) (lf 1777825)) (node (lf 101717107957927) (lf 9298167905236374257692) (lf 101717107957927) (lf 101717107957927)) (node (lf 9076798002144061472918) (lf 1008919572671742024) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 9298289549712696230074) (lf 7248535620) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 1269903) (lf 117653516083252) (lf 972891874627551300) (lf 1269903)) (node (lf 68723570745373) (lf 1080977167783411752) (lf 68723570745373) (lf 68723570745373)) (node (lf 794719) (lf 972854491702034444) (lf 794719) (lf 794719)) (node (lf 17249018049) (lf 6789068428839538032652) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 5033517067) (lf 3162439) (lf 936830091722784788) (lf 5033517067)) (node (lf 6862972516324592599178) (lf 7895981161854204739600) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 58829979607051) (lf 1008901980485484590) (lf 58829979607051) (lf 58829979607051)) (node (lf 16846250187) (lf 1098983323445657636) (lf 16846250187) (lf 16846250187))) (node (node (lf 10403094675) (lf 3457393) (lf 7969903257133114802212) (lf 10403094675)) (node (lf 11215908652483279650832) (lf 864776894657396764) (lf 11215908652483279650832) (lf 11215908652483279650832)) (node (lf 132505178595473) (lf 963883575726948404) (lf 132505178595473) (lf 132505178595473)) (node (lf 1135043461982863588) (lf 101161445654584) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 12550627467) (lf 131948912074792) (lf 1098976173398458418) (lf 12550627467)) (node (lf 35737953558569) (lf 819750793317302312) (lf 35737953558569) (lf 35737953558569)) (node (lf 2040025) (lf 8265105228598277226574) (lf 2040025) (lf 2040025)) (node (lf 141304224522429) (lf 122608834936902) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 1319069) (lf 878307492936286266) (lf 8117540281008563880010) (lf 1319069)) (node (lf 1135011022429847708) (lf 1135043453861691432) (lf 1135011022429847708) (lf 1135011022429847708)) (node (lf 123709622460577) (lf 860280997248581652) (lf 123709622460577) (lf 123709622460577)) (node (lf 3293453) (lf 6567788564747913576460) (lf 3293453) (lf 3293453))))) (node (node (node (node (lf 1138821) (lf 3227941) (lf 7969930265536739541004) (lf 1138821)) (node (lf 88253503491431971867082756) (lf 963883583041880142) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1153027620231151776) (lf 7600878308063751618604) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 1892547) (lf 972882532805312532) (lf 1892547) (lf 1892547))) (node (node (lf 9731940491) (lf 3244369) (lf 6789167521225479897124) (lf 9731940491)) (node (lf 7315234829) (lf 79169669464080) (lf 7315234829) (lf 7315234829)) (node (lf 14765605004) (lf 9150449847353957941294) (lf 14765605004) (lf 14765605004)) (node (lf 16175194343) (lf 990896932522786854) (lf 16175194343) (lf 16175194343))) (node (node (lf 10537312389) (lf 3539325) (lf 7305739406784581795878) (lf 10537312389)) (node (lf 31339638579237) (lf 8855220867485170778140) (lf 31339638579237) (lf 31339638579237)) (node (lf 8929206034056095482002) (lf 9298023806540972556346) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 13872528070710259515448) (lf 909830485197799484) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 121506840682645) (lf 1135001675037114412) (lf 9002947957855609290808) (lf 121506840682645)) (node (lf 138001394393259) (lf 138546787024936) (lf 138001394393259) (lf 138001394393259)) (node (lf 9224371956382669815962) (lf 118760074371160) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2105535) (lf 1004421478118785104) (lf 2105535) (lf 2105535)))) (node (node (node (lf 2483200005) (lf 3309875) (lf 6567788569145960087572) (lf 2483200005)) (node (lf 88859811120682653817520134) (lf 6346382602065745772560) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 47834058006599) (lf 963864884029227052) (lf 47834058006599) (lf 47834058006599)) (node (lf 1876133) (lf 1004400584444756004) (lf 1876133) (lf 1876133))) (node (node (lf 3154255887) (lf 3359067) (lf 9002812838871671652388) (lf 3154255887)) (node (lf 96218744414351) (lf 8265006115321614434320) (lf 96218744414351) (lf 96218744414351)) (node (lf 131405532717255) (lf 9298167915131978907694) (lf 131405532717255) (lf 131405532717255)) (node (lf 7986913395) (lf 1004418177033715754) (lf 7986913395) (lf 7986913395))) (node (node (lf 14429905047) (lf 963877532305375248) (lf 9002812842170206535722) (lf 14429905047)) (node (lf 64325524299813) (lf 9297996768450533867548) (lf 64325524299813) (lf 64325524299813)) (node (lf 48934106587207) (lf 8855401031261475225664) (lf 48934106587207) (lf 48934106587207)) (node (lf 8389615707) (lf 114362027737156) (lf 8389615707) (lf 8389615707))) (node (node (lf 270351) (lf 1008913530592428078) (lf 936852083834486844) (lf 270351)) (node (lf 33539064504349) (lf 1080969471201902632) (lf 33539064504349) (lf 33539064504349)) (node (lf 139103053766813) (lf 76972189843468) (lf 139103053766813) (lf 139103053766813)) (node (lf 8658034801) (lf 118760074477656) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 13355835527) (lf 3375425) (lf 6936804515414115024916) (lf 13355835527)) (node (lf 90068884532267570048622626) (lf 981863889644093456) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 1035941177349128326) (lf 9150566939844758159404) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 136355549855972) (lf 936838888822538276) (lf 136355549855972) (lf 136355549855972))) (node (node (lf 9731956877) (lf 3539297) (lf 9002857874867945439268) (lf 9731956877)) (node (lf 7583834159) (lf 8265105194513416765456) (lf 7583834159) (lf 7583834159)) (node (lf 62127843385361) (lf 963875879145439284) (lf 62127843385361) (lf 62127843385361)) (node (lf 66528306159669) (lf 936853737799548978) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 1269787) (lf 107214061027368) (lf 7674674294856513683506) (lf 1269787)) (node (lf 135802102669479) (lf 819749693805658152) (lf 135802102669479) (lf 135802102669479)) (node (lf 66526963769431) (lf 981902372551442504) (lf 66526963769431) (lf 66526963769431)) (node (lf 68727329366109) (lf 134155384815684) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 1564823) (lf 123151745310772) (lf 990910671452045380) (lf 1564823)) (node (lf 139101174472891) (lf 1008923970718318632) (lf 139101174472891) (lf 139101174472891)) (node (lf 1843423) (lf 105012756578316) (lf 1843423) (lf 1843423)) (node (lf 9482761497348356702400) (lf 666609717912698892) (lf 9482761497348356702400) (lf 9482761497348356702400)))) (node (node (node (lf 13624254603) (lf 3342663) (lf 9002902902068126203924) (lf 13624254603)) (node (lf 8633913991695749628042) (lf 9150359758868735950864) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 12175328519691862294538) (lf 6863008546213539004462) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 68726792478765) (lf 860285396503117862) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 14161207443) (lf 3309941) (lf 936838889694953508) (lf 14161207443)) (node (lf 1466419) (lf 1008892084880736284) (lf 1466419) (lf 1466419)) (node (lf 132506252353681) (lf 1008923970718318644) (lf 132506252353681) (lf 132506252353681)) (node (lf 7986798679) (lf 1004413779926663224) (lf 7986798679) (lf 7986798679))) (node (node (lf 1286173) (lf 136347495456808) (lf 7969930286427460468786) (lf 1286173)) (node (lf 66524816023605) (lf 927837185984806952) (lf 66524816023605) (lf 66524816023605)) (node (lf 104576584825608357357961242) (lf 8855419053356566134862) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 1153060609606779068) (lf 945866978798223434) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 1319057) (lf 1135014320964337722) (lf 990906274479308880) (lf 1319057)) (node (lf 516151) (lf 783720897994670124) (lf 516151) (lf 516151)) (node (lf 9445746397716005126304) (lf 860288693830090772) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 3178773) (lf 765688909715030028) (lf 3178773) (lf 3178773))))) (node (node (node (node (lf 1204359) (lf 3162407) (lf 1098955282677858316) (lf 1204359)) (node (lf 88255274414894044026257412) (lf 1008923975214694486) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 581699) (lf 9297978762848117375020) (lf 581699) (lf 581699)) (node (lf 1990851) (lf 1004423673115541524) (lf 1990851) (lf 1990851))) (node (node (lf 86321394720901) (lf 3195219) (lf 7674611236765148987428) (lf 86321394720901)) (node (lf 59927477723149) (lf 1080943082922737680) (lf 59927477723149) (lf 59927477723149)) (node (lf 61028331806795) (lf 1080959575597318190) (lf 61028331806795) (lf 61028331806795)) (node (lf 16040943791) (lf 91266713640998) (lf 16040943791) (lf 16040943791))) (node (node (lf 1237015) (lf 3441023) (lf 7674692302657953431590) (lf 1237015)) (node (lf 33538661834773) (lf 864776894657495068) (lf 33538661834773) (lf 33538661834773)) (node (lf 14832787605) (lf 927847081589669952) (lf 14832787605) (lf 14832787605)) (node (lf 13872528070710125068344) (lf 972880879981101116) (lf 13872528070710125068344) (lf 13872528070710125068344))) (node (node (lf 103914386137229) (lf 878301994572759086) (lf 9002983986652628320312) (lf 103914386137229)) (node (lf 138001260109979) (lf 1080963973643681832) (lf 138001260109979) (lf 138001260109979)) (node (lf 68725718605853) (lf 1004384090159480844) (lf 68725718605853) (lf 68725718605853)) (node (lf 2056383) (lf 1098992666073096272) (lf 2056383) (lf 2056383)))) (node (node (node (lf 1220741) (lf 3522869) (lf 6567806583544469602324) (lf 1220741)) (node (lf 1035927981531652258) (lf 8264843985735028801552) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 47833655336967) (lf 1116987273641525292) (lf 47833655336967) (lf 47833655336967)) (node (lf 6912794663) (lf 860290893927120932) (lf 6912794663) (lf 6912794663))) (node (node (lf 9731956871) (lf 3178845) (lf 7674674287159932289060) (lf 9731956871)) (node (lf 1071961176664260774) (lf 927820693310603280) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 8781650092566125297806) (lf 864791188308672564) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 7718199347) (lf 105014769844266) (lf 7718199347) (lf 7718199347))) (node (node (lf 14564139159) (lf 783715955829489692) (lf 846770195682263082) (lf 14564139159)) (node (lf 93091568025198314593337364) (lf 9298023790048298139676) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 65426781003847) (lf 8855446067257749012544) (lf 65426781003847) (lf 65426781003847)) (node (lf 16980599019) (lf 115455096930372) (lf 16980599019) (lf 16980599019))) (node (node (lf 188431) (lf 1135002774548742190) (lf 8117540273311982485564) (lf 188431)) (node (lf 35738221977645) (lf 117653516124200) (lf 35738221977645) (lf 35738221977645)) (node (lf 16980386013) (lf 909832137485139980) (lf 16980386013) (lf 16980386013)) (node (lf 8657969217) (lf 1099000919121363032) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 1187975) (lf 3522881) (lf 9002839851673342902292) (lf 1187975)) (node (lf 96218878664843) (lf 1134986279256391696) (lf 96218878664843) (lf 96218878664843)) (node (lf 48933166964805) (lf 9298239971626505338924) (lf 48933166964805) (lf 48933166964805)) (node (lf 16644964582) (lf 972867685841567780) (lf 16644964582) (lf 16644964582))) (node (node (lf 14027071633) (lf 3178861) (lf 90167201792036) (lf 14027071633)) (node (lf 7583670313) (lf 8855446040869469945872) (lf 7583670313) (lf 7583670313)) (node (lf 12396716465226540187664) (lf 1135012667535654964) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 13724936101522781798452) (lf 1004421476105519154) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 6107144219) (lf 105564055535656) (lf 7674692309255023198258) (lf 6107144219)) (node (lf 9076653869361651925158) (lf 927836086473162792) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1549304248486510664) (lf 1008926169741606984) (lf 1549304248486510664) (lf 1549304248486510664)) (node (lf 114852675792889672658288700) (lf 1004417079401119814) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 8191210140627507527822) (lf 138549404860468) (lf 7674755370644922777670) (lf 8191210140627507527822)) (node (lf 106115557073053) (lf 1008926169741606952) (lf 106115557073053) (lf 106115557073053)) (node (lf 1843297) (lf 1098955282677751820) (lf 1843297) (lf 1843297)) (node (lf 3252619) (lf 6789140486433576091660) (lf 3252619) (lf 3252619)))) (node (node (node (lf 13624369291) (lf 3490121) (lf 9002947938064399990804) (lf 13624369291)) (node (lf 3020251149) (lf 6862972500923845558288) (lf 3020251149) (lf 3020251149)) (node (lf 13893197963) (lf 9150404811357684154414) (lf 13893197963) (lf 13893197963)) (node (lf 13429734148749317144620) (lf 1004406082137194534) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 7748434236364146507923) (lf 3408249) (lf 9002983975657512042532) (lf 7748434236364146507923)) (node (lf 92484965266054652776169490) (lf 6420241642551826022428) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 12470512453668972421186) (lf 1117012562409111604) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 16712130791) (lf 1004421476508172344) (lf 16712130791) (lf 16712130791))) (node (node (lf 51131384569869) (lf 819749701120606252) (lf 7674692312553558081592) (lf 51131384569869)) (node (lf 136902151184567) (lf 1080959575597105192) (lf 136902151184567) (lf 136902151184567)) (node (lf 138003542139091) (lf 8265123247394833252438) (lf 138003542139091) (lf 138003542139091)) (node (lf 1056887) (lf 1004421477716131914) (lf 1056887) (lf 1056887))) (node (node (lf 15100813457) (lf 981891934036115520) (lf 15100813457) (lf 15100813457)) (node (lf 1564855) (lf 8855220876281263800364) (lf 1564855) (lf 1564855)) (node (lf 942181) (lf 1004406080929234964) (lf 942181) (lf 942181)) (node (lf 3375389) (lf 6936804511016068513804) (lf 3375389) (lf 3375389)))))) (node (node (node (node (node (lf 155653) (lf 3359007) (lf 7674692288364302270476) (lf 155653)) (node (lf 417827) (lf 1135014321366990912) (lf 417827) (lf 417827)) (node (lf 8657575993) (lf 94562832252972) (lf 8657575993) (lf 8657575993)) (node (lf 1892581) (lf 1004411578487455764) (lf 1892581) (lf 1892581))) (node (node (lf 24740957921293) (lf 3342667) (lf 6567788577942053109796) (lf 24740957921293)) (node (lf 59927477723179) (lf 8043564121643404345360) (lf 59927477723179) (lf 59927477723179)) (node (lf 14832771275) (lf 9297996778346138517550) (lf 14832771275) (lf 14832771275)) (node (lf 7584211023) (lf 1004411579695415334) (lf 7584211023) (lf 7584211023))) (node (node (lf 1243022086335799314) (lf 3539321) (lf 9002776811174164250662) (lf 1243022086335799314)) (node (lf 133603213598867) (lf 7600833263271384809500) (lf 133603213598867) (lf 133603213598867)) (node (lf 14698602707) (lf 1135039055815114804) (lf 14698602707) (lf 14698602707)) (node (lf 16577781975) (lf 1099000916973879352) (lf 16577781975) (lf 16577781975))) (node (node (lf 85837127663781805736230924) (lf 107213927022636) (lf 936849882932084792) (lf 85837127663781805736230924)) (node (lf 33539064487979) (lf 105557411659816) (lf 33539064487979) (lf 33539064487979)) (node (lf 138003407855819) (lf 9298276023513268551766) (lf 138003407855819) (lf 138003407855819)) (node (lf 974943) (lf 122609103372362) (lf 974943) (lf 974943)))) (node (node (node (lf 1335443) (lf 3162411) (lf 6936714443421567451156) (lf 1335443)) (node (lf 1368103) (lf 1008926174237950042) (lf 1368103) (lf 1368103)) (node (lf 1728707) (lf 7896071249239915102252) (lf 1728707) (lf 1728707)) (node (lf 7852630117) (lf 1098959680724262932) (lf 7852630117) (lf 7852630117))) (node (node (lf 11611021453) (lf 3359063) (lf 6936777502612443775012) (lf 11611021453)) (node (lf 846771849111306380) (lf 9150404794865009737744) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 100949364644900102929465358) (lf 9298086850338686091310) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1974385) (lf 860285396771553322) (lf 1974385) (lf 1974385))) (node (node (lf 1237127) (lf 89619861667856) (lf 1098969576328691750) (lf 1237127)) (node (lf 33538930286629) (lf 1008892084880834588) (lf 33538930286629) (lf 33538930286629)) (node (lf 16443482261) (lf 1135012667535720512) (lf 16443482261) (lf 16443482261)) (node (lf 16712114393) (lf 1099000917242314812) (lf 16712114393) (lf 16712114393))) (node (node (lf 8117288054694580748428) (lf 107214061240366) (lf 8117459208518689669180) (lf 8117288054694580748428)) (node (lf 9224227824150619963546) (lf 1080966172666970152) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 15101305051) (lf 747674510333100044) (lf 15101305051) (lf 15101305051)) (node (lf 1958079) (lf 115455969452114) (lf 1958079) (lf 1958079)))) (node (node (node (lf 1105927) (lf 3359035) (lf 6936777493816350752788) (lf 1105927)) (node (lf 3825541159) (lf 79168327188496) (lf 3825541159) (lf 3825541159)) (node (lf 98531217785703672605851654) (lf 9298086849239174463532) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16040911047) (lf 122606552907812) (lf 16040911047) (lf 16040911047))) (node (node (lf 11745222791) (lf 3318163) (lf 846766894463025188) (lf 11745222791)) (node (lf 4362461229) (lf 7896134284241535614992) (lf 4362461229) (lf 4362461229)) (node (lf 62127843434569) (lf 864793387331960884) (lf 62127843434569) (lf 62127843434569)) (node (lf 16577880275) (lf 860290894866645042) (lf 16577880275) (lf 16577880275))) (node (node (lf 1777813) (lf 981891931620196380) (lf 7969930282029413957674) (lf 1777813)) (node (lf 93696104730989123407855654) (lf 1134992876326420508) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 9076798002144061571270) (lf 9298276011418640646208) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16846250203) (lf 120952655151172) (lf 16846250203) (lf 16846250203))) (node (node (lf 1564833) (lf 4832387124) (lf 936857579513495620) (lf 1564833)) (node (lf 33538661785629) (lf 138546787188776) (lf 33538661785629) (lf 33538661785629)) (node (lf 16980353181) (lf 945832893937762316) (lf 16980353181) (lf 16980353181)) (node (lf 17249050817) (lf 134148204101727) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 1812045835) (lf 3260741) (lf 7969840197942238478356) (lf 1812045835)) (node (lf 129205167055019) (lf 7084324422609508073488) (lf 129205167055019) (lf 129205167055019)) (node (lf 1663051) (lf 95662343880750) (lf 1663051) (lf 1663051)) (node (lf 7181262891) (lf 105014367191076) (lf 7181262891) (lf 7181262891))) (node (node (lf 5570224147) (lf 3342701) (lf 891802893421166628) (lf 5570224147)) (node (lf 7583834153) (lf 774704900767809564) (lf 7583834153) (lf 7583834153)) (node (lf 14027448465) (lf 131948912115764) (lf 14027448465) (lf 14027448465)) (node (lf 16980582645) (lf 1098983324385181746) (lf 16980582645) (lf 16980582645))) (node (node (lf 14698127515) (lf 123158389325864) (lf 891810587452407858) (lf 14698127515)) (node (lf 35737953558581) (lf 1116987273641295912) (lf 35737953558581) (lf 35737953558581)) (node (lf 16711885015) (lf 1135030259721961544) (lf 16711885015) (lf 16711885015)) (node (lf 139105067049149) (lf 990900776048754758) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 4362346513) (lf 1008913531129298998) (lf 972886378411655238) (lf 4362346513)) (node (lf 1135012671898730668) (lf 1135030259721961512) (lf 1135012671898730668) (lf 1135012671898730668)) (node (lf 106390194929471083827036192) (lf 860278798225293332) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (node (lf 3178765) (lf 7969732107153134878732) (lf 3178765) (lf 3178765))))) (node (node (node (node (lf 155659) (lf 3522847) (lf 7674737324360576057356) (lf 155659)) (node (lf 1466531) (lf 131954482479176) (lf 1466531) (lf 1466531)) (node (lf 869299194305118368) (lf 1116987273641361452) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 1876131) (lf 1004417076045676564) (lf 1876131) (lf 1876131))) (node (node (lf 9887652997286160605188) (lf 3490127) (lf 747687705345048612) (lf 9887652997286160605188)) (node (lf 7315234853) (lf 9297942718657935556624) (lf 7315234853) (lf 7315234853)) (node (lf 14765654218) (lf 8043645202929371578414) (lf 14765654218) (lf 14765654218)) (node (lf 7449927727) (lf 945847187588923430) (lf 7449927727) (lf 7449927727))) (node (node (lf 10537312403) (lf 3391869) (lf 9002812839971183280166) (lf 10537312403)) (node (lf 1089973376418857106) (lf 9297933718055750565916) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 14698569875) (lf 9150449851752004452406) (lf 14698569875) (lf 14698569875)) (node (lf 2039929) (lf 891817742196850748) (lf 2039929) (lf 2039929))) (node (node (lf 121506572230797) (lf 1008913530458210348) (lf 7969903268128231079992) (lf 121506572230797)) (node (lf 103916399648923) (lf 123151745187880) (lf 103916399648923) (lf 103916399648923)) (node (lf 8191345281055680184474) (lf 9298276029010826690656) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 2105591) (lf 1004418179583852624) (lf 2105591) (lf 2105591)))) (node (node (node (lf 1409392645) (lf 3244337) (lf 7969732111551181389844) (lf 1409392645)) (node (lf 56628003266567) (lf 1117015865977405536) (lf 56628003266567) (lf 56628003266567)) (node (lf 11953940559313576148996) (lf 9150449846254446313516) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 7852564517) (lf 860280998322323492) (lf 7852564517) (lf 7852564517))) (node (node (lf 11611119757) (lf 3178841) (lf 7969795170742057713700) (lf 11611119757)) (node (lf 103365704188044) (lf 7600923328666862616592) (lf 103365704188044) (lf 103365704188044)) (node (lf 114912858300559) (lf 8265123225404600696878) (lf 114912858300559) (lf 114912858300559)) (node (lf 17248952529) (lf 93464864260138) (lf 17248952529) (lf 17248952529))) (node (node (lf 14429642899) (lf 878297594512916496) (lf 9002983976757023670310) (lf 14429642899)) (node (lf 64325255864357) (lf 819740898920677404) (lf 64325255864357) (lf 64325255864357)) (node (lf 134155184259220) (lf 8855365002464456196160) (lf 134155184259220) (lf 134155184259220)) (node (lf 16711884985) (lf 111063492804676) (lf 16711884985) (lf 16711884985))) (node (node (lf 8117414157133615890572) (lf 963877534318641198) (lf 8117477222917199183932) (lf 8117414157133615890572)) (node (lf 35738222026781) (lf 963875879145439272) (lf 35738222026781) (lf 35738222026781)) (node (lf 14832853149) (lf 1004400582834143244) (lf 14832853149) (lf 14832853149)) (node (lf 8658067569) (lf 1099000918718709842) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 1368199) (lf 3522875) (lf 7969795161945964691476) (lf 1368199)) (node (lf 32438747504683) (lf 79169669365776) (lf 32438747504683) (lf 32438747504683)) (node (lf 118211393151111) (lf 9150548925446248644652) (lf 118211393151111) (lf 118211393151111)) (node (lf 15503777959) (lf 909832139095752740) (lf 15503777959) (lf 15503777959))) (node (node (lf 1187857) (lf 3473761) (lf 7969840206738331500580) (lf 1187857)) (node (lf 3154452497) (lf 9150512881256066826256) (lf 3154452497) (lf 3154452497)) (node (lf 62127843434513) (lf 1116994970222805044) (lf 62127843434513) (lf 62127843434513)) (node (lf 16309182643) (lf 122607492431922) (lf 16309182643) (lf 16309182643))) (node (node (lf 14564139169) (lf 94562496643112) (lf 972870985248866346) (lf 14564139169)) (node (lf 101717107957911) (lf 9298239962830412316700) (lf 101717107957911) (lf 101717107957911)) (node (lf 9076798001593970114710) (lf 1080977167783411784) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2072701) (lf 14966161476) (lf 2072701) (lf 2072701))) (node (node (lf 1564827) (lf 117660831105076) (lf 114356457701444) (lf 1564827)) (node (lf 95509714816837451367415836) (lf 1117005965339246632) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 778331) (lf 1004421473555382284) (lf 778331) (lf 778331)) (node (lf 17248952545) (lf 6936642381429482881036) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 9597722763) (lf 3211591) (lf 972858889278619668) (lf 9597722763)) (node (lf 8633913991695816810658) (lf 8043555114444149587984) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 12175328519692063694914) (lf 1080959575597154350) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 16846250155) (lf 1098968476817285156) (lf 16846250155) (lf 16846250155))) (node (node (lf 12013707411) (lf 3482023) (lf 9002920925262728740900) (lf 12013707411)) (node (lf 11216124835161132335144) (lf 85766739132444) (lf 11216124835161132335144) (lf 11216124835161132335144)) (node (lf 16175079633) (lf 1008919572671742004) (lf 16175079633) (lf 16175079633)) (node (lf 2023543) (lf 122607895085112) (lf 2023543) (lf 2023543))) (node (node (lf 14698111115) (lf 131954482479144) (lf 7674737345251296985138) (lf 14698111115)) (node (lf 66524816023607) (lf 837765192095219752) (lf 66524816023607) (lf 66524816023607)) (node (lf 16711950553) (lf 8855401038958056620110) (lf 16711950553) (lf 16711950553)) (node (lf 139104664395965) (lf 1098987168514957382) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 10805813393) (lf 963877535123947578) (lf 9002983996548232970314) (lf 10805813393)) (node (lf 1135012671898615964) (lf 783720896652492844) (lf 1135012671898615964) (lf 1135012671898615964)) (node (lf 9445746397716005191888) (lf 1004396185324437524) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 3326221) (lf 747674511205515276) (lf 3326221) (lf 3326221))))) (node (node (node (node (lf 1204357) (lf 3260709) (lf 936825695555420172) (lf 1204357)) (node (lf 88255274414894044227608610) (lf 1008919577168183374) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 1153027620231119008) (lf 8264961094718503436332) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 1892515) (lf 972858889748545556) (lf 1892515) (lf 1892515))) (node (node (lf 95118293049483) (lf 3293521) (lf 6936741473815424745508) (lf 95118293049483)) (node (lf 33538124849165) (lf 927820693310439440) (lf 33538124849165) (lf 33538124849165)) (node (lf 14765654156) (lf 9298023799943902789678) (lf 14765654156) (lf 14765654156)) (node (lf 16175194319) (lf 990883183862710310) (lf 16175194319) (lf 16175194319))) (node (node (lf 1286293) (lf 3359103) (lf 7674674288259443916838) (lf 1286293)) (node (lf 31339638579221) (lf 9297942725255005323292) (lf 31339638579221) (lf 31339638579221)) (node (lf 14832836819) (lf 981886979388538938) (lf 14832836819) (lf 14832836819)) (node (lf 113643749955258445950812216) (lf 1004413780195098684) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 103914654638221) (lf 1135014320024813612) (lf 7969939296925250109496) (lf 103914654638221)) (node (lf 138001394393243) (lf 864791188308672552) (lf 138001394393243) (lf 138001394393243)) (node (lf 1810525) (lf 12818677855) (lf 1810525) (lf 1810525)) (node (lf 2056439) (lf 990906273606893648) (lf 2056439) (lf 2056439)))) (node (node (node (lf 4630683653) (lf 3375413) (lf 6789149498030877360148) (lf 4630683653)) (node (lf 100617059360903) (lf 6420169578360718196752) (lf 100617059360903) (lf 100617059360903)) (node (lf 56630151028807) (lf 981879282807144492) (lf 56630151028807) (lf 56630151028807)) (node (lf 16443547813) (lf 860288694903832612) (lf 16443547813) (lf 16443547813))) (node (node (lf 5301739535) (lf 3391835) (lf 6936804524210208047140) (lf 5301739535)) (node (lf 131403384971431) (lf 8855301925681393827856) (lf 131403384971431) (lf 131403384971431)) (node (lf 113813078204559) (lf 9150666020136072118318) (lf 113813078204559) (lf 113813078204559)) (node (lf 7852679251) (lf 972882534281707562) (lf 7852679251) (lf 7852679251))) (node (node (lf 1237141) (lf 1008913528579162128) (lf 6936804527508742930474) (lf 1237141)) (node (lf 64325524299797) (lf 864776895194464284) (lf 64325524299797) (lf 64325524299797)) (node (lf 65426915254355) (lf 9150548936441364922432) (lf 65426915254355) (lf 65426915254355)) (node (lf 8389615675) (lf 114355585286212) (lf 8389615675) (lf 8389615675))) (node (node (lf 221207) (lf 1080959579020197934) (lf 9002947960054632546364) (lf 221207)) (node (lf 68723570860085) (lf 1116998268757737512) (lf 68723570860085) (lf 68723570860085)) (node (lf 1843421) (lf 122604942295052) (lf 1843421) (lf 1843421)) (node (lf 8658034785) (lf 118754504335448) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 11208417415) (lf 3408193) (lf 7674674278363839266836) (lf 11208417415)) (node (lf 90068884478223274941366282) (lf 1008885487810969616) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1035945575395639430) (lf 8855446056262632734764) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 136355549855972) (lf 945860936114782244) (lf 136355549855972) (lf 136355549855972))) (node (node (lf 14026940559) (lf 3162467) (lf 891802890871013412) (lf 14026940559)) (node (lf 7583686673) (lf 8855401004873196158992) (lf 7583686673) (lf 7583686673)) (node (lf 62128917192721) (lf 1008911876090232884) (lf 62128917192721) (lf 62128917192721)) (node (lf 68727597867061) (lf 1004417078058942514) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 1946378259) (lf 3489988643) (lf 7969822200036403380274) (lf 1946378259)) (node (lf 100617327796375) (lf 837764092583575592) (lf 100617327796375) (lf 100617327796375)) (node (lf 66526426882121) (lf 1008923970718318664) (lf 66526426882121) (lf 66526426882121)) (node (lf 68727329366077) (lf 909835982755938374) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 1826967) (lf 123158389325876) (lf 118754504278084) (lf 1826967)) (node (lf 103916399599773) (lf 1080981565829988392) (lf 103916399599773) (lf 103916399599773)) (node (lf 1827035) (lf 76973062479884) (lf 1827035) (lf 1827035)) (node (lf 3162371) (lf 6125057699778824273932) (lf 3162371) (lf 3162371)))) (node (node (node (lf 11476787339) (lf 3375433) (lf 7969903248337021779988) (lf 11476787339)) (node (lf 1417261) (lf 9297933711458680799248) (lf 1417261) (lf 1417261)) (node (lf 99740291233317385788735498) (lf 7084369475098456277038) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 68727060930605) (lf 1004400584578973734) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 12013756563) (lf 3342709) (lf 9002947946860493013028) (lf 12013756563)) (node (lf 32439284441139) (lf 1080949679992406044) (lf 32439284441139) (lf 32439284441139)) (node (lf 1080987069898670224) (lf 1117010363385823284) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 7986798647) (lf 936853738202202168) (lf 7986798647) (lf 7986798647))) (node (node (lf 33537050976269) (lf 783720904101576748) (lf 9002947954557074407474) (lf 33537050976269)) (node (lf 66524279119913) (lf 963865983540641832) (lf 66524279119913) (lf 66524279119913)) (node (lf 104576584825608357357895706) (lf 8855446074954330406990) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 1139548161054572732) (lf 1004418179181199434) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 1581217) (lf 107215269199936) (lf 9003002014245277368400) (lf 1581217)) (node (lf 516143) (lf 7600842279266732589100) (lf 516143) (lf 516143)) (node (lf 9445746397715736690848) (lf 1004403881905946644) (lf 9445746397715736690848) (lf 9445746397715736690848)) (node (lf 3277077) (lf 7305712370893166362636) (lf 3277077) (lf 3277077))))) (node (node (node (node (lf 1335431) (lf 3211559) (lf 6125057704176870785044) (lf 1335431)) (node (lf 94569074278532) (lf 1008923977362178134) (lf 94569074278532) (lf 94569074278532)) (node (lf 614467) (lf 7084387488397454164012) (lf 614467) (lf 614467)) (node (lf 1990819) (lf 105013293449236) (lf 1990819) (lf 1990819))) (node (node (lf 95117487743109) (lf 3227987) (lf 7969759141945038684196) (lf 95117487743109)) (node (lf 103915460059301) (lf 1116971880478572560) (lf 103915460059301) (lf 103915460059301)) (node (lf 61028331806791) (lf 1116988373153153070) (lf 61028331806791) (lf 61028331806791)) (node (lf 16040911055) (lf 122606687453222) (lf 16040911055) (lf 16040911055))) (node (node (lf 3691175955) (lf 3506559) (lf 846767996659007526) (lf 3691175955)) (node (lf 64325524299827) (lf 85766739230748) (lf 64325524299827) (lf 64325524299827)) (node (lf 16443400341) (lf 963875879145504832) (lf 16443400341) (lf 16443400341)) (node (lf 16712130805) (lf 1004421476776607804) (lf 16712130805) (lf 16712130805))) (node (node (lf 121506572181645) (lf 837765199141748782) (lf 936852081955340348) (lf 121506572181645)) (node (lf 138001260044443) (lf 1116992771199516712) (lf 138001260044443) (lf 138001260044443)) (node (lf 68725987057693) (lf 860277698176778252) (lf 68725987057693) (lf 68725987057693)) (node (lf 2023663) (lf 1099000918584492112) (lf 2023663) (lf 2023663)))) (node (node (node (lf 1351813) (lf 3359031) (lf 6936741465019331723284) (lf 1351813)) (node (lf 1035923583015338118) (lf 8855139796094808195088) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 56630687948871) (lf 1135001672419442732) (lf 56630687948871) (lf 56630687948871)) (node (lf 1958119) (lf 846766896274964516) (lf 1958119) (lf 1958119))) (node (node (lf 11745239183) (lf 3244381) (lf 7969822192339821985828) (lf 11745239183)) (node (lf 1071961176664260750) (lf 1008885487811231760) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 8781650092566125265038) (lf 963870381587218484) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16577896691) (lf 1098971775352168490) (lf 16577896691) (lf 16577896691))) (node (node (lf 1319061) (lf 107212853116956) (lf 972870983906525226) (lf 1319061)) (node (lf 93091568025198314593222676) (lf 963856087936204828) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 47834326425623) (lf 9150593972437638709312) (lf 47834326425623) (lf 47834326425623)) (node (lf 16980599003) (lf 122609640030276) (lf 16980599003) (lf 16980599003))) (node (node (lf 86441664369572614215221262) (lf 100059182432291) (lf 972880880853516348) (lf 86441664369572614215221262)) (node (lf 35738221977629) (lf 119852807815208) (lf 35738221977629) (lf 35738221977629)) (node (lf 15101304989) (lf 909804096918732812) (lf 15101304989) (lf 15101304989)) (node (lf 8657838145) (lf 120953527591004) (lf 8657838145) (lf 8657838145)))) (node (node (node (lf 1187973) (lf 3547567) (lf 846758098370002964) (lf 1187973)) (node (lf 129204361732267) (lf 6420241635954756255760) (lf 129204361732267) (lf 129204361732267)) (node (lf 48933703852103) (lf 9298276000423524368428) (lf 48933703852103) (lf 48933703852103)) (node (lf 16644964580) (lf 1004421475165995044) (lf 16644964580) (lf 16644964580))) (node (node (lf 936836693155233932) (lf 3195245) (lf 1098968476817063972) (lf 936836693155233932)) (node (lf 4362444817) (lf 9150593946049359642640) (lf 4362444817) (lf 4362444817)) (node (lf 12396716473473078771728) (lf 113254932742196) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 139104933028083) (lf 990889780932476978) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 6107389979) (lf 107215269134376) (lf 7969840214434912895026) (lf 6107389979)) (node (lf 9076653869361651925142) (lf 963864884028997672) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 15101272279) (lf 1117012562409111624) (lf 15101272279) (lf 15101272279)) (node (lf 114852675792889672121417788) (lf 945864779774967878) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 1318945) (lf 138551552344116) (lf 7969903275824812474438) (lf 1318945)) (node (lf 139101174472877) (lf 1080983764853276712) (lf 139101174472877) (lf 139101174472877)) (node (lf 106390194929471084095537232) (lf 1099000914021089292) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (node (lf 3285391) (lf 6936714439023520940044) (lf 3285391) (lf 3285391)))) (node (node (node (lf 13624500363) (lf 3162443) (lf 7969939277134040809492) (lf 13624500363)) (node (lf 7315234859) (lf 7084333429808762830864) (lf 7315234859) (lf 7315234859)) (node (lf 15772377291) (lf 9297978763947629002798) (lf 15772377291) (lf 15772377291)) (node (lf 13429788193594314407980) (lf 105014501081126) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 1220629) (lf 3424633) (lf 9003001990056021557284) (lf 1220629)) (node (lf 92487031301390908245950482) (lf 774704901304713244) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 12470404365078690807826) (lf 1080987063388209204) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 16712130775) (lf 1004423675531460664) (lf 16712130775) (lf 16712130775))) (node (node (lf 85835946946058649289785356) (lf 837764099630121004) (lf 7969840217733447778360) (lf 85835946946058649289785356)) (node (lf 16711622839) (lf 1116988373152940072) (lf 16711622839) (lf 16711622839)) (node (lf 121510733439131) (lf 8855419057754612645974) (lf 121510733439131) (lf 121510733439131)) (node (lf 1056879) (lf 990902981514461258) (lf 1056879) (lf 1056879))) (node (node (lf 15101075617) (lf 1008913531800387648) (lf 15101075617) (lf 15101075617)) (node (lf 1564847) (lf 9150368781461153497132) (lf 1564847) (lf 1564847)) (node (lf 876647) (lf 105013293121556) (lf 876647) (lf 876647)) (node (lf 3391773) (lf 7674674273965792755724) (lf 3391773) (lf 3391773)))))) (node (node (node (node (node (lf 286725) (lf 3408159) (lf 846753703007846412) (lf 286725)) (node (lf 1351843) (lf 117660831105096) (lf 1351843) (lf 1351843)) (node (lf 96718788228421268288241696) (lf 927836086473228332) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1925349) (lf 909808494965243924) (lf 1925349) (lf 1925349))) (node (node (lf 9887652990688889487364) (lf 3359055) (lf 6936723459416915230756) (lf 9887652990688889487364)) (node (lf 59926403964941) (lf 8264925050528321617936) (lf 59926403964941) (lf 59926403964941)) (node (lf 14027415693) (lf 864786790799114286) (lf 14027415693) (lf 14027415693)) (node (lf 7584210991) (lf 909818390569893926) (lf 7584210991) (lf 7584210991))) (node (node (lf 1243022085866012676) (lf 3187075) (lf 6789203551122010554406) (lf 1243022085866012676)) (node (lf 837769598262853778) (lf 8264916049926136627228) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 16309215443) (lf 1135043453861691444) (lf 16309215443) (lf 16309215443)) (node (lf 16577781943) (lf 105015977476156) (lf 16577781943) (lf 16577781943))) (node (node (lf 103914386186389) (lf 927848737165393964) (lf 972878680487919672) (lf 103914386186389)) (node (lf 94905178124558541550665754) (lf 4832264232) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 120410684874907) (lf 8855446081551400173658) (lf 120410684874907) (lf 120410684874907)) (node (lf 909407) (lf 1098989367538212938) (lf 909407) (lf 909407)))) (node (node (node (lf 1597587) (lf 3309867) (lf 738671707312914452) (lf 1597587)) (node (lf 30239724216359) (lf 1008926176385433690) (lf 30239724216359) (lf 30239724216359)) (node (lf 1459221259681833026) (lf 8043645201829859950636) (lf 1459221259681833026) (lf 1459221259681833026)) (node (lf 7315693637) (lf 1099000914557960212) (lf 7315693637) (lf 7315693637))) (node (node (lf 95118293049477) (lf 3424599) (lf 801730898189238308) (lf 95118293049477)) (node (lf 103365704237220) (lf 7084387473004291375120) (lf 103365704237220) (lf 103365704237220)) (node (lf 100949364644900102929432590) (lf 8265105211006091182126) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 7584194641) (lf 1004400584847409194) (lf 7584194641) (lf 7584194641))) (node (node (lf 1499287) (lf 107212047712272) (lf 7969930279830390702118) (lf 1499287)) (node (lf 33538930286613) (lf 1080949679992504348) (lf 33538930286613) (lf 33538930286613)) (node (lf 134155184308434) (lf 7896134310629814681664) (lf 134155184308434) (lf 134155184308434)) (node (lf 16712114361) (lf 108864469516356) (lf 16712114361) (lf 16712114361))) (node (node (lf 8117414157133615939732) (lf 927837191689322542) (lf 891816087560699964) (lf 8117414157133615939732)) (node (lf 9224227823600260169882) (lf 1116994970222805032) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 139103322218715) (lf 860280996711710732) (lf 139103322218715) (lf 139103322218715)) (node (lf 9445859000902036996286) (lf 122609640243282) (lf 9445859000902036996286) (lf 9445859000902036996286)))) (node (node (node (lf 4765048839) (lf 3391803) (lf 801722102096216084) (lf 4765048839)) (node (lf 3825541157) (lf 819734300642836496) (lf 3825541157) (lf 3825541157)) (node (lf 98531217821732469624815622) (lf 8043744281021662281772) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16040911015) (lf 891817740586237988) (lf 16040911015) (lf 16040911015))) (node (node (lf 13892706439) (lf 3375457) (lf 7305757420083579682852) (lf 13892706439)) (node (lf 3154485265) (lf 8043708236831480463376) (lf 3154485265) (lf 3154485265)) (node (lf 44535523123217) (lf 102259413696564) (lf 44535523123217) (lf 44535523123217)) (node (lf 16577880243) (lf 1004406082942500914) (lf 16577880243) (lf 16577880243))) (node (node (lf 14564139157) (lf 1008913529384468508) (lf 936842188229836842) (lf 14564139157)) (node (lf 93696104730989123407855638) (lf 8265069172313467502620) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 8191327264458147414166) (lf 963883575726948424) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16846250171) (lf 122610311200836) (lf 16846250171) (lf 16846250171))) (node (node (lf 1826977) (lf 13086818356) (lf 972886377069330500) (lf 1826977)) (node (lf 68723570810925) (lf 981897974504865832) (lf 68723570810925) (lf 68723570810925)) (node (lf 16980353181) (lf 1004418175020449804) (lf 16980353181) (lf 16980353181)) (node (lf 17249018097) (lf 134155384815724) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 2885787659) (lf 3293509) (lf 846758101054357524) (lf 2885787659)) (node (lf 129204361715851) (lf 774698305577123856) (lf 129204361715851) (lf 129204361715851)) (node (lf 58829979639883) (lf 927837185984856110) (lf 58829979639883) (lf 58829979639883)) (node (lf 16040943819) (lf 90167202013220) (lf 16040943819) (lf 16040943819))) (node (node (lf 5570453523) (lf 3285391) (lf 9002902910864219226148) (lf 5570453523)) (node (lf 7583637521) (lf 783712100156768284) (lf 7583637521) (lf 7583637521)) (node (lf 132506252353743) (lf 136347495497780) (lf 132506252353743) (lf 132506252353743)) (node (lf 16712114405) (lf 1099000916571226162) (lf 16712114405) (lf 16712114405))) (node (node (lf 12550627475) (lf 131948911853603) (lf 936846584397201458) (lf 12550627475)) (node (lf 31339772813353) (lf 1135001672419213352) (lf 31339772813353) (lf 31339772813353)) (node (lf 16711950553) (lf 1135043453861691464) (lf 16711950553) (lf 16711950553)) (node (lf 141304224719069) (lf 1004423676470984774) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 6509830161) (lf 1080963977066709046) (lf 7969930299621600002122) (lf 6509830161)) (node (lf 1135012671898730652) (lf 1117024657037197352) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 123709890961617) (lf 747678908379611156) (lf 123709890961617) (lf 123709890961617)) (node (lf 3244301) (lf 738667311950757900) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3178789) (lf 891789699281633292) (lf 77978150488493595035746308)) (node (lf 1351717) (lf 136352529055816) (lf 1351717) (lf 1351717)) (node (lf 1153027620231151800) (lf 7084369473998944649260) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1925351) (lf 945837291984273428) (lf 1925351) (lf 1925351))) (node (node (lf 86321394720907) (lf 3178833) (lf 9002758795676143108132) (lf 86321394720907)) (node (lf 4094009357) (lf 819734300642934800) (lf 4094009357) (lf 4094009357)) (node (lf 120960239353996) (lf 8265006131814288850990) (lf 120960239353996) (lf 120960239353996)) (node (lf 7449731119) (lf 1004418176765280294) (lf 7449731119) (lf 7449731119))) (node (node (lf 1220755) (lf 3416479) (lf 6936804525309719674918) (lf 1220755)) (node (lf 8929061901273685835922) (lf 783712100559470620) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 133605361377491) (lf 1008906378532159542) (lf 133605361377491) (lf 133605361377491)) (node (lf 66528305946681) (lf 891816086688284732) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 121508719730843) (lf 1080958479508570156) (lf 7969930289725995352120) (lf 121508719730843)) (node (lf 138001394393267) (lf 131948911951912) (lf 138001394393267) (lf 138001394393267)) (node (lf 9224371956933029675162) (lf 14965833791) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 2105583) (lf 972891881539829840) (lf 2105583) (lf 2105583)))) (node (node (node (lf 2483134469) (lf 3326257) (lf 738671709997269012) (lf 2483134469)) (node (lf 56628540137479) (lf 1135030264486920288) (lf 56628540137479) (lf 56628540137479)) (node (lf 1459221259480481796) (lf 9298023798844391161900) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 6778560549) (lf 1004396186398179364) (lf 6778560549) (lf 6778560549))) (node (node (lf 6346382602072256233604) (lf 3211609) (lf 8117369123332002562084) (lf 6346382602072256233604)) (node (lf 1433647) (lf 7896071233846752313360) (lf 1433647) (lf 1433647)) (node (lf 131405666967751) (lf 8855446057362144362542) (lf 131405666967751) (lf 131405666967751)) (node (lf 140753663541456) (lf 122606955561002) (lf 140753663541456) (lf 140753663541456))) (node (node (lf 12282159239) (lf 864780748316999696) (lf 1098969576329019430) (lf 12282159239)) (node (lf 64325255864341) (lf 7084387479601361141788) (lf 64325255864341) (lf 64325255864341)) (node (lf 134155184308372) (lf 8043744292016778559552) (lf 134155184308372) (lf 134155184308372)) (node (lf 9445854497302812229816) (lf 111057050353732) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 270363) (lf 981880387217866798) (lf 909830486070214716) (lf 270363)) (node (lf 68723839311931) (lf 981890277923356712) (lf 68723839311931) (lf 68723839311931)) (node (lf 16980353243) (lf 860288693293219852) (lf 16980353243) (lf 16980353243)) (node (lf 8658067553) (lf 990910678095855704) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 1630343) (lf 3277117) (lf 801722104780570644) (lf 1630343)) (node (lf 32438613270539) (lf 927820693310341136) (lf 32438613270539) (lf 32438613270539)) (node (lf 1035945575865442498) (lf 8265123224305089069100) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 16712081639) (lf 909817291058266148) (lf 16712081639) (lf 16712081639))) (node (node (lf 5435957261) (lf 3490145) (lf 8117414159328276348964) (lf 5435957261)) (node (lf 7583686697) (lf 9298086833846011674640) (lf 7583686697) (lf 7583686697)) (node (lf 62128917192777) (lf 1135009369000722484) (lf 62128917192777) (lf 62128917192777)) (node (lf 9224480056519836713138) (lf 1004411580500721714) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1777849) (lf 107213926793256) (lf 9002983978956046925866) (lf 1777849)) (node (lf 135802102669491) (lf 783720896249823272) (lf 135802102669491) (lf 135802102669491)) (node (lf 1777753) (lf 1117005965339246664) (lf 1777753) (lf 1777753)) (node (lf 68727732084845) (lf 134153237332036) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 1826971) (lf 119859854393396) (lf 1098992666072973380) (lf 1826971)) (node (lf 106115557187757) (lf 1135020364117164072) (lf 106115557187757) (lf 106115557187757)) (node (lf 778327) (lf 990868890211549196) (lf 778327) (lf 778327)) (node (lf 17248952513) (lf 666609715228344332) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 10403029131) (lf 3227975) (lf 1098959680724041748) (lf 10403029131)) (node (lf 8633859947400709554314) (lf 8264916043329066860560) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 12175256455500754599946) (lf 1116988373152989230) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 15772246187) (lf 1099000915631702052) (lf 15772246187) (lf 15772246187))) (node (node (lf 14161191059) (lf 3178869) (lf 7969930278730879074340) (lf 14161191059)) (node (lf 11216124825265393434640) (lf 963856087935942684) (lf 11216124825265393434640) (lf 11216124825265393434640)) (node (lf 15101206673) (lf 1080977167783411764) (lf 15101206673) (lf 15101206673)) (node (lf 8121147479) (lf 891813887665029176) (lf 8121147479) (lf 8121147479))) (node (node (lf 14698373275) (lf 136347495235619) (lf 7969885250431186681906) (lf 14698373275)) (node (lf 66524279136297) (lf 864786790262095912) (lf 66524279136297) (lf 66524279136297)) (node (lf 51133398278219) (lf 9298122896727891165262) (lf 51133398278219) (lf 51133398278219)) (node (lf 1153060609606975708) (lf 1099000917913403462) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 12953329821) (lf 1008913531397734458) (lf 8117540284307098763344) (lf 12953329821)) (node (lf 532543) (lf 6715398563727063498796) (lf 532543) (lf 532543)) (node (lf 8302034753247350751392) (lf 860285395295158292) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 3457297) (lf 765688907030675468) (lf 3457297) (lf 3457297))))) (node (node (node (node (lf 1597573) (lf 3309861) (lf 9002947933666353479692) (lf 1597573)) (node (lf 88255274378863047984037892) (lf 1008919579315667022) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1597507) (lf 8855256905078282829868) (lf 1597507) (lf 1597507)) (node (lf 1990891) (lf 1004421474092253204) (lf 1990891) (lf 1990891))) (node (node (lf 10537246859) (lf 3342673) (lf 765702101170208804) (lf 10537246859)) (node (lf 59927477723173) (lf 963849490866274320) (lf 59927477723173) (lf 59927477723173)) (node (lf 1695823) (lf 963865983540854830) (lf 1695823) (lf 1695823)) (node (lf 16175194287) (lf 1004423674323501094) (lf 16175194287) (lf 16175194287))) (node (node (lf 1220741) (lf 3383707) (lf 7969822193439333613606) (lf 1220741)) (node (lf 64325255864371) (lf 819740897712701468) (lf 64325255864371) (lf 64325255864371)) (node (lf 16443449555) (lf 1008908577555415098) (lf 16443449555) (lf 16443449555)) (node (lf 13872496543863466033208) (lf 1004418178241675324) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 121506840682637) (lf 95668450787374) (lf 8117540271112959230008) (lf 121506840682637)) (node (lf 102816351084699) (lf 100060390408232) (lf 102816351084699) (lf 102816351084699)) (node (lf 68725987057755) (lf 860268902083624972) (lf 68725987057755) (lf 68725987057755)) (node (lf 2056431) (lf 1004423677142073424) (lf 2056431) (lf 2056431)))) (node (node (node (lf 4630814725) (lf 3391797) (lf 6936723450620822208532) (lf 4630814725)) (node (lf 127005338427527) (lf 702640710196887568) (lf 127005338427527) (lf 127005338427527)) (node (lf 43435608825863) (lf 1008900880974020652) (lf 43435608825863) (lf 43435608825863)) (node (lf 1892455) (lf 1004403882979688484) (lf 1892455) (lf 1892455))) (node (node (lf 5301985295) (lf 3490139) (lf 828752495953510436) (lf 5301985295)) (node (lf 131403384938639) (lf 9150449830861283524624) (lf 131403384938639) (lf 131403384938639)) (node (lf 8781650092566125297862) (lf 9298239972726016966702) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 7852679219) (lf 990885382885965866) (lf 7852679219) (lf 7852679219))) (node (node (lf 1515671) (lf 1080971122617221136) (lf 7969822195638356869162) (lf 1515671)) (node (lf 64324987297813) (lf 8043645193033766928412) (lf 64324987297813) (lf 64324987297813)) (node (lf 48934106587159) (lf 8265123235300205346880) (lf 48934106587159) (lf 48934106587159)) (node (lf 8255135803) (lf 122609505796164) (lf 8255135803) (lf 8255135803))) (node (node (lf 221199) (lf 1080971124630487086) (lf 7969939299124273365052) (lf 221199)) (node (lf 68723570860077) (lf 1135012667535654952) (lf 68723570860077) (lf 68723570860077)) (node (lf 16980386013) (lf 891789698409218060) (lf 16980386013) (lf 16980386013)) (node (lf 8658034753) (lf 1098997069152944216) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 13355901063) (lf 3440961) (lf 7969822183543728963604) (lf 13355901063)) (node (lf 90068884532266470469812234) (lf 1080943082922639376) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 8486466157489704943750) (lf 9150593961442522431532) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16108011748) (lf 1004418176631062564) (lf 16108011748) (lf 16108011748))) (node (node (lf 10805715085) (lf 3309923) (lf 936838887815807012) (lf 10805715085)) (node (lf 4362444841) (lf 9150548910053085855760) (lf 4362444841) (lf 4362444841)) (node (lf 12396716473473078771784) (lf 1080969471201902644) (lf 12396716473473078771784) (lf 12396716473473078771784)) (node (lf 66528306044981) (lf 1004418177570586674) (lf 66528306044981) (lf 66528306044981))) (node (node (lf 1946378251) (lf 4496719912) (lf 828760195219259442) (lf 1946378251)) (node (lf 135801968418983) (lf 864785690750451752) (lf 135801968418983) (lf 135801968418983)) (node (lf 66526963769417) (lf 1117010363385823304) (lf 66526963769417) (lf 66526963769417)) (node (lf 68727329235005) (lf 1004413780866187334) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 1564815) (lf 136350381572148) (lf 1098997064119550020) (lf 1564815)) (node (lf 139100906021037) (lf 1117010363385823272) (lf 139100906021037) (lf 139100906021037)) (node (lf 1827031) (lf 122604942622732) (lf 1827031) (lf 1827031)) (node (lf 3187075) (lf 6272631652368769122316) (lf 3187075) (lf 3187075)))) (node (node (node (lf 13624270987) (lf 3424585) (lf 9002920916466635718676) (lf 13624270987)) (node (lf 3020251173) (lf 783705503489703952) (lf 3020251173) (lf 3020251173)) (node (lf 14698537163) (lf 8264961095818015064110) (lf 14698537163) (lf 14698537163)) (node (lf 13429788193594314408036) (lf 860288695038050342) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 14161240211) (lf 3252619) (lf 7969939285930133831716) (lf 14161240211)) (node (lf 32439150206995) (lf 1116978477548240924) (lf 32439150206995) (lf 32439150206995)) (node (lf 1728595) (lf 1135024762163740724) (lf 1728595) (lf 1728595)) (node (lf 7986667575) (lf 1004417078461595704) (lf 7986667575) (lf 7986667575))) (node (node (lf 51129237020685) (lf 878297596391964716) (lf 9002983983354093436978) (lf 51129237020685)) (node (lf 66524816023593) (lf 981880382318559272) (lf 66524816023593) (lf 66524816023593)) (node (lf 104576584825607806998102042) (lf 9150593980134220103758) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 1153060609204125884) (lf 972888583004946506) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 1843361) (lf 927848738507571264) (lf 1098992666073202768) (lf 1843361)) (node (lf 1581247) (lf 7895990184446622285868) (lf 1581247) (lf 1581247)) (node (lf 843877) (lf 846758098034458644) (lf 843877) (lf 843877)) (node (lf 3293461) (lf 801717706734059532) (lf 3293461) (lf 3293461))))) (node (node (node (node (lf 1597575) (lf 3309863) (lf 6272631656766815633428) (lf 1597575)) (node (lf 125355869642914) (lf 1080981571400237142) (lf 125355869642914) (lf 125355869642914)) (node (lf 680003) (lf 8855274919476792344620) (lf 680003) (lf 680003)) (node (lf 1597603) (lf 81371108990996) (lf 1597603) (lf 1597603))) (node (node (lf 9731940485) (lf 3277139) (lf 765702103854563364) (lf 9731940485)) (node (lf 95119232770189) (lf 1134986279256490000) (lf 95119232770189) (lf 95119232770189)) (node (lf 44535523106831) (lf 1135002771931070510) (lf 44535523106831) (lf 44535523106831)) (node (lf 16040911023) (lf 1098983323579875366) (lf 16040911023) (lf 16040911023))) (node (node (lf 3691175943) (lf 3539327) (lf 9002857875967457067046) (lf 3691175943)) (node (lf 29140480991253) (lf 927827290380206108) (lf 29140480991253) (lf 29140480991253)) (node (lf 16443482329) (lf 1008911876090298432) (lf 16443482329) (lf 16443482329)) (node (lf 16712130777) (lf 990895278490615868) (lf 16712130777) (lf 16712130777))) (node (node (lf 121508719730837) (lf 864786796906020910) (lf 972880879511175228) (lf 121508719730837)) (node (lf 7010609527555859234970) (lf 864793387331960872) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1567320846489067610) (lf 738667311078342668) (lf 1567320846489067610) (lf 1567320846489067610)) (node (lf 2023647) (lf 972892981051457618) (lf 2023647) (lf 2023647)))) (node (node (node (lf 10000375941) (lf 3424567) (lf 7969759133148945661972) (lf 10000375941)) (node (lf 1035927981061849222) (lf 9297861653864642740240) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 47834057990151) (lf 8265069181109560524844) (lf 47834057990151) (lf 47834057990151)) (node (lf 2023655) (lf 1004406082002976804) (lf 2023655) (lf 2023655))) (node (node (lf 13892722831) (lf 3277149) (lf 8117396144929766834212) (lf 13892722831)) (node (lf 1071961176664227982) (lf 1080943082922901520) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 8781650092016033906830) (lf 1008906378532012084) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16846332147) (lf 1099000916034355242) (lf 16846332147) (lf 16846332147))) (node (node (lf 12416458901) (lf 878307490923020316) (lf 93465736675370) (lf 12416458901)) (node (lf 1499191) (lf 981870486714122268) (lf 1499191) (lf 1499191)) (node (lf 103367511432038939215151126) (lf 9298167925027583557696) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16980598971) (lf 118753631862852) (lf 16980598971) (lf 16980598971))) (node (node (lf 1319067) (lf 102265520603188) (lf 9002983988851651575868) (lf 1319067)) (node (lf 68723839311925) (lf 123151745351720) (lf 68723839311925) (lf 68723839311925)) (node (lf 139103322218653) (lf 1004413776973873164) (lf 139103322218653) (lf 139103322218653)) (node (lf 17249050873) (lf 122610311331932) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 9664774276) (lf 3178821) (lf 7305757411287486660628) (lf 9664774276)) (node (lf 102815948431499) (lf 774698304234946576) (lf 102815948431499) (lf 102815948431499)) (node (lf 48933703852101) (lf 819750793317351470) (lf 48933703852101) (lf 48933703852101)) (node (lf 1925227) (lf 990896932388569124) (lf 1925227) (lf 1925227))) (node (node (lf 1204243) (lf 3244397) (lf 7453376408669798318116) (lf 1204243)) (node (lf 7583834157) (lf 9298167898639304491024) (lf 7583834157) (lf 7583834157)) (node (lf 12396716473473078722576) (lf 117653516124212) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 16712114419) (lf 1004423675128807474) (lf 16712114419) (lf 16712114419))) (node (node (lf 10537361555) (lf 13086818344) (lf 8117414167024857743410) (lf 10537361555)) (node (lf 9076653869361651826838) (lf 981879282806915112) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 16711885015) (lf 1135026961187029064) (lf 16711885015) (lf 16711885015)) (node (lf 114852675792886373586534460) (lf 1004418178912763974) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 2214830097) (lf 878307492667850806) (lf 8117504250012521594950) (lf 2214830097)) (node (lf 139101174472861) (lf 1135026961187029032) (lf 139101174472861) (lf 139101174472861)) (node (lf 106389051217826615441096736) (lf 860277698713649172) (lf 106389051217826615441096736) (lf 106389051217826615441096736)) (node (lf 3293443) (lf 738667309266403340) (lf 3293443) (lf 3293443)))) (node (node (node (lf 7453250302387237781643) (lf 3195211) (lf 8117540251321749930004) (lf 7453250302387237781643)) (node (lf 33538124898341) (lf 783705504831881232) (lf 33538124898341) (lf 33538124898341)) (node (lf 14698504331) (lf 7084387489496965791790) (lf 14698504331) (lf 14698504331)) (node (lf 13429788191944845590572) (lf 91265841004582) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 29139004465171) (lf 3449251) (lf 1098968476817391652) (lf 29139004465171)) (node (lf 92487031319405306755432466) (lf 6715389547731715719196) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 12470512451469747699730) (lf 1117015860944044084) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 16712130743) (lf 101162318291000) (lf 16712130743) (lf 16712130743))) (node (node (lf 85837127663781805736280084) (lf 864785697394393132) (lf 8117414170323392626744) (lf 85837127663781805736280084)) (node (lf 16711688377) (lf 1135002771930857512) (lf 16711688377) (lf 16711688377)) (node (lf 138003542139083) (lf 9150566962934502342742) (lf 138003542139083) (lf 138003542139083)) (node (lf 1056863) (lf 990902975072010314) (lf 1056863) (lf 1056863))) (node (node (lf 303139) (lf 1080969474624847936) (lf 303139) (lf 303139)) (node (lf 1581121) (lf 9297942734051098345516) (lf 1581121) (lf 1581121)) (node (lf 942183) (lf 81370236354580) (lf 942183) (lf 942183)) (node (lf 3440925) (lf 7969822179145682452492) (lf 3440925) (lf 3440925)))))))
set_option maxRecDepth 524288 in
private def p33544 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x6f29a0c0e3259d1fde46287f7020d4cfe31886550c221baa410c8ff10414cf61668c6ea61304a498448ab91a222aa41fc8ff107d4cee0b181a2a6731b64216933790ce23ca99ac0e1259d4cce17382cd1a064924637533183de104a997c1f508250ade3d382b703b54cb602c864d08ad4cae06280c1005110b620c842ca653184c00f823ca64f0fec37f812706b94c962e587bd0bc14c8e16c82db15694c861fe80bd249105b60b680b903b54c7e0f188d302fe200e42e8802a63b4c7452082df14ad4c7616e82e916c54c6e39f83a08bcb172c2f253198c86196298bc6930d22188298ac3fb024e0d62989c15f00514c4646588fd91fe23f2987c78d0f2a1dba967c419006a041c967842ca61b1094295409582c202540d1530b8f821dc2984c5d7242a4c04382854aa60f108c3378620a60b184c00f823e87470fe41d1482990a220a2981d2ff2603013411f52ff8c96191c3d342fd840a0bf297ec73f074549ae3e0926aa5f7049c1af52f98842190422952f78412190c11d52f583da0f642e392f2874b0fe41d252f382c606a2978c66f00fa09c2977c7ab0daa1d6a976c1ed0142037215fc3fd057d4bae1fb81ef0819088e103863504454ba615d92e78d3e1a6c31052e58a66156a12bc20300ce095a934c28724d110563e884148957120c2558494a5c748b43f252e18f5a1d6a96fc1290a914b7601892d8a5b7080c0358256a5a3081c15192d0a5b3189c21752698c4e198c20c820300ce00c49344867918a219a96bc0e300660cdc92c92d5a4a6041a969c8c50fed0876020821ca5a3010411152cf90d21fe642887f8a59b183c308874aa42b193490a42378f361e5c11b82c0a5971f143b952c98fa207f420952c7817a0372962c3df25871f1420952c18f62101a95fc1f9082510ae20c8627085548ae312922aa57b18cc86d52bb8d4e435a95cc8310fe54ade94e87bf0f4d17d63e885f4a56b1c8439587a6a56701ac12a4831920e20c2958c20700860882957c2cf05ca29f22fac5d303fa17d2956d2ad0c5a18a48ec52ada1b6189486e52ab81f2144a1a3c3f3068d4aa61a59214a54f18cc14f922180824882952c5d7243a4a8e014815f03b54a86464929f921e1ff294ec73b0e72188211ec209047948561049214a5370fdc3e5837b08294a661fb8414a52f056c2ba44bb8bb2032425d529590b2233e46888cea50700fc0748028a4f71cdc0ae8386a4db0fe43a3926b8d221e9a932c5d30b7217c246fc5d507f21d243d341ad8d9a03e418541ab835606fc0d648258c064a0c33f47e18c76011c22347db81b2017a3ebc6970d5d094e304860d0c4618cc31890bd2332461c8cd81ff006e1f84932929522fa49b410d927b064249ac8aa885f10c60c343eb87db07060e2c41288df226e198c12982cf0cf549b6319926ca52b07fc949c333052e086a3f0c8170fc2219c935d1870c66106485e80370c4610ba932d1870c6642f401b81ff0c62466c8cc86230c1a181c10b821904ea0a0c932926aa5231cfc3d3528f8f821dba946d26f10254a2e3a9867ea51321ac42f52878c16181422952858c064a0e46d890711a94a063a986daa4ff07fc0178299043549f6330867aa4f707fc10d92590642415c0769154a4f3198c143867aa4ef07ac0a8527581b2463a939c42b0cfe49c6431926f91ee237a0cac19501ae02ba935c297064249ac89b526da17a0a348cc526b84e245f41c591548fbb1f7447886daa4d3095c41287d710be10ba933c70902660d72931c06f24c521f643e890710bd49961418299226e01c47ff526380da498609e813503b5497e3158035085d497636587490619496e0718108a4b318b419b821aa4af1c240998548a4ab078c0de85e1100a245c4635253902a1fd647387f4a4a31c7439187a6a49f138c926c6950d5d492e0e181c1057e1e741af52498d2e0afa923c719107a245c47c52458e7a163a921c633043d490603880aea47f071c0e085490f4e141c3368620a47b174c2fa523b8ca648e638f87290f4d1a06321835100aa08fa33ec6810bf219f291bc6610cfd03a607580e903b5001e13e800689771a8425d523587fa0af23bbc5d90d4212fa3bac7750f161dda904c20d241148ce2ec84baa46348640ed522f920e21f2435c7d710d548b64838824800f001c001866304a948ae3aa867e913f04a40ed486d8fba227a3ecc7d910d948a633f922790fa241c46d481d92122072912c63121b90ae61fe82b8a44718cc7ef481b920e206a910c2070445487e46687ef91da1fba90ec12d026200a290dc12f025600a290cc125024600a2209c3f70825485e39e81650b1d485602c823ea42717542718477097548461e881ef08253436076830a973b34341b9836506e22e72686d2111a1a0d9c5da521186d20dd45ca520f851a0a2c13b8ff2a41b43e41498fe4a41743fc1498fe8a41303b4361830aa40f07040e481a8a407480c9039153063a464a903c329062245d2901d15b22f60c5c8da52018386072c0d4421783fe085a8ffd203240247fc869831322c5480e901832906220c9485952058f261e2c0b183a2a3ff0c5c19690a4926f24dc500893105aa268249bd1ff136e0b4449b5201a402480e901831d0666428a901d0c306324562900d0b522a20c848c151ff85a60ba449651fd80a201540ed4429883210a28fdc1e9080d) (ReplayFast.packedGroup 6 0x4dee16c8a9ca6874d7c0f5929906f20f6c9a1805b181a2e4494082db0472340c27892aaa6870f6c60683f703d62e444ec89d70316026c0d0808f2432087473182c326854de61618c6ea6ef012c02f5375829e48f29b9c4ef26714d7e9af937199b20fb41f3937117214d7e9af92d8a6e30b9417182cb1a062a7463780bd04b24dbe34b9234a6db1a8491a535f9652341c9af8cd926da16542ce8cff03ee4da29b6c3a903c20d8c68387b1080e21644678ce726da33fc9b3c5e309824d9a9b6c14f03ee2e4491e82e505c6340c2798a9ca6bf2ca4683840926be16542ce8cff26d315a42f8535fa6be4d9601e9302a6bf2ca49af8cff06f2341c6738b9126ca4da4606928126d7190c980536983c61ebc9b185e326cf133c2618d03249a33c29b2c1e31a0e1ebc5c884c10bc64d8c60682d905b62a742788d02a6c7232494f88c7108a0ea41e78ccd02b21cd41c48181049602041545361854608729afc40917224d5c2b4923ca6bb13bc91e535b90da21929acc7330ae54d5e27784ed26a14d563ae935391e2232220ac3f708294d46681934f85ce2a7299cc5bd0be54c8e433880a905320a4406530980864c0e3198220a5f7059467d404b8092012c0ed52e98fbe202a96cc1f525314b5e0de88d8a5831a5425e52b38c564ce2957c0970051234639988d0a52f1ebc2ce85e0a5171a5c15d528185860b6c16c8c6f1a064c8454e484d909a234a939c0f90d9a0c32411c8cf104549ae3ad86250eb948fe105923e856f0ff415b44ab884612aa92ac5cb24a9496620c9272857b082415e524b84124c228fdc3fb25f5247e1fe92e8923b0824981491b8c4a4a0248cc6252515245e16b932282db17540b6490f8e7649aa486c2e7255d24261f792c0920f07fc96b48ff88324b6247bc665256523b63e786ae91a3173494b48c5838a492a3edc03324b1065601c819485f700e43ed4205840a0bea109c1ff04250956101825488eb107423a45e38b96178a220c41b0881111e20d844686930fcc1a44233840208ca118c201046111c620e8470868b0fcc1a2434387e60d0a10cc1ff043108560ff8214843707fc10d42ff840a0bfa45bc3ef23f5101e1f7840690bb00d421444278832109a217c419085d13fe20f84fe8887106c221444588361112224c41b089113ee20f84fa8a07107c28144fd883e13f22bac5cd0ae912962e884a490132174404485b90ba216a426c85d1099210e42e88429077217441d41bd91a206f2400c8d110012236468888c90f7234445b47f191a21fc2428c8d110f5003e428800e905f2144417481990a220623f6c8510fd91f7e46287de918323144604895918a22523f5c8c50fd5228646288a091d723b4475488b91da222a43cc8ed10f120e647f8838914f23fc453487791fe21da478c90f121922d648788b4908f243c4234837921e20da46ac91711a91f8e48b87e29167245c45948a5922e2292443c917110d211648b8844907b245c41e48e791ce23c245fc8e7117d22c647388b0909f239c42748bd91ee22f2449c8f71125220647b8880905b23dc41647e791ee1f9a457c909115d22464848890905724244154603920e180a3eac9070fa9226648388988f13247c3c4491592321e2246cc91d0f11235e48d878891ab24543c4460391aa180a406c8d90c05202e46b8602837b202c0de4809901a06f2402c80903791f8e40281bc801f1f8c00747df8fbe003a3eac7d5001d1ff60f185cb0bc6232448787fd02b205fc48687350eb6231c48b884506460e1a9a6c48309521252949c1ff0c4a4a4a1c3c3f1070d0e261f883888aef17342bb45738b9a15ca29fc5cf0a7d15062e78540894f1744253446f883a11ba239c41d08e511b620e846c8a03107c28045e18b9617822eec5cb0bb9177e2e585dea64b07a4992531b87f24c6a922c5d5248910560fe8414a603082498052df8bae4b7a983c20b260d4bf61fc92fca5eb028c97a52a98c9a4aa210ec20704394b6e33292daa55707e49634237818a08da943c6cd2555497e20c925ea4ff18a493f526583e2499293dc04f250d4976106925ca4930fc493d5243840e490a3f0c41b0fc1485e1fe92488b6716cc90b52258c66489215dc3fd05750b061fe82c08443081c110421f840e087a25fc5d9097d09ae105826a84df082c137426d841609b22c5c5d50b15120e21184829a1b083468644b98bb212e225bc5d9096d12f62ec84bc86b70fec1ad435f87f60d7a1b0c3fb06c10e9e1fc83a687430fe41d0439f87f20e7a11fc209047d08ee104823a84e3082c1384307841a0c1a185c20d0615144e21285128473082411c4455884211522a6c5d70a99152e2eb854a8a93175c2a4435987f60d621aec3fb06b948461fc9210861f08341874309841a0c22186c20d061909ce105827288af108422b44538842114a227c421089d114621084508a8b175c2a245478bae151a207c3f7081d10461fb8410881b0fdc20645f18ba617c2909c6952425164e2ea85928b1f17542c7458d8baa16322c8c5d50b2117be2e985ee8bdb174c2f645f38ba617ca996c42126594c161be9326a5e3082c978461f8c3e4c129a5c63525614b160f792c4a4af175c92b41ad841a06b2933c3fb24cd1a061048680a693243c486875aa68f18c4375534580a208f29a1cc6f017a076a15ec239047e191c15e4807900e)) (q (ReplayFast.packedGroup 6 0x4bee319865893b31f3c95f41dd8fde13bc0ee49d782b24f2a410c15f02c200a20eeccff1a061fbc1ef89d913ae20840ee81e303d22ca466c80a325d6104c3c78b91059e0b6c6378c0d017a48d40a1805d00b6096c98981a29043340c9f787ef27da2ca405181ed19fe1ee49628d0725f6178c465882127d24fae9f58c0ca7d34fa43f753eda7da4fbe66c82e517214fb63f78cff07be4b0c68393d911964fac606882127d14fae16d8b90a7970ee49e553e9814a0f7c0fc84130f1e10341b182ad041e2e441678c6f017a0afc1128248a7bf016c01452c383f24b0a9a8c16503511fbe54e87ef07be4d449ef8cd927cf0b8c5c853e585ce2e429f1c88709494f8638087a68d8f1b1c3d353df83de4bce3e78412844707bc97940438086088a9eec859119e17929e8c16327a14f6e3368272a7af14142c787950a914bee1ef85950b2e4bec0d4533382b20eb40c04cfb83be4f64346c3b90d191fbe54e8b910fde13b49eb47ef99fe2ca454e81df07be4d4499987ef119a4f6468387c119f6178c3de93d519b14f662ce87af0bc54cce2718cf1016a2e441ef80d105c60b640408cd9181a0fdc3e78413055a070c319931926654d469a88b90a7af0b9c68153d58f8a4cba9e9d32f04b21e2c3c783a503964a9267dc3df0b2a16643b9873d19f54f4612c92a5279f1e5c1d253cd82b24f2e39a8388a7931f342f9489f8bae227a99cc7cd26714f1e4788854a78b21e446653c38226043401452138f82493a286d21308ee031c061858d0a1a00a29e0c8a70a814efe0b2939aa77b141496f53bb815204640d245bb8f8616ec9af53b985720afc34d8270a76f18bc01b842704324ed640c8868a76707dc2f853a58f824e929d8c25d0ce133360528ccca75f486c1af53a7816e129a9bdc7490b254de60aa817e813b02740488028a4d7154437ac4330dee04842a0468d8e6a05641f8859d0f5e078c2e588c71192211494f88f107120e1c0bf81810eba1d6c93580670cc61adc070867b11b648b4418860304aa0bf437a868d11a94dce093835ca6e31f3499ec5b526bd0c163a18167060a0e9a952c25924694a060d6858e99cf131c6734ff19006244a666c4c101ba02fc67384c519e1330614c8ff087bf33346608b9125022ca41ef937119b14a066608ccd0f824cf467f8b9113b2275c94085950b3233ec39e937927064c5c35784f126e54a066668cc10f824cf45c892a525022a729bcc59526af1b843b74cc1a6ae330466c8ccd17224dc617192ed09e22a729b1c27305514bb616b82cb05c630346378a9d017a4bb29abccc126e14d3e0f980dc99834d5c6608b9107b630349bd8b9101463034955937899834e9c99e8cff1a0e1ebc59481e30b3a178c9ab8ccd0f9e33041079363269e30329d6c04d04794eae2688ce6a74f33343e7933d19fe493c67884c319cd4d569aa85e2a6af130466687cf1982083c99e8cff1a0e1ebc5c893a7153a079c16c8c0d07b62ca42ce9356a74f13c4666533d999a1f3499e93a589da4e9299ecccd0f9a4e9c99c933d26e14ea6321823ca67b4cf49d3c4ed19994e962dd93a383ee17ca9cac5bb0be54ce60f89338a67b33343e681fd26794d0e32084b6a67b33041078ccd17224d3c60693430fae4cf454e534f97220b0c3eb8c6ea6870f3c9ca80a511da1f5c05c82a90d2209ca666cb911a064e8c6668d0317220f6c16d8c0c999b340c5c893a3274a33fc59481e326861e3c3d48d0317221f14683859d19ce133c2f18ccd0cea0b3c6068c6f26c60a7491a80bd269d4e969a18d0317221f449d1c2e519b14e4e0ad859b0aeb1ccc2ba4ccd87522324478875d0e6a333416d83cf18194d0e5c88d0326864e4a9d0c29924fe4a3433f539f99fe4e762678ce6a727340c660820f17224e4c683539b83d604540d2538da71a12929ccc14f25314e5e0b787490b214e5605280dca7271eb417382db05ca0b3c54e8c0d19b231bc0fc80bd014a0f6c06e8b29098213bc67f859d03c64d5e9b185e299eb0e24125923499832e44660935707be0f8467a8cd8a72302f491a5357972233049ab9372a71f00f4110538d88ca124a9c1c6e90edd4d5e66093570b2a2e449a18d0309e24e0a9abccc117224d5c9b9538ba54206029abccc116524d5c940538982b60602940ccff17224d0c6818ce709e2493c9c18cf109864a029c3c0bd26dd4e1694a85e2a5032e449a18d0303e64e1460682d725020b0c66c8c6f07a64a6405e869706f248d43219319047e181c00c8270a70b4d0c6818cff03c60ea41ee83d719b233343de82cb02b2178c63788c7017a1a5c422923504960e2439b85ab19f54e0e5c893431a061abc3cb86930ede4e063188658a6ff029424a535799822e449ab9373a54a2a729abc1f726ae16ec66052a585c60b6495253678b2a4d7e0fd935789de17ca9a1c2e505b64a9666c83dd18193306660859526be341c5c892a519fe165c67d816503d604540d280a3015a2a7416c8c0ca54b33042ca935f172207c49ab85f299834d0c66c8b9119820b8c54e4cc19a0e4d0c66c935f19ce2e446608cf585ae3032660c7b103d60ea44ec89d726e633fc0f493671196234c43b885b116e0dac17282cb1982340c63783fb017a1a5c3eb9235098213ac02e805b04b633c49528cf50aa24df62198460a6e707ac9b95343a6be0f6c6068b912686) (ReplayFast.packedGroup 6 0x204c91787eb24de11c404384cd0cf551ae034946aa8ef150ca3ac04f08a951ce433842ea8e34b5410d546d82e61d341f4546b902e1fac045546587f20fec07c86cd061d39ce1fc83fd1ce5518e27880dc9d3f06843b74e9999ae0b446364e8b8d860c22667c3ad199d39f635b86da9cef019c0454b1b870a198c12b47e78fce204a58ccb1b16320ebc5954e7380e209aa714c0330fed379632084549b471aec07384fe8fef4b5410c424d87f20fec3fb8e291b4639cc18481ad2802518c3618e8b1bca093474f8275120d39c6a38821a9b471fdc71483fb07ee51ac73e424d87f60ff473b8c5f07f232e43fb8e2918020934738826b00e23a6414c8da29cfb0fec73b83f719762e041fe94648fef519ca378e731cfa39dc74f93091bca51cc01a946d0d6e0bf43fb8832a8df0fe41fd8309060e182400a8220a8db518c1918e72a8cb0b2c62f4e77a8de4d947148e7728da18b4a32546d9cee050c6f2947326ca38a4019946f0e1a51b408392d311e651d473994771d3e1adc36c54779cee1c9ca37547587f20fec18486b10d861b6474f547387f20fec06f80e1060e39caa38c81511ce1b6273bd46f0f261e8473b8e938ad61cba73bce7726ca38a4123947128da1e4c0e294731d262e3429285f09d2751bca3681150dca14945748b930b3a3a4aa39c72528dd51c6a3781d3038a1c940a8546fa8da0fec1fb81dd070239dc1b6836f170951b6a318e7328da38a4a338e9f06464c246f2546da8c639cc1fd83f728d70c4c1908e771d3e51a63938380a8cf00f431a8220a8c70fe41fd9462a8cb1c9c74f546386120c1ca0086090d8600546f282211d3e0cdc714546187f651561fe92f6a583139ca2a4d6189d64b026a6c3bf12112af61f8873511a92aee6a68abb1a96133455e4abb89aa132455d4d4d957e35342658d60a8bf00dc21393b5042d5176105820905751b1e36586c6a8b741548c98337217533fe014932b19fd084e0198212a8b307dc09485f10f1a152aa2bc1fb09e651563e6923c9153170c59785c111514d4e0e485929153344c1e48cc49117165c39987af03c64f641e493528353028c0f681a88efb02d445488a51116231c253877d287d514e0fa840ca8a305bc3a4858ea89f1efc372872ea7f71ebc9fd544d817202ec014544b82c2057c9efc05d27bd4e563e19394a893056439a8386a7a707f49e954478e0e0d82a22c1f10be1510e3e485b50be151063de943f83ce13442f2543d8dee04841a4543b857e4ee43c79210a79b0f2c12693cca8730f2c1dc8c1ea86f16740c0543590322032a19c62f085950c60798028a85f145c2a6528380e2082c941538b83c6056c2cc938b0bc119760f1865ca41b0a4c1468fda9abb400c14590c0967b483459e85531aba165c6b34b3d967a16746ac520d8aae15446bf85971b094066906828d05164062a16c1330a994d563999354a8571bbc38a40f381ee03cc0ed542987f2058c0ed542782c60e92a12c7cf249d501e3c586aea777170c9dd94070051508e35080c909794f0609093c0a5fb50048ff4d4f84de01d403880dc959b30ec2618c4295832b0456e8d77098e358a560cd4f159a130c5604d4f89a2132c6a7528182c64bf2552c365154919760ac87370b320e2494081808cb7196c302865ca843120c249541f818a08d415f541d821e045c014541b807202baa08c5050a9105a6a088169060d4fae35093eaa83307441b05411835a504418454178cda09c23aec7330eb950561978323068d504e940817ea8231b2c2c7540f8572098c90d540d86024caaa05c88b119950261ac87030619501e0af81110349501617a9248a8070bd41c353f982424fe2a00c0ed060d4ffe099854aa7fb04a42a553fb8bc24d4e9a9875aa4cb15a493253f98b9e0fc437b82f5068e210c3c453f78a2614b29aac7af26a9457e17a915ea7eb4cac15f53f3884a108c2c653f1815a04540d553eb81920afa957c5c303920494091939b27764aba9e0c6f7068d4bc625d92f117214e7e23b939e91134f0444453e582d2076a9e9c7d10be54f262b0854aa73f1e2c3c793798b224db60e59232a6d33fc40c052819002212a802c5b526d1340e01f80ae8ffb16743fe4cff84b648d2678c87b1095339e94083a699b307441af4ccd8a0a495a637c64d00b21152606c3cf27a52e46064936c953b00c421680870fdf1fb443447df8fbe209a1efc0ff26f107760ee87ef03e62a720eec7ef153a0f7c6068d0313b233640ee80a5172107763f78a9d07be303468189d919b207742608c6e981b1fbc54e81dd19ce336416f8c0d200a33fc0fd8ccc99cf07741ef92c9273d1fbe9f28d0303ba13046738cf10d2a1fbc67f87cd0d5d339e67381dca75707c49e4539d8076012c01452eda6a61782963c4f70a5540169ce81dc8a6f21ec0ad8733037a14dc2b94b29a53e06023f7d3ab03bb077459487ef25da3362637d2c718de0b149f78c0c8fdf1fbc1ef89d927e24fac6814d07824e0542594c7ef07be2ca49618cd927e22e4660682d717212ca66838b2903ba0f7c9f88c0d079640148d9828d043a432a802d005052646ca9f8c7ef07be02949f7d36505594fb645a88c8a7cf06044008858a5db4bb45c847ef8fde33649f38a9ca7d31f043eb47ef8fde0f7c68193cb8f9e4cba3f7d3e5153907763f784f103b94c4e11a83010051))) (q (q (ReplayFast.packedGroup 6 0x52ee00c80aea9731fd4432885ca96f23f438c52218c6a4882a5ac5d70baa4a1aa59c5d70baa176422784510c1e006424154b1806e496aa57d2870a5922be2ac88af10c152b647f87ef25a952ae0f487bd0e66165c1df8d4d278e1d6aa54c0ef0a2536b66e38dad250f109494354a7809e1142a52c7af0ebd16fe3e185bf2889528e3a4816f07495286330949d8c4e52a299cc4ed267152660fa837f25314a463e09290a573038435b8323020e4ae417f548f808e08c2a39c6570cb21a5495a546f8c863b823f4c2990fb5133603486610999042608487f50fd151b61998295043550b639e858aa5d30f8415652d580d2021a929c14d0276076a914c38b06193ce6034866108e1095e331828704ad3b861a5823e9d8b0d2c1854ec1a5aa49fa716c45b08593876384942c9bfb00dc10d4df980d219849148470849f039c18c82ff049e086a6f9c3fb07ee51a26f7d35b085d37ae1208216903b20744084daf87f20fdc0cf946e9b2f205c3fbc86704a300dc317842e84570c440d082510fee08ac6cb8319063e37e2115c62f006e37bc762833104551fde1288311034237cc3fb8e1d1b2d1fde31780370fee52346f58d978c5e00dc11547f7849a36ac6cb8daf01c20c7c3fb4df3862209443178037034237cc6d58d9701c20c7c6fe8dd9020e494c79c4dfd8d6e0c7c070862f006e38b46fe824c9be70c4412881a11be53aee3db840711521c526f9cdf31c3a18bc01b8ec11bbe523475d4ec18c5e00dca478ea5851a086a70ed4731bde0cdc7724df3a91a4ba46f5cdeb1c3a0c7c7704deb8c5e00dc217886910323a946f78deb050637ca752c31f1d823a92974c62f006e523c79c4ec185063b0279cc3f907f60fdc10d827507ca1b941c04251862206841284dfd84824ba2128cec91bfa0c7c01982511e7218a47a442519d9237f4070831f00664b52127c831101d08a6128824f04513aae75582b104994ba6019862d28da0862115c24d291e5272114c201045208ac974546d87f20fdc40b881525a6239c084946d0db552361508e72a8e70c8418f8e229f87039c7e14df38c5e00dc1fd83f704360c4ca348df29d8318bc01b83fb07ee10bc434881904360caca348ec0a8df1db41f34fc38d76140279cd49d049938b613a8ddfa91e086a482c6630cfd22a642d8904862306847188d9d1e720c446ef8e3b0636390412683f907fa22a471683851f8522a671d831b01c222a2188c1a11c820c440a18e349f870ac463048a99ce609d4a4c8e650cbe189c4544f39834239046ce83f907ee3ce41f1819b1f86377a79cc3111c6a050c6ef80351b3a3ce4a374fc39f86238c1fc83f728de39cc1f28e2d0e9a3994313866304fa19faa37c8e307f20fdc13a82a11cca38b43138663015a0f9c3a6867e9f8700d479cc86711fe399274fc32318f718ac01a8c7b1cab21a42174c7b81c2241e3fc81068623523418848338ade1402188ce31106636746ef8907049a0d041fc83fb07fa0fdc18883171c7639ac0cd83e707c60a8471682b118ea0dcc3728c7a920f09341a0824d07f609145c04833906638c247bc64128ed20ce12683411066395418a803501c203f41b181d3038a041c3f9815110620bf435b85171cd520ce18a803501c209341a086bb05fa51cc41941a191ee241ca3781a11b3922a601a83f907ee10bc43488630ff249bc084867f02f20f0c1dc88a91cbd0686a328e4107f20fec1fe83f7060e500418480211bbe185c36182731cd638b479c8e9f07ce0f940d08fc31cbe1d4c7324e9f9cd639046ef879b07f21e4c1fb874d1f863a7c1f14fc384ea39943318f4fa946238c33f4f3987f2185c1fe82731c5a39ac6ef824d1c760cd415883f907fa0fdc6308c630a5a0ebc1d68c710b8a2c3a791c29f1ce5370e40d8230920f241c31586251e91241e1fc83fb2942189c7458fc291ef0bcc47b862f0c5a3d3a47bd49f11ee3c8ca5288f7293e3c8c6cb94651b8600dca5589069e47529c01b824d1e460cdc92f886910325272791c037049a10bc43487f910323ce41208f229f53198c33d4f239f520fe41fb8219042e0cc413a8f2307c605cc08154ab84820932a54c42f24e219eaa53c3f907f60c2430b94991bd600dc126824104ee496a7d4c0df1f51529679c8dd8a947219c92f525ba91e085a483c337120e086279cc3f907f63a2a47bd49f1b6223dc6fe490781c64b523fbc2430fed23de01994651e720bcc1268241120e09d410b881324de23dc75582a129323c1c7a4865f066219fc3ac8f43049a090424594950d4e3cca47bc24d048200cc17994651e72241c13a8217102a239c40b92d3101e226491680e304020ac447b8f2d29420cdc35a925b0db614042cd84891e8552861798f4e920f39cc7558277120e3d3aa4fc3f907f65002a4ec2410431526e15882eca9330fe41fe9486a92f0a6410b49198cc62462a4ac21529274a3433d4dbb858e0b746484da79b4e52046dd4ebb84ee3aeaa48cf9f28ab038c083424d87f65154126548fa8e6205aa3cc75928f152363138e649f53038c1fc83fb28ca0c3c3618fa89053199441492daa917297c5f682d1180552265a782d116ad3d3e1fc83fb1e9e3a2c764548780e209caa42c1a1054d520e0338086a9030fe41fe947f8cde01f4139547d8cca11c2a3dc8ab0a8151e6314821b251a48da266c80f102e) (ReplayFast.packedGroup 6 0x181c30295712ae62d5c96a84e5048a0b3c3f286a3211e48b415a953f2141214e3c786390f2e18c43b8955d218a18c4869878f081e3f7231cc6310c711d463f592d48d670b9c51946398f2e1e3c3b886330d6618e23a7c6f10e31023646586f1296d0226046800301111ace148878f28720a443c7955d0eaa489499786a70f1e0a44aae875521ea1d6487e9571091612147f494ad21d919ce3f6886925b918e631987970f1e1dc41b190d32ab6558c13e909500e21e3c31c8413266207e4a0d46398f1e55d431c8be905ae350a31cc78f2aea09f484a860700e209bc15a908704021a8414990c5083238f471c86230d0619cc3a887530e9e433c24490c91a5a0b5c98e8af503c2101c42c8853100223540c286b30c724c8c92f4d2d9a5a122cabdd0cb0932431cabcc04f25f155de16e82d9176555d616f82e10cea0b6c52d92bf176d556e3c7955b18b655765b3955d05ca4afc617555b86c61e3c3a887532aea2d8caad82e3059629c45fd80bd2aee13042778c55116e07a49c25577a18a4d3c86786230102122405190c9161219840f0867b080e238c42c88671002497c0c25575a18a1e3c9978fdd8d4e432cab88753219e122c2428fdd219252b601894acaae755c453282e5148155c617382e916ad55be98885e4aabb2d9c1738a74879755bc31883cb0c664304200878f081e1e5c3b8957104f2427caa8908d048a55745d95571a18243fc19484010f1e103c6015561817a0ae293dcbed077e2ffa1e5c7970f1e1dc4ab7927b0c660f2caaed5630f1e0b6c98e9560a4f71e5c3c787712ade18cca1c956f24f60b94aae8b66a4f7436c3c7932f16ae0b3c5f886a10cb61cb487c8c2108b649ec872556f8c664342ab6c2d117f555ae36a8373230555a6078830a969b0ecc1d58b4c9a0b07b40d14b4d96ae4cc45724b27809e114a1e5cb4d078e0f041e58b272662335a5a6cd05078a0eec5a693311a85559e350952eaacb12bc8725563aac60a441478fe6aac73f7414990d0895f12bc93d55518c0e1814aa8556185be0b84aaf841303f2296c1e58a30aabf2edc1e58aeaaabb0efc5a8555ba65e30aaaaccb6715ca0f0c5ab54ef869653bc770555785c630aaa1ccc5b2872302c1df83c918564844584555591f21c52a1ccc5b183e50e41d793311855554e3aa8c5aaaa30ad411e801904dd50e6584943918b54c76051931d26622ecc52582e116ad52563149494849f1aec1274ec1805e3b02a21c567288520a620e882899ff517467f54078f2e501a989c20d262512ae33384aaa4b3189c92c554f806a10ba716c0311c594d562cb93548efb131c3be55458c5e517aa1bc1e3286d4abe0e092ae8ffb0ed43fe491da8c22472494d5451251548e0f19522aa1b1664a865497805e525aa7dc03329f54a461fc92908fd307fc3f4554d806210ba91bc627246d2c6e1428b1aa7a30f549e8554b8b824e0aa72c62f29c954fe143953eaa931f3c94c54598ac65162a24c3b928914f660f193d8a5bb106496e47db83fe1f6a45bc7bd116d546e270951a9ac302fc6b045b38baa16caaa3c1bf03960372aa2c2cd058e252aaa1d543058a0b2c4a5554392b60b0c4bf4929924a0b0c494554187ca0fb40b183a69bbf18bc6ef553f80ce198c12a53ff8e124ffaa9ec6310e4a4c62a9dc63d0c7e1e9a565c5ad159554e63788346aa6f01c40369234aa6b178ca0584a695971414a9a4abb95962aeaa9ac1650b1d1b3e3ce87970d9e4c5aa99c6130c16194a6bac1c903820692565cacb2a66131c2698d74aa672b2c56484c515b554c633384829597134426784c3159554be3228452aa5b014c0ed4d2b9a56131c68f552baa56413418c902caa570cc418d90acaa5354a418f833722e954a683d8321209541268248321063e41ca824d049066e45c28fed2ff23fa08faa93c6c7061954962ec80bf03b5548e2cc85e0aa4322f444e433b85ea0ceaa8fc3dd2585547634c8620aa37169423b939f0be606fc0e185910f2e48caa8cc1fd0fa217c26efc0371bbd545e0388270aa2b1e3c3cb876eaa2707cc0b693df27cb17549f254998f965262a88c1ef082133d60a981cb19e9543e27886aeaa1b056ca84550b83c605faa84c1e303014cce0f09332aa0f3e2496b8ebe9abf1adc17e4b3f8ba617546ad8b3f0b3a357aa82c337064638ca419c0e31065540e2998da29daf038c0708ed6aa031b0428954ff8bae337aa7ec6c30dd553ee1958218a9f3398c0bc8e3ea9ef53dc71983311d8d53de18f831b1c7d53d60058102a9e70004216532d8bae17649964e7b866239ea681c19b1a0553c65f084c3179553be00d830aa9db1b941f654eb8066041aa74c5d319c5539e038826ea9cb00dc21654e39c224a1c6f854e190d61f82a6fc30b074d53760679482a9b7200c3c454d98832246493892dca9af1264a6254d5828e38da996ce2b265a392aa69c0cd0d4a13d2a68c5d70bb23a8c9968f6ea953175c2ea94a8a99f15bc7e154cd8d86532e076830ca993050c77e4dfd8c5e37f2a63c6c324515316023863b0889530e9888718900b229c40254c190fa23fa239c661113a21b4440886508e6000c47f522185464882a5fc5d70bb2529a3eec7dd10c924661438918a97b185c2894907920e21a2021c2ab00854b5e2ea85d90a7701f4337848289471b0c18644a18a7a14ec25184a125ad)) (q (ReplayFast.packedGroup 6 0x1f542328045087e164c5ae85110126569a0c2c0812b7e0f2c94a80a315ca536c5b081850b762d9a0c2cb510f1e0ffc5b180cd0c0e188c3028185042e204c41682eb055e1a8c27495c2830b4d9c0fc841307520d8c019837f16ca575c0c1c183035e0612aebc6d50f5a1ffc40088fd12224bbcaeac7810e25536eadf92950796028c3c787972a96536aa92c7970f1e4e0e2ca9382a9b70204572878f03f2104c1d483ff16c6033430586070c4618143d283eb16ce536c3518093013e4864a92816727bd536e0f182af0d420bac5ad882b09922044aab8033042d4e262e594db286d4a561b18b63010256fc3c78b5729861eec3508b5b252a0ea498e83ed15ca07842038859119e20049c494b78dd2575298ec0bd0c1618143d287a303da062c04d94b72ae2076a94ad5d716c62d5c3dd8363010256fc3c7931d15ca07841de840710b2233c400938916ae2b940f094c30d422d6c3dd87970f1e132494a85e30b2a1dcaaebd5a316c54e265b0935f0b4a16549c48b5eabab13242f193d90b2a54545b3531d8f1e4c72ae9c7a50f46486ca1481db2772057c11a8028a52b2b945ab955d2ab24a549ec55d1851a483c14595511fd9573e218854aab9b1b549ec93110e2556fe87295b3a932196aad4c2892af70a341459006aae70cdc6ef54b78f2e1e8c3c7879d2aca0ada1a2c90311f2200441e834506920c7c0d894b6aacf15a4abd55578b3a4f649508184a5b323e438946b3a5b20b6c35952d994620b8457252bbaaee4aec5b18a71059a2fea872c9172ae62d8caab8a708ffb1ebc3fe50df88a6031415c4fe7ab6e0164ab34fe195420da454843cb9fc2437c1e5878f1fce4b643d287a30f1e1e7448b9597017a18c43198fd72aa2561487280db0cb6076c09c872ea1cb245cacb80bd269d3f9e7f090df0796182c3d287a30f1e00e496c89172b2e036406980d72b5218ccacb86a10c0e5544ad990e52b7255e47f35231ab0a48c2ad4d5612b0a01c491854398c663f5a95ec595092936ee6dd82df05c20b2453e5223975613245d8509980aa08fa7f3c45921313f5e7eb8fe69fc3567492190df2872565c350865b2b7255e43968fe120324af422d8293244550e686f9597122e0f2cad4865aa557181c30292ab28720372873c323203d40a68739029064642a2872d5bf21b5426684c827d21c9572e0a79018ab4301bcad055c9891617c2ae3d27306c1566eacd90daab8b05840b583eaab370a4c7ef4fe19fc20a4c8725577ab360b8416482db1485245eabb891705be0b8452555a9817a1e5c3d1878f01ae56a2ae1c14f0be9570687982931fc556fe13e9096ab7b1ed471e55bb8a1200a22d7c5af0edd565eacb82df05920b6c5b755b9ab720b7c16d8ba8ab732f0416b8d20ab2f565c5d982c516f556de02c823ca9e353c45e0556580aa5592adac72d0cb53f9e84f827b1fcd556e060955a9faf0a4c13e8fd6ab6743ccad88293056a539c7f155b1a1e609f484d55af880e22a438c55ad8daa222aac2c1cb2b0a0ae2ad2c16f02ca0faaacdd59b14ae0b0c544559b858e0b645bd483b90761e22a07c38d06195036a0681d1281d50363d287a30f3a076ca0683609b7736ec55a82c51511565e16b82c3192155deabb891714ad564e2d485050a4d437e86f95a4a65f1eac36a8714a1bf437c1e5932f0cb54d760678fe48813102405e959b2b254cbe1bf8b63075230ac17182cb14e22fec32d86a1188230ac1b1879d0e5a30e4abc935d18aa07a4261932f0aa2565c625535d8f1e4d72ad5c68103b556a61be891d2b2552ee00894baab4f027c014557faafe30641b28c2ca1bf437cad2c6310f1e1e74749865aab472d441728c02ab43062c05752bba5760b3c1738a5ca1bf567486f559fa4e223faacec37f0cb5564e3d287a32ac204dc0ed80792b25566e3cb87a30f1e0de448e5593ab265582ab2c351047d4aee52082d5169d437e1e586330c6255cc066879d2986564432d86a10e5a4af4353957925760364acb958b1fc2435401892dd10d21fb496a808921be05cc242951507d94aee95d90ef21c3116c87052bda57a559487c5599829e565e09b854aab2b07a4997559387224ee2ac8cc2105ca2d62ac7c56327f92296219937d0a82229443a558d80b24be2ac5d58105ca308c6108433184956065ad958116b156269be93c5a78a17929aec1fb26b9559622f845b2aca43caac3c879120156161c880792771560e1c88270ab0310cc5ae557f86d20dcc607557d8f4a1e8c1858309071a03c40ed557b8b6a5462abac1e31c7955c60e892192ab701c415c555388661502a61d4c305a60b945a754c396ae0b3c5f854b7836a05f2a56c1e90aae4cbaa1cc0bf0d454f769929295a52a22da997c7bd27ba22da876c1f92531433e2f384f49fbb00840574d2d8b821dba429c85305aa0b4c532485397e20ba452e463981460fb21e5c7970f1e0f2c31c8853052218cc85a86310ee255d4148827d212a181cab1807104de0ad484382450d4218c486987970f1e1dc45f48bcb0ea6433c244848b2af64322429c78f079618e420787970c66214c6158d2d080218c43b89553218534b65b190b50f1e103c61583711815214e3c78639081e1e5c42986310ee234b4aae4e3d8aae38e6a6185e49a5b18c435387590eaa43f486190f5244a100424584851fd243b401886a721ea) (q (ReplayFast.packedGroup 6 0x25361dd9594923b1ef49c288b6921323c447d4875a09240a2429c5690b6e17c20ddc1bb094d20ae6dd885314e255b4615415582aa565ca618c2b05962fea031c60d00c520762ab84c32b29204601b842e8fcf0e5c0ed47bb81ea076a3aec3bd27b9197631d84488b2304cc1af4511903a0852257c037043112966e1880e881313443da8408886f0f643b9440983ce155c2f2921f01a10e9631d948e811f491ca1e4063ab7e023c1d2806287970dfc8764349907a0d221d2c1f9255613940fc878f082643b4303860508121a8a175c6d10e3506ce467888d0bba17942ca81b3271908c607a940e836f20ac4088216835f07841e1890880c7023c1e5806304825744031808f2b7e08c461582cb17f61a8405e818518aa1ef40f48c411872130c02d952f035e06dc625423185ca530c3508c23017a061461484c90f721a0cac8805b2a5e06bcac58c250aa24df443a8879110e233425381b30bc9018e04795bf0796055435080bd00c60a345b18b5b2b2206145b084c916ae07a43dc81f301ba12bc0d78b5d036f1544ac441af8f3a060e09493c882ab565ca618b6280c7023cadf83cb0d4202f4031920f051656a4aa8958502aa06140c195b8830b07ec27780dc83072f2c3d294f1202a12bc06d900f0866227c5ea4155ab52483caa8828b05be1a845d59585017a1e945d484c5202a12bc06d900f0866227c5d6406382aa56fc04783cb16c62d5c0c2818315ca078435080bd0c461e943d1959103e6037427784af16c2018caa8958503b6227c5ae95810aa204e48f240638d422d6cac884c516ae1eec06687970f461e3c3418ff32ac2450c017891d2b16085c9ff88170a9e1fac2f28087118e018c03493e2830702f435080cd0c461e940b981ed030603747f984af2aa2403cac2889f2b1506163508b5716c60abc0668623030a2b941d2802f042e203c40b881b0fd6021c00482eb035e08c431d9579234d06163508b5b16ae2d8c05e82af019a188c3c7817303da060c06e9007030a12bcaa8900f2b223fb421b863b0462206c4078215077e2d34aae92f516a90556adf808f019a0f2c31187970f461e3c12582772ac22d8c48e81b715ca05541d283a90f2e1e3c3d1891d16ae1eec3508b5b017a182c30287a52b223f9c262900f202a562c277813327fe2d842a7938b2a262d7a1d2cae516ae401c175c3bd2b4505560178155290506de05e86a1019a182c31187a50f4605cc0f680dd095e060c807958b0266512c0ed418596ae1e5ca138b55200e0eacad14183805e02240aac7e7042d023eadf83cb011e0a3413b8155030609040c286070c0a539c9d6910283070554adf86070c0a060c0aa95bf0796023c13b828d036e1e3c87686070c0a061435194e709ca451c5e0913f08be56d48a641b7811e0b24adf8155079609dc14686070c0a061435194e716f213948a384cf16e106be89d9551223906360ad93690eb90556adf8155011e565c1e595bf074a06bc0c681b705ae084466b41b7879656fc0479597074a06bc0c6827705122bd40f98be1017a182c3d287a30126027c918809f0126020430587a50f2e1e8c3c7891d009a486c01481db27ca059c5ee865d174906363508277051a0b6c0c681f3017a182c3d287a30126027c0db8225246106de06c91472aa244a20d7d5970d4209dc14682892276554488e8241035e2f8457a81b70f2e1e3c3b991c10b3a2fa20dbc48b29e246ca0d7c2df031a2ec457591b309161e5c3c78773238216745db418d85be488a0c1c183030a1a8a0c1c78f21da13a4ada85f4811f56fc0c1808e830b1e3c0fc8413081243b20c1c78f2b3a43b20abd5a50b21023e1e5808f048e56fc0ab81831856028c58481850b76316a0c2c1e101021e3c3d883c3080e2164400935f0b2a16940c0815b18a1060e0ab95bf0b7656fc1e5808f048e06bc0ab82e529861a846118183185e028c58083ed09de06348bd41578796023cadf87970f1e055c62a954b18560b2c5fd86a1188209041238c5b036e0ea445b8859119e028c175415785ca30a40ab83430c71055e17294c30d42308c264824102ae30bc0518185160106beadf81af03f61e3c2779374874b028cadf41af8f2e1e3caa581ae86871e5c3c7954a835f0f2c0478241048e56fc0d78c2b18aa316c16581e90f7a2fec3508c41036e0ea42038859119e4c74175cb0927b2130c61c41b785962fec3de81e918b60204305879701462c241e1859d080e215c42c883f10024ccca1b8c1f036a054c1d183a5013e0bccaa88343182e035ca0641af84820b946148c2f01462c041f694c30d42308c2648185830a06361e495a2830b4f64464929f118e221c04087970d0650dca8681b702a6056461384a5183a528c23295510b22122c88d408fab7e0f2c5b1878f030a43b40aa808e83071314ac841558f1e4cf2047d4c30d422d6c5ab87bb01022d840f48155011e2b94a9294b71192234c94f885b02ae0ea40c188b70656568a0abc7970f1e026e3748770811f530c05e860b0c0a1e943d181ed011e026cae9815703160f640ed90992771055ea61860b0c0a1e943cb87a30f1e1dcc0c681db213255c20aad4c30d422d6c5b084c916ae07a43dd894d010207fc30586230f2e1a0c5b380a315ca55642ce93d92aae231c4648033110e4a7c10b950d286e203c5af81b702a605540ab9535094a) (ReplayFast.packedGroup 6 0x2bee5df937122991c5634b956716f10d160d981f52932018c34a8697068a07745668715058608446518c9d098629a630384f11a9e18ccad8471580c61a5ca4c81b3068a2b343c786950c0e2f345be8beb178602dc38a8a6915ed1c563d784c30d061e742ce81e32a6a10c4219818317ad0d162e581b30f1e07d494c837906c6018c34a86970d061ed41a282c30e2a31946338c5f18e2155c26186f10e9e38f447c81e3157a2c3c9088c608e2b06cc1a282c30f6a176c3c781f525320de41b180630d2a1a5c38a921115f6327c6528c7d190a155c378874f05ea38f447c81b115fb20f4a9c4afb8f1e1c54908834503660b0c16c81f525320de41b180630d2e1a0c36a8afb0f6a172c53f8a7914f6155c37892f48e2b06cc1a282c30f6a176c3c781f525320de41b180630d2a1a5c38a8c9f194a31f49998b148e2b06cc1a282c305b21e3c0fa929906f20d8c03186950d2e1c5457dc6d503660d14161878f03ea104c1d4929906f20d8ca4c80630d2a1a5c30384f11a9e4f9431886330aae1d7c2ca8ce68e2b1ed453f8a791502529451a434583661e3c0fa929906f20d8c03186950d2e181c1a2871522862e1c5c48b93016e2bec5348ae895f7130c3da86830f3a16740f19535086210cc0c18b8a8e2b06cc031878f03ea4a641b18379068a0b1c34b86070e2a29a4031878f03ea4a641b1837903660d14163871507ea1ed420983a90d2a1a5c303868309e2353c67386310c6616542d48fd701022beca448af917be155c9c54afb8f6a1b543af8557172e2bb45de86f10e66056c9c44a69a42209b4051920f28711c563da85cb0d2a1a5c3c78683149a44a45278a470aae130c36a86f10e2a240c47c88cf157a4f6453443458f6a172c34a86970f1e1a0c5b98b7116d22dac5bf855709861bc436a8715120623e44678abd27b20d12566cacd05b20b0c5454acd96fa0b1c52c4a6994624844524434595ce48445b641b3868606cc031869729320d147f6937118ad0d160d983452ace30221a2c0630d2e07d43c792990c0a0de411d81b308260ea41b186950c0e1a0cab38c5917f230fc5b08c15182e1eac2e890290de2089c2788d4f0e26339c47c86310c66170c55e8a69068a2c1a534cb61182a305c814822709e244aa0d9c78f0f2e552c0d94a5d82521584a0841b38bb6018c34b86050f1e07d494c83790476104c1d4836329321a543038683036629742608bcf263a4c7c88187af0c6218cc5348d4f19ce528c1f58b0507062bec1138acd068b4d7c3788713220a4494897908f24d20d1257dcc110986304a52ec68300c61a5c34a94990f1e07d494c836306f206cc302823b08260ea43038a5d09e2353c67394a30c6216542d483eb20920e0c57d8c3b18ba2d9460c8c431616314c3d78227016e078c9aa9121220254d422d926927152bee3da8afb0daa301457e933318012bee3da948918364ccc5864a5d8d06018c34b869529321e3c0fa929906c60de40d985cb0c0a08ec20983a90c123fb47f992471b761ed452e94db1b8648442e194f1059a2984531822705ea442a52ecdbb0bb61e5c3c786830b3a165c6e1921114ba0b345308a6d14c62b2c39a93f914d529763cb868322362b2c5af41b38bb62fd45fe8bef17da2ffc5f987b50de250dc2ab874f1c7a573448181e715f606cc0518a5ca9e32d4c5aa86f10e6a2af448592eea9b7018c34b878f03ea4a647f994991fda1ed420983a906c64f6446488f125de1e04ae654c38de252de3da9574960b2c142618b029b87370c57254a589861bc4ae654a3814616c406e84910172120a673c797091a125403980a32a620facad28ce694d329a42618a66a91f232c46488fd11e21c543c092ee9b7736ec5b34c1f983e177a622c07504dd2f3ea448c4505862f942618bce988b31642618c44a91330f41618bc4a84f0a34a13543797ea130c5fc4ca5994a327c2618cb2a7c702dc444c12111111d7e9f1875e9fe31ccc0ad875b1fe205fa9f1c28d27c5509e8a3827721e51d7e3d5875f0e35503e1e09594a793503c16193c8a81f323c16b8b78a81b09dc1469146a7cb181c5b88c9d04221b54318863321fe4f8e905827d29ce42829e4c2c51761222621986f711114e569ca82d70586324a9cacb7d058a2ed29c6d38d05ae0b0c643538d96e20b145d4538596ca30b41658bfca6eb2fe41658c28a6cf4cf45ac535f8e9a1b5498f8c16a67b30841658bf2a667078c3788e3ca63f301c2618c04a63b2d6c2618b589faf483c7eb490992121c523afc9090ebd4bd655e9554a5db0e2c13652ab98ee0bd464052958f6a1792923c30b2afa48c6010801b0195488e8e091e5243f487c16b82c314f9487e53282cb14b947968e08a4114860b1452551c1a3820b6417182cd17e14706a4482dd058e2dba8a6ca7f058629328a4c13306c107f627681fd2729450e8a182d9058629da8a1ca45058e2da2894cb7f058e296a88dcb6716aa2d4c5b08b5d0e6a1ebc9fc5103859a132c5fa5049a2920ac4895502994de0b345fc500fa5da52927f9ca5f16a20b345f64fed96ca29cc1668bfc9b8728cc1668afa9b7729d41668bfe98ab048429f4c51aab64ee2625d31f0bc531063da8be6985754a487a902b064642aa60fd2a12a11305e60486d518b12fee2d285ec96c706fc2c748899112129a5a6c59d07864f72538c5b50bd9))))) (q (q (q (ReplayFast.packedGroup 6 0x1b545024b3387560ef41df8b32945b082c10382a8941f283c80290490aa6281a507ca0f145941262ab9004a05315446914a0f944215445075005943a15545054d1d8aae154c68e4fed8dde32f27e9c3bf2ad5370e0f083bd27ce305a6ddc9f512820ef44e34d5d8b3a1d726a7c03900bd34b6037806d03b5339e00880130195329652a84c3149d328e07a838d060d1506029845283771bbc21981bb0a813286334826e993f0bd49e04c9d97c615445eb4c99964e566264bc07903b532361618c8a990b0a3489d4c67898627d262fc597191931662ab8bee98af10942934c3f8b52162a5fec1c117f92fde2cc815b24a92bf600c80c5277125de146828b1fa5253e13e9094929b48346ae43438686280416b896c86870b6c16f895c8477314c34986950d222fe457e80630f1e1e74a4c922312ee4d9c586894d068615ac0ab86df17ee1cbc2a8837d0d56253c11d821f12fd2c362b69456929f1a4c34a86830f3a252c4a78b5916a630fc5ae8b0d262d25fe8778241224d25de4bb897e98a72fe457e949902a9310e261843318861792626c63d0cad31260fb90049887502c9d34bf7984a2d741658bf6911302dc2618888987f2d845a78b5b263a4f8a618c4ed2479306e34986950f3a2c9cac74c1783c20ef42034bf997f21a4c031865892ef25dc310954312e925de4bb82cb129d305642b88fd01351d761b9875c9827184430b86a2825f0d741ad812f047930463cb878f1a592ffe120903897fb074406e4bef8f562fba5fcc06317792fbe0f18bee97e70824106835a97e319a4a734bef8792167436a948f0bc122d645a8914979f51241dc815928252ef631e86528d3b1a74a8e41578ac2055a5afc6dd0edd2c5690c92a2961b157c5864b0f8c4204a421284210a9925fe4bf89810c412c3628381318a9215140988452960b10942108544931b1544444498b931626343104afd8d2e018c34f865695f70cd487d4a69864642b23bdc77b18ae1544626477b8aae1554624471b8c52085a38bd21d0a9502362a9808d0bc9055e28392de81371c6c3bd871680c729a404d815700c61a5c9119371279129a603181570d2e026c4a69371244525369ba8b60868b509cad842eb81fa4b1a04dc09b02ae018c34b82eb0ca24e52175c0630136055c34b86512709026e0ab80630d2a1a5c04d82eb06860b5c1628afc86870d0c98e42eb8136055c03186950d2e0bac1a280630d2a055c04d82eb0d2e2bea175cc230986308204dc2eb00c61a5c4a68a6905d60b1416e809b00c61a5c53b4a6985d6018c34b8a69129b07cc4a64a6985d6026c0ab80630d2e318c1638a9085d7026c031869705d629a41658bec94d3055c04d8c02906b060c61245dd82ca0692175cb510137055c03186950d2e026c175834305ae0d16161938d098632221a1c5db267a50dc26182cb18450bae031869702ae026c8e0921f03e60bac1088a6885d7018c34b815701360dd43da87970f1e4cf42ab8343059607a4a5685e5075249ec46588fd05d61dc21a1c09b00c61a5c34a8157267a0dd45f88c23068a0d0c61743458aae1ed43cb86830daa1c6c48188cf111a4f642ee93a71602165c2198c271596309204dc15700c61a5434b834501360b1441a8afba71a130c5d5483580c61a5c41a81f30136253630384f114d2353ca06409b80c61a5498e806302ae1a5c57d894d0136155c9b3409b86e61e5c3c795950752026a57dc0630d2a0d14341879d129a0dcc57d94ad116e565461888590a9e154c4468c33274e04a4ae74afb877e2d9a4a6c15716ad20ee06581da8777078c51c434582ae018c34a8697068a2bec57e883b129a1ed43cb878f190e07a41dd88b710b2233c9c185e295fb4e342618b7295f71a5c1b98b6e90771e7434b883b129b155c4a68b6e9077321c64f8373281e1b542a785532956325c9de8c98906b055c031869723c91c562ab940e868b018c34b8b4e86730bd43788339068a20d40da8afc868b0ce441a8837108a23ec1c387790e2506ce318951482af1e3c0ab816d8f2e552a0abc1b300c61a5ca4c834502ae2b340b682c326e22f8a0b6d3711961055e1a281b30f1e07d494c837906c6018c34a86970e2a0b0c0ab914318ce317c6388c6b18ca1bc43d594570a9e158c3a78b0d18d1055e0318697068a06cc38a82d905861e3c0fa929906f21a54304860702ae05b49b88cb282db181c30480630d2e1a540fa878f25320de41a2871503660b64161821102ae104c1d483630d0605b4908875f0daa1eac9558c81194231dc19c83f10e6a1744378883a82db181c30480630d2e1a540fa878f25320de41a2871503660b64161821102ae104c1f5875f0daa1eac3c781f508260ea494c837906c61e943cb8683194231dc2e883f30de21c4c47c88fb11aa20dc3998339195a0bccad283a704de04dc0b641578f1e104c94c83630f2e1a0c9238a87151a29e454087ab0daa0fcc37885d10e2623e455e88d514f61ccc54295a5074e09bc03e85a302ad1c561a281b300c61a5c38a914326e22e323afc14f28ad1c5603181b3068a1a5c38a8be526e244a238ac1b300c60d1438a82c70d2e1b5457d875f16092c364818433024251ea3afc1b300c61a5c302878f03ea4a641bc823b08260ea41b186950c0e13c46a786310c66412467385950ebe117c912828d23b12c16163956714a9) (ReplayFast.packedGroup 6 0x1a9c06784dc9d7b17442e594e50d7e136246ed5b111ba39b431785d10b96539417688611122136417082e728bd0bb62e885cb05d92376ad895af1bb6490c2e885cb04ea0a7c75e8fc50cc61a9c313867b11ba135aad7d5af2b63117c0a28fb8ab5f033c01885d10b961364448886108563f12ad5c6bb05f954762e3951cab531f142074deb8c5e37aaad3c565030924760f4891cab4b00f4ad1c04d00bd56661fd86ff0f4d56460fb85eea08f194432786208be71f3434a85f3038612f2031c0630d5d409e81383370642411aa0bc7050a95429e1c99416a04f409c19190a68a831a5c90b854105754f4e30786070cb117d69e984ed0be933c6363830893af33c44eb4e718c5a39c2a09c1592826275a9e9d3d30d2e1f3c2f386aea7a713b49e9558fab56485aac5c019018208fc90b46c58d921b143d355898e021e9c364854caafb243c13841b7851606da2a0c0c104e10bb6a7286bf09ad016697c86410a82016490b41b7836e0bb2449c643047d137e26f86bf9126218a35ec6bf0d7a1e9aabac73f074d55c60888119265555ae3e387d69df715aca274ef99df63be40ed55578df61be4310552986fa47ea932c7cb21d9439e2b385b72a3142463df876e9fb33f241918fd896f7439c84841f1834a020411541858dfa152a0afd56b16f6295c1688bb2822707c42de815f0ac617c43c695190ba6555c094942928b254a40c292650ada525c1c0815102265492ab6d53b0ca54c763078652a43f4c74249415f8b7a54a4aab921f02be05942b481152a01487e0f885d3034a49840a287930be13a6674c921eaad755ac17482d3148555ae5b782d51495555e2de952903964e6a2b6c7c90ada17c20b0c113021a0ff499581db02c24f0a932d5290b7a07c493285692ace04549cd878f0f8617bc0d581cb02c605940b084e1246a555c1f2555da8ba00a4995804d057d556e5da8a592ab30ba45f3555784ba5082a80c52f2a0214a2aaac423092512ee27084baaaa7108c24655518c2a183432949858dde1554aa94983930626140145529815a028c2de93392a52546487255398c221502a9ac05f0092013c25e5529a67215b432d5525809e017aa8ec3e10ee94afe1ed92beaa1b0f749ea54a38b821dd2a4bc13327fe495c7f395c6a8e702b40d553e78ca2193c94e523d824e0d82085c1f70ada1f2491e41058216001408253a78c82195a940caeb176e0ee45cf4d37967234fc2cd8d369a7734ec9f34e2d8c4e38b28a6c7b5229948fe34793a6a28f18a4a4b41578e02055a2c8c7090b213f9e32695b69a470f649404d11838a48fa250c5d1094114de2e685369a131764a39450da7e6143264ed4a31a220dbc1bb8d088c8f191c7f34bbb993a2eea688cd1106d6348a84bd1230486436280ac7b50bc13fbe938842691bb224446e4cc19982451c80a828121e53f7e7ef8299050e425a7efcfef05063f7a9f2c04f2a5d326e9f2950d19360b2c690550d859e0b94643540d809a50322c7c1c90b1d542621794f18b3e22f645e8862a9c301ec2c38170a9b7538442f54c3806a00dc81554a59122237433e51479982451a69dcd3b05960b9465754a397522f0c1b68b96a7cf4f9c5d8463d8c7a18cc32b4cc1a9460a0c66054a39fc60a1c84d548f96ae2d941b68b52a91307a40f18aeaa8fb01aca3e547ba76a37f2a1cc20b040e0a9aa1bc2cf05ca267aa13c37706de303aa07cdfd276a5392a06c6470479502e2398fc2a7f30b145b94d3b9a760b3c64753e797c20b4c5bc49b7a7ce26dc50082cf134126de17282cb136d4f9e4b6895305a625729f2cb7117520b4c5e04bbb97862efc2a98bba993b32742aa855717a5328615a8ca0a7c718a410c53c58c4e4ab29ded5c1051a405414595c09a2b056c0ac8d14a72b056c2cc950aa71715bc504417d900205f29c2c0a509214e0e399815b0b3615ca12fc79702ce097c1d35357814a0612587d3d9109a275a1c3c157161d06d6a9c81b5070d4cbe9ab8a949a37132c68d48a991524cba9b3cab907922a429afc2f5122a211ca2447818b3a0f249ec88c911e24bbc3c087af2b994d5e2618a92a66749cc70e531f808e08ca98ed47f05512cee1d983b51675483649a89b305a227f28a6c7b722992b769068adca5eb056c6e1485383ee214a963c6d50f5607941b98d4d115250aa955c33120f548462a79210966f165c59b52a383d2179293dc3dd0b824b2a71cc7b50dde154c71c4fe18b4e1dba552caa51fc22ada552caa506e60db45474aa5954a0772881c3c30de20db4881465d808e1972934c3dd2595491e0f387b509a238f251fca3f077e0f0c51b4a3f947e0ef454f52258986530a90fd21f14ed3a6674c82e905aa318a90fca9b05a62a42908d519091617d2907c3c32205483665882d11a792b3e2618acea3cb16a4289852a9a5734ac5595049854e104c03881bf209147660778526879b1d641e651c18f2e1e3c9ab517585aa32b28adc661292945363d58d3e8e3700bc38d512f89e2124212fc7a50f4603c43dd407f84be01fa274c1fb017e13a406e512ba78a1182894c037006641b2893c7b7080d44968ba831921e9446e865915b064246d2322c64508ad442e817832321614416361830a897302fc25c504f8642413a881c7b72b5d41263cb82a1074619a41394d399676166469c4717960a1c5a802c9c11406)) (q (ReplayFast.packedGroup 6 0x113627485d10b9a173c2e584c1089a23046bd8d711ab623746bb8d810a9202fc3c68ad909a61abc6c348dd918223726c0c5cb1182173426084e9089a173c6bd85d11ae22ef42258a25144e01849198d770a921c044514d778b9a172c2e781291af52ef62a3854503a21e7425e444d889a23062748507898216d4ac8444d8ba217342e785cb098235ec6b888c1089a141c06184b5177a00e42484bbd8b96173451285cf1af61094add45078ba217342e58d710982237491985cf1af623042258a25084a018423c86210b9a172c2e785071af523762e685cb0ba235c40308695189923062e585cd0ba235c42e78d7b084a13a426088c1097a1e749fe48c18b96173451285d11ae2173c6bd84e900c213040e894170a961e7438084b7114711e4310489d896e12e434a8ad309a636022c6c58b0b1a1e5c9b6489782de4dea3a0c5ab285913a62b084e88bd317342e785cb0ac235ea274c5cf0b9615a426084e90ba235ac030850b246612dc0638de48a17173c2e58a1b0ba235ac2e68d7b143a1e5c34e850b187d159e3a087450c4113a62e885cf09d217a423b85cb0ad235aa274c55d09d217a423b85d10b96157c6bb44e980c2108c2f4847d0b96174423b8563142a223c38684e90ace172444b8d790e7a141492281c9039a1534320865318221f043d348978b9611dc2e886d519d917a62f485630ba217342e58d71112e01842b384c11ab622742e585cd1b12228c6c586d519f1228e2e585cd0ba2484c6b8489d9b0e2ef432984d30c822b6405f84bc912f15942f4c5cf0b9a172c2b48d7a89d317442e685cf0b9613042b08489112e35a46bd85e91aa622746be84d309d22b4244ec5cd0b9e17449268d68912f17442e785cb0b4a11dc6b54895817e4d3a447c63f0e02188226cc7c10d5d000e2e885cd0005135e45f85a088f70ccc6ef42ed828a387a0cac85d2b6e1332030c2ed00c2159c0ca85d10b963d2c23d84d7111e237226bd22f10ba1224797447b80c23d2c2b38db3032a17442e586331c8611ec6ff87e9102e225406784d888f718cc72181950c12033c01782990ba2172c26c88970fda2064a41927f25263ab41908f091d9603b491442ed80c2159c0ca8f4b0c66390c7a287530ba2172c353828d294a135a001c86f10d6220442f846f000610b2077c5d10b9a570a030c567032a188c030885f084d01de6f081451cb5018644c84dd00c2188c03b8145084e219445f88b10b9e172c2ac84cd1f62146c7d0407780c218cc2e885cb00ee378492f88611122237203bc0610d4e0bb2030c62308f600dc44e8ebd29ca0bb442f8869245e20644358fa5118201844518e1e80c33654306860b0ba217342e4803b01de00a4030846f00ee3e0a460c5d10b9e011402784431ed101de03d807724c1228e17087da913b10b49ad84dd8b9a173c35a84fa88f718cc7334195832a3d2c3198e4308f63ca422e8f3f113a203c40b8813245e2254937885d1e5e56bc6d9828d09ba134c33e8753118113762e885cb0d4e137244ecf4b0c66390c14687db028a37fa2cfc5cd0b9e1ad4266952109f513362e685cb0b3d11ee0ca8f4b0c66390c23d8f3b0d6a13346ff83372b72228c44e88991032220447787e910ba246c6d988c11e5d13360ca847b099a3cea460c4891e89133635a8f4b0c66390c6c8860d0c1617342e485cf2af2013c01d84cd1b66230401480df01d6140c44e888110ba3cbc25a9260918355e46c885c9018623026c9c0730051133635a85cd0b9e364c407889909f511ee0ca8f4b0c66390c6c8860d0c16188c2e49579009e11ec6ff803b01de00a403080c3118236cc14c802f1b26133440b88131e5e1fac937807d010e3ab42698fa89b2749fc19681431dd52306037926088f706543198e431e9611ec14687da88f706547a585cd0b96205c23d88c10b3e3d1223dc633032a390c01983371e9611ec79f860528ea55e46c886090c46203c40a8813245e239c937885d1e5e12d42448db30532364c3aa8f091c2a39c43878ec11dd6038476582310292227a70ac633032a390c7a582990c461804353867a9b271b6c30093a088f71814a3b41958c66188c22f84591f5656fc7b08e5b2af200dc7128fa1085e013c306860b10be21a4917881910ba4a4c7bc8f1b096a065470a803b01de11ec01441959b26183430585c90fd21f6c6e58275007201cc0ca94309c4b17342e78e24ab7f18ccadf95c11c91389635a8e2511fd570601b95c71b6e0a646ef83372b81571e2e685cb11fe217c432922f117e21747aa84891eca167e3a9859eab83051470155bf8c0a1584a3a4fab8c66188c30285cd0b9e3da47338fb528ea00dc2a18fa50d6a10bc712d35b09f5159e2b38f5091bb1a9c26b4871916221c2036c06d00e648ca42ec5d10b9a1984236456791ba389401a95bf0ba2172c42e8fb90ace188c21688611122135c3538fc490bb56fc46e8e250b9e172c457885c8acf237471295bf2b823eac01a85d10b9610a442f886110d6224426b86a50b9e172cae38f6d0c82150c32985671aa9571e2e885cf088218dc32b55c380d211baae0c03508524d6cadc55bf91ba38947a8803508be11647dc8f6d0c8251d42a18fab2b7221b4432842f0c46159432c55af8ba2172cad755b98b9a173c07184fcab6f48bc45d48dd91ba3d42adac0ef005156c63e685ecab5f) (q (ReplayFast.packedGroup 6 0x219c1588007085d398e74b8e591d563b6435b8627049a039c7318ebd085e4b746e482b1000e48b446d8eb89d7b198c3138419049a080442f8863245a180c9378eb91b92019ca9f822d00621f5275cc66304fa48ac9688f189d57198c3138419049a0804a4f94650342384c7cf803100ce4b7407186b510be1f549168603045a54fa74bc3f907f60a0c6ef83370642384c738d4011db1398e1fc83fb0c0e18243198e591cc6377c19083091db1398e1fc83fd04ea0a0c1368eb49cb707d49cc4e4185ea454271ec5d727c1386e24582ac9c2b184430486589bcb0f749794dd183da028ca31430f8d8e0c3a6d8c7cd09da1aba279c7cd09e61aba6cac0bd26ad16360f7858c9b271064aa786bb26450e361c6830e9b2318b4a364d818c5e55326bfc03b2b6935f63e7840e9aef1cfc9654d5587ba56a26a9c7cf21d9325e05e9561246a076c34f9098836b0ed40da437b8f960dea135c26b00ea325a6a5c0e72b55352614d8fda9a8f083c813916b063e41ba697c6a724f9195630786070ca9342e9ff8fe70b21311e1fe87cd0d2e1e9a3ddc3fb02561eec61fc6ff06b92fee27393aa977b3f7c89f90db0502402a3a8cbbd0ea23aac1fc83fd16da1d445fd81a11d923aac1fd83fd16d60bd45b44bfb8ea22894040936505512b4625495788ea32fec5688db1177a1d441fe83f928fe3cb47a4824d228e203c40d922f074a3ce479384972af12ef6126824117f51d4612687a50f260fec1fb8751059a0b2c16782271a16543c55047518ea20b547a48ad11b62289413a83fd07f251fc7968661177a2fee9b28e40977b18a4a4991468ea32b446d883fd07f251fc7968a2504ea3d249b28e41228e00bc3a8881695a30934512829f1c820904a468f0701020684764831904ea3d243148215102649bc1fe83f928fe3cb433094950cfe1a9c3ac8f3309163d0a512c7a50f260ff41fb81552a1e488a50dc7c70d5d285639293808693155c3da836f044e1d3c71e88f903620d2246ed49925321f3c32d48c1aa7e520c16a8fa8913b22749b28e62913b22747a348a38f461e44357489d8c5e00dc46e889d0ba61764451848701b213d47c086a51f7e198433d88e5103237ac74b804d05f5228e4608f970c5e00dc44e88a31f024b5c75c8fbf085a218c93786a71f51228e4608f970bb255e47b3862f006e227424c842d28be217c434886b103253146fe8e97009a190c1238efd02863b844518e1a91bb37447a3862f005e227450d8a2511ba195c3188fc11bbe0cdc19694c91c35237650a88dc944b03346e886a51f7e4b74a5088691f021fb496b94831d71286e2e985d9092a13d43528f471ba23efc24992dd25ae218c75c926f1f51285632182411d2d23767a38dd1005e2274317925a918317647cb84592af23d9a451c31f1dbd22761468fbe8b131ebc80744a5894a085a2c1c5890b0614a23e8c7df04a906d61b482f50de21cd43d586d525b220f442281b48dbf3f9c064958c8bdf16740f193fa8bd31b9c36f862088ab0ff434f87a680a7014c2b485e880a7014c2e885cd08aa35242f481f7098217a42d285ee8e0300e46c945e98b9e172c2e880531ad6352c2b084548b1b0f6c979445580a655e422a450790d611020abd3690eb5014e260815700a616a49cf40538b1a014a030c5690a0d014e2e585cd02ae014c2f48061144a173c6bd870d0f1a4ff422593d3070d17b60fc840c8b1b055c2e685cf0f9a1f442c68d2f1afa354c2698ad1017e0b7c9ab8c468b1b158c283405382ae17b43c68053098216342b195910a324b7a2f6c5cd0b9e172c6bd87c91afd16360ab87930f1e1e2c02985cd0b92172c9288d888a171d6c9e3912689d31e3496f415789d2055c28544e989d216a42c644e98b1a142c27480530b9a17242e584c1144e289428c851f177a112c030869d0c4217b43ca87a10dfa4934ab645ed8a9207440e992330cd61e9a2c6c50b09d217342e5858d144e28942f687010896055c03088a28e03142c0ab84e90a1616342e685cb00c217b45128a2700a6130434e84bd03a211e43108705285e505a2f6c4c10919163628584c108ee14142c6450f88ee4de2285c50b09d2172c2e785cd1af6130423b848c86f70deca88450b89d2173c2e585cd0b5235ea274c5b509824e8a259c16f0e920e8a226c37f081d07ee320947480c318c4029c4c109d211340298bfb098213a4226805300c21e342d19411038217ba030c4c109d2014c22685d10b9e01842d185ed0bde1f340fd8d6d158a134c6a3406180a6546c2264053889a13a403085d10b9e172c0298d6b142a285c25985a90a0a1c14098c5670262188423e858a896713a42e585d100a612cc2e793fd1ad504c628781308967172c2e880530b9e35ac27486410966142c098c7010261142e2e585d100a6285c50a85cf1ad6113403085670c4212cc25ac47d187d12ce282844c80a71134259850500a5115622a8f3f08b23d8222ac45d08be3ca2029c5cf0b963554226847700a6173c2e584c11139014e03084c10c821154029850a8967113423b84b3089a018426084b50b26072c285c50b246512d6260844d0b9e172c2598a1b143a01843cb93430acd12ce22684e909822ef425a879d0f2e12cc9a98548896b130422684b503a2230225ac4c109d22ef422685490f2a12d4460c477246512d60e584b50b25) (ReplayFast.packedGroup 6 0xfec0938fc12a4e0d82828d045149a2914525855706e64f72822c1e7208a1cd482882d116e22da426890db8aae0dccaca505197522e142ab86d527f541165cf82d116d93e067c08a5aa04f0f5499d4f979f2e2f82807cf271b613f7e0278c9100be3f6e01c93d3007a0ab41e7822e9f831924384947497430de498a43498de20d2203fc16b00fd2bb657687fd17413efe5d081b517893ede2ab912a9f6702fc27580dc99233244a5f804f0842196c32095791e4e51d432c80bf1c2613ac30686af0f1a1e4c44a80d70e0203cc2b092de9923324427295789f5f192437e94749f5719b41c9827299233244320856528e916162c2852c99fb130c67e4c919f5652646484fab8f8e1abc793c69527c932460f98c909633409c58c4c91809e3eac06e80bf294e114c3078bfd1922037405c80bf02aa4e1479384949f433e845c24fab814a05524adc96912a20b4c4ad4d3394a22eb41748d329f432e3c1698b689f3f2dfc5f482d3176d3e5e52a82d516f1191632281549f1f0b745d84f8196fe0b445db492592b624941688950907734b441d4eb5970a29141688b689cab03d40144cd99d6a104a322d0e517f2395222bd3eb0b22191422b82bf0c923362699cd3317aa0b8c56a4f679806297c1718b509e0f3d9c66b8f0715353dde840902d064241327b3cf6715220b9c5c24f6785ca0ba45224f49976a2e9c1d78bea9e8f4d748774d4395c60b8c6a14f438f1a4a62799c2d905ba2ed23f3cab714b20b5c539435586aa1f9a796c6ff289d3c9e2bc84828817429c20587a684cf099c34d93909e472c6c07c92568dc71db424a46dd8dba1b8c3104f1b87b64baa78cc4d50ff93c1e1718b8e9a833504aad4efd83d605840a84d419a820b9c1728ab69a832b841718d409dd70ff4060807b03b5344e1e48d129dbf1e3c9c84ed996fa0b5452c4ec987ce0aaa760c03108593af62e0852e9d731bfc1b04c918dfa152213dc27b00625372427c617109d2ad64868ab519213ad60e182be956b0b341658ab499232a241718c909d5747942974e9f949639ce1b68a469ce32ec41b68b989cc70ab403882a69cb352e408342dba76e539416d947a8fcb033c0188067010e1f943f6922d10d209542fc842c9cab02f415f4e13817e1a5427592329be704a437e85650a9112861fa84a1247d37260f185990bc532ee1b78cba9b5f079c94a4d938ad256426a3d2c109ce158c63ecc6f284531ce0939098965f0ea4144956296371c248a44b199a8e4372427c25d123d16de2db87c30be11fae0ed814906b918d6157953e8b7b12a4ac6456f8ca2555a226c23f25ee014491a43cd82864dac9938658870b0c84199833720890be617c831f0662458a17cd0690632414217bc6ff2a5106362cd818c85371f2c226424fa666499a117c013007200f49b140438086296c1748bb680870b941738ab8801f2c645998b3b165d001e3a88fb307f20fec0038fb7001e3a2c76c400f800e3edc021800f1cb218d4116c0410441003e0218081001e3ad4313820f006e0a0c115822d04362054427822f02e6066c0ce8f191f5e0e141e6422f801e3ad41418627006e08b410d881324de010c040820f0456001c7db890505061d3423d8f19070a093a116c0071f6e074c0eb81c5039a0c4c6f98ef88087003c75a86630c4e10641268dc900620a1c03380431cb208bc0b98e770fca1fac916881704ae54fc116821a845f003c75a8dc9008639641178f1900ce0a1c01886630c4e106412683f907ee15bc91682572a7e08b414d93a0845b080417c82f70c0608b43ea456f87f20fdc46d890505371d341f3422f96360c64916880f24fd010e6e48031001e3ad40038fb70c4e0a6c0b9822f1e3205d40218e12845f0a1c12683f907ee0f9c3a68905045e236a14dc287049a39dc3f2822fa45a022e158953e801f022c00741098fda3952045c031006e37247918e58801f003c78c83fd07f251fc7bb80071f6e189c084822f1b92022c9a58e58811701a414d8661063249fc9d088170fd6022c1dc824f8a3a093c7cf422f801e3c641fe83f928fe3ddc330824d1e4639cc72c8275063251e47d78241292a1a9c2458f8e8213003c78c83fd07f251fc7bb8e1301c20c6c084808103433c8c11541099b920a6c03481750211003e1fe83f928fe001c7db948d001e11ec3b68492801f001c7db83fd07f251fc7bb824d040252340d08e130cc2189c0078d931f3e07140e6851903490426084808a801f0ff41fc947f0342384c070948d1b920ea40038fb7049a124c3b6847b001e08bc116856e801f0ff41fc947f1eee01a4018862708320934100800f1ca915be2ca83f907f60ff41fb8c7318fa31d42de873518ee07a49fd447b87f20fdc1f341a19eee001c7db8daf1f5e14747cf856f2815001e313841907f20fec1fe80071d6a51fc7bb81a11b9200c496e806910be21a43fc881908f6384c3f48e591cc60c8c19a8ed91e320c2414e861725d9398e330824d1cc63b64a3294909cc720c410086b701c2180c3ea822f1abd11ee40c847b2612396223dc3f907f649fc1908e70834339cca468f2304ea3c6423d8e58800f06840038e631f3d068670981a125ba3ae47558ed88343384c0d08e9f1db13ae619180e11d2f00d448340079d2e001c6e44e97a9b2146c7d740079d2e39643198627049a3ae446d88e3245a)))) (q (q (ReplayFast.packedGroup 6 0x1f041e08ba91762292c5db8557287e231c422828f173e2cbc204c73519e90a3e1fe8c6f113e4854027805f007a04a47938fd5297e0d54a14839106ba557c14743c19caa3c9c11783fd297e40d405893eb0fd61e9c3e08c6f0192227c6a392150896208c7ea804f00be004c311881d007a04a401582dd149a295452d855707821964303827106aa0e441ae828f829e4332058c823297e08bc1fe8e551e4e40d47ea804f00be004c311881d007600e463784532b1a183c64885410162072c94882050c9a0a3c16e8a4f149a295452d84c30e290a3e5d48bb114962edc0f3840909a20a4c147808526aa2bac5d785b103491936411881d009e08bc1b18457173a2e1416e8e728057208c1178e551e4e3f5481a8c6f07fa52fc027802b27d6324499084530162072c0e180c100be183c32480390076150494882050c4619341b18457193a523c145881d1ce2102474f464d8c9a2d5c5ac8b6716ca2d6c0998b608c9b0a24145881d0c9a20b67c78a54903b3ccc52c464d8c9a0b742048ba88c9b293c526881d1495188e3e792f308164a62102c7cd0ac630c2099c557103a2d341d481a315c900ae1178e551e4e3f54637945d297e013c21086df242a3f041028623026600ac7d546238c9a188c32c42059caa3c9c11783fd297e48547e090350fd61e9c3e78823040a0c0e5ab82ef96ca0dcc5a84205845e31bc90a8e551e4e0ff4a5f8fc1206a1fac3d387c10f9e3f54ac690dd05120a2c146820507ca401a102c36324ce0e2c80341339caa3c9c11783fd297e48547e090350fd61e9c3e087cf188e31bc36f8133067e563486e88230d4a0abc181814325520bbc146828b041e2cbc4bb90071fee0c7c0708219101e20c4102838307c90bbe0a1820f16b22d845ab8b6716ca085c2ab8813169a20b457282ef09a2053ca5691631a110c0e72a8f27045e0ff4a5f92151f8240d43f587a70f821f3cac690dd0c9a1b7c4118fd518de10842719267041e517491992f10cde0e2c1818621129a2d5c5b38b6516a218c47e94823845e39547938fd5206a31bca2e83fd297e013c21884211fbe1b7cac692151f8204cc3f587a7188e1ea43e387c10f9e208c89f86ad25e2243412387e722c6479416b8211152147965338a7514ca29bc51985571699458e0f59428904739547938fdf0dbe563411783fd297e48547e090350fd61e9c35687c725e21ea46238c6f1faa517409990dd044a013c2188421121a411489f92bd104544fe16c82e3184230b461481e7227d208e92187e722c6299c5328a6f0aae0ddc9928249904609228b1c2d72ac62aac559838b0aae572c1ae47eba42a3f047938fd50cda1faa8a4ca6705c630823f5cf271faa31bca2e83fd297e1faa7ead28b0dbe48d23f5c6df242a04cc7ea827107320e743f551199602441e1718a32a1bb4fac90a8fc117220324637945d297e013c21080391f55333e1e1800e9667003c5998ccea08b07d43e78379253117760f585dca06b39547ef8f272b1a40d427186aea06b013c21094bf045e3954793945d1fbe1b7c63792151f824dbc486805f0072569432682ad0ac209741c392a500761f043e786310a5e170c1f3500fa32643d419291b49fbf08bc7edd3eb2af13e062e181a498df31bc9f594a69cab08bc32d86412af251d49f580c90d424dac72a92a51f01395632d8e552932439272ac65b0c8251d4117957927d64dac7d780c917221a849d3860d1ca93f56a5f804f0842004c7d5c90d2a493e066f9927326093956a5f804f08422432688cd1106660be2688cd1120620c748104d1186360cd48594d09aa562e0c1d78b92921b04cc1fe890d03e6017492b889f029e01e472a937299234faca9782be959b07e494d4461ab0e118235fc6bf09b524361fe81f300ba076c07980792ab9237612c83e7055908be0278c9100be2b3411792bb156a52647ed422f959a013c648805f007a00ec01c802b1fce1904a3a890d0b2234249e986590c62237491182ad05522fec11786ad07060e2c6888f810482430c85192b920453e0681a91192572441a688c247048a2a947ea80cf211123760fa88dc9a133244486864128ea04a4793804f00be00f401d803908423ebca4c86510f8e159491181511a220aa2486cc912af23c9c486804f00be3424a1292229a131904a3a9579007a00e40098fe7297e0ab41548fab1a124ad43038fdb045e0e2c58d8380921b2b340278c9100be00f401c802b07ee09343a89223121a090413a82a91cca52046aed4a11c992b366488acd2932057c3e38bfb9e4e3572566c04f1922017c5fd8b7d14b22b341688b651fb62ed25fdcc9117f62fe495d92230f9e357635784e32af12fee0278c9100be00f401c8fdf17f6403c82290dd055a0f5c7c08d5d22922dc65d482d116e14526a4487b5086244fe2688fb69abb29345188a4b148a155c6ae5127a8fe124a86ecc911fbe013c02f8039007a057c154822f28fe183c24884e3164d411689f8a54a01f3f7c648900f02bd2fee648815f009e017c01e803b007207ac81382ad07520f847c090dd034a059482287cd288a2fec828c563294d41168228a5514a6165c8285045a27e41142cb8baf05a22dda86ecc9102be3f9c2ca905121ba449c89fcb7905a22ec2893c1eb0c8251d4593856325814376793804f00be0054a5f8a55148a29243e681b5148e) (ReplayFast.packedGroup 6 0x15344ef86fd14060d244ae44578b8e028c24a41a980c2281435089fb058e054c0ad815d127e27ac2e383d90351104e16380610b762812163c1f9126e018450287c11262108c2e08a412aaa1fac24689fb010227f426081e713ea2074163893f02b6166460f83a90ee61cfc4f583b313810b1e0fc82c680c3018449f85c300c224fc0fc955508260b1e05682c688270184051893e851f14d42b940618c9a07e44d083f50846104c50188230f560f0422b89fd00c20a3c48a8847279a260425081df126213bc9c244a180c2104c50187ab0c9a0f040fc89a107ea208c22b89fd051e2454423944905e61e240ac80b308461094404811b0eee27e409089df094227ec2d2858b0f2a4ca41b044a183f226841fa84131406208c3d5864d0782115c4fe828f0f1201840ac80b310121ddc4fc88d910f610842cd85730a6e14f42da856923c50a3e2e685d113f6546c4fb406188ae27f403089f9025233d2030c06103620a3c2098a030f560f040fc89a107ea19344118425084627ac44b89fb0b9a235c453898513e90186147864d084a108c4f5889713f6166c0ad841314061eac41181f913420fd41e085cd11b221ec2b98575111a1e2422b89fd016620243bb89f900c212823bbc11b19e90a3e21181f91342115c4fe842113ee0a3c2708a0109720b54498464d8846109439a864c88af0f042098a030f56208c0fc89a107ea108c21285cb03c616743bb85e1118e233c46c8abd0c990f060fc89a10842108c34186870d1e28041e089f6882702cc3d489fd0f5e104c4fd84570eef20744fa445788ae27e40fc89a107ea2fdc09089df0dfe4ca4a9440b383f226842108423016602dc49889f709ca12e2209c7a913fa10842118425112e16a42c593f30f2e072c25f89f713d60ee42ce81730e9a108421189c107ce1ff48d2849923590a3e21084230d2a139c25b41f98e2a0a3c3bb81f908262702152c0a50549104e3bb8715051e07e431189f7129227f46338715051e1ddc0fc893f084a108c209889713f6056c502894913fa1ebc1e481e30b36312c44580fd0da240142b5930c92931c5405e899526ae25224cac69709e5252638a828f0eee07e41f68981084624fc50283c90c4627dc210899488270a3c38a877703f224fc50283c90c4627dc01186190842108c1f38413129226041389387132b280433a91a7235e126427791b29293365438a44138e2a0a3c3bb81f913d6281449f862313ee008c30c842313fa1ff426084c914024e1c9c2827083f3186c01381f9181a0c3400f86132932342411f93212a6507e65669391017a0afc20981f9003e184c11f83791a120e2c206492d925a28a44a443c587920f144ca4acda9322fe2209c1f9004618641f582711dbe104a3bbc28f0e2a1ddc35092c307a6008c30c951f04e24e443d180bd27721f1487681f907fa009c30981712aca076a3bbc7150b761dda2d3c5a714811dde3bb8981051e24fc4fe81e308461704aaa8a41091a02044fd84c10b32056c4fa881d183e0f144e047778e2a108c052861f8b82124a147c715051e02843bb428f8e2a02f46e8828e8687108c05185c709250a3e38a828f06862602147c0bd00463954a1d861f1caa008c30c8acd051e0f441388bf927210a3e05e80231caa50ec0f6801f0c32184c209840d0f1e3b849c8828f04e139563098f1b06f202f495f878f26020afa147c3d1051d0e161c282f89a8f0d4c11f4d0983ea0de40938f4306b9341e3ce82ba99eb108421285630a8d28a65148a2e9923182c3098658969b182c30994990cb12c3e30586130cad28a62cc8a28960b43f48578317217d29062118425285925169ec87fd0d1924b6496859b0b3a289a496c9470b2e2512486c1290a8d214e37e8b049047108421286f10dde277c70e89f8903b10942ab8551140637cc4fc47eb89da554a3d4c1f728851df63e188528eef108c2e184928e8307dc2b64715803e005c02f46df8dca315a350c423084a1d02311c6a10c4519364f58733112e27ea324c43324d615443be46238842108c06484be8947128c17182cb1259128e49382d112a5115e2128df2889713c4246440982ca4fca163c93113020b1c4d043c189c612da1d7c0c90eed0a3e9029330845f128c93980f52489081637f835b0c8604ba099c15903c61ed42a995231196231c46488fd108a4a7c924817f062a0c8ca1540b186fa341a015d4bf045e0ff472a8f27206a04cc01587c70f4e1fac7ed402b845e04cc72a8f271faa31bca2e94bf009e108401580bd2642243490a402b805608bc09988231caa3c9c7ea903518de0ff4a5f804f00be00e401e80b1038607d40a481f703d6052c90b92150fd6499c3d387c1040a0a3c1f49562851f0e2cab1420584962d645b28a4116ae2d845728b670aae13441e18b0f219a0e2c5aa41338c923f04593921527d502c6027805f0026208c1178e551e4e3f5481a83fd297e02c409992912af904ce52094bf07fa3c9c7ea804f00be004c311803b007231bc5b38133040a2d82099cb5716ca2d647ea855728820a3c0e586df01922d6c099836308ae523a147c8d310b6231c422812907fa485c44f9215051e2d541aa942906ba2b941b181ae851f0ebc20440b1a97e08bc1fe8e551e4e40d47ea804f00be004c311803d007200ac4118c6f103a02c49f580c90fd6351c44f87a70f52)) (q (ReplayFast.packedGroup 6 0x103e3178037048e496a1e6c21508e601ac21090e308b243bc2a6848b1fca43e4018860b0c2610bca5088690d4a1fb432992d529320ba403042338b9e17342814215a1b2103c10a8313063e15d210ad0d90a6e10948e8840f01ce1aec86c81ff0846472421091c700d6105c10a91290436203c44c8fc309fe10e421d846b0c05085610a91d7081e0bcc21091c70c16184c0a19187079a436489190970a2208ca10ac42523a2103c17990d90846472421091c700d6182c20b86130c5a0c8427c906d0286461c25c8215079a425a25cc42523a20bcc3058613101e20c46a58341079a448a207d0d9084a474421191c90842471c035841722d212e48eb84f9081e0cb42ba440f882e01ac21091c70846472421291d121b245a425c91d709f21ad431681ff0c36009c185830d1c3a0e0c4e68439105244f430d9169004e0c341c5919f20da15d40a1840e89f31ad431681ff00661f6c071880f1032226427f8501087210ec406846b88d61f5225cc4730a4a41b486c912900d6186c013860b0842108c212830b061a387444b84b929fa13e4195837d230d13e62128423112e47448e48421238e105c4e789cd09f210e48ea81ff0c521984a1a821a897343640ff842523a2108c8e48421238e11cc03584170eda467c8ea83310c5219844e789cd043613e421c94348467011c31d8233067e0d04904916888e7005c00f847300bd129e31794b088e701ac2108423019a11cc86c90eb21c6116487780d91fca00c403480870fda21a42a6954c88e701ac30586130842129c23986570cb21f1ca2b8d6121da214c03085350ae225944b084b9098607a43de912a8ae30dc46ef4535884235848e382470971129e21281430a5111ce30586130846461c8c680370cae1a94a50919882130424043443f86660cc484043df999e2cca1e2d49900c101ae32683c500d6186c0138023084610941ef874d0b8214a429380fd0ed2050c09e8493091a036494c941b00c20f5c18689c7087e461c1899168887f5514a72837110c614d48cc926f246d0f7e30d860b084a10fc294852701fa1b4437587a9094e284450583a91282078c21184250b3a1ebc2f7858923a647e48f58ff10bc21ae4239850111924a7c1ef44a7927a377c4ee89d50b3a474a21fc3a90c36182c21285a90b6a15c4375852b01fa050c21f893d13ba273c4ea87af272a4a84a91443f8c36009c211843f065a0c4c8bb91ed23ae0c34a7283830716217c253914e887f186c01384230d42461c18694e507060e2c42f922d087d15c62da85a90752186c0138423084a19948e491d10d461b44292906d0ae20c7c19591690ae6461a2b8c93d13ba273c4ea85710bdd1a8e21291d70a56050c8c3832d138d199630d802708461094aa294e51bbe217c91686650a56050c351830d06160e0c1c582f7087e4ca41b881f88d47007c3099305047e1a84121832d22591a868aa83212335199629286650d420c4c18f872720ad1a86826832b0e4e4552332c61b004e108c186830b07060e2c1be843f065641d496d903e887f463496d9136878b01ac30d860b078a467ca72885f10d2218c44c881924de37f421f864d0cca1bac3d486a10a4a4194195872722f91a8621291b7084646ac01391bb299e24b48ae925d0b15199621191ab233e1d3491b91bc8c9b10942e185df822a14a221fd1bf233e37f419687db22fa050c83243c580d60f144e385c106660c942ef8525087d177e19883250c1654ac986905708131c9ca7e43c5938e1024035861b0c16008c30c861308460c94198857529ca217c91685df12720f141d983bd0d4207e4030898904de54644c5859923d64b6c8a545df88461c5405284928aeb461c0a1906c8ae70df41854535884615ca204c06b084614d420491c929ca21a440c8dfd064a0cc42b9d18d028641d229ac42523a2539443488191bfa0c941989195028641f2204c06b0b86102221fc14323351026204938b23a6539443488191bfa0c941989197028641fa207c40128a60182035c06b087e433421190eb21b2186c30590f90cc249643a6875521f61bac393840f217910fe86690d9006a40b40a1813d217a103429a406b80d6427486c8027003e008c00b843f00623f941508982887f01ac84e842121c6109487b842321d643640118619082e15cc150892104de09c431188970716261c4c490ad08d2119c21f4573884643ac7f2806921b210a443487ed010e033442f922f1e8e124c87c85b529423ce4352849709e901ae21190eb00d619942b988270aea095221fc0e70852217c91788990faa11c421f8da28aeb0abc1589329211515ce86c8867084e153631390f88a6f18a48ea440f8752100403087cb081d14d620080608973258c2198960894f48b496d44a18a561db429444578f924eca209c52509250f06305801704410d0e3178216858f4a2421641a98f2a1e2c397411b8c764c7a059c1290ac2151a030c1f90c1618643098421084a26841fa8061140a0b1c20989fd13ea207422b8343127e078c05983c109ca1a840d484f113ee27ec50086a30b321ee4621925513f2046c2eb85470a9a1e543d0923a868701845028343058d115e20989fd13ea10841638423097227dc26181f9134202dc347881d0b96018450283f5084a1a840d4845713f624fc2cc81e30bbe231c44387e3094e046c21989f91c3a) (q (ReplayFast.packedGroup 6 0x82c3e581a906b61cbc1d089990dda1bf41d489ab132e4e54090941482df01844d787330f5e16640f188d3122622e42f185030eb623442a786d102de26e4977899682df11942608061135e1734106820904161f2c0d4835b0e5e0e9c4cc86ed0f3a072c1f987892466126c4d3406182de01821e2c4cf13450b7e34d82c0842b2964528855314a907e66b28b410b36356a0cbc0170e861d1c823415f8772336a035c1e303c2077c5594061841a082c3a483a6804f2ad40af401f8c5610b200bc01f002e324416f83c4803f009c0fc806a802f005c0cb8b0f0e2a324400f8613047e009c21084251ac24c845a68061059626944cd89a9042a26cc0f487bd0986179446588a71be649ac4d64215961a32420cbc01f002e184c11f896d12b21014493895f192210946f982152932258c4b280610c92065c4b04405a642254c4af84211ac225843478c91004e10946f98b0d12c622244b244038d1e22221e5c7c70795065e21186231c26128a011c2a1214d005e6488197004e007c0118619002e0df498282f7024e2c3c0fc806b00be09d499481f3270e02f413883971df10856648801f002e2c3402f419799220f1400b8197003e017a0fcc56b1921065e202840307fe07e46488027084a065c20b89b71be62c3410a896312c225941478952842b105c9948c9105ee0b2c10a44179922182c30986572ad6182c309841683f332444af851103f24ca417b89e106ce271a288c371138d140e3d785e08a0313c426c44f990be497a25cc73f07ae4c2a257d1e90eaa46a2235c36f248d04ce1d98599026511a63da952288af407c81d8321208104261e8810886770efc1b988b685a7149c0a3852c851f1a3c62141978842188c6b089b682a711a43ea40278a9e11ac0cb854f084a0b4c0a984f908ae251c29385290a061b4407e89d5145e0f241478a2b004e24b4513833b1002244423983c48677056c3e384b902fe01840ef837f21da24d2013c1530a9e065c27c84570a0628bc169894713aa0f24212852901fa149c368861b004e108c44b89ef061a4c144f282f52892212441c833b06ce2592147c1530a9e065c27c84570a0628bc4ea853705a6251c25785cf0c36009c21184250a6a1eb414788970b1627bc1868731260a279437b935e851f054c2a7819709f2115c2818a2f0f5a14d4169894713aa0f2421285270da214dc25785cf125a289c0ad873325c22444485887b051e23520a9c5db141e12bc2a882d31282054c1d48501053601841de850313b9054e2578551032e153c21281530a06149c29486d101fa28442cc81e30f5e3fc2281c1970a9e1b7a0a9c50302a61ef41e24503832e153c62b41538dca12bc2a881970a9e1094294850302a616745084503895e1544504415381fa1b442118425112e4fcc2c594cd02a61cc4982950b0ff6200442289110eb627744f9940313d112be16981970a9e108c21289430a4e14a436880fd139a12bc50e81e309f21b94511859d0f5e0f247f88a19112e27b4a668bcf260a0bd44f144f9941e12be212854f032e149c30d860b03ee15b42db86ea85a7065c2a784250bbd065e2a685b509f2283c1699499032e12bc245956b241912be2a685b505a6065c27c8a0f2932186c30586190c26122c052956b2792262a0cbc2d30b6a13e450781970aa252640308503095e1304ab589a50596257a281c9c706e2257a257c59500c21ef40f485e311a6216c4e3891d1a9a36ec2e28a1085a713e42da8a0f032e0b4c2a88a0d078a0b944af42d38b6a13e45078a2b12ca52641728060832f0b4c0cb80612932283a169c19700c248442a641978a9a02042ca854f139a12bc50e87bd032e28841b982d31286164c6e1857114450b4e30d860b033a17142884197895e28744e6854d0b2a153c30d8027032e0b4c18589e30b120eac1de89ed1a46250a169c54f06fa3cb20cbca1d139a165430d80270846109451183bf05a6284c2c489e3260a0c3444b8a19032e140c4a14197833a065c058458985a6284c1b28a0709862472257c9cd0a9a16242a680810b2a153c51087b706e612bc2df85a712864bd450c44af944215340408595144612bc2c9c3bf0daa0dcc3db8423084a07846e1850b02a6056c398859314311626245810a8aeb07ac0d18573839205422b8c15b0b5628622a6cb0f003e005c211912f00bd14061d483c30a0114de1f783f503f226ca29ac6850d0e285c31189b28a231bac98642d38c4626b421185111266384c1698a1e8a23188c16889ac8a07140c2618a068a070f0c3de81e302b6312c2f180fd11924c3447886d108e5140614d806089f3153c23544b983c2056c0bf44af8b72250a239c7330f621d6a235c421084a243221dc1cf0f4d10e6123824521150f3631784ae86b71bfc1ad43c188b21264760887d1e7108561b5899a8213058c1cf406b878201ac10a83cd0212007c00b842100be10e48c58fff08b249d221cc1430c16184c21286590e4e14aa084c21500d6007c3058613002e11ac22c8109087243ba084c06b042a11ac22c8423021210ec8f34109842a18bc018801f002e01a402f80cd021111ae10a8031003e005c210842323ba01a42358087019a017a235c2150842438c31783cd23161fb4434954f028641c221dc01f0c16184c00b843980be105e2788656879b0f3410a8423081e43aa1e6c215079a) (ReplayFast.packedGroup 6 0x397229cc1e90aa61bbc3ff449d8a66126429c849d116a15da46cce5d29aa378a46bc1d5038e1c94393815091a3006402f48c985261aa245ccfad066e395a45bc8a91c4e378c1908df091535414773831f1cdd225e0bc8f16911f14bca54852691171ad435b88899e7a52d476645858b821b94987457f8afe1612443c78b0f2a3a4a43ec6650fd51bde37b8c5490f7442c19b904e90a70b441718b78909f030c06386a08fbb18ac3a987dd11fd1026318840890932c942cd8cf890731834a4c8061055e20e2423c3372085210e37e872e9083139c420457383d64e6c08a857290831f34926483f8a0a151a41cc839124a0b2c497483980c20abc166892490531f3462441f1839a07140f8405780ae54b2310c6210349209e0f680a30b861e240d2482380fa19bc137481d903a2dd2410d0d30646429240ec2d114a120361d381db05664d1230ac0a31a09183630a860d0cb1202632881970ace05c21cac39507cd07062d1855d0be20704a0848038c8608242dc48018c86195a247c5c302ca0f1423b80a9091d1ffe1b988a91a99005e00b8efc8dbb005c36e47eb802e4fd22b7c0170add1f8e00b884e8fb7005c6bf45e9802e17a2380c0170e0104c600b81308acf005c2b347cb802e223a3d6c0172ab91ea600b95708f13005c4104777802e4f9a3a4c0172aad058600b81608e8f005c9d74715802e411a34ec0170d391b7e00b95128d9f005c36746d7802e4f7a369c01728951b2600b8cfe8d73005ca2646a3802e4f0a350c01728391a1e00b93ba8d0b005c9414665802e4b9a326c017255d188e00b93128c43005c9ce409d802e027230ec017262d186e00b891e8c33005c95b4613802e4a72305c017243517ce00b92188bcb005c90e4029802e00a22f0c0170c4116be2d7920a8bbf005c1fe9537162a506a2edc6a7294116fe7ec8fe88af71b242bd85128b73005c928866d0bd116de145828d201516be145828d20350ec61d884908877073421d45ad841a082475c4109878604221e0c627078111ae378846a87bf0ffc1ef45a7875234422c9c73d0b5d162601b8dea880715442014343806e0d0a2b8c7bd25450e3607a838c8adb00bc6c8454d8c56553229bc5d3188d14d627385f2804701c4011451180a6382a286c0531e69140e0298f948947014c729449b80a63702239c0531f3110960298f708847014c7c5442180a63e6a20bc0531eb110460298f90880b005c157806126550f1e0f18c4a837715540dd43c58b521432147c551051d0eae1d58b3a876312542d88482840f02fc919417d82fa4f5410343a18f5e4e221cfc3ab06ca39021b4c1650b5a4e6a1adc36906b627fc03082af286d0da603082af12b50d6e1658060840f50e417a417d840e05f410582a705eb550c030417d841a082c1d8817d078e252c17a83a10f160da217ac3b102fa0f1c030839f1296089c106820912fa0d6c4bc82f522110e7e1d889d902fa0e7c1e243c7878e0ec44ec817d00c225a4161898e878f0b2403043c580c2279c164897a876f07bc9a843b1a87224a4030439f841a08245d0436980c2187410682070c1a08244c981f5053610444c886eb12f20de436a897b044e443488f8319211d0d6e1ad8979137e0edc4ed435b86b60ed41e3897c86b7264c1d889f0868f04a4ad3406180c20ce6104820b25160a9217cd57507c50a9630686150cad0a0685590bb062a40aa0bfc0a307c50186030899f02fe25d416b8950845309dc6424211929e43420bfc061133e28b4052892b05c625420b7c0a5145904262cd847280c30834104806117422662030d49902de01844ce820d040e082c4dc8109132e0bd40da836922a244c485189bb07ba455c1418974821326e40fa816f021201844ce8363132e25440da89bb02fe26d46f2897504220ce20bfc6a52aa10426084816f80c226744cb83b3076a05bc4dd417d840e082c1524109932e05f44dd86d513720dfc4cb817d13761b544dc8109127607bc3688061133a0834103820906b647fc4cc83db05ea25d4aa489b50cea455c19690b082fb04240b7d2c51275042608489bb0f8a07d494c817d021226ec4cb81f502de01844ce83791332254417a817f042225d46f2955082ff08341038143204105f60b789b9021226ec4cb86d70da601844ce8923041a081c104820b01fa03fc19b810106460cbc8528b7b210a428c1ee837912ea2664114895082df0834103899702de0cdc191832f06fe428a0b7c1091376439c4d8816f0b2a16644d7873d24d225d40f1899700c226740ac820d040e0824105837f05ee15ac77d89990dda1bf417a89ab024205fc898834721462104140817c82ff0834103832d215a15444d1416f821226ec87389b103c61b444cb8061133a05641068207041205fc3ff87fb107e21141bf82f71df6266437e9405135626bc64f85ab065a2c12084d49913721b544cb4061841a082c084893b0c3a18344cb806126360e7c1d089bb037e1e2c1e4841102de050c17c837f0dd50be6106820705f2434a0b7c9970daa0dfc4dc4061932e0184ab389b080c30f4c4dd83a9041a082c084893b00c226bc1e286d10daa26e42b5837f080a05ba1e2c3d313761ebc106820b021224ec0f18061135e1ccc2cd83cf12ea0ea40ad85ef082e055c44589b9010a24ac1e583c51369105e2ab89a2880b210c401820d0412)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x38c10c8eed065653aca9e87f51d02205412193e31e99040e9b28103039e18bc40883cd10d21fe40fc87250c62145c10c81d50f3e4c6470a835f112e53ac06f830b1dad073e0fc85171cae378c07181070fea2194405410382064d940e781f90e4a18c410c88a31c6e378c18a8e3329fa1d34734862711ea23fc431926f0cfe19dc13a86a5116a09f471748b583f21c94318859525ae0e2c249931d2a2d228e0fc87250c6208640ea879f0c5e2044431926f11c60cac18f8ec329fa1b0c3a68f01114622d475448e383f21c94318821903aa1e7c6fa83131be253f4361874d1c42228c6f688b587160c24a9e835e91470a0c48241cf8432073c447c88f114637d41928dfa91470cac1988ee8911f38dc6f183271c7d073e2ca81c7039e069c2eb85d9111e378ca7c8b1d164210cc58f488f83f2145c10c862f10220f3443487f9111e37d4121953d1bd1225e6fa82431bd1223ea75810501c6225a405c42f11fe18bc734410383f252fc10c8ef11e56202c725888f0a46145c7028f5f006a038c45188690ff2041c081832702ee3c449108db8914752fc702803511fe3daa447d4bf1e56086477885951ede223c2968e05296a0cbc63d8ece911f05140fc480b83f252fc79582191de218bc01b842f10d2206440594fb079a381419685231edd202e10c81f9297e3bc42ca81d50bae1e7c2ea82431d0a54f49b5835d028a52ba3ccc5d70bb21142214c317062639ba0fcc2190f3e0754451835f038e05449b2842903f2397421c89131f760cb431683cd1e8107e62148219038e07540a89365114652fc3c8879f03f23a147258f6b048a0a343cc872f116a3dbc3a9880a8f33392c28e892d2a8a3caa0fcc791085208640e381d502a24d9494c879f11460d7c2ca879903f21dbc372888f193907e610c81c703aa054408a879f06be1e442e985d70baa07e4447872f167a202c5ce8848911f116c28e920912423912214c219038e07540a89365022a223c35294bf03b2073c77c8ef11c6e3c04146893104323c043a6867d11c63bb4433803708b610a2498c21903f2116c776492f855a0aa413083e6911f4d944474913a412244a496c2190f3e07541af85950a5248244968e4b08b63912496c2190f3e07541af89211e5624b476749218bae116c7408ecd1e7a0d0418985331979244e7a0892d1db5223e45181d90f460afc3c881c704324a64a5f888f0f3e196ca278c9b1242244c12282411c6d24862e98d3b0bae17547cf859712422f442a88f62925b18bc18983cc9147190c104888f04321e443cf865726321cbc2f488a309e2568c10c85950f4607640ea85d70f3e17540088015047e08f4a80835d246a0994a6648a38c86223c4518656925739741958e16911f18c44474929a50e3d7a169c2d31e4a0c647734927aa6e00a210cc1430431223e2ca8609111d08660a782190b2a14bc491c6430c621c9c32c444ba97a120a10cc14f04321c9c2ca85d70baa17640a193d30cb6540400a80210036017c241844a9243175c2ea85d9178e10cc5e848b98b2e2bc2450d4cd034920ce29987e0889f38ac7348e4b1c8a368472b8e5d25ba14cca6d41f98ba617540fc8b3f0b32165c5a242d386420ccc76342218baa175c45b92871172384210cc5d70bb2086411094a71edd088610c82210bae1764a538f2a844308642eb85d904421d4ca538f6a8443113c316881110ca239c10c859504420b4c2eb85d9296a529c76742218c5a0c8473e4219889e08642ca841b114208843168921028e38046f4852d102218ec27b94b510661adc6f8492188361654293888f09ee52d435889210c763a747408e75006e0c843ee49218c5a07fc41988111e9a3b3419086db11de180c330866311b33cc496b8eae906718b40ff885f10ca180c47386db06422494330866310264b5c753422184420864227841b03fe16547518e271f8e3d4c31d93c51022217c0a3888f0d6220ca450c2191142050c71348a184321d4c0a18e209067180c33086632a0d202e40585d30bae359c6c285511b19202e2eb880b0aae154c6ac480b8ba6175c6c185551ac9113e10c822106c639bc7158e691bc61894491820111ea20cc728844f083a202c43394bf1c963914213845b11b120ce7378e690ea6248c31292d71c5e20cca598e4a906723d4100841b0c7609f44124219844208647378e2b1cd2189410088f5114220cc72894b31c96106c31d880b10ce497c72248339cde22841008e69089e20ca450c6b50d6e18de4908e56889f175c2ec86370c76113c7254833883a23d473786251016180c45088ef1066246c72b94b5115123d633086631ca24b5c7174219843218a43168fc6843303f411082191f8e23d4a5a88b7051a52d477380e1006651c247ac0fd0b2a14b210cc0fd0b2a086427b852c84330cdc01982191d1e3a74a5a8e750d6e246c47a88191d49086612082189027175c2ea8ed1250e3dd210cc3370066086440a881311ce49bc4938753124a038471449278db6180435b8925051a19fa492c5d70baa3b8c9438fa6879b20449da83cc92471ac435a94a91cad2486a5a8e32923f3a5c92f4221a61218cc2ca85d70baa17641108013002a0104a80872d27a6508248acd970799244e4008e79048e38aa488c26507c5242e7688ed509323b3a45ac5950f321e443b747ff82861cba2bbcdcd0516) (ReplayFast.packedGroup 6 0x4ea20aec3c31239054e016845b039e53fa082d28d24f900b60e787a30f22174c2ec810519c633740168f3709921abc672402da6ca04140e78897005a3cc496b8bbd05523012016c8971b6a00b47a993651c8a18b408281cf0bb23374a5f8f2b0bae337c21e89c30baa338410c888b08ce180c407927f1e9904160828f41297e3cac0a7815308663bb49b28e45039e17641238b8882a70414a5f8f2b063617642eb81cf19d6130c3c881c708c621e446685712532334a082c02d039e1e442eb879f0bb2153c08294a71e560c6c9b285510aae39140ee872f06fa2e2c9b582411d01041e30886090cad04160e785d30bae0414671855319bd04162a7802d039e1e443cf81050e5e0772082c02d0a9e054c2ec85d7294e3cac7a9888b1b1e073c2ea8363028614ac70084f7111233840ee8cdf19ba0dfc9b28cd11c8a041c3de80e1039e040c2e488ef11e620c496982ff020a05741d68737093a24720a9c1cf29d1041e31686d8805b040c44e81d5038e00b4214854f0a4a0542016c14f1e82050c70094671c8a073c081889d0a323cf407194eb0fe6226401981ff005a36d44478f31083e175c2ec95791e5614cc27e8ceb0442054a016c103113a146479e85251c02038c016851f1152107c0e781d5038e054408394670fe6391444c81ff0faa088602284290206227428c8f3d0bb255e47959503008e0882454c06900ce2362451c1cf1b0221a440c828b1bf9225e081848b1139223e0818489113921c616d82d909b51f7e2eb85d529c51f76081889d1cae146c6f1479999c6154c0ee467f8c5619fa2edc1cf26810c6e0e785d30bae1764676843319e50c665c38cd105c62a4a0e7d365039d086620c841b1e55073e0e7814f04310886766946f1d01073e11081cf063614aa0e7c1cf020622743b687df0431073e9b28219029e073c2ed8e5c839f0c649b281cf0bb255e4110879900660cc478b8f111e16116c419862f058d1e6672b8e4b1cd2391422d88330c4e00d4163431984324d940e794f7069639ec71541cf8632040c44e85250bb255e410c814f26ca08840e78de31c2e38147088df11c02116c01b862f085a217c4358833069637a22edc3190206227428f85251e3a0cc470b44298206227428f8f40863310a49b28e6f1e4a0cc42ed8fbb039e3b9c18c82190bb23d4c01b95791ede116ca19885f10d620cc1a58ea28bb7389c0a38218885310a49b28e3f066e0c6c6fd4429a6ca0ccc19a831b1bc50d2e321834b26010c6e0a1821886334d941108e571f5a0ccc78b42218206227427b85190a360882169d4b51dcd086621482191e0a0b4c7748333066a38dc9848df485a70b4c08185c111390b4e2148f0126ca38dc1698ea904ee1e440e392990206227410c8f05066e37d40cf83ed05523bb42458489006e3bdc2ed8ef285a710a410c8f0526ca38dc19b8df5039e3b0c1c594cb0c221e7c0ea940106be040c44e819f01da1e8c3c881c725320f8c01d804d0d924eb210cc1d5038e1f744058150839f073c18d8319063a0b4c10c8e2685a7519c08187991139073e17981cf06460b4ca7b94671e490b4e0e7831f08520b4c9b28e369017040c28f889c85a7073c9b280fd05e6040c405889c839f0bcc2148103113a0b4c0e78df526ca202e45b876d0fbf1c9c358c6311c2a1baa0e7c4290d62050c0e7470d8fbe022a358c32102062274292842902863c12169cdfb0d620b4c9848e3e8d631f746fd4429a6ca10a4081889d0d62147c495854f06c607540e381510d631f74214c3630f22071c94c880b06c610a41b883750f3e1e440a2872f0d62174c2eb8d35205234f2214c103113a1c3440585210e1a202c081889d10e239bc214932d0a36395c1b187910bae1e7c358872f0a661c3c722845b1aad21c6386880b0206227428d842906c61e442eb81c7065a3eb4a6888490d6214cc7a9862f006e116c21688651162156c1b9929917592126081852111391c36081889d0a3e1c323ccc5251bc51c361b181d5038e1f740a8442986c6040c44e81d50f3e08941af842910161464438870d06560c4c70b8e111be21b0c185801b1c021e6431780371c0a116c16388328e1b0d8c3cf81d5044a0d7c2148871111e040c44e880b0eda146472e8e571bc60c5471986c30616006c72286310f3253f4725870d109121c6081889d0a3e202e4058e6f065e378a405c32b065a389a214c103113a14843ee86b106c61e7c0ea822506be1f742148103113a146c4058e571cde1c3c72285d92af2392c424c45b106621c4972480b865a0c947738f2528020e2c75f82771ea6551422d94bf1edd1f76081852511391ac67dd832d1cb919fe191933483f34d94734410383f205140814677909216742cb8b2284334c2473741cfa61238da081c595020614b4a5a8677039e08649b288a88433073c01a94b504323b9c33f842f0c5e4d94737467f81c2241a10cc035296a175c2ea8c7b123e037c28986b10fba3b8a0e7c1d504321e7ca5a835d26d637d47138df11bd218ac18b83410cfe20440e7467f8d6e175c2ea885f10ca20c44738d5f0db2037c3868e150a2519de10c8595020614b4a5a8eed1c023d4c766832f01c21adc33b810725a623cc48d8f4c8207040c33f86779c0200cc33b467f806a00dc0e7d3651bc5040e08181cf0cef4d9472241cf820638040fc85171e7a)) (q (ReplayFast.packedGroup 6 0x49c1be930502061b7c23383550da6186603c81708c0701e408145ef8e6a0ee42f745df89e24dfa2edcb9d170207741b68b84805b00b44064057805a015a2ecc02d1005175e01686208b7300b42dc45d5805a33c22e9c02d0bbd17260168eea8aef00b441d4571805a458a205c02d0815005e016801686ab00b41aa44db805a48e224ec02d24a509ae016826a861f00b41874471805a325a22ac02d08a9119e01687ba889f00b4ac44445805a549a21ec02d2ad905860168160885300b4ac7441f805a34b21e6c02d0d890f0601686bc863700b49bb42ff805a566217ec02d24c10b6e01691fc85a700b4a9d42b7805a4a42143c02d0d8d09ee0169428844300b434240f3805a03ca025c02d0095086601682b683f300b448741db805a4bfa0ecc02d256907560168618839f00b492841c7805a49b20cec02d24c503a601680e882a700b43d34103805a076a066c2cb059a2aba043c7490e5d01a6016805708a500b62ec8103113a00b40348087019a0204018957902a606749b28de31c96146c4248459078210ac728844f10be4b5c0ff922d0c6a38ba0cec1f902a700b445180cd82a6223c0ea821900d200b42ec9579019a116422f81451ec503362ec95790206227444781d50432146c01680370072073c3d193b72866217c41880cd1ebe09047428209009a4dac0ff833f1a96067476740cd83aa00b401b943310be20c443581cf276e040c44e888f0432146c0668f7503b23a241218833038d0766081889d0a36223c7ba8039039e1e8c104804d26d607fc19f8d4b1da206760768926819b075401680372866217c43581cf281e01a4a6b80cd051a3a72066c069005a075401b94330932218444881cf281e09d444782190f4607640ff9235020622740ce803900d200b40e79241019a0b6c26d4219805a18bc0438069039e17647049579043238120eac087005a0754313862b1c4239a49a58fc683ab01a401685d92af2075422c827a83ab1764abc888f0072021c034802d039e1e8c0ea936b03fe0cfc1108e4b1ca2378c3ee84270932217c418922f1a9651f47198e2f01da01c43d6422183fe1e8c0ec92a7246907562ec95790442075413dd3651c9508869b28e2a83ab223c9b28069005a3944213928929ad054e0ea81531bad08661e68ddf1022116424c8861112221c20a9c02d00d213040e78ddf05060a1c6d44087839e00b401a808701c6054c72c40878bb255e40a9802d006a01a40e78103113a0884313842b10be48bc13d80870a323d7c7ba84990cc211c400692ce810f09ec016803502a60884215885f010e3e247d6821905a509ee016803502a601a4110842b10d21fb40438465111e0bf4a83827b1bb90bf644792d7005a00d40a98069044210ac43487ed0206227428c8eb304f6371a110c0870206227417f8fc68433038403480870bb255e47b7849902a6073c4358831245e535c1108ea304320bf217fc5191f4d088630085ff05fd086619f936a810f0864043831b1249021e016862b02a600d4216885f245e1764abc85d70baa021c10c82210636107c4478dac883f01a426085d70baa204ca3e890b093224a218dc02d02a619fa110c02d02a619fc11042ff88e200242224221843200b43158153006a10b44348819005a073c110828d1bf9088603484c104424b5c24892a70c6d0866016862b0431021e016862b02a600d4216886910321fa4043808100d213041108287a5ae1242110d3651c5d021e016862b02a600d4216886324de21a43f685d900d2174c0339279050e1a9404380cd157508660a985da838f3dec0a78ef282a700b401a8069039e175c2ea85d908b2117ca538f6310163dbc92f8c7b10d23b3c3fc928728aa3d7a034c1c702a601a413a9243112e08646eb828d1b410866034827524860a2c1498e6880d301a40e381539c1a040c44e81530a2a3e34071880b1f3a00b40e7891e838f21240a9406982a6040c44e8849101601a40e384851f09071e0a98849101601a444b802d0c4e071c01892dd10be21a4431922d0fda49bc10c88c12a0d086601681cf1bbe08649b288f4843300b444b81531092202c2ec8069038e4b74431926f10d21fb40e78ddf0062189c081889d0cf648ac35290cf090a033478a8e512906490c14e8eb0838f040c44e84851b7d01a644b802d039e071c6ef806903ab4d946d04069805a19cc03441c7912e00b46eb8e211f8e01a43f7925e80d300b40e78ddf00d200c42e985d9010e033427a86a5294207e20a9c1531f26225c0e38275248615da0e3c02d02a6073c6ef93651cb9054e3cf854f0f22040c44e802d0432116c0a985330442075428c82ff06361cbc28d81cf0f4607640e380b106fe2e1c9b58cd105960afc632431b805a040c44e8519039e175c2ea8e150a26037c96786270c563f1a17fc02d020622740ea85190a36225c0e785d31b36389c3ef80310d6e4acc2a98ce283ab0754708854f020622743c8879f0a4a1ffc0e785d30f3107562a781d50ba6175c0e380fd05fe235c0a8892328ce2eec74782411cad0bfe07e854f0a55088610c81530a663e3410c802d08b6040c44e85190a3652d47ce8ed50cfe383210cc02d020622742ec95791eb6225c6dc84851eae3dac03492dd005a189c01885d92af2073c2e9886910c61fb440c926f24fe392c9218275010e534c93e41ff809a) (ReplayFast.packedGroup 6 0x1d0a49ec7a103a6152a31cc7950c7124ee86c845921c504362f9810c84d704e40f6839104d51c062ce8b36872719b41c946398ce21c0a039c03900e61c042f280f30a910b2606b82750c710b0e03082c9058625a21c9c39304d9246e68b8d0f1236338a49cc795071e0d82383c7650e0d24de3818152926b1e541c7835c905b20b416b82d9156524ce1fe82bb246a0144492493180a208fa483c019120d24b686190a30646408a495c7bf05fd24a60f980bd00ba098a492c1db047d248e0f181df14a91d0e3a185e0920f004448347059c7a1c142f047bb9eee1eec53490fa923706d46b14789879a14b22bcc5790a751dae29d861e8e0f1dac0a9418b8722062c1f447038e0e1c0c2f04263855e01841fe8263072217cc08145d38cd6054a2dbc5b72b350a4e4bb8fc9052640ba1d3c153074e0a1c38540d781ae0a3613a9242842301d406542078c96351a0d1c7bf0ee104360b3810281af068c2e98275051a035c108810d00e205f43c4820718a11e260e589252835174e13a817d03460a3410880710566043449442dd92360b7213bc23f0f12182c081410d851a036406bc28d042201c40d1827504ee035c9f585d32836044c55d92170396170c086490780361eb22e9c1a301ae09d4144c0bd0511035e1468039042201c40d1817d04ea0acc15a804d0ba608440d182b5051a00e4038827501ae55ac321827d05234f4c13840d7851a035c0d1821100e200e415a87ad05664dac32d837d08cd09de13b90cb052243ca40fcd2b09862ab23fbc1cb0386069a108c277120e0842310c8e320550a36ab18277834609d43fb80bd04ee0a269908c53057d09de3fb828d05120a2c8038277234203648d9802b08b2469a13bc1a30fee0a34144827722760a2c80391a10c5e0ad405e807107fa00e402680d70f5a088407990672372248c123862123011fde146828904ee44ec1459007034609d4495911d0482468488e93eb055e55e48d383a50fee207a495c07102fa0acc494c2b51241249e3189318924b122c0864923a76e18841959180924300e402685d3a83607ac2e9491b85ae0b64555491383d6227a418d183066e414a16ecba905ba293213ec0bd01ae4c043d681670e6d09e641891b4821b00e40e18405021a069a114c74903a9081e01c941b0be615c20d1c229034609d4ab1827d04f20a4484f8e65040d09f61149563034609d471d90d104fa081c84a490784f20a4484f4897912e241a485c149026e107a351c149093304dc081422985160a3413b8289034609d489d8f21200e081e5f894e70c1e181c33681d90cb1068e13a82291046068c48990c90d4617b4485891b17e2539c06c82070c1e432c5938499218d246eab18913851a1a8c2f682750452208c0d1890b12262fc4a7380d9235e081c30791b3164e469c24cc499120d244e0d1957a920f4fe45d546fd865e434a114c1a3042208a40d1c28904f20a440d1909e83db052c09c8102834709d4411829103da10041448b2f1cca241c5f894e700e2181c33686a3122617b40d1959716de384c3e394571756054c17f93c90dfa2e545d684032719244e0f682890522241c35184db0345241e12281ff21191a8e13a92231afa55da0d1c1ed080217b40d195972abe1f043f941ed920e0a2414890c0834707b42f6817d0bb607fc48980d91236072c05c80bb0d46068a48dc3fb024e07b40be86d30205244e2f691fb0e0e1e3413a959700c61962487c0ed0051242e4838247048a07fc8434907a16a0a348c0415782b61ccc0ab4905907202bc47ac5f324ed0db6abf8c0118060db40ee48f3a7fa1dea477c2bb1055162e9328d530cb5159e2b3858a84270cac123821291cf1e343ce86ae91c70cac19790f48eaf1d643ab91f691b30b341718c6291af2a1c1658ab2919b0aa41c882ac918342e41209112916f042c55d48b5805e4b52454c7a10f261cba451c5e9010d22763e78e5a811f1bc4047489785ae0b0c64448918d221aba447d0bd0482445a445d0bb04824452367c6cf0d5d222632d8879a932009a438c2d116e92186122824721112126527843314a120ee53f8aab05962932419d32f153120c619b906090430cdc8df4813980a30242618c0690130a1c18544c9a3f60bdc31f8658803b006c00e80190c9e2022262c4c91026131467e4813899233bc2678cec902319ac241480da1e643c43ac90ca8b0b16140ea480b949a132c5dc48059a362aaa401c803100a35e42638ade900b13445674803958635442658d648fff0b341718c8a883b198420e86250d6a4a1493e47f38cb24f4c16983f904e51fbe8a18ff2832f0fe40cb81528fbf300c5a882e518151f761fb87cf05a51f560a9876f07f20f9a3ddcf77066e0c7c8bb47a7987630f46198c210a7230da3d1c7a306560c4c82547a3a0aa0c7c8a944c999ca33742648ce281f70374aa380fb0d711dee3bd8c3b1866154c61b479f82d6059c014479989e2286a3c8cca5098e13445e4422789d64932047c22706de023a39bc3fb024e040a37ac7b503ce3eda36cc1f3017a040a1c2c38510424092366c7cb0e2d1b1e2b093fe8d8b4c1c24844b58a0a12d235ec26302d64f3c91a4685871649ca33fc5d107e6155409088050de919ce2b08ccc8c6f015402881028c6b03e43668ec48c4343449a0831f069645822b2c6fd0aca1cba1aac0db01aa))) (q (q (ReplayFast.packedGroup 6 0xe9c99e862111820e342788788874f04e43cc860d1c2a017402d81f306be0d6447380d5020616bc07a830c871b116485b824122210d2603992430872016c3cc80a325f200b4322878d2a1d028e0158d6080e71e649e9860d1c2a490c990805b03e600b40a7814300e64be42db86550f9e27641bc895b01460d243dd81ad06120e34976838f121a1f741d343499812204c5f68c0503ba0d24600438f871e0c22051c05d03e600b43bd80a30d72102a32ac02d029e1e640f9805b00e6490c990879f0f4e1c7c32a47a7829e07cc02d8073026e24fc64c84f111cd1c7e278897f0e3e130c9ba479f805a053c3cc81f300b601cc97c877b27fe0e02039c60d017e384c6b084eb1f6607ec926878d0f2601ca3ccc02d04761e623c4c86111151c7e61182cb17e91afe1c78444887310e4447468186e20ddc0ee46718f6e1ec462e46558f4e30120b3c1670dad19162a788f285f30be41f64621a84e30b41b58c188b5f0fe42d745db8c4e3fbc33d41b38366176a0edc24d03b5176e8e0861c8b6f1e84003957911e5043601c810d005116be3cf81ec81f72ff407d457b8616550226fc54f0a5d113e22794170bc104b601a8fc8814704b405144678d2e5032205c40b121a227c07995c50dad102e02e889d081607b222ac749032d10ae1fc810285932e741644283a26a42d414191808853137c760440b80b61b4c3cf83e88807120c2c0849487271afc215427fa27209fc8c0427d807209f2074c5f3005203a40a843919276117422f90d4860b438486b4295852a400a16dc29705323fea16ccb8717520d945cb42d797162e045b48b8d08062e22164c5db03ba0ddc65d42938af614aa146c63f0e150a2e03c827104de059c34b87ac844f1884471832d20f503ae0fa954880b31c0c9b940238c7e190c22a8023251500b601680592b66245a06bc1d10d020afa02cc0eb0f9e396c16480eb208a09d406b802d10720a341138fd703ea1f3c94c949917f2102c31f958b0f2a40641fb93d31c2a196445283910e1618c421482db07060e2c29885af0b6e0324062805905161a84149428b851a00d495c925f10be21ac16b845b0fc23fac145908485af3fd414590a88593089c146827501d652645fc87cf01ae0fdc0fa90451fae0e4c3ee815327a6385462288a5129d089e07581f507ee00b406b82750072568418d40eb851a00b441c80d704ea488c1fe8697044e193c3e3865105923f5c0ea82d70e3e136c18280eb214e31cc15981eb0c05075632887c70c9e1c840ea819707c90b5e146827501ae00b4911822705923f5c3e3864f0d2e0ff416b92170bb21cbc37f930085af070c0e880c502a200ec02f42c98d2e0ff416b82c90c8a25249b742d78d2e54dc68183fd0c8a119c16b936e844f0b640a7822685bb0d141c04227851a195480c8789005a0b742ab82271059195613a802d0caa488a16cc28d04ea035c01692230caa3f5c16c82b30ce20ff49e981ed114b01e4ac142d9805a09d4911828d01ae19544a68fd727a615041c59315005a176c16c8aa48ce30a3413a802d244619544a68789203219c438789270b5d225e01593ff26d51e2601682751e661f9a338c27501ae00b491183fd2b0a485c0e181d102a200ec18d46558d2e20e4a9b86451242485a322c0c51a9d119e01c890488170ff420580130032008444987ea872309c42a086432b150d16a0c9216860b0ff415f82bb09b6030485342c987fa251c15d42c5914a10cc0d8912a85871584385826b87821e22113c7cd03ee30c204fc6710bc100b613580bd07fa00b413a92431fae089c04f82c318a60afc321930106aa4d3a135c02d04ea490c7eb8227013e035cacb839307ee0b1493242278cb6027e04f822709e255aa113c09f2642190c9c380bd07fa035c13a81f318e64f4c02e86d904c6087603c8270814714242a3409f805a035c13a809f0ca21f1c11381f329322c349e4938d112e130c10e821f1fae03540158347014615442199019028a09ac115828b1c8d08760168275043e4ef204fc02d01ae09d45fc81f327a6385404f86ad248603547eb839304da0e441fc815305a6227c39b870a813f00b413a934f2486254a016c02d2932027c32d417f8bc20c1435c409f84ea00b4a4c8958805b07cc04f827501ae05fcacb895f07fa2fe432a86452722545c321868100460e441c5802c82ff07cc04f80d704ea05fc1fe80bd270e1a5c214807108ce0e44148417f84ea0bd404f821d01ae0b243e38b0d0e424e3411393c9112e130c1a2819702fd0d1613a86ab17e20d12164c27517f21404164495f98a6119e1fe939105af008c0ec42c598a6076212fd319288d027e2c580d704ea027c12f81f3017a00e432d8c53057e54dc3d6864308ce4c0212fc1f3017a0ff49c393210d2e190c63981030a02062a051c0a305ae3232075c64f032e07541f440a396ea0b145d6409fab2e09d417a80d70146024c278809f0dae03b407583ed07c61f0444894e72ae9027eacb84f10126028c04f827524860bd404080d703e617cc0a880d30dae097c11581ed02ce13641f4495d8c5618bc9e290fe92b718c41e086ea92b32fe427888ec92a731147eb495187820f34295494f913e1c2a4a4c02300e2328426d49478046136a12fc3e317e2097a4a1c79d0f1e1cba4a0c7db045603ca49fc641282d1d0e1fc8153038e) (ReplayFast.packedGroup 6 0x260e4c19152873f2d5c5a98b51073e2d52170c2e114b10af615e82889017202c5df45b9841616e24c8c7950df2027a4c7cb8b03ba154c5c64681928618c462643498d020d24601498b8d1a1d12452d52327da4e4a063c4bd018e4ea223ec617090a11f4452498985a617824bdc70306bd1136321844c85b700640b88636852f18cc400412f825e4bda142c285052e424a13fc27f21810a5616d897b052a430216dc97b05b635224c3d0990a95143e2d4850e86670ccc8bd4983a3260c8485d498180c62a4a2a3d257242a15142a3864b213125fe3188800906320c485a497d81e20c324bdcffb216a0a648c0496192f634941e48b3488af115c4b0831f066e44ca4bdc3bf077a2d124bcc5c1092925de19992aa84f309e486545a7a4e60e1216fc60f26020b7a177c47f05dd0e162d3838492eb06640c7810292a714bc4a9852a92971d8c1694061805a0182144c0630512055231cc79d0c7113c61868c1308890186030894b059e263a078c0f109e125b68729217244525963ca8aca92c72e5c7df8bc292c32dec850495f99f234045928ccb02b6275c9ac4959863e0cdc88640a381461eea49dc93b1f41237646e82a888572244ab040f581ea03c4215830892a715f4289494f805a253a49dc93b05ca0b3c631494f848e55124a6c2a9055a0f5ca3f482390460f3ca3f45d38cce174a1dbc3db076d2526303938e90232044a9882fe928f42ec1138ddf23090c7618e8333215524ee66b82cb18d9249617f8924926f24dc5c78a4505aa2da249bc937059a0b9c636493795360b3c53b49278e8e0c3248bc037122d24861fd89368d8b183c30386c49237183c3038656825b00c40964917805e00cc7e749058a321252468c5b50a5d15e624885790929230646888c091e70b545b548e391c60b3c1738a8c91c72b8c1668cb691a3234416782e71515234665a82cd15c1230676c8be6914b144c29348958cca0afa448d461009a4bdc05e82bc911f19842ed41978f8e065a247c4e3091d05860f581608fd700b4a4d43c582de0f120c5c2a103151bd626886f48fc751743f5461b8c0e1f8a2efc3390c350bc601682f0871b177c1c6438f8d960e3a3a2c1e3252d12d63a284b48d7b030435e46d987fa1b622c4c02d0b1105be0b7883883b708940ed488b8f6a3eda238c3fd08e106de01781b690c31c24a4b48598772504a11dc02d047520ee198833320b5027e0318839013d20b603a807905f9204e15084908d8b185c362427d911e09f2113c22728b5100e20184908f5f124424185a909291eb63e68a708f4f20ec16682e3190d1c7e00988d0860b0c1487747058e0a1c7c1df83c316491e7e5d6843317551e6635586ad08751dce8a687af1a89182e1ae8bf30c15097e12f8658803b1f1c355801d02a51d7e15482730e8f0aa41c582ac8e3f33541e48b388e0b2d2c69f83bd1a01142e3d5850a8da72fcc3a346b987ae49cc2504655879a1522310c3d704e513c607a810280c713c4052806288bb117431090ef062645ca310c391062645bc22c916888bb1174182831322ce116c8b6445d8722117c22e831322c9177e122824c89e34d9403182a909e2177c89788950b5214ea1c6c38d04991856010816b29bd18365da8b95173e2edc0da8b84889f04a49fe87a1089d17961aa8b1c8b772e645f28b8d17c606d45d1435586aa2d0a2dbccb318ee32c463581b5190114063d586d50e2513ce48d8d6489d7116c786415f82be33121d5c3ab1a250a3630b866d051a054a205c5e50a91027e30e809e879705f43bb872726150d565988b45036a2cb2177c52901e654020b7c16f00c50a4e149852e80e72c7466883c319d101be1ef928080c7018c0378d5300e600b45ab82ef00e600b40378d5316ae018c3de835485df2d8458682ee86ab0f2c17783fb005a01bc6a9807316ae07a44a587c705ee2d6420584eb16b656341a38b5d051e2d3c1aa9386881701343eb93a8879701cc016806f1aa62d5c0318b5306ca2d42031c4f108161f04016806f1aa601cc5ab850124262d6c1e58b5916ca07a426195bd00c61bc498c84c916a5102e039802d09e600b40398b5916ce14045b2806f1aa62d5c2058b508a0313c4016807316b22c345b087c700de493c5ad957909860d1cac0918884fb463c8c59187217a1164aa240db81b60354081406f89e201ba11ec70502a505fe3bb81d880df05fc0268225049a190c44993a9047a0df49c386972a8e01bc9e9827d2a2d05fe0bf84f1005a08ec26c43cb8b762d820bfc073005a05fc5b3802d00e627645a883cb16ca0de45a981b516aa0f44572836316b23164279d37116c105fe0bf836300e600b45a88b6716ae2d945ac840b0ebe2d82205c6d50aae305419d417f86c601cc01687c7161a2d845a88b6716ae07a46a68859119e2d640bf924f15ca2d6c26193d882ff1f1c016807309e21944448864f12964c846e88c4500ba050c369861502fe0f9211ecc7303e618dc36c823c874f1704145c7c10ee501ce016823b0a0201ca051c87508b62c62039c05d00b607cc03980a303fe4f4c4499387017a0a2c39b434986ea1a0461640a380e6119ca30805d00b61f1c32781ff112631cc9c386d905fe19b41454073805a08ec27992430f3200b40398d530692028c1fd824d0c420e361208e348147016c3cc80a325f2354c9219321005a)) (q (ReplayFast.packedGroup 6 0x5f407b81d1017202f436b85ed0176036c180815505560ab44a48272817703dc0e8807900fe05f405d80b90d4207cc0a8856b017e15842b480d5017a075c2f6806301f6055207bd36501ee01fc15640f780fe05f407b81f30e6e059c031865b07f64c14083897c81ef490c03c807f28a601fc02d817d01ee07341fe882d08550736031815481ef01fc0f981cd00ba27040be807902a2074c2f9817d00c6055435e82670cb617a437280f7259a1a7c0e741cd80f201fc4e081f300c600b40e68135021e082c08187930f4a0fe41c68809073d082e03f821c839b25dc3ef40f78b5211fc24940dd83e61cdc131847081b70d641ae864b275901fe06d8079138203742c5807e81bb016c0f981d10172054451686a080ff270406d807903e601fc1fe87a10f261e943cd81d302a20e5430f954b2562253203fc1f301ba036c51689c100ba016c07b807905fa227c07481cd00fe121417741cd8b820bbc30f416b8f460a0207dc06312f24e143d787d30c1e185c38585d281b703ec07b816b07f6049c06d835a82d705ac0e6805d00b603dc03c81f301ba2ff405c81510d421afc10582f8839b017407b81f300c6073406d8155067211c42f9892900fa187c1f4416b81ee018c09c816a86b725e41f641cd87f20f8a07bd36501ee03ee03c858a81ef551c27281cd03960724031835b02ce1b7c1f183e70ed60aa2079c3e306b616ba03cd365132a0ab4031959d01ee265409b8143145a0aa403c86d901e60f9c1fc874701f6036c48240f387ae1db48934079932a0aa45168143029e07cc0e581cd119a01e41f386d701e6128207bc14f0286265415480f70a5607cc06e80bf0af103de0a1814f0a562654154852f01ee04dc0f980d501b61e843c987a52902187c1ca40f7855223342be80f70c3126564ca80632b39265602d80630cb60df44498288843b05f40b3821d0511161e4ca8b8680f703dc03d444b8ad6196a03dc07b0b0e112a4eac5c30ae5273e04986a0939b082c10682f902f927062b589c085af0b5c5c348918e7e42420b5c6d902a903ee02e805b03e605ac07d816701b5087697b930111221b64307821c938f034c049849902d603cc0b8416b81a6107c086416782d6059a4e0c0630cb51dee016877a91bf166c2ce8bda912b2e945b682d5149120ee44a883a8967237c1a784b293572ac4559859715711c063808d388a1326ac246440b8042142420549bb847620ac1fe8152901326ec40449bf805a522a4b4d36f12620aea46cc8d903b925062e585cf0ba235aa02cd3ad00b24bda487c2cd192516de0ee85b70aa631a2477c0cd1505236654c8553152d225646c8eb49077291454882cb14ed20b641686a084230acc1084831864e532c8ff43918ca20e421c3c7cb070d208697e8326891f0ce444a42558f1609520b7c16f091d088e1e882228c370ce430d46bf841a243a22ac83900c625a2161c78d058504361fc810c804b00944a04277841209da146c669051900760e6801c87231f1c22a41578b36055a182c391060909563cb86be82f70c9c68691fe82f31bf40bd81791f95019e0338e7725c6095237ed05322fe05dc7fd4665847623ba194c66524690c9e4188821064e1bf4812432786520c9c8184831906220ec861833520450cce199900f06520cb48654333a01e0ccc85d43bb83ce0eea410c32b064a0cb483447058f661aa2078c0f1060d10fe382843f15f640b2382d06510424332039c70500e5069611881a48087010c6a18be8887710ec1c04337a0ba0cdc8d149bb87f20c1a4dcc25b080926de8ce84a721950e561f383f9072926ce3788fec91c7238c5bf8be905aa296a1cac103072a054a293c5271366144a1d5cb910756563430290de936b1f2c9fe49b3a3b214ba4cacbc515da2efa202c40505711c0e173870291e723cc5cd470396260b3457a43df85ce0b346574119932a0f7c55f82e51555044608c811088771c0c18e43df85ce0b8c69043ab972256342ef953905710d36202923480ff01fc1f3415f869a0d3c1cd843b0205003e0af800f07be0eaa0afc3df02be003a4d8d209035a14a24d7ca4d178213545df44cf89a2133c52b49ad8b864fc20c9c2792996064a18ed23d0701064e18e911a8313064c0c481028737040c1cd897c847b1e343ca879d047926ae07b94e092ef14ac0d68384869300c47f1431d863a449207ac0f5061509e613c897721ea0cd4815430386920c0a49fc93f0cf50166302860f0c22532c02c49a981d60b224d3d1fb059126963da956f0f6a1c424a5c94b1429268e4cb8a58934316a424940c380ae040c03480c30051267e38191fa92c3567c33e47058e0a13444b0460380ea180a054c0151fb9025e05480970be526760768444932708ec3574991933a1aba4c5c01b019603c24abc39913251bee37d899092ab2e4c5c18b8d12aa255c4c58ae884d7157c13593f6933b4934a984961947e4d9c51c407392c201ca4cdca4b14620f0c52d499980625272405c663293920164028d1e8f231e44405493fa4e210b245cc1c30f520692142c73f07c50a0e2ce88b884ff09fc14282828dc31b8437485e08f4f1e9c4cc487190e22eb232ac93f0bc21f2c32a499996e229324cbcbb505a22df2020c0412605044608886c8930f4ffc4c347e38d2e1f8a16dc01b05b526565268ba905d22f024c9c66d0e95) (q (ReplayFast.packedGroup 6 0x2564124434b817a30f4ad68c34867f52643e780eb00c6239c926889d028655e49fe8e1501a64d1c755431392c62e1a188c32d122905e60bc86fd200205d482c42b1a176129c8c24293855a18841544207899e26ba0c5c90700bd055601287a7004a00f4ad280d302a9041608282b082ab1f8c08c4105805a0554837810520f600ac839942308b207fc5ff954482ab41bc3178037020a41ecabc907308b2055483b842d10c649bc0168d2f21050556082907b20de55e48398459041e00b40aa82470482416c81c8149026e0d2c0ff936b1a121724a07838520de00dc317907b085a218c9378155048240e401690830d4e3ea449f867d2082197c3a682b30e6e062c2014105a0de041432d802500565264839811908b615ac840411b890a0eba082c0251c461ab4355802b020a4dacad2804d01a640c408d905b029e081c9ff829302a5046e837802d081d0416841906f0d4a40e408d9077020a0ac208dc6ab210641bc01590732072189c08d82b1a6ca40c208dc0250e3e18ec023802d1072090401b8343094a203c15782b11036410408d866f04e60cfc1c8831120b6053c840845b2a890c461b189a885af0c4c06d42c19066131c2688cec850307441ae893080db2434094854908a61e7403642698d360a02132c8f3148d098e01f930283af1f1c39741a990721a82091c025004d01be0a1838c800f009400383fd07ee009a003c1430f4a0514003806f007e22a41b3893d1b622eec981838c80df4d2c01281230e4e051401f8367127a02041888751000e0fec90487a503ae0e340d4806f097a0fec1fe87911dea3b4c18982d680df0fe41fb84c1022a1b9423d806f09d6161a0d4c793038a57240854123828a001c3c981c5007e048c1b3893d071a2eec618865a82470fec904824d044a1e841fb831c816320ec0318fa0814f012417e4097815a0ec204ac1eb004a0fe40b1856b022a02542b8815100960dfc3908097004a07ac0b183f9063600e481390e4812f20e40cb86950d2e1c7c06540958ad6045404a812303a2029c0f580b1004a04dc9b581a91286025c1e883d904c60b042bd86f907d1098e2b58115014e04dc04b83d1128607ac058936b012a0744012883904c6004c134839104ca488a134c91b057e09ba131c56b022a029c09b8097012a0f444a181d103d6009441c85f304c609a41c8882a812f04dc0128839012e15d2053c11503d615ac3938151004a20e4326409583d6009441c83d5204e025405385f287d731bca1143e9907208ec0cb882a81eb0a1c07a439f8e0234da0afc1c303a2057a11ec23d0a890e560e181d102a10d9e0129524820b18a401681050b11036e9b290b301b644348b58241066f00b425340db86b63fe40169365216645ac317833701b6205c43392dd22f10cde01591710c8631cc0ff82af22d60cdc012835b1ff24d948598ee5048e45640a1814f029245dc44b91791c5a217c916953f22660acc08180d31c2a254a1adc04d06b300e402f4337a60a4daa17cc7c50f824392177c78d0f9e0c7215ec0d310110a961698658850b18dc449424f8b223f9c12742818e764ec206ac3e1050202b4a8e934b01a90a0e3b3876107822622140c0ad25d1099e39f8436834b06940d542218072036418d412d825a10ba10ec4e10a75085e45e842e841700bca3580da83e7510c27a415f8076054207ac15f01e90756304860529dd06b6012803d2a4905a60d6945102d10736031883903a907264be9231061907060168a6716b20b9c1718c391afa308205ec025017a0704ab38b068383070458481c9039a411458041cd95ca009488341c995fe2b940128a3305c62c04a4c8b0b08d62c0a0e0c0250d6505f60be87b9188105f65f087b317c504b648b812c82cf171c1f14155805a5512086c45b129d03ee07d8af317ca2f4c28288de81f703ec2ce859917b214145ef40fb95de2be4282828281ef1f043ba87710916501a079c0190026017e012805e81bb168c28281c10be21e545b140db805e085a06ac5c70355034e00a801b00bd02fe02480ca817b00b488c8ae48143171c3ba409d866e4312049c48b0ee90246143895702a501fe43d917921fe0c7c841407992ba4ab2030c76f050a1dd202ec7250cb5016e1b88367181d0096012807900b602844e089d480b7018c030805b004a045402e882680f3017402d8025022a26540508a2d104d00960f9806300f200941fd8127083e016c02e80d30cb6049c1fd856b06fa16b4074402580f202040f9806300fe05f402d805d01a6196c2b580930122027435085f302a21c9c9b280250a55024e03c807f00b605f44e780bd00fe018c32d829b0ad6024a05ed24300c6196c2b5807f02fa01e404081430e4e08ac295813701a6016c0f986df138d02ee3128f4e814b1b94a51407f80f2018c052810f00b601fc152809c80ff029403c805b00fe07cc2c580d307c60fe411082bc814b01fc2c580a4817315840948150814b029405c409380f207cc0a881c90246273404986d6817301e403183e300ba034c05c80dd02a902e603c80d300ba016c03f81f300c607240798150814b029403c407f80f2029403f80d300f101fe03c81f300c6016c06c81370102490c0a1822b083e12640a7807f01720fac030810c81730f4c2e08509094101fe1f685c107020fb41f194ed112101e6031807900fe) (ReplayFast.packedGroup 6 0x419c3138df720c2508c01686a7033e3f34018806f1d82033c080903d10be21a41c98a9d085217f42bc886b0fda20bc24f800900ca1254831808905e2111c2ca853d0f7a14cc92a419f86b6059e81b9365204a162440b8867006e23fc833412d8056417a037c02d0fc9001e037800680f3009427a4007944a01e49f78081000e068203cca25055602040039365045501be0379365004a0ff41fb802707fa0fe40b3822b01020aa4a3f8751006200b412686a5038a01e4096819f10c609049378e6524fa39320e2c3fb07ee51a431881d30f361e4c0e283fd01e6054439287f2833f129c6ae8e6482cf08ac0408025033e124c1fc83f707ca0fe41fb8166833f0ff41fb882b0f4a1e4c35783f9090a07c41f1406fa612001c3cd83f90f260ff41fb822500de16543b7921f07c901be037802d000e00941fe83f704161a9410089bf0552092c0cf8dd31b3a456c6d34201844a527c0038200841708940038025293e0ff41fb8e990403067c6d58d9d064237620cfc75100620894037802d293e001c20c824d04020fe41fe83f700f2082c0cf83e307ce0aa43a6947f066e39ac7188e651c9a1adc3308df9104a496424b84352af2391a105c79b07f21e943c987a107fa0fdc3ea876f1cbe05cc1f2820b055251fc7be4225a93e1d44037802d049a08943d083f7094e38c4152872706390a9612683fb07fa0fdc71a834116d62e5401282d1148d0a460169572825f190c097422d845a0aaa146c55320290a2624a849309c614ea143cc95176e0b3455c40bb850e180405d42878c4a1b6c99b92dc84e31a9c331845f0bb509b63bc95d484d700b48a48b5884ab006c00a805e8493009444442398c4e49f207fc79b01fd087e144896c833b001c0ce408f8f86023a108c3d31aed03762ae80dc8413014410842038f3609520dec23f0c2208243028329047104ee0f48025077504de135852e823f15ac161411d8ed2252a080c627127d03fe365839a81eb16c405683b681d71b7484840d18dca4242047c73d1fc1020e01287a680d3338c66e84c509962602011c7cf011e1abc34988e7293203d49e580ff079e163435880830156493c1fb81f5004604a420f806310721584205941127fa05c4034408f81d6526407a86b10106122c44e81430a5d008e82293cb0f9e03aca4c808b01ea03fc1e7858d0d62020c1508023010209d41d483631052077403186a501a2023c34186af098204046648a97164233cc4e589c919f504060ee81010b762a641668c6a820338e40f181e7146d023e0ee89b30202173c04740238d2e008c4b4410199922c8467983f10e6a05641d0408f83ba1eac0808b831972332c6308553011d04060ee87ab13662af447c8719131e236416685b681a3018c5958d011726330c54f8cf703be1ed42a98e39011e13043eb8c708107020c08086ab1b61020e08084c101fe16349e583cf04ea03d40459499208a018c352808319d2271454989c3198e179467d84f2810703fc2c693cb079e09d407a9499011607743528083171a155c4aa408380c641140758363011652640ee80ff0b1a1f3c927813727a6040435584c127960f3c13a80f507520fdc41c86a5027634044e98cbf13a233b45928ccb0f5602d40ef81590e6a19fc67981290106153c32a86332b260aa433b824b10b20bac4af408382b2077c05a85d10de20fcc3a7890311f221443f881bd108a235423180d1023e047416683890d1200c404187d082771bd423585571b5e106c6618cb9162e26f43464137946e2a3c54a9225153104063e786af0d261f5c9e580ff2932196431982a91046124207fc02d2932022c0ee90451802018c52f8b51180a11ac60485f50fdd03d6a4c808b03ba4114031950d005a2d4452f8c01180a11ac0fe8c08815f09b413880d70c05022e045814301d5022e9e580f529321f3c1fb808b0ec618c4152408b81d64f2c07a950d07a652643e7904503ea0fdc4c986ab01160a4430180d702520a34136408b81ea4b14a8680eb2796490c3e783d3208a0fdc0fa89930d56175401680bd026e1d34a4c83ff00c61a9422684572516022c24594bb015e4c3c92781fd083e4be409d86450f75022e045810501fe0402057c3f707fe41143e7949901ea1d34a8692c527960f4c0759243132604dc35585d5040600b4031848b297602bc987924f03fa164c67392f90c8a05c424e87ba840700b405e80630d4a037c010801b0152224c14884570203040401588748203106c101808b01b60414080831f0b7e423c87f8083008e1c32045c02d10f61894331867911b62394916882f0116087c19183212039022e04587eb048216fa10fd08512b240ca09bd3cb01ea54341e992c5075252643e7904500c6130401680bd14c629cc530877d0b2629bc53687b5280a21346e440f5867e1aac9e580f50c66087c1e787cf25624d84a4c83f712b638549e986590fba1d2c2bf89a081eb03ac0a183f70f9e0cfc35593cb208a03ac0fa8063026e17541c7880901ea0a1c1c58615003624cc92780ca826f04dc3e78bfa826f52641fb87cf067e1aac4ad8137113a028a09bd49907ee1f3c19f86ab12b62c6403c842710ca22c442f886b1c2a21d401684c127960ea40758363208a018c44e813726d6034c3dd8eab0a5e170c298883f0b2a1f842ac855b0f6a0d2c1e7831306aa34540f183c70bc6))))) (q (q (q (ReplayFast.packedGroup 6 0x23e03e804508e6023c21180ef0a2a1042077c6250a1a00c421788651162087407784a2843b14340188625085e21a440c808f08461fa428d851081df173c2e5855908b606b420b408f8a1a00c4712407d808a0bb4312807d0062389421780ef10ca22fc266808f1ee612147d1408f80fa0114176862501de023c10e84850a36381a10ec0310c4a10bc43288bf099a21a440c885f245a386410e927f0ada0c8478f8edd24e61a141c182571d6d08769848e60811f0114176807d006218942178865117e1334434881910be21ac3f4808f01fa16a410e85e711a108762e885cd0b9635c427184e51b0e2b641738bda811f39840d680252b4a3d941e08e9480fb0eec02282ed1e5e0edc1dd8f2f05da020402285d10b9e0f1c7a28753099a22fc47089191d5a01f410e808f08ee14146b7407d80fa11dc0c1c505128101f603e866f0b9a173c2e5934d1af6362c9878182878f0eec1e343b79e76167c1db43bb808a0bb431285d10cc23ce4442922f0fda206446d83bb1c860a6445a914705ce19ea1ddc04505da174479c8883117e13347a28465010217342e5861f0b8616a42da8d8b169235c43aa84e309ca3c246c383bb15b2313c14e8b9122e90f1e2428f2e878317442e7865c877719d40428ada85db3d2c022862b00620bb47da80ef1f06007c5688f68803f01142e785cb08b622bc00f40578a8612a4228894100f617ac02b42ed8062011431582ed1f4a37bc26e42ed85da14547de42ed808a17342e5854d10ca22fc2d0817705d90ede2428f44875f53cc22143a190ca05dc26b43938b9a172ca78854c81df0e4c077439b90a62ec41668c8e808b01147e2439190ba489c11c4045808a4d947364045808a376c31484210ba23d441c884851f0e3ce41c9d22f10be55321c8cf51008a376c14c84210b9e172c2498ad11eda0e447dc8e2d08b622ba1c8c14f028a3c0c082838f8656377a022c421008a121c7c340458072108406c85d10b9a173c330846d10fe1f64a9283591eda011402684490c763a821c6d48505510626012883900220064092818911e9055e0ef815686ff041c37c81d686df08ec91a882a863f24b41b78105063e036a1b7c321108d078605e81e103be2992003c007121502be00380ae86ab001c35140a7800e029a141c007050508860038220847b001c11e41cd800e07320e4c00703910a1600382848123001c04840f1800e03c21a5c0071059062600381888683001c4ce4137800e04da08ec0070239030e00380c2867f001c4be42db800e0b6a19bc0070b710cd600389748653001c2e94323800e24920bfc00702fd03a600380e88637001c3834313800e254208fc007023d07b600381ec861f001c48942fd800e1612114c007045109de003827680af001c02b42f1800e175a175c0070ba90b96003857685a7001c26d42c5800e0c3a161c00708890a96003843c8497001c1e6422b800e0f02112c007063507e600382fc8097001c02541d9800e07e20e7c00703b106c600381ce82a7001c0a94103800e040a0b7c56b0272292c2a78839156e196c70a93d303621b443188a15044a18743208aa10a3e0dbc04d8903119e08ac2b48ab3049a2ae43a2824b02de28e2126c0070f821cf4169422b8296153c558824b000e034c38f88390a6a138c5599535097a11a401c81cb0bae28e20d8c65b156e05142a7824d0d2a15a42b08ab303f61ed40d8852d0b522ac42e084e30b862ae425b8a3908ca22920d8c561155e15a4559865b049a1a541158e15156e034c525814f0a9e2aac27b851303620dbc55091fb0f2a138c28741b18dde1ed438c890311561bdc29f8aa1036247ecade87950982143a126c24b156d08ae55b822b04972ab42a78aab0ad215845598207155e1ed437782c48457190c32d856128ea138c0444225829e18c4a9e897a84175044282858e816f082c3e3924d2ad6042c05b957903fe0d1c17b8225172a0b3463a4225844a321c6458c8f0c923222112c225059a2eac5d88649175108963ff8bac816f042c03187c70d5e1a0c926956b155629f45598aad016e55e40ff834705ee2abc4c68aa08417018c3e3924d0216081e103881f1009081e40284d11a55080600382b50bb107f624591ba83a7074c20a41f1800e13c4010898a83a707f4ace40ff96ae24745b04095935e081c52a84d317c1014617b9305004a0254028872301d501460288025260a0bdc04a872901d7001c069830d088a119c083405180a20a6c1be86ff03ae074a04ac05105361bfc01288390476065c0e94051a932049c1be8051012a24d41f6823b12550146003812705ee4c1401283e507c61efc2e381eb01fe072c02880eb0f2e034c22240eb800e1efc37f883905fe076c10c876f01d61a642bb88a081ff001c3df897d01fe2d7a0e9c02521c9071617182e514ea018c62d41c1802600844dc4017824e005a0aec59d02b9068600382d281a30344372873d0e72149a0cfc007004a052c18d416788ee12fa096c487013d033e012883b004624da063c023070102ee19a87550175022e083848f004d022634a9423018d01be82e806582ce009483380652b4a0d6c8128fcd05320ab4015905f08b641940a7953d20a60c9c1238b5080cb01bc032812c80df059c026802520ce0becad28fcd204a0a64a0782ad04d60704045959c80cb10c40b381ff055e) (ReplayFast.packedGroup 6 0x19c22d84430882002400085f7085a217c917846f06b63a1a02bc0050a1a1044239862704ad001600f851700ae0014029801f2a7a3e9474683c110de220442e84871ee501160298487008a3d2a03bc517003d015e00f80050a2e108a005c48b00a50016002800b11361f641e08e7f06b6014a005c00500a617442e685cf09fa13ec006800b0c0217fc224886f110211d403b850c800b17442e685cf00fa116c04284fd09f6001402b40858ba2173c44d886d0fb2219422084430bee53ca03ec07d10be21ac44c83c12b72021203ec5cd0b9e01f427e84fb000a17ec217407d91361f641e0807d010b019c1e0801f2a7a05146f3407d806a226c3ec83c100a60d6c47f8e9a80cf014c1ad8e9080af002c2fd82c70885014e0338233090a014c02b807d01ba014c11984ed09de138402b95190ba2173c188407d8466014c27684ef09c2015ca8c85d10b9a34a46b982e9158d015e03e80ef0b9a172c0988085016605dc2d088bb117e226443295b925ba019c1198f6900ae3e92059c0530466019c0598e0309524142042c07d01de02cc00f81751c3e4b74042885e82eb01f407780310ba217342e785cb02ee168445d88c3117e21ac3fc88652a9a17dca7a8448826302cc70c80ef00fa007c28b8fa32b7221b443292dd1f79021643583c12a7a379a033c4930b6a014e2e685cb0262356c0338b490ba235c4059823301de01f427284e315b2361c04282e7094e014c0ba817726ca3782029c053030505d611985cd0b9617440988d71095203bc24285cd0b96173c6bd8f6508b615847d840538b9a172c0338131169201f40ba8177003e1b443c1877f0c3e014c6c5934911d1014e2e685cb00ce04c45a485d11ae208cc03e80ef0062014c3c3877f09ca138c56c8d87010a0b9c35482d5189e129c10e8cad1c9e3c4c14e8b90826316a40984183816601f407780311c0e05ce10e8e1e826305cc03186a500ce02cc11980ef00fa17442e685cf0b96138c5a38ac9010a04c40c192dd1332217c300889909f6383c0bb8fa2830705cc11984e3030505ce0128172826302cc098807c82e708cc249847709e904c670f81771f79019e2e182330532139441c80b3003e35d424984a9047a11e403381310a95019e2e68233053213942e5847715b2138c6c3823d095a02cc0d583a902e601f40778031003e1b4402987870f0a1e0c0dc877f0a9e0c3c0b18d190abe362438888f91202211447583890e0a0b54464866300cd0a6614c85cd0b9617446b880b3046612142ee42998b9a172c2e88d710b62124a105c2ad017902ce0598413003d04c631887ca81670a64119801f0a3a148c0988383041612a4059420b84660a6400f851d0a4604c41c1807909d2312206ec0dd0f1a082a1c1c23d2a3208cc2e885cf09c213bc188cd6d158a0ba4693423d8b9a173c2e5894108ee35ea098c23302620bb411e8477128108f62768232826308cc27680631072007c291851d053208cc2e885cd0b96138c6b884b50c6204c4320823c85db17442e685cf0b9635ec2738d68853312141194243803e533490485d10b9a173c2e5851d0a46514492b8d7b09c235a2119c01f046614442928494846701f407780310b9a172c23982330a060e8447f4233803e08cc28c8422846701f407795b910da219496e847281df01f407782331cfe3d2c016850d15a23ca41e0887310324d9472182410e3503be07784930c86007c318850d0b7a200432c8a1509c613b438e89871281082e3c5820a8467124c077c0ef1e95085e31886ad036206560d0865881df01f42e882171e5e03bc79c8e4310fe1f640128194842f121428640ef81de3cba0cad5a51cfe0f040d68f2881df174479c922f11b6221440c87ed0c520a648a388b505ce49f203ecdb301de17442e785cb00fa36dc22d82570ab217dc28388ac80fb01f40d680371b3d039e35d80e7046503be6e5801f01de148c6cc40ef9baa36cc01a801f0b9e172c47f885f10ca226445895b91b8a145c6e585591b6600d422d807d1b6d023e2e685cb006a189ca84407d89362b446de821d1ba9011642e8f2e803f03bc047807d008a007c6d98f4b1e8a065403bc4871e5d007e17680ef011e007c7de82171c32098c730803700ed085e0778fbd011e00d403bc21d0705007e176804500ee00d410b803904863ed400f83671ed1090e0228035042e0d6c74d80fd04863da41e0886b09f1090e07788f70a5901de176824306224d9403b4311808a00dc10b8e1f028a3ed2121c0450726387c1318e6706b6050c74d8eff04860c421c9c0450c56023c2668217117622fc01b922f10ca2174213845b0726393c5688e488727098c0d68e0285db011401280ef011e01f46ea8dcf099a0bb445d803710d648bc6cf885d1b7a56946d283c115a236da1c1c4871efd085e31582168643121c7bc42ed808a18ac03e8dd51b9e085e10b84cc84af17442e785cb08b6156445688b110d621941d7421da9822172077c08f00fa011424584851baa36cc6de885d110648bc436885f24be366426e851b1b89023e286808f008a11cc312807d093603bc2518037043a10ba077c07d0936023c022847301de144492f821d90be48bc42e8489084903be03e82630935023e022847300fa126c281850d099a22fc432825124be128c131851080fb01f40228473011e140c3a983930a19)) (q (ReplayFast.packedGroup 6 0x496097801b0619047e38e83290005047615d829d19b1046e2cb8bae81ff47cc3aa91f480032ca400040ef804a20e41c38641136903a61cd88d714a9039e3e193b28147028c041405980761e3c3c691fb26e6013402c80df81da1b2206cc025012902ce95d83cf04ca230447181b5112902bea4c80230cb502a608d84f481431bbc4d2409f804a20e409492df02a2013c38f87da811f023c1ad92170396070c110408f811e018c0119222811f1f1c0318839015a193c355808f00060cdc38e87c7038e0764020809e811f023c3558099015602b424384e30f8e018c1ad82fb031602fc01182f701421cbc00e83548143010403188390ca215bc39086fb04c20a84410883a813f0a9c01183e6811f1aac396888705a5021602484be80e3020c03885510aae023c56b82d1195501f601094fc80e301c42aa8adc80e3023c56982d1194d01b63a382c480d30b04034405b8e4a18c470a86eb029e18c4392814b2a7a132450a863f0d26148c28f811d049a0adc9b295a90592001c03180d30e3e05c402d8225007205e4105406789da239a02dc275052a09fc038941a808b265c171890e805343940138259054d008601480210eda26c2014c631005201141ab834f099100a611d802107ae533435c4021804a00a400a94c70eda019c249805b00421b0c11887690ec6049c0f681c3095a339c03e814f00d901f61ab821880b7019c3714021804a0082014c6e9041a1b0c3b187690eda019c249802100b61254014861d00f900a636182310eda145c9228067092608343b187690042016c29d8085092a001c4908029014213d40e985eb013e0f8a050c14b25160722014c76d00ce124c3b48021041a1d8c49084810d8608c418080290296012a010c0670eda125424986c324123a2c185816907ae0e2c1e980210956011405084ad09c60dba050c493004212ac241860f023d027e30d81f0811f34c468e8d3480cf019c1c5808f0ed21d8c361820d0dd218740d0812d0d5d023e003806707ae02a4361830b07a61da43b1808f06ae26ea047c3d707a60e2c33240858ed21d8c10681db06ae0ca4370407d8efa13d203bc6310342195a036cd0706bd019e00386c3061a019c24380a905421da43b1806d0dd2068404f406d800e1b0c1868067090e02a415083090256006c11887690ec6083431881a10c72178402282690d3a0b940fb84f480cf1b0c186876d091a1da4117802113221da43b186e90dca0a9202dc69d08f2248202bc06310721872003c00701aa0094962823b21ca0be435782170b8a035401282f904ce001c37492c52446045441c87630c2606ac3218c5115fa07440b087f680030004403405380022352022c7690ec6054a00fc6bf0c150016181800500a2016c5ab836516a5001e08a802d000d00269b982c8800f001c06a8025258a439405083a91072044c00487770b8a4242004d0e505f2264c260800d060600242ca84df2b29003653782e316c1002607f891d05c629ba003c0d5004a0be411d92c521ca02841ec83a91072044c6148a65183a001c179927305860bac2d98c2713264924260884b119e0024005c77705fd00260f38303185a38e46d78c250a9e151c7914007a58a03545ab802521ca490c7b3823b244602841ec80070012087c2a0834503a2181c37f825e80134b1406a80a1004a439411d8f6705f2490c5ab9223000e20e41ec8993098229940898c2903ce190c11a8009060630b418f8e3906a630940ec81eb015e2e4464c40098eee0c8a003c05b063e07341c0400598062d44181836b00a23002001c63104561782000c01f0c6200043208003000e1c94286865300ee002c0044003800a000c7da801f0c620004320800d0cae007c39180050006104435280630d5620e410b822b0e2a19ac01683911ef10036000800500061044320801f0c62014c32986a5005a0e4419040098d5a018c41c80010c82007c31880530ba217342e5848709da493c2b38d708007000400f86411429000600f800100a6105c7948f69008a392491080031e1e380c004800c808b00040028f61003e011428b8f5c808b00040028f611e52007c128885f113256e42918e0280131d6404740079e7e0016029803906ce00040038eef00a60d6c7418245003e18c420b80d90072001407e854f0ba217342e582fb024a01240a881bf03ee07d45e48bdb078a022a003c00100a6007c318841701b220e401c800501fa153c3938149000e08949e9865b0d9a1aac10b858305d900160028dff000a007c28e80090a1a3cec022888310da039c1218eca8013014c245850c800b007c002851d001100362458f648013014c28880d90002380c02980392a49001600285110002380c0d68ad11bc2381c01b8172800b0014029854f0002002420b8641009e07ec012806d03510026004805301b220e4029803f033a000402985d10b9a173c243825110be48bc44c84fd001a037c2378029009e3d52004c05300023d74012804f033a06a2002c053000a098c25140058a9e00040018e4900a600fc0128143009e55e40ce8839027a12c4074400384c6014a000c05300ae0004022887f0fb20f041ad8e7e8003014c02b8487000a000443788810006116c7da885d1ef1000e435885f001221bc44085d10b9a000c2fc846c80133e0c31384268003014c02b8487000a17442e685cf0782) (q (ReplayFast.packedGroup 6 0x20a45f1400582960ffc0318a59008a20a45f187bd17861344a1f959511960d8c43b8135000a15845eb83eb26fa2f3209ac82917c6052c0318a590f7a2f0ca1f88cb10ee1344aca83ff008a138c5e681350ac24df45eb414b87fe018c52c80450a9e030209ac363001d04ae0128d40823f2f9c5da82e90207009452c40ef87ca001c1f1406586560c9403240bf8d56085a05ec3510566040a051c9270c2e1d7a04fc8010bbd021e0128f0680ef1e5449a834106b901b600582590105017e085804f803a0094069810700be1ca43918077003a009402f87c909ea1cac39187290f1a041c09e804f013e05da02fcc490ad60074083802501a613d402f806d028601de755802b068d01b6012883912861cbc42181611f5e05dc25f405f803a009427a856b12361c7c06988390dce1c9c03b85e90dca31349d380ef02c212fc095848508ee540435081f9073a08dc124401d8ad6009400e8651271e1c7c41c80bd00be1a5434886ab017e100c1aa405f8e42194432787c7039e1d0c9ed804d8552002a00ed36500160094328864f0f8e20e4154801d0cd2228a00ec2a90ca2052c26480bd004a008c00e80d30c9e1f1c19b817500da3ebc05180ce803b00ec02f8025027a012c38f864f0f8e20e400e804d0e3a047c19486950d56100a026c025026a0a6c0a1803b00be00749b2804d05ee01240a286510f8e20e4043837f02f619bc16f883a826b009406981430076017c09e804b003a013417b81452a4a04d40c286510c9e1f1c41c8ca3114611e4333807b023e11f4367401d804a00ec02f8049028a04f402581430ca2193c41c849109261aac0c4801d0e924d9441c949905fa24bc005404f828600ec02f814502f21a0402741799236009401d805f009207e438f84f5080503ae0758982805f05e401b802f201105e61a490d682ef121423b852682eb0cdc3974173818207fa0b4c96514b9059e3c7904882b31eac484875a82530564a01405d80b60172042c2ad0ef5013e0278084813f04a404f854a82c3213c1ca4021804210220afc1272ad1054e09d806b167105260058275029242f48c38253094e10e40a5c04d100203049d4414984a64e3a098c64318e504be0c38191020503762d180dc825b04a42b093d682430ab400541118d2a54d2075c32d05ad037e8d987532361035e947873d0511011e023863b04821292060c00f00164d940608697120e1b2401c80bd1c2a249c15480230286035c1c0825f0c62037c1598355112e254a06fc697120e002c06086c9001e035c9b28039017a385449380230702097c318814316363aaa060c06301a502be05682a8807b00e401e82ac801f018c07586ad0f9e04b405780eb0f1a02f434b941f26e647ec9b2800f072a4dbc02c801500720ab4a638e15112e3aaa02cc6970315003e01d80de800b03ac35680bd000a094c98c802d26ca00ac13e400581d61f3c3c68059001e00b40024059817a269a007c697120e018c41c800f002f03043508394801f1a5c483806310724dac00b80eb04ea4d943e087cf254a016400783e700de43341c7919e81d71a5c075803b031503ae0758111017a018c70a80d3072a485c9b592671d55044605e86970c624c641ca82be81d703ac34b8063057903ae34b80630316049c069803b02a2070c462936f06ae054c1cc82c2817b1a5c03188390f8e193c32880bd114602bc37f82ff032e19b49b7928b01d60a0205ed4990016018c41c8697039e1c840cb817f2ad6023c3e380bd1d9219b438a83e7055a4c2418940bd8d2e073cab5808f00c620e405e941f02220484336936f0396070c06086868243018c41c86970e4e1f1c38a824b0a5502f634b81cf0c9e1f1c031883912d219b438a8115062502e616d823e815f1a5c9b5808d8316057c15f4061839622e2028c0af0231003601288388017002ca4c865b0046002e012823b05ea488c872812d001a0be400593d300a2000c10b86430e7e1502028c00d05f2001c03085c10019002e00682f921ca488c17a823b000e19443278777001608a40d889331222068a006d0e524460bd411d800d0f8e0234327805112d200ac48380d306960cdc1a383131d5502362b5800d805a00140068161025a1304872802d011a2d945b380b9029602f205cc02d16ce02e40b98b5c811b00340b0802d025e04c4171808d14d602e62b0802b27fd023601681670dde00b4089826b017a07842aa920e801b00b40b08671025a13041b6816901720484097813105c629ac046800d022609ac05e81e10aaa440a046c1e90119048605c816102d200b41b68b6516ce2d740908149017a05ce0898167801a14e47b34149825a1304872802d02ba06bc006885709ce229c135898516b502e6016836d02c204b426090e5017202f40a4814b16cd052609690e5005a059c0a44169805a2d4c1718a60817304540f583810171059e2b0812d0982488c11d802d0262057405e811503d6492c483821f05f6072c7c04161805a30b40b0826b005a29940898c2903ce2d5c09684c1111611ac2188c0f0d8e30940028e3882c300b409690e502c213b46144161825a130401680bd03c230b4135888b08620014a5b8e390dda20d20a5c15d029313b40064131805a0714617412f805a1f9c1718c2c825b00ac87292232ad608ec483942327a61c7c1ac87ae825719040d081672599) (ReplayFast.packedGroup 6 0x122c2c98526802b000c04793d3000e1aac03188390f82003c9b280150e3e034c17d941b00921814126863f0342267c15b82c5290e05c415380a70ec60184067404980c6001c38f848b28360bec02480d3011e1f049c084b90b2605c40fc852e802b0d6c001c08f00064d9400793d300c61c7c149800a8007023c9e9806310721f04009800324864c0c31983dd002a4c640ca82030875000e001800b010b0aa42e080d68007023c05f8763002602fc3b187c10d56023c9e980631072000c320863f0c624c6409595a901ce113c8fd82c9271e02140a4408f811e013a048c6110c2e18241148e1481031bc4280406d83ae023c4734067946229542ce8a5a80bf017c32d400180022f840368005012a02440338be900022f84040806d000a07d404e8363171e1b542f78ba5081a0f3c005409d80022f840338be9010201b40028bef171d02460008be100da001404880958aae2f02048c08100ce2fa45d9800117c2167403680050eba2e3a040c00b15ea01b4002806717d200045f0814b17662e3c36a83730a7252ac5ea816917b901b60338be900022f840058091176601b457a85c301ea02b40f783db0446481c9008bdd171e0dec5d280f10b2e2e6c1da915e80db02445d9800b00ce2fa40008be100da2e3c3fe8081174902460128001012a002c0008be100ce2fa40488af5015a2e3c1df809d123a165c1b48bdc813b002c05685c306c615ac2b9409187fe002c13a806717d200045f0802512d6259c0ae8027012225145d2409186c6002c22a80178ad6022495280c5002d022634d89430d3e17a2040c3cf053501b600080d880cf002c0008be101022ecc03686e50f7e02241d483e115ea164c5ee859900cd02262e0806d0dca1dd2040c06d00160f74052406d800e00940008095000a2f845e08557171e295c0be943f118e211457a80691766002c2e0927b1aaa08443988379174a04a45cd4069877a436a000c77d0002559c5d94001804a295c0008bc117d216541ff811315ea166c0c38741031200149638b8e800301a40898af50efa00040054069804a559c013400184ea559c5d98be907861ec41f7802514ae077c4b3806d17ba056c399806902ae06340c087fb11664e4c9c1846509762f2c05a818501ca0002034c5b50102364c2708bc1179601a45ea84e10b6a51641d5853b092501a6298806880db16d406e951b17aa2f2c5e0806998de10cc3a08569000a15548f14067971e00943be8be100ce025448e406786c60dcc1b2800517361bfc77d40198022006411a86d28027031c03680130f2e36c2009d2c903ee031c009884100c6002c9b282a7024e097c318806704121cdc1a987990a6e1eb40a383851075019e093806706c1004e063936527a6002c73182a710520d3c00980ed00d209cc35686ab09660242036c06d26ca002c15680131c2a4d1c15380ed27a6521c03180890f2a0d3c1d18385037e4bcc41d4089a6ca002c15680690d560a9c07693d3290e1ab4259806d002638549a3809100460e14039c063107501b69b2800b055a01a40098e15268e0a9c07693d3290e398c243848b272e008c0a383810a4e1b1c384806c80d3050c034406d822e018c41c86411fce008c2f9813f021e0c741cb80c280d3004c70a934726ca002c15382ad01da4f4ca4380890c82060c0348385072e018c41c802302be0e040368301015a02ac03980c3013a053422f843e80d3060c03180690d2a23b441d4089802638549a3936501da060c0098e15268e4d9403180f726320754044838500d103de473936500160ab407680f705de0c740b386ae81ef008c0098e15268e4d9400582a7055a03b49e9948707021b1c180814f1d5503b60a780c08027004c0a780ec8027002c1e58e150f824c0c31992fb0082004c00a8057032a4c6431f82ab0e7e4f6c161811d05b903b600583cb1c2a4f4c3e0806310720ab415380f7015618c49c08057032a4c6431f812b0e7e521c0828cd907020d1407c80ed0a51036e260809502221e42030c31f00c20cb406d4189804a16542a787410efa54649d980050f9a15540c3859527661f340899519004a06242cd8a3115d60ba457a4189804a296c5db82e917d1061e0c38baf17ba0ba4529418781ba34ca0c2c6b50c4a107493e868b11b6014c44c86f309fd02f605e828481bf037c8da41658aa650ac988828c825b059409640f184f603c20c1c279019d05fe153819b055105ee027865a82f30b240a44177a81247ea0bad30f056d05863de877282530ecc0944135805a084a06ec55d01b904ae3188282823f1ffc4774105867221f2081c02500d1036e18b832f2041018608280db062a0c7a002c00517c6559c08f8135000b00140168b64800b01840958beb15ee05d45d3800517ce040c78c81dc800b00140308af702ea2e9c0958beb04ea25cc4b786a50f9e05844a2400582562fac0ba8ba700c22bdc1dc8bb5000a047a0bac17502ee047c03189a282ef05d45be802514b20b540118be682eb04ac5f5806115ee30345da811f07860012095c17716ca05d40958be682ef05dca868bb482ef040caac817580c22bdc0118bb502ea2e9c1d6800482eb002c39f83d7074d05860318a590982132c9268bcc82570094170406180160184095814b87b626b2030c0ad0b1a2ed40318a59000e25c402285c3000a01849e88f48826b)))) (q (q (ReplayFast.packedGroup 6 0x194330823911ca20641a18027001609d4352836700e10196005827521d2479caa2845b06ce476a02bc027007e098c01b800b04ea43c48f7954508b60d9c8ef4037804e00bc2ca8035001609d4352803700de015c010803b094e02ac98194c312c243ca02bc037005e165401a805700761dd4020806480af00d40058d7d00de00dc017859500c61b4402e8631280e56c4007828b01d202b409d80670a521b0407d8057036201142a980a080df00dc0178595006a002c13a8263028635f4037805d280e0a9c24695b1001e0a2ca3f80ad0a3a26dc158945108020e7a037c143005e098c01b8595006a00ec3ba8065806a01da01bc04d00fa019404a8037006a002c13a86a500de41e43ac896080cb02540268035001609d407e8ddf066209e4032802122f502560268595006a002c13a86a521e6203404994c312c1024e026807d828605140b98788809b01040174035805e00d4013800b04ea02ac03e8367009a55cc83c84a70286091c8c8407d806a009c005936504ea01f402e814f028a103c4a3407d801602ac1b38027006a00dc15082750d4a03040ff807d1016451422d914080fb00dc00582750d4a0404aa286630482440201ac02700160a849b282750d4a43cc84d866301560d9c01a902b028a01c618285da809b47dc8f0802100ba464408691f0806b426c8798027006a002c13a86a5101500ee03880de805f4d940318033003a009c0288e15012600bc0a28143007604f41b38225060a377c0758231066500be0498063003a4f4c38f9365005e009c019807d0012013404a8ddf205502563528ddf21e643d405d891f2196202c070909b21560e2c139404d80664d94615804d003a4f4c03180d30e3e4d9403e80a304dd024e00e93d300c61c7c9b2807d04ea09bc660407daad6018c38f93d30056508c3d74033a8ce002c156804d004201740078631003a07fc24a803300fa1e24292816b016100269b28121012a405c04980210c6200747fe807d0046239c0044095812a3ff480493651fc6050c1488fd0812b0254809870f26ca3f8c1968093003a077204ad00926ca3f8c317802f029e3ff419681451fa2125404a87f5102a4ef410d4095a6ca3f8ca7580e30129024e2259013201200ac049900c812b1454808409388b60142041c6c50761014601280510046024c02880ed0105024e0aa808300a2003c00580932516096490b831900ba0744069814502ee0c1c0304093812615ac04980510016020c04a869702aa0d6c09c818b007a0aa4159806d066a0da40484095a632017400840938106003c028409185120aa2044c4c1116d01de1998b9280e31d5c07f406d91ba0fb202cc0251569009e0158026808f045c35f40339046204a013c033004a011c013800b10f25434460933f11c624dc36a91ce808f00cc01288e7008e472c01193fd0f5a03a404180710aa202dc08f881c808f053c0199185008e01740a291cf20d60cbc0674047a30a00cc0ff9121048a239c011802523964ff43d681ff00e2007403b806c80674d94048803900b2435c048803900660abc8e280251072011c0a2818b0112196a023d185048e41ac09a880f10360e941ad91208067435c8e68629055e4714016814320d600cc04980472241024e1ad8091a1ae508c012800b2012024424a8491055214ec2c080950482024a04ad1cd28460abc8e28025228e203c40d83a50127448410483548123402486b9423055e00940059185048e024432d93d30d4a003c9f4805d239e18b40db83ff0e3e025c46e4091a8460244a4c90d7230a091c8e28025003a0d1c000879f05d22122048c091230a002c78d8c0d1aaa105486b82470b0d0246012801d023101ce039893a810b08b4153407780ba0084011804111ce003c031803906ce47ec16c80d30162441422e40218e4e008432d405f8f6a1c4c98885e280431c9c02f80210025017e01187270702049c318825e80b72bac1668a388093190c32c801500224bdc1be80030cb50046008863306b60aa2008c01500220d4ca5182a1056a0c6c06b801506fa196a008d4a3002a0f741c09215068e1c843968011056a0c6c0684011802a224c00d801129460f741c087bf02da0d3200ac049002a18cc0424049802a1f0409894a300b6182415080490d561134245928f261e01dc048835c80934fa447381252751005632d94a300be0a8431983dd0092024c245801481272e4432d87bf026254548489391089a1d0427a8abb00ee089c783405fa946196c3df805b0c86035402f9515261e4244397873d0126224c05c801b028204da049c65b026201dc61f8091a4e614b202fd4a30cb61efc3b28091004a017a048d2150c8e0bfa02fc05f0cb60124054801480b70f5c3ba86331c360052024c6090f7e4ea497b820500360c3439f83d70ee1005632180030cb61efc012871f06b64eb49b5837d0b2612442b28c7d1021000e001806310721f0435786910d261b8400187c118221aba001c0630f82023c9e98003002a016c27185930e3e120c30f40158006016c24580070d56018c3e0859302ea1c7c069803902e2067a001c08f00c620e435580910006005498c86310016018c41c87c10916138c05580990b264c3cac687170a4d00560058015011e012405f87630025012600180930d56000c15082bb0972023c00a80c710c2018c41c80910f82) (ReplayFast.packedGroup 6 0x2a4165802300b50066008800b02460f6c1ee83cf01ee006401280a9059e0192012c00d01ce1b540918029059e030c0da805706f2030c20a824f00fa009404240298daa03740da80a506f21054127809700f600962a985ee8033003407386d506ea0b9c1668703190606d463c81df059a0b9c00680e70f56048c1bc801f082a32a41ef859d02c900460058019004a048c00083db0021009600c800d000a0ea400580230036001c1ea8113008200b407486d50e6a00a4068802f03d214e428594ab004a165409680368053008c00c801b000e010400583d5005a1cd400680050daa044c07483a903ce00a401785390a160b44a5580250b2a04b45bb40298046003400280070082002c1ea811301d2079c8a6860d001e007c1b180ad004a0da408d816480372b9c57582d101a5006600c8023003600641d4802901ca03a4006800500a2013c36a80030081013e00680050aae0154027802480ab15846858178809f003400285570dde013c0178eba809f003400287b501a22dbc268828f0012138c5d540299052006200dc01b0052010400c8829001a00141b1804381d200c662c80508053003400d8019018e0d8c002800b07ae00b49d2803101ca007c0128553026600a408885950b561d745d74041976e2dfc1688070805b2e7c5b682d1017500a626c84c11c71009643880d6803f1584430401b80460066006800b02460f741e780b301ee0de400680050daa03fc0008123082a093c07a8f1901c617ba006c08f001a5264091401195ce0b54069400d8032045404780112932006c297800d00324d94012801f0332063c05e800b0032004400d9365015a009412d93eb009e020a00fc01f0a550096005817f071a14ba00dc0210019006600680210016023ca4c801b004a006446e829d0c66025200cc01900223af2012c01b27de002a00dc00d00425264047808700320044006801b0a56010400fc0870052169a00dc52f001600b415082a30156122c295801b0f762c6403f845704e230aa00dc63501f2101200cc14300190046396800da93200342b5801112860232006c08f001a1b94021400d801600440e0800d00ba006406280df0729006600686310022023c045400d8e9a0064047808700224fac0058107004a00340e181f705720afc03c82590c7a0f9c0c9400d8e9a004417b8019011e021c9f5800b020e0094006811d07ce0c2490140198ad6006c008894300320afa00dc011011e18c402e808b0033070c0e880e102a10046047829729320044047897e8023002c00882a90032045c04c801f00360d342b58942803f190c00f8893008e027a00cc00b00220aa402a809900310156047800b002a200200cc08f00160064043801100aa018415483e70156188c449801b020e0c2a02ac0af0015004604780870032002c321825b04ba096415982a1016e02e400888dd00aa0184939833f033214b202ac117025e064402a82768033023c005829b010e03c40148e63054e0804418832723fe208437c811700321afa078c08f052d02de0478106813f1bfc1404095820e027a047c08f0f8e00243eb924d00a203c4a4c80b705960b8c04a84c30216025a078c7c7249a002408580f08113130426387d7249a2dca00fc2b9246a06f43ce801e80c707940314025804a0222033c0251005016e012805a802f0094033400d801a005a06dc02501b5047e0128ac0823b00940f94119804a054a088c00d036502ce01280b28053009401440e9804a03a2087c02502dd022e012808a821b00941034105804a0a1a021c0250085040601289aa81ff009444a40fb804a047a07bc02511c503d60128f9681e300943c840ed804a266a075c025126d039e01288c081cb009449140cd804a0332035c02500d5038e012821481c300343d440df801a1a82065c025019503760128a7a81b3009454840d7804a294206ac0251485034e0128a3081a3009452540c3804a2aa205fc025154d02ee0128a48817300342f040b5804a2a12054c025146902960128a788147009453b40a1804a2a3204ec02514f9025e0128a86812b00945404093804a2ab2042c02515a901f60128ada80f700945414077804a2a2a038c02514b501be0128aa080cb009451e4063804a28ea02bc025154501360128a88807f009455b403b804a2ae201bc02514a500d60128ab0806701740a4403180c6008c074402f86e20dcc002402789da0022007c00f00c6034c38f81eb022a20e400580ad004e170c178802f0012138c249856100f614b2017c4c10929009e02e800f80c604540f588390c9a0542004c02f008200c4004800f004e00d400582750d4a530c87a90f321961d544b040318012003c0138035001609d410782791bbd00260498008801f00cc004802100ba003c0ff80410f1100260058275004e129c004804d21e500260138037001609d435280090066017401580ab006243c41828489111e0192018c00b006a00cc318829f01090026013803b001609d4352803f00ae1d544b08031298601040044057806a4d94865403fa6ca43d201dc03500164fbc02b803f00ba002c0138263006e09d401d88e510320d0c29090f0807700d400582750d4a08e433e803b091212ba02bc03f006e14848f9403f804e00fc131800b04ea015c87991f12a8a116c1b391e080af009c02b8489007e098c00582750d4a)) (q (ReplayFast.packedGroup 5 0x2741bb80a31afa02749b2800301420efc85a81ff0482443a00fc01b0022003400f800d008a001c171801b002201cc0098003001e041458883c90051009600680110026006a00fc0131af9006e003801102464b2400d83df012d006e00680e7024600440059453029654341b1837901ee03ac36a801b009a02a405281e307921674378805f267e1a9c8e1401b8246004400580eb2a1a03dca29836302960034073800700621c0a003c011001a002c00280d5003e2de40038023000213540759453029654341b18ae70f0203da003c00700822dbc06a801f16f2003400280510aae5104469885b06762da2003cb6f003e2de406a800d000a001c00d805109a201a45b4401f81aa004496481230f9a014404480268023004406740198aae0142008c00d0016004400c80250b1a001c1ea802b05960b3408280bf007e06d4037801f002200ac00c800b004a1634066801100560b2c00c800b004a163400682cd007e1bbc003810507aa02fc1ba87350daa0ea40898043015a05642ca93bf020100ae005802507aa001c00c858d0022003499c80e902c200ac171804503ce041463f83750daa06d463a801f01f602b40b2836918bd00ae00c800b004a163400883d5267203a4003800d013a028406e80770a7206d407d801f0149009600c80030022009416682e3003200ac0118b108057004401282cd05c60064006802b0046324a015c019004600441ba8025059a0b8c00c81050daa1eac0158bef01d221040168c8900a203ec263843308c2013a015c01100320094171810506ea010c01780fa805300a407d804306ea2fbc0a4856901d100a616682e3005231d436a83751a1600ac2a78903013500a61ba86f1005200ac48185008057233c019854f005620a49fe80e911ce13049ec403386ea2fbc0a4856301d100a636a837501f600a447c88fb107a20dca1e93c104820bcc19e936501fa01840218032805303ec3d586d506ea013a012c019002200340058025006a01dc1ba803b01421eac01483cf013a305c42b88fd00a602040524053801a01dc1ba80a10daa02743d58c1710ae23f442a88f1021202d4029804f01f6342c016854f17de025a029c00d00ee02843d580c7009e19cc07d4029814200a41f3403b8006006201ac01100160b2c01a8053079e0f5c01d40538032008c01bc00307cd00d600882cb0032003401a8023007d00d601280370f561b54008837505960fd400c8023019a1bbc027890311f222ac446804317de03a442087cd0126014434781bb00a6130439993a30b4a00d2027d42b0087155402840378022009400c802306ea00be021802d983636c2012c0190022) (q (ReplayFast.packedGroup 4 0x7c00d8009001a0074414800700260d8c1d48019021a019c08f8103002e1edc203885710aa23f4478826d257a4bba00fc003001a006435681a125f62374000401da6ca048400cc03906b6095400c401ba7d60002007c005001d005600a817b001e008c0058001055a0aa412c803680331f8c000401586b600e412a8001001a1f8c32d40118c620052003c007000b0064002818f03d6053c9b283550096002c1c68075002203040654011803200140c783550192004200cc019022a51cc00540198032008c07780ad00360074063401b822a07ac6ba93bf06fa38540d2825f0c66024200cc11503d6058c0d383d50015005e08f81030daa019a009c06b0276018c08c40018002001e006865a800300040088005801a004a000d365000e001416682d50002000c008800b1afa0b4400682a71cc6005c5c28e15268e0c9c8ff8047072e029a00bc01100160a9c731800d27a609ca002c01128a6003400c80050022048c06880030082005c02e8fd30161005e02881230006003400c80050022002c414803d01b6003c9b280e9002e002407682ad0aae07f200cc0070596003400d803f003e03a400c801b000e0b2c006803f004a05241ba80d8804b006c00382cb021d007e00d882900b1006e0089452800f004400680070036007c03b80251afa) (ReplayFast.packedGroup 2 0x1a196c004800d0006190c97d8021000a008c0638353003a000434b8007056e012407740098046000400e800f000600349b29319000e00440054007803201b2001c00d27a603cc9b280030032005400d87ae8007002400e80030046001c1f64009804600340638007024e007400183e71272)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33544 : (runProg 6 (evenMask 217) (s33544,get4 s33544 0) p33544).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H3_R1.H2 := by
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
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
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
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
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
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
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
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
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
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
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
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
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
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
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
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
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
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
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
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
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
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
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
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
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
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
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
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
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
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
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
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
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
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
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
  have Z2533 := (m.upC 48 1 [50, 16] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2539 := (m.upC 48 1 [32, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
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
  have Z2647 := (m.sepC 51 (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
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
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2980 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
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
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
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
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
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
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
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
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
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
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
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
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3910 := (m.poolC true [21] [16, 32] 0 1 (by decide))
  have Z3915 := (m.poolC true [22] [16, 32] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4197 := (m.poolC true [19, 25] [16] 0 0 (by decide))
  have Z4199 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4241 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4245 := (m.poolC true [19, 59] [16] 0 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4369 := (m.poolC true [25, 26] [16] 0 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4381 := (m.poolC true [25, 35] [16] 0 0 (by decide))
  have Z4383 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4397 := (m.poolC true [25, 42] [16] 0 0 (by decide))
  have Z4399 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4405 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4407 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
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
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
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
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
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
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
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
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [33] [30, 46] 0 1 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5935 := (m.poolC false [43] [30, 46] 1 0 (by decide))
  have Z5947 := (m.poolC false [53] [30, 46] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6039 := (m.poolC false [5, 18] [46] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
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
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6125 := (m.poolC false [9, 29] [30] 0 0 (by decide))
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
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6189 := (m.poolC false [17, 29] [30] 0 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6191 := (m.poolC false [17, 29] [46] 0 0 (by decide))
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
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6259 := (m.poolC false [18, 34] [46] 0 0 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6263 := (m.poolC false [18, 36] [46] 0 0 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6271 := (m.poolC false [18, 40] [46] 0 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6275 := (m.poolC false [18, 43] [46] 0 0 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6279 := (m.poolC false [18, 45] [46] 0 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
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
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6435 := (m.poolC false [24, 45] [46] 0 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6499 := (m.poolC false [29, 34] [46] 0 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6515 := (m.poolC false [29, 43] [46] 0 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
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
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 45] [30] 1 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6634 := (m.poolC false [39, 43] [30] 1 0 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [18, 24, 45] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [24, 34, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  intro h24 h68 h76 h84 h88 h90 h98 h100 h102 h106 h116 h118
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u38 := (R u102 Z1924 102)
  have u42 := (R u106 Z2136 106)
  have u49 := Z2507
  have u113 := Z2508
  have u52 := (R u116 Z2647 116)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s33544 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3456,Z6978,(R u1 Z3 1)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4544,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u24 Z1617 24),(R Z5327 u90 90),(R u24 Z1617 24),(R u24 Z1617 24)⟩,⟨(R u49 Z2518 49),(R Z6132 u98 98),(R u49 Z2518 49),(R u49 Z2518 49)⟩⟩,⟨⟨Z247,Z3665,Z7166,Z247⟩,⟨Z1082,Z4805,Z1082,Z1082⟩,⟨(R u102 Z1907 102),Z5450,(R u102 Z1907 102),(R u102 Z1907 102)⟩,⟨(R Z2779 u38 38),(R Z6256 u98 98),(R Z2779 u38 38),(R Z2779 u38 38)⟩⟩,⟨⟨Z476,Z3862,Z7300,Z476⟩,⟨Z1273,Z5077,Z1273,Z1273⟩,⟨(R Z2108 u42 42),(R Z5583 u90 90),(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R u127 Z3056 127),(R Z6488 u118 118),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z695,Z4272,(R Z7641 u118 118),Z695⟩,⟨(R (R Z1442 u84 84) u90 90),(R (R Z5222 u84 84) u90 90),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2330,Z5857,Z2330,Z2330⟩,⟨(R u63 Z3237 63),Z6616,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3510,Z7040,(R u65 Z28 65)⟩,⟨(R (R Z914 u84 84) u90 90),Z4688,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5363 u100 100),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2540 113),(R Z6164 u118 118),(R u113 Z2540 113),(R u113 Z2540 113)⟩⟩,⟨⟨Z287,Z3704,Z7201,Z287⟩,⟨Z1110,Z4827,Z1110,Z1110⟩,⟨Z1989,Z5484,Z1989,Z1989⟩,⟨(R u127 Z2852 127),Z6291,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u15 Z531 15),Z3910,(R Z7355 u98 98),(R u15 Z531 15)⟩,⟨Z1297,(R Z5109 u90 90),Z1297,Z1297⟩,⟨(R u106 Z2175 106),(R Z5714 u100 100),(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨(R u116 Z3106 116),(R Z6526 u118 118),(R u116 Z3106 116),(R u116 Z3106 116)⟩⟩,⟨⟨Z717,Z4328,(R (R Z7695 u98 98) u118 118),Z717⟩,⟨Z1495,(R (R Z5248 u84 84) u100 100),Z1495,Z1495⟩,⟨(R (R Z2370 u38 38) u42 42),Z6036,(R (R Z2370 u38 38) u42 42),(R (R Z2370 u38 38) u42 42)⟩,⟨(R u127 Z3259 127),Z6655,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3578,Z7081,(R u65 Z67 65)⟩,⟨(R u24 Z971 24),(R Z4768 u84 84),(R u24 Z971 24),(R u24 Z971 24)⟩,⟨Z1786,Z5394,Z1786,Z1786⟩,⟨(R u116 (R u113 Z2623 113) 116),(R Z6194 u98 98),(R u116 (R u113 Z2623 113) 116),(R u116 (R u113 Z2623 113) 116)⟩⟩,⟨⟨(R u79 Z340 79),Z3747,(R Z7236 u118 118),(R u79 Z340 79)⟩,⟨Z1181,(R Z4866 u100 100),Z1181,Z1181⟩,⟨Z2030,(R Z5519 u90 90),Z2030,Z2030⟩,⟨(R u113 Z2946 113),Z6402,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u76 Z604 76),(R Z4152 u100 100),Z7454,(R u76 Z604 76)⟩,⟨Z1343,(R Z5153 u100 100),Z1343,Z1343⟩,⟨Z2214,Z5750,Z2214,Z2214⟩,⟨(R u127 Z3162 127),(R Z6552 u98 98),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z743 79),(R Z4380 u90 90),(R Z7728 u118 118),(R u79 Z743 79)⟩,⟨Z1515,(R (R Z5274 u84 84) u100 100),Z1515,Z1515⟩,⟨(R u106 (R u102 Z2391 102) 106),Z6075,(R u106 (R u102 Z2391 102) 106),(R u106 (R u102 Z2391 102) 106)⟩,⟨(R u127 Z3292 127),Z6700,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨Z194,Z3633,Z7121,Z194⟩,⟨Z1058,Z4786,Z1058,Z1058⟩,⟨(R (R Z1843 u4 4) u52 52),(R Z5419 u90 90),(R (R Z1843 u4 4) u52 52),(R (R Z1843 u4 4) u52 52)⟩,⟨(R u49 Z2706 49),Z6219,(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R u1 Z414 1),Z3814,Z7258,(R u1 Z414 1)⟩,⟨(R u24 Z1198 24),Z4901,(R u24 Z1198 24),(R u24 Z1198 24)⟩,⟨(R u102 Z2058 102),(R (R Z5546 u90 90) u100 100),(R u102 Z2058 102),(R u102 Z2058 102)⟩,⟨(R u106 Z2997 106),(R Z6442 u118 118),(R u106 Z2997 106),(R u106 Z2997 106)⟩⟩,⟨⟨(R u79 Z646 79),(R Z4224 u84 84),(R Z7586 u118 118),(R u79 Z646 79)⟩,⟨Z1393,(R Z5204 u84 84),Z1393,Z1393⟩,⟨(R u106 (R u76 Z2272 76) 106),(R Z5783 u100 100),(R u106 (R u76 Z2272 76) 106),(R u106 (R u76 Z2272 76) 106)⟩,⟨Z3209,Z6583,Z3209,Z3209⟩⟩,⟨⟨(R u15 Z761 15),(R Z4432 u100 100),(R Z7780 u118 118),(R u15 Z761 15)⟩,⟨Z1546,(R Z5307 u84 84),Z1546,Z1546⟩,⟨Z2477,Z6103,Z2477,Z2477⟩,⟨Z3326,Z6908,Z3326,Z3326⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3463,(R Z6994 u98 98),(R u1 Z8 1)⟩,⟨(R u113 (R u65 Z853 65) 113),(R Z4572 u100 100),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1644,(R Z5336 u90 90),Z1644,Z1644⟩,⟨(R u113 Z2527 113),Z6140,(R u113 Z2527 113),(R u113 Z2527 113)⟩⟩,⟨⟨(R Z271 u38 38),Z3683,Z7181,(R Z271 u38 38)⟩,⟨(R u24 Z1087 24),Z4810,(R u24 Z1087 24),(R u24 Z1087 24)⟩,⟨(R u102 Z1959 102),Z5456,(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R u63 Z2820 63),Z6264,(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨(R Z484 u42 42),Z3868,Z7321,(R Z484 u42 42)⟩,⟨(R Z1283 u90 90),Z5085,(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨(R u106 Z2113 106),(R Z5598 u100 100),(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨(R u127 Z3063 127),(R Z6495 u98 98),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z704,Z4296,Z7653,Z704⟩,⟨Z1471,(R (R Z5227 u84 84) u90 90),Z1471,Z1471⟩,⟨Z2340,Z5864,Z2340,Z2340⟩,⟨(R u63 Z3247 63),Z6628,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3525,Z7044,(R u65 Z34 65)⟩,⟨Z925,Z4708,Z925,Z925⟩,⟨(R (R Z1734 u38 38) u42 42),Z5369,(R (R Z1734 u38 38) u42 42),(R (R Z1734 u38 38) u42 42)⟩,⟨(R u49 Z2548 49),Z6170,(R u49 Z2548 49),(R u49 Z2548 49)⟩⟩,⟨⟨(R u102 Z291 102),Z3721,Z7218,(R u102 Z291 102)⟩,⟨(R (R Z1125 u88 88) u118 118),Z4846,(R (R Z1125 u88 88) u118 118),(R (R Z1125 u88 88) u118 118)⟩,⟨Z2004,Z5496,Z2004,Z2004⟩,⟨(R Z2880 u52 52),Z6304,(R Z2880 u52 52),(R Z2880 u52 52)⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),Z3986,(R Z7381 u118 118),(R u79 (R u76 Z545 76) 79)⟩,⟨Z1301,(R Z5113 u90 90),Z1301,Z1301⟩,⟨(R u106 (R Z2184 u98 98) 106),Z5727,(R u106 (R Z2184 u98 98) 106),(R u106 (R Z2184 u98 98) 106)⟩,⟨(R u116 Z3114 116),(R Z6535 u98 98),(R u116 Z3114 116),(R u116 Z3114 116)⟩⟩,⟨⟨Z721,Z4340,Z7705,Z721⟩,⟨Z1500,(R (R Z5258 u84 84) u100 100),Z1500,Z1500⟩,⟨(R u106 (R u102 Z2379 102) 106),Z6044,(R u106 (R u102 Z2379 102) 106),(R u106 (R u102 Z2379 102) 106)⟩,⟨Z3264,Z6670,Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3593,Z7098,(R u68 (R u65 Z115 65) 68)⟩,⟨(R (R Z994 u4 4) u52 52),(R Z4772 u84 84),(R (R Z994 u4 4) u52 52),(R (R Z994 u4 4) u52 52)⟩,⟨Z1791,Z5404,Z1791,Z1791⟩,⟨(R u113 Z2634 113),Z6199,(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨(R u79 Z346 79),Z3759,Z7240,(R u79 Z346 79)⟩,⟨(R u24 Z1186 24),Z4879,(R u24 Z1186 24),(R u24 Z1186 24)⟩,⟨Z2038,(R Z5526 u90 90),Z2038,Z2038⟩,⟨(R u113 Z2955 113),(R Z6410 u98 98),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u76 (R u68 Z608 68) 76),Z4188,Z7473,(R u76 (R u68 Z608 68) 76)⟩,⟨Z1366,Z5183,Z1366,Z1366⟩,⟨Z2238,(R Z5763 u100 100),Z2238,Z2238⟩,⟨(R u127 Z3166 127),(R (R Z6562 u98 98) u118 118),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z747 79),(R Z4397 u90 90),(R Z7743 u98 98),(R u79 Z747 79)⟩,⟨Z1519,(R Z5288 u84 84),Z1519,Z1519⟩,⟨Z2401,Z6082,Z2401,Z2401⟩,⟨(R u127 Z3296 127),Z6884,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3641,Z7127,(R u1 Z201 1)⟩,⟨Z1069,Z4791,Z1069,Z1069⟩,⟨Z1886,(R Z5425 u90 90),Z1886,Z1886⟩,⟨(R u113 Z2739 113),(R Z6228 u118 118),(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u65 Z434 65),Z3827,Z7265,(R u65 Z434 65)⟩,⟨(R u24 Z1202 24),(R (R Z5059 u84 84) u90 90),(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨Z2065,(R (R Z5550 u90 90) u100 100),Z2065,Z2065⟩,⟨(R u106 Z3008 106),Z6452,(R u106 Z3008 106),(R u106 Z3008 106)⟩⟩,⟨⟨(R u79 Z657 79),(R Z4242 u84 84),(R Z7592 u98 98),(R u79 Z657 79)⟩,⟨Z1398,(R (R Z5208 u84 84) u90 90),Z1398,Z1398⟩,⟨(R u106 (R u76 Z2281 76) 106),Z5823,(R u106 (R u76 Z2281 76) 106),(R u106 (R u76 Z2281 76) 106)⟩,⟨Z3216,(R Z6595 u118 118),Z3216,Z3216⟩⟩,⟨⟨(R u15 Z768 15),Z4468,Z7802,(R u15 Z768 15)⟩,⟨Z1550,(R Z5311 u84 84),Z1550,Z1550⟩,⟨Z2492,Z6108,Z2492,Z2492⟩,⟨Z3376,Z6916,Z3376,Z3376⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3489,Z7016,(R u65 Z19 65)⟩,⟨Z875,(R Z4588 u100 100),Z875,Z875⟩,⟨Z1655,(R Z5342 u100 100),Z1655,Z1655⟩,⟨(R u113 Z2531 113),Z6148,(R u113 Z2531 113),(R u113 Z2531 113)⟩⟩,⟨⟨Z276,Z3690,Z7189,Z276⟩,⟨(R u24 Z1091 24),(R Z4815 u90 90),(R u24 Z1091 24),(R u24 Z1091 24)⟩,⟨(R (R u102 (R Z1973 u98 98) 102) u118 118),Z5461,(R (R u102 (R Z1973 u98 98) 102) u118 118),(R (R u102 (R Z1973 u98 98) 102) u118 118)⟩,⟨(R u127 Z2834 127),Z6275,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u106 Z492 106),Z3878,(R Z7333 u98 98),(R u106 Z492 106)⟩,⟨Z1289,Z5091,Z1289,Z1289⟩,⟨Z2122,(R Z5615 u100 100),Z2122,Z2122⟩,⟨(R Z3092 u52 52),Z6500,(R Z3092 u52 52),(R Z3092 u52 52)⟩⟩,⟨⟨Z709,Z4306,(R Z7671 u118 118),Z709⟩,⟨Z1481,(R (R Z5233 u84 84) u90 90),Z1481,Z1481⟩,⟨Z2345,(R Z5915 u98 98),Z2345,Z2345⟩,⟨(R u127 Z3251 127),Z6635,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3553,Z7052,(R u1 Z42 1)⟩,⟨Z940,(R Z4751 u84 84),Z940,Z940⟩,⟨Z1765,(R Z5374 u100 100),Z1765,Z1765⟩,⟨(R u116 (R u113 Z2569 113) 116),Z6182,(R u116 (R u113 Z2569 113) 116),(R u116 (R u113 Z2569 113) 116)⟩⟩,⟨⟨Z300,Z3729,(R Z7225 u118 118),Z300⟩,⟨(R u24 Z1130 24),Z4854,(R u24 Z1130 24),(R u24 Z1130 24)⟩,⟨Z2010,Z5504,Z2010,Z2010⟩,⟨Z2912,Z6320,Z2912,Z2912⟩⟩,⟨⟨(R u79 Z556 79),Z4008,Z7411,(R u79 Z556 79)⟩,⟨Z1305,(R Z5128 u100 100),Z1305,Z1305⟩,⟨Z2189,Z5739,Z2189,Z2189⟩,⟨Z3124,(R Z6540 u98 98),Z3124,Z3124⟩⟩,⟨⟨(R u15 Z727 15),Z4354,Z7714,(R u15 Z727 15)⟩,⟨Z1505,(R Z5264 u84 84),Z1505,Z1505⟩,⟨(R u102 Z2383 102),(R Z6062 u98 98),(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨(R u63 Z3268 63),Z6675,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3613,Z7106,(R u65 Z126 65)⟩,⟨Z1032,(R Z4778 u84 84),Z1032,Z1032⟩,⟨(R Z1813 u100 100),Z5409,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u116 Z2684 116),Z6204,(R u116 Z2684 116),(R u116 Z2684 116)⟩⟩,⟨⟨(R Z375 u4 4),Z3763,(R Z7246 u118 118),(R Z375 u4 4)⟩,⟨(R u24 Z1190 24),Z4889,(R u24 Z1190 24),(R u24 Z1190 24)⟩,⟨Z2048,(R (R Z5532 u90 90) u100 100),Z2048,Z2048⟩,⟨Z2965,Z6420,Z2965,Z2965⟩⟩,⟨⟨(R u76 Z614 76),(R Z4194 u84 84),Z7567,(R u76 Z614 76)⟩,⟨Z1375,(R (R Z5194 u84 84) u90 90),Z1375,Z1375⟩,⟨Z2247,(R Z5767 u100 100),Z2247,Z2247⟩,⟨Z3188,(R Z6567 u98 98),Z3188,Z3188⟩⟩,⟨⟨(R u79 Z751 79),(R Z4405 u90 90),(R Z7754 u98 98),(R u79 Z751 79)⟩,⟨Z1529,(R Z5298 u84 84),Z1529,Z1529⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6088,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3300 127),Z6894,(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3647,Z7140,(R u65 Z226 65)⟩,⟨Z1074,Z4796,Z1074,Z1074⟩,⟨(R Z1894 u38 38),(R Z5430 u90 90),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R Z2750 u118 118),Z6234,(R Z2750 u118 118),(R Z2750 u118 118)⟩⟩,⟨⟨(R u65 Z446 65),Z3847,Z7274,(R u65 Z446 65)⟩,⟨(R u24 Z1206 24),(R Z5068 u84 84),(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨(R u102 Z2072 102),(R Z5564 u90 90),(R u102 Z2072 102),(R u102 Z2072 102)⟩,⟨(R u63 Z3025 63),Z6460,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z669,(R Z4246 u84 84),Z7604,Z669⟩,⟨Z1405,(R (R Z5212 u84 84) u100 100),Z1405,Z1405⟩,⟨Z2312,Z5828,Z2312,Z2312⟩,⟨(R Z3225 u118 118),Z6603,(R Z3225 u118 118),(R Z3225 u118 118)⟩⟩,⟨⟨(R u79 Z788 79),Z4510,(R Z7825 u118 118),(R u79 Z788 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5316,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2503,Z6120,Z2503,Z2503⟩,⟨Z3397,Z6939,Z3397,Z3397⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3496,(R Z7029 u118 118),(R u65 Z24 65)⟩,⟨Z888,Z4676,Z888,Z888⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5350,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2535 113),Z6155,(R u113 Z2535 113),(R u113 Z2535 113)⟩⟩,⟨⟨(R u102 Z283 102),Z3697,Z7193,(R u102 Z283 102)⟩,⟨Z1095,(R Z4822 u90 90),Z1095,Z1095⟩,⟨Z1978,(R Z5468 u100 100),Z1978,Z1978⟩,⟨(R u127 Z2846 127),(R Z6286 u118 118),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u106 Z503 106),Z3882,Z7342,(R u106 Z503 106)⟩,⟨Z1293,(R Z5103 u90 90),Z1293,Z1293⟩,⟨(R u106 Z2168 106),Z5698,(R u106 Z2168 106),(R u106 Z2168 106)⟩,⟨(R Z3096 u52 52),Z6514,(R Z3096 u52 52),(R Z3096 u52 52)⟩⟩,⟨⟨Z713,Z4318,(R Z7680 u118 118),Z713⟩,⟨Z1491,(R Z5243 u84 84),Z1491,Z1491⟩,⟨Z2352,Z6031,Z2352,Z2352⟩,⟨(R u127 Z3255 127),(R Z6647 u118 118),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3566,Z7067,(R u68 (R u65 Z62 65) 68)⟩,⟨(R Z964 u84 84),Z4757,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1773,(R Z5379 u100 100),Z1773,Z1773⟩,⟨(R u49 Z2609 49),Z6189,(R u49 Z2609 49),(R u49 Z2609 49)⟩⟩,⟨⟨(R u79 Z328 79),Z3741,Z7229,(R u79 Z328 79)⟩,⟨(R Z1176 u88 88),Z4858,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2025,(R Z5509 u90 90),Z2025,Z2025⟩,⟨(R u49 Z2929 49),Z6336,(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R u76 (R u68 Z600 68) 76),Z4128,(R Z7432 u118 118),(R u76 (R u68 Z600 68) 76)⟩,⟨Z1310,Z5144,Z1310,Z1310⟩,⟨Z2197,Z5746,Z2197,Z2197⟩,⟨(R u127 Z3151 127),(R Z6546 u98 98),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u15 Z734 15),Z4362,(R Z7721 u118 118),(R u15 Z734 15)⟩,⟨Z1510,(R (R Z5269 u84 84) u100 100),Z1510,Z1510⟩,⟨(R u106 Z2387 106),Z6068,(R u106 Z2387 106),(R u106 Z2387 106)⟩,⟨(R u63 Z3272 63),Z6687,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3618,Z7114,(R u65 Z130 65)⟩,⟨Z1051,(R Z4782 u84 84),Z1051,Z1051⟩,⟨Z1819,Z5414,Z1819,Z1819⟩,⟨(R u116 (R (R Z2697 u84 84) u100 100) 116),Z6214,(R u116 (R (R Z2697 u84 84) u100 100) 116),(R u116 (R (R Z2697 u84 84) u100 100) 116)⟩⟩,⟨⟨(R u68 Z392 68),Z3774,(R Z7252 u98 98),(R u68 Z392 68)⟩,⟨(R u24 Z1194 24),Z4894,(R u24 Z1194 24),(R u24 Z1194 24)⟩,⟨(R Z2052 u38 38),(R Z5540 u90 90),(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨(R Z2989 u42 42),Z6430,(R Z2989 u42 42),(R Z2989 u42 42)⟩⟩,⟨⟨(R u15 Z621 15),(R Z4204 u84 84),Z7577,(R u15 Z621 15)⟩,⟨Z1388,(R (R Z5198 u84 84) u100 100),Z1388,Z1388⟩,⟨(R (R Z2264 u12 12) u42 42),(R Z5778 u100 100),(R (R Z2264 u12 12) u42 42),(R (R Z2264 u12 12) u42 42)⟩,⟨Z3197,Z6575,Z3197,Z3197⟩⟩,⟨⟨(R u79 Z755 79),(R Z4416 u90 90),(R (R Z7768 u98 98) u118 118),(R u79 Z755 79)⟩,⟨Z1536,(R Z5302 u84 84),Z1536,Z1536⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6098,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3320,Z6904,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3656,(R Z7156 u118 118),(R u65 Z237 65)⟩,⟨(R u24 Z1078 24),Z4800,(R u24 Z1078 24),(R u24 Z1078 24)⟩,⟨(R u102 Z1900 102),Z5440,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨Z2775,Z6248,Z2775,Z2775⟩⟩,⟨⟨(R u65 Z452 65),Z3858,(R Z7285 u118 118),(R u65 Z452 65)⟩,⟨Z1242,(R Z5072 u84 84),Z1242,Z1242⟩,⟨Z2095,(R Z5577 u90 90),Z2095,Z2095⟩,⟨(R u127 Z3045 127),Z6474,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z690,(R Z4258 u90 90),(R Z7632 u118 118),Z690⟩,⟨(R u76 Z1426 76),(R Z5218 u84 84),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2326,Z5834,Z2326,Z2326⟩,⟨(R u63 Z3232 63),Z6611,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u79 Z792 79),Z4532,Z7833,(R u79 Z792 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5323,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2510 49),Z6126,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3420,Z6970,Z3420,Z3420⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3458,(R Z6980 u118 118),(R u1 Z4 1)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4548,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u24 Z1623 24),(R Z5329 u90 90),(R u24 Z1623 24),(R u24 Z1623 24)⟩,⟨(R u49 Z2524 49),Z6135,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z249,Z3666,(R Z7172 u118 118),Z249⟩,⟨Z1083,Z4807,Z1083,Z1083⟩,⟨Z1923,Z5451,Z1923,Z1923⟩,⟨Z2806,Z6259,Z2806,Z2806⟩⟩,⟨⟨(R (R Z481 u12 12) u42 42),Z3863,(R Z7305 u118 118),(R (R Z481 u12 12) u42 42)⟩,⟨Z1274,(R Z5078 u100 100),Z1274,Z1274⟩,⟨Z2109,(R Z5584 u90 90),Z2109,Z2109⟩,⟨(R u127 Z3057 127),Z6491,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z696,(R Z4274 u100 100),Z7642,Z696⟩,⟨Z1447,(R (R Z5223 u84 84) u90 90),Z1447,Z1447⟩,⟨Z2331,Z5859,Z2331,Z2331⟩,⟨(R u63 Z3239 63),(R Z6623 u118 118),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3514,Z7041,(R u65 Z30 65)⟩,⟨(R Z915 u90 90),Z4692,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5365,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2541,Z6166,Z2541,Z2541⟩⟩,⟨⟨(R u102 Z288 102),Z3706,Z7215,(R u102 Z288 102)⟩,⟨Z1119,Z4835,Z1119,Z1119⟩,⟨Z1990,Z5486,Z1990,Z1990⟩,⟨Z2855,Z6292,Z2855,Z2855⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),Z3915,(R Z7357 u98 98),(R u79 (R u76 Z539 76) 79)⟩,⟨Z1298,(R Z5110 u90 90),Z1298,Z1298⟩,⟨(R u106 Z2178 106),(R Z5715 u100 100),(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨(R u116 Z3108 116),Z6530,(R u116 Z3108 116),(R u116 Z3108 116)⟩⟩,⟨⟨Z718,(R Z4330 u100 100),(R Z7696 u98 98),Z718⟩,⟨Z1496,(R Z5254 u84 84),Z1496,Z1496⟩,⟨(R u106 Z2375 106),Z6038,(R u106 Z2375 106),(R u106 Z2375 106)⟩,⟨(R u127 Z3260 127),Z6659,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3579,Z7095,(R u65 Z69 65)⟩,⟨Z972,(R Z4769 u84 84),Z972,Z972⟩,⟨Z1787,Z5395,Z1787,Z1787⟩,⟨(R u116 (R u113 Z2624 113) 116),(R Z6195 u98 98),(R u116 (R u113 Z2624 113) 116),(R u116 (R u113 Z2624 113) 116)⟩⟩,⟨⟨(R u79 Z341 79),Z3749,Z7237,(R u79 Z341 79)⟩,⟨(R u24 Z1183 24),(R Z4867 u100 100),(R u24 Z1183 24),(R u24 Z1183 24)⟩,⟨Z2035,(R Z5520 u90 90),Z2035,Z2035⟩,⟨(R u113 Z2947 113),Z6404,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u76 (R u68 Z605 68) 76),Z4168,(R Z7459 u118 118),(R u76 (R u68 Z605 68) 76)⟩,⟨Z1362,(R Z5155 u100 100),Z1362,Z1362⟩,⟨Z2217,Z5751,Z2217,Z2217⟩,⟨(R u127 Z3163 127),(R Z6554 u98 98),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z744 79),(R (R Z4381 u90 90) u100 100),(R Z7732 u118 118),(R u79 Z744 79)⟩,⟨Z1516,(R (R Z5275 u84 84) u100 100),Z1516,Z1516⟩,⟨(R u106 (R u102 Z2392 102) 106),Z6078,(R u106 (R u102 Z2392 102) 106),(R u106 (R u102 Z2392 102) 106)⟩,⟨(R u127 Z3293 127),(R Z6710 u118 118),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3635,Z7122,(R u1 Z195 1)⟩,⟨Z1063,Z4787,Z1063,Z1063⟩,⟨(R (R Z1844 u4 4) u52 52),(R Z5420 u90 90),(R (R Z1844 u4 4) u52 52),(R (R Z1844 u4 4) u52 52)⟩,⟨(R u49 Z2707 49),Z6220,(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R u1 Z415 1),Z3816,Z7260,(R u1 Z415 1)⟩,⟨(R u24 Z1199 24),Z4902,(R u24 Z1199 24),(R u24 Z1199 24)⟩,⟨(R u102 Z2059 102),(R (R Z5547 u90 90) u100 100),(R u102 Z2059 102),(R u102 Z2059 102)⟩,⟨Z3002,(R Z6444 u118 118),Z3002,Z3002⟩⟩,⟨⟨(R u79 Z647 79),(R Z4232 u84 84),Z7587,(R u79 Z647 79)⟩,⟨Z1394,(R Z5205 u84 84),Z1394,Z1394⟩,⟨(R u76 Z2275 76),(R Z5784 u100 100),(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨Z3210,Z6584,Z3210,Z3210⟩⟩,⟨⟨(R u15 Z762 15),Z4448,Z7787,(R u15 Z762 15)⟩,⟨(R Z1547 u90 90),(R Z5308 u84 84),(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨Z2478,Z6104,Z2478,Z2478⟩,⟨Z3327,Z6910,Z3327,Z3327⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3465,(R (R Z6999 u98 98) u118 118),(R u1 Z9 1)⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z4576 u100 100),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1645,(R Z5337 u90 90),Z1645,Z1645⟩,⟨(R u113 Z2528 113),Z6143,(R u113 Z2528 113),(R u113 Z2528 113)⟩⟩,⟨⟨(R Z272 u38 38),Z3684,Z7183,(R Z272 u38 38)⟩,⟨(R u24 Z1088 24),Z4811,(R u24 Z1088 24),(R u24 Z1088 24)⟩,⟨(R u102 Z1965 102),Z5458,(R u102 Z1965 102),(R u102 Z1965 102)⟩,⟨(R u63 Z2823 63),Z6270,(R u63 Z2823 63),(R u63 Z2823 63)⟩⟩,⟨⟨(R (R Z485 u12 12) u42 42),Z3873,Z7328,(R (R Z485 u12 12) u42 42)⟩,⟨(R Z1285 u90 90),Z5086,(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨(R u106 Z2115 106),Z5605,(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨Z3068,(R Z6496 u98 98),Z3068,Z3068⟩⟩,⟨⟨Z705,Z4298,Z7655,Z705⟩,⟨Z1478,(R (R Z5229 u84 84) u90 90),Z1478,Z1478⟩,⟨Z2342,Z5865,Z2342,Z2342⟩,⟨(R u127 Z3248 127),Z6631,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩,⟨⟨⟨Z35,Z3546,Z7046,Z35⟩,⟨Z926,Z4712,Z926,Z926⟩,⟨(R Z1735 u38 38),Z5370,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u49 Z2549 49),Z6172,(R u49 Z2549 49),(R u49 Z2549 49)⟩⟩,⟨⟨(R u102 Z292 102),Z3722,Z7220,(R u102 Z292 102)⟩,⟨(R (R Z1126 u88 88) u118 118),(R Z4849 u100 100),(R (R Z1126 u88 88) u118 118),(R (R Z1126 u88 88) u118 118)⟩,⟨Z2006,Z5497,Z2006,Z2006⟩,⟨(R u116 Z2891 116),(R Z6310 u98 98),(R u116 Z2891 116),(R u116 Z2891 116)⟩⟩,⟨⟨(R u79 Z550 79),Z3990,Z7382,(R u79 Z550 79)⟩,⟨Z1302,(R Z5114 u90 90),Z1302,Z1302⟩,⟨(R u106 (R Z2186 u98 98) 106),Z5728,(R u106 (R Z2186 u98 98) 106),(R u106 (R Z2186 u98 98) 106)⟩,⟨(R u116 Z3115 116),(R Z6536 u98 98),(R u116 Z3115 116),(R u116 Z3115 116)⟩⟩,⟨⟨Z722,Z4346,Z7707,Z722⟩,⟨Z1501,(R Z5260 u84 84),Z1501,Z1501⟩,⟨(R u106 Z2380 106),Z6050,(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨(R u63 Z3265 63),Z6671,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3595,Z7100,(R u68 (R u65 Z116 65) 68)⟩,⟨Z1023,(R Z4773 u84 84),Z1023,Z1023⟩,⟨Z1808,Z5405,Z1808,Z1808⟩,⟨(R u113 Z2635 113),Z6200,(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨Z349,Z3760,Z7241,Z349⟩,⟨(R u24 Z1187 24),Z4880,(R u24 Z1187 24),(R u24 Z1187 24)⟩,⟨Z2039,(R Z5528 u90 90),Z2039,Z2039⟩,⟨(R u113 Z2956 113),(R Z6411 u98 98),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u76 (R u68 Z609 68) 76),(R Z4190 u84 84),Z7479,(R u76 (R u68 Z609 68) 76)⟩,⟨Z1369,Z5189,Z1369,Z1369⟩,⟨Z2240,(R Z5764 u100 100),Z2240,Z2240⟩,⟨Z3175,(R (R Z6563 u98 98) u118 118),Z3175,Z3175⟩⟩,⟨⟨(R u79 Z748 79),(R Z4399 u90 90),(R Z7749 u98 98),(R u79 Z748 79)⟩,⟨Z1520,(R Z5289 u84 84),Z1520,Z1520⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6083,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3297 127),Z6889,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3642,(R Z7130 u98 98),(R u1 Z213 1)⟩,⟨Z1070,Z4793,Z1070,Z1070⟩,⟨Z1891,(R Z5427 u90 90),Z1891,Z1891⟩,⟨(R u113 Z2743 113),Z6230,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u65 Z437 65),Z3829,Z7267,(R u65 Z437 65)⟩,⟨(R u24 Z1203 24),(R Z5062 u84 84),(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨Z2066,(R Z5560 u90 90),Z2066,Z2066⟩,⟨(R Z3013 u90 90),(R Z6455 u98 98),(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨(R u79 Z658 79),(R Z4243 u84 84),(R Z7596 u98 98),(R u79 Z658 79)⟩,⟨Z1399,(R Z5209 u84 84),Z1399,Z1399⟩,⟨(R u106 (R u76 Z2284 76) 106),Z5824,(R u106 (R u76 Z2284 76) 106),(R u106 (R u76 Z2284 76) 106)⟩,⟨Z3219,(R Z6596 u118 118),Z3219,Z3219⟩⟩,⟨⟨(R u79 (R u76 Z785 76) 79),Z4472,Z7808,(R u79 (R u76 Z785 76) 79)⟩,⟨(R Z1551 u90 90),(R Z5312 u84 84),(R Z1551 u90 90),(R Z1551 u90 90)⟩,⟨Z2498,Z6110,Z2498,Z2498⟩,⟨Z3378,Z6919,Z3378,Z3378⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3491,Z7017,(R u65 Z20 65)⟩,⟨Z885,Z4628,Z885,Z885⟩,⟨(R Z1656 u88 88),Z5344,(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u113 Z2532 113),Z6150,(R u113 Z2532 113),(R u113 Z2532 113)⟩⟩,⟨⟨(R u102 Z277 102),Z3691,Z7190,(R u102 Z277 102)⟩,⟨(R u24 Z1092 24),(R (R Z4816 u90 90) u100 100),(R u24 Z1092 24),(R u24 Z1092 24)⟩,⟨(R (R u102 (R Z1975 u98 98) 102) u118 118),Z5462,(R (R u102 (R Z1975 u98 98) 102) u118 118),(R (R u102 (R Z1975 u98 98) 102) u118 118)⟩,⟨(R u127 Z2837 127),Z6278,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u76 Z496 76),Z3879,Z7334,(R u76 Z496 76)⟩,⟨Z1290,Z5099,Z1290,Z1290⟩,⟨Z2135,Z5662,Z2135,Z2135⟩,⟨(R Z3093 u52 52),Z6503,(R Z3093 u52 52),(R Z3093 u52 52)⟩⟩,⟨⟨Z710,Z4310,Z7672,Z710⟩,⟨Z1482,(R (R Z5234 u84 84) u90 90),Z1482,Z1482⟩,⟨Z2347,Z5935,Z2347,Z2347⟩,⟨(R u127 Z3252 127),Z6636,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3560,Z7055,(R u1 Z43 1)⟩,⟨Z941,Z4752,Z941,Z941⟩,⟨Z1770,(R Z5376 u100 100),Z1770,Z1770⟩,⟨(R u116 (R u113 Z2571 113) 116),Z6184,(R u116 (R u113 Z2571 113) 116),(R u116 (R u113 Z2571 113) 116)⟩⟩,⟨⟨(R u15 Z308 15),Z3733,Z7226,(R u15 Z308 15)⟩,⟨Z1167,Z4855,Z1167,Z1167⟩,⟨Z2015,Z5505,Z2015,Z2015⟩,⟨(R u49 Z2914 49),Z6328,(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨(R u79 Z557 79),Z4028,Z7422,(R u79 Z557 79)⟩,⟨Z1306,Z5137,Z1306,Z1306⟩,⟨Z2191,Z5740,Z2191,Z2191⟩,⟨(R u63 Z3127 63),(R Z6542 u98 98),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u15 Z728 15),Z4356,(R Z7716 u118 118),(R u15 Z728 15)⟩,⟨Z1506,(R Z5265 u84 84),Z1506,Z1506⟩,⟨Z2384,(R Z6063 u98 98),Z2384,Z2384⟩,⟨(R u63 Z3269 63),(R Z6682 u118 118),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3614,Z7107,(R u65 Z127 65)⟩,⟨Z1045,(R Z4779 u84 84),Z1045,Z1045⟩,⟨(R Z1814 u100 100),Z5410,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u116 (R Z2694 u100 100) 116),Z6207,(R u116 (R Z2694 u100 100) 116),(R u116 (R Z2694 u100 100) 116)⟩⟩,⟨⟨(R u68 Z380 68),Z3764,Z7247,(R u68 Z380 68)⟩,⟨(R u24 Z1191 24),Z4890,(R u24 Z1191 24),(R u24 Z1191 24)⟩,⟨Z2049,(R Z5536 u90 90),Z2049,Z2049⟩,⟨Z2969,Z6422,Z2969,Z2969⟩⟩,⟨⟨Z618,(R Z4196 u84 84),Z7571,Z618⟩,⟨Z1376,(R Z5195 u84 84),Z1376,Z1376⟩,⟨Z2248,(R Z5774 u100 100),Z2248,Z2248⟩,⟨Z3194,(R Z6568 u98 98),Z3194,Z3194⟩⟩,⟨⟨(R u79 Z752 79),(R Z4407 u90 90),(R Z7759 u98 98),(R u79 Z752 79)⟩,⟨Z1530,(R Z5299 u84 84),Z1530,Z1530⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z6094 u118 118),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3316,(R Z6899 u118 118),Z3316,Z3316⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3651,Z7144,(R u65 Z227 65)⟩,⟨Z1075,Z4797,Z1075,Z1075⟩,⟨(R Z1896 u38 38),Z5431,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨Z2762,Z6242,Z2762,Z2762⟩⟩,⟨⟨(R u65 Z447 65),Z3848,(R Z7276 u118 118),(R u65 Z447 65)⟩,⟨Z1235,(R Z5069 u84 84),Z1235,Z1235⟩,⟨Z2076,(R Z5573 u90 90),Z2076,Z2076⟩,⟨(R u63 Z3035 63),Z6464,(R u63 Z3035 63),(R u63 Z3035 63)⟩⟩,⟨⟨Z671,(R Z4247 u84 84),Z7613,Z671⟩,⟨Z1407,(R Z5214 u84 84),Z1407,Z1407⟩,⟨Z2318,Z5829,Z2318,Z2318⟩,⟨(R Z3227 u118 118),Z6607,(R Z3227 u118 118),(R Z3227 u118 118)⟩⟩,⟨⟨(R u79 (R u76 Z789 76) 79),Z4512,(R Z7828 u118 118),(R u79 (R u76 Z789 76) 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5317 u100 100),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2504,Z6122,Z2504,Z2504⟩,⟨Z3412,(R Z6944 u118 118),Z3412,Z3412⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3498,(R Z7036 u118 118),(R u65 Z25 65)⟩,⟨Z889,Z4678,Z889,Z889⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5351,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2537 113),Z6156,(R u113 Z2537 113),(R u113 Z2537 113)⟩⟩,⟨⟨Z284,Z3699,Z7195,Z284⟩,⟨Z1096,(R Z4823 u90 90),Z1096,Z1096⟩,⟨Z1980,(R Z5470 u100 100),Z1980,Z1980⟩,⟨(R u127 Z2847 127),(R Z6287 u118 118),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨Z512,Z3883,Z7346,Z512⟩,⟨Z1294,(R Z5104 u90 90),Z1294,Z1294⟩,⟨(R u106 Z2169 106),(R Z5709 u100 100),(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨(R Z3097 u52 52),Z6515,(R Z3097 u52 52),(R Z3097 u52 52)⟩⟩,⟨⟨Z714,Z4320,Z7681,Z714⟩,⟨Z1492,(R Z5244 u84 84),Z1492,Z1492⟩,⟨Z2358,Z6032,Z2358,Z2358⟩,⟨(R u127 Z3256 127),Z6651,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3570,Z7069,(R u68 (R u65 Z63 65) 68)⟩,⟨(R Z965 u84 84),Z4764,(R Z965 u84 84),(R Z965 u84 84)⟩,⟨Z1774,(R Z5380 u100 100),Z1774,Z1774⟩,⟨(R u49 Z2610 49),Z6190,(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨(R u79 Z331 79),Z3742,Z7231,(R u79 Z331 79)⟩,⟨(R Z1177 u88 88),(R Z4860 u100 100),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2027,(R Z5510 u90 90),Z2027,Z2027⟩,⟨(R u49 Z2932 49),(R Z6342 u118 118),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u76 Z601 76),Z4130,(R Z7442 u118 118),(R u76 Z601 76)⟩,⟨Z1311,Z5147,Z1311,Z1311⟩,⟨Z2203,Z5747,Z2203,Z2203⟩,⟨(R u127 Z3152 127),(R Z6547 u98 98),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u15 Z735 15),Z4366,Z7723,(R u15 Z735 15)⟩,⟨Z1511,(R (R Z5271 u84 84) u100 100),Z1511,Z1511⟩,⟨(R u102 Z2388 102),Z6070,(R u102 Z2388 102),(R u102 Z2388 102)⟩,⟨(R u63 Z3273 63),Z6688,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨(R u76 (R u68 Z172 68) 76),Z3619,Z7117,(R u76 (R u68 Z172 68) 76)⟩,⟨Z1052,(R Z4783 u84 84),Z1052,Z1052⟩,⟨Z1820,Z5416,Z1820,Z1820⟩,⟨(R u116 (R (R Z2698 u84 84) u100 100) 116),Z6215,(R u116 (R (R Z2698 u84 84) u100 100) 116),(R u116 (R (R Z2698 u84 84) u100 100) 116)⟩⟩,⟨⟨(R u68 Z397 68),Z3810,(R (R Z7255 u98 98) u118 118),(R u68 Z397 68)⟩,⟨(R u24 Z1195 24),Z4898,(R u24 Z1195 24),(R u24 Z1195 24)⟩,⟨(R Z2053 u38 38),(R Z5541 u90 90),(R Z2053 u38 38),(R Z2053 u38 38)⟩,⟨(R Z2990 u42 42),Z6432,(R Z2990 u42 42),(R Z2990 u42 42)⟩⟩,⟨⟨(R u15 Z622 15),(R Z4210 u84 84),Z7581,(R u15 Z622 15)⟩,⟨Z1389,(R Z5200 u84 84),Z1389,Z1389⟩,⟨(R (R Z2266 u12 12) u42 42),(R Z5779 u100 100),(R (R Z2266 u12 12) u42 42),(R (R Z2266 u12 12) u42 42)⟩,⟨Z3200,Z6576,Z3200,Z3200⟩⟩,⟨⟨(R u79 Z757 79),(R Z4418 u90 90),Z7769,(R u79 Z757 79)⟩,⟨Z1540,(R Z5303 u84 84),Z1540,Z1540⟩,⟨Z2454,Z6099,Z2454,Z2454⟩,⟨Z3322,Z6905,Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3658,Z7157,(R u65 Z238 65)⟩,⟨(R u24 Z1079 24),Z4801,(R u24 Z1079 24),(R u24 Z1079 24)⟩,⟨(R u102 Z1901 102),Z5441,(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R Z2776 u38 38),Z6252,(R Z2776 u38 38),(R Z2776 u38 38)⟩⟩,⟨⟨Z455,Z3859,Z7286,Z455⟩,⟨Z1256,Z5073,Z1256,Z1256⟩,⟨(R Z2104 u42 42),(R Z5579 u90 90),(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R u127 Z3049 127),Z6476,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z691,Z4262,Z7636,Z691⟩,⟨Z1427,(R Z5219 u84 84),Z1427,Z1427⟩,⟨Z2327,Z5853,Z2327,Z2327⟩,⟨(R u63 Z3233 63),Z6612,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u79 Z793 79),Z4536,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5324,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2511 49),Z6128,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3451,Z6971,Z3451,Z3451⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3460,Z6985,(R u1 Z5 1)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4552,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u24 Z1624 24),(R (R Z5330 u90 90) u100 100),(R u24 Z1624 24),(R u24 Z1624 24)⟩,⟨(R u113 Z2525 113),Z6136,(R u113 Z2525 113),(R u113 Z2525 113)⟩⟩,⟨⟨Z261,Z3670,Z7175,Z261⟩,⟨Z1085,Z4808,Z1085,Z1085⟩,⟨(R u102 Z1952 102),Z5453,(R u102 Z1952 102),(R u102 Z1952 102)⟩,⟨(R u63 Z2814 63),Z6260,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R (R Z482 u12 12) u42 42),Z3864,Z7306,(R (R Z482 u12 12) u42 42)⟩,⟨Z1280,Z5080,Z1280,Z1280⟩,⟨(R u106 Z2110 106),(R Z5585 u90 90),(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨(R u127 Z3061 127),Z6492,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z697,(R Z4276 u100 100),(R Z7645 u98 98),Z697⟩,⟨Z1452,(R (R Z5224 u84 84) u90 90),Z1452,Z1452⟩,⟨Z2338,Z5862,Z2338,Z2338⟩,⟨(R u63 Z3242 63),(R Z6624 u118 118),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3517,Z7042,(R u65 Z31 65)⟩,⟨Z917,Z4694,Z917,Z917⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5367,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2546 49),Z6167,(R u49 Z2546 49),(R u49 Z2546 49)⟩⟩,⟨⟨(R u102 Z289 102),Z3716,Z7216,(R u102 Z289 102)⟩,⟨(R Z1123 u88 88),Z4836,(R Z1123 u88 88),(R Z1123 u88 88)⟩,⟨Z2001,Z5487,Z2001,Z2001⟩,⟨Z2859,Z6298,Z2859,Z2859⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),(R Z3982 u84 84),(R Z7361 u98 98),(R u79 (R u76 Z543 76) 79)⟩,⟨Z1299,(R Z5111 u90 90),Z1299,Z1299⟩,⟨(R u106 Z2181 106),(R Z5716 u100 100),(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨(R u116 Z3111 116),Z6532,(R u116 Z3111 116),(R u116 Z3111 116)⟩⟩,⟨⟨Z719,(R Z4332 u100 100),Z7701,Z719⟩,⟨Z1497,(R Z5255 u84 84),Z1497,Z1497⟩,⟨(R u102 Z2376 102),Z6039,(R u102 Z2376 102),(R u102 Z2376 102)⟩,⟨(R u127 Z3261 127),(R Z6667 u118 118),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨Z88,Z3589,Z7096,Z88⟩,⟨(R u24 Z975 24),(R (R Z4770 u84 84) u90 90),(R u24 Z975 24),(R u24 Z975 24)⟩,⟨Z1788,Z5396,Z1788,Z1788⟩,⟨(R u113 Z2632 113),(R Z6196 u98 98),(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨(R u79 Z343 79),Z3756,(R Z7238 u98 98),(R u79 Z343 79)⟩,⟨(R u24 Z1184 24),Z4877,(R u24 Z1184 24),(R u24 Z1184 24)⟩,⟨Z2036,(R Z5521 u90 90),Z2036,Z2036⟩,⟨(R u113 Z2952 113),Z6406,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u76 (R u68 Z606 68) 76),Z4172,Z7469,(R u76 (R u68 Z606 68) 76)⟩,⟨Z1363,(R Z5156 u100 100),Z1363,Z1363⟩,⟨Z2236,Z5752,Z2236,Z2236⟩,⟨(R u127 Z3164 127),(R Z6555 u98 98),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z745 79),(R (R Z4383 u90 90) u100 100),(R Z7734 u98 98),(R u79 Z745 79)⟩,⟨Z1517,(R (R Z5276 u84 84) u100 100),Z1517,Z1517⟩,⟨(R u106 Z2393 106),Z6079,(R u106 Z2393 106),(R u106 Z2393 106)⟩,⟨(R u127 Z3294 127),(R Z6711 u118 118),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3637,Z7123,(R u1 Z199 1)⟩,⟨Z1064,Z4788,Z1064,Z1064⟩,⟨Z1871,(R (R Z5421 u90 90) u100 100),Z1871,Z1871⟩,⟨(R u49 Z2719 49),(R Z6226 u118 118),(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u1 Z421 1),Z3817,(R Z7263 u118 118),(R u1 Z421 1)⟩,⟨(R u24 Z1200 24),(R Z5057 u84 84),(R u24 Z1200 24),(R u24 Z1200 24)⟩,⟨(R u102 Z2060 102),(R (R Z5548 u90 90) u100 100),(R u102 Z2060 102),(R u102 Z2060 102)⟩,⟨(R u106 Z3003 106),Z6446,(R u106 Z3003 106),(R u106 Z3003 106)⟩⟩,⟨⟨(R u79 Z648 79),(R Z4240 u84 84),(R Z7588 u98 98),(R u79 Z648 79)⟩,⟨Z1395,(R Z5206 u84 84),Z1395,Z1395⟩,⟨(R u76 Z2278 76),(R Z5785 u100 100),(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨Z3213,Z6587,Z3213,Z3213⟩⟩,⟨⟨(R u15 Z766 15),Z4456,(R Z7789 u118 118),(R u15 Z766 15)⟩,⟨(R Z1548 u90 90),(R Z5309 u84 84),(R Z1548 u90 90),(R Z1548 u90 90)⟩,⟨Z2479,Z6106,Z2479,Z2479⟩,⟨Z3372,Z6912,Z3372,Z3372⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3467,Z7002,(R u1 Z12 1)⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z4580 u100 100),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R Z1653 u88 88),(R Z5338 u90 90),(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R u113 Z2529 113),Z6144,(R u113 Z2529 113),(R u113 Z2529 113)⟩⟩,⟨⟨(R Z273 u38 38),Z3686,(R Z7186 u118 118),(R Z273 u38 38)⟩,⟨(R u24 Z1089 24),Z4812,(R u24 Z1089 24),(R u24 Z1089 24)⟩,⟨(R (R u102 (R Z1971 u98 98) 102) u118 118),Z5459,(R (R u102 (R Z1971 u98 98) 102) u118 118),(R (R u102 (R Z1971 u98 98) 102) u118 118)⟩,⟨(R u63 Z2824 63),Z6271,(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨(R u76 Z486 76),Z3874,Z7331,(R u76 Z486 76)⟩,⟨(R Z1286 u90 90),Z5087,(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨(R u106 Z2116 106),Z5606,(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨Z3071,Z6498,Z3071,Z3071⟩⟩,⟨⟨Z706,Z4300,Z7662,Z706⟩,⟨Z1479,(R (R Z5231 u84 84) u90 90),Z1479,Z1479⟩,⟨Z2343,Z5871,Z2343,Z2343⟩,⟨(R u127 Z3249 127),Z6632,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3547,Z7048,(R u1 Z40 1)⟩,⟨Z936,Z4716,Z936,Z936⟩,⟨(R Z1736 u42 42),Z5371,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u49 Z2550 49),Z6174,(R u49 Z2550 49),(R u49 Z2550 49)⟩⟩,⟨⟨(R u102 Z293 102),Z3725,Z7222,(R u102 Z293 102)⟩,⟨(R (R Z1128 u88 88) u118 118),Z4851,(R (R Z1128 u88 88) u118 118),(R (R Z1128 u88 88) u118 118)⟩,⟨Z2007,Z5499,Z2007,Z2007⟩,⟨(R u116 Z2902 116),(R Z6311 u98 98),(R u116 Z2902 116),(R u116 Z2902 116)⟩⟩,⟨⟨(R u79 Z551 79),Z3992,Z7391,(R u79 Z551 79)⟩,⟨Z1303,(R Z5117 u100 100),Z1303,Z1303⟩,⟨(R u106 (R Z2187 u98 98) 106),Z5729,(R u106 (R Z2187 u98 98) 106),(R u106 (R Z2187 u98 98) 106)⟩,⟨(R u116 Z3117 116),(R Z6538 u98 98),(R u116 Z3117 116),(R u116 Z3117 116)⟩⟩,⟨⟨Z723,Z4348,Z7708,Z723⟩,⟨Z1503,(R Z5262 u84 84),Z1503,Z1503⟩,⟨(R u106 Z2381 106),Z6052,(R u106 Z2381 106),(R u106 Z2381 106)⟩,⟨(R u63 Z3266 63),Z6672,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3596,Z7102,(R u68 (R u65 Z117 65) 68)⟩,⟨Z1025,(R (R Z4774 u84 84) u100 100),Z1025,Z1025⟩,⟨Z1809,Z5406,Z1809,Z1809⟩,⟨(R u113 Z2636 113),Z6202,(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨Z353,Z3761,Z7243,Z353⟩,⟨(R u24 Z1188 24),Z4881,(R u24 Z1188 24),(R u24 Z1188 24)⟩,⟨Z2040,(R Z5530 u90 90),Z2040,Z2040⟩,⟨(R u113 Z2958 113),(R Z6412 u98 98),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u76 Z610 76),(R Z4191 u84 84),(R Z7481 u118 118),(R u76 Z610 76)⟩,⟨Z1370,Z5191,Z1370,Z1370⟩,⟨Z2241,(R Z5765 u100 100),Z2241,Z2241⟩,⟨Z3177,(R (R Z6564 u98 98) u118 118),Z3177,Z3177⟩⟩,⟨⟨(R u79 Z749 79),(R Z4400 u90 90),(R (R Z7752 u98 98) u118 118),(R u79 Z749 79)⟩,⟨Z1525,(R Z5290 u84 84),Z1525,Z1525⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6084,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3298 127),Z6890,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3644,(R Z7132 u98 98),(R u65 Z221 65)⟩,⟨Z1071,Z4794,Z1071,Z1071⟩,⟨(R Z1892 u38 38),(R Z5428 u90 90),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u113 Z2744 113),Z6231,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u65 Z440 65),Z3830,Z7271,(R u65 Z440 65)⟩,⟨(R u24 Z1204 24),(R (R Z5063 u84 84) u100 100),(R u24 Z1204 24),(R u24 Z1204 24)⟩,⟨(R u102 Z2070 102),(R Z5562 u90 90),(R u102 Z2070 102),(R u102 Z2070 102)⟩,⟨Z3018,(R Z6456 u98 98),Z3018,Z3018⟩⟩,⟨⟨(R u79 Z659 79),(R Z4244 u84 84),Z7598,(R u79 Z659 79)⟩,⟨Z1401,(R Z5210 u84 84),Z1401,Z1401⟩,⟨(R u76 Z2287 76),Z5825,(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨Z3222,Z6599,Z3222,Z3222⟩⟩,⟨⟨(R u79 Z786 79),Z4492,Z7811,(R u79 Z786 79)⟩,⟨(R Z1552 u90 90),(R Z5313 u90 90),(R Z1552 u90 90),(R Z1552 u90 90)⟩,⟨Z2501,Z6112,Z2501,Z2501⟩,⟨Z3380,(R Z6930 u118 118),Z3380,Z3380⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3493,(R Z7020 u118 118),(R u65 Z21 65)⟩,⟨Z886,Z4634,Z886,Z886⟩,⟨(R Z1657 u88 88),Z5348,(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u113 Z2533 113),Z6151,(R u113 Z2533 113),(R u113 Z2533 113)⟩⟩,⟨⟨Z281,Z3694,Z7191,Z281⟩,⟨Z1093,(R Z4818 u90 90),Z1093,Z1093⟩,⟨(R (R u102 (R Z1976 u98 98) 102) u118 118),Z5463,(R (R u102 (R Z1976 u98 98) 102) u118 118),(R (R u102 (R Z1976 u98 98) 102) u118 118)⟩,⟨(R u127 Z2840 127),Z6279,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u106 (R u76 Z498 76) 106),Z3880,Z7336,(R u106 (R u76 Z498 76) 106)⟩,⟨Z1291,Z5101,Z1291,Z1291⟩,⟨(R u106 Z2163 106),(R Z5667 u100 100),(R u106 Z2163 106),(R u106 Z2163 106)⟩,⟨Z3094,Z6504,Z3094,Z3094⟩⟩,⟨⟨Z711,Z4312,Z7673,Z711⟩,⟨Z1483,(R Z5236 u84 84),Z1483,Z1483⟩,⟨Z2348,(R Z5947 u118 118),Z2348,Z2348⟩,⟨(R u127 Z3253 127),Z6639,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3563,Z7056,(R u1 Z44 1)⟩,⟨Z960,Z4753,Z960,Z960⟩,⟨Z1771,(R Z5377 u100 100),Z1771,Z1771⟩,⟨(R u113 Z2576 113),Z6186,(R u113 Z2576 113),(R u113 Z2576 113)⟩⟩,⟨⟨(R u15 Z309 15),Z3735,Z7227,(R u15 Z309 15)⟩,⟨Z1168,Z4856,Z1168,Z1168⟩,⟨Z2016,Z5506,Z2016,Z2016⟩,⟨(R u49 Z2920 49),Z6330,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u76 (R u68 Z593 68) 76),Z4036,Z7423,(R u76 (R u68 Z593 68) 76)⟩,⟨Z1307,(R Z5138 u100 100),Z1307,Z1307⟩,⟨Z2192,Z5741,Z2192,Z2192⟩,⟨(R u63 Z3128 63),(R Z6543 u98 98),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u15 Z731 15),Z4358,Z7717,(R u15 Z731 15)⟩,⟨Z1507,(R Z5266 u84 84),Z1507,Z1507⟩,⟨(R u106 (R u102 Z2385 102) 106),(R Z6064 u98 98),(R u106 (R u102 Z2385 102) 106),(R u106 (R u102 Z2385 102) 106)⟩,⟨(R u63 Z3270 63),(R Z6683 u118 118),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3615,Z7111,(R u65 Z128 65)⟩,⟨Z1046,(R Z4780 u84 84),Z1046,Z1046⟩,⟨(R Z1815 u100 100),Z5412,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u116 (R Z2695 u84 84) 116),Z6210,(R u116 (R Z2695 u84 84) 116),(R u116 (R Z2695 u84 84) 116)⟩⟩,⟨⟨(R u68 Z386 68),Z3765,(R Z7248 u98 98),(R u68 Z386 68)⟩,⟨(R u24 Z1192 24),Z4891,(R u24 Z1192 24),(R u24 Z1192 24)⟩,⟨Z2050,(R Z5538 u90 90),Z2050,Z2050⟩,⟨Z2978,Z6424,Z2978,Z2978⟩⟩,⟨⟨(R u15 Z619 15),(R (R Z4197 u84 84) u90 90),Z7573,(R u15 Z619 15)⟩,⟨Z1381,(R Z5196 u84 84),Z1381,Z1381⟩,⟨Z2250,(R Z5775 u100 100),Z2250,Z2250⟩,⟨Z3195,Z6571,Z3195,Z3195⟩⟩,⟨⟨(R u79 Z753 79),(R Z4408 u90 90),(R (R Z7761 u98 98) u118 118),(R u79 Z753 79)⟩,⟨Z1534,(R Z5300 u84 84),Z1534,Z1534⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6095 u118 118),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3317,Z6901,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3652,Z7147,(R u65 Z232 65)⟩,⟨Z1076,Z4798,Z1076,Z1076⟩,⟨Z1897,Z5432,Z1897,Z1897⟩,⟨Z2768,Z6244,Z2768,Z2768⟩⟩,⟨⟨(R u65 Z449 65),Z3849,Z7277,(R u65 Z449 65)⟩,⟨Z1236,(R Z5070 u84 84),Z1236,Z1236⟩,⟨(R Z2081 u100 100),(R Z5575 u90 90),(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨(R u63 Z3036 63),Z6466,(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨Z688,Z4254,Z7617,Z688⟩,⟨Z1409,(R Z5216 u84 84),Z1409,Z1409⟩,⟨Z2319,Z5832,Z2319,Z2319⟩,⟨(R Z3228 u118 118),Z6608,(R Z3228 u118 118),(R Z3228 u118 118)⟩⟩,⟨⟨(R u79 (R u76 Z790 76) 79),(R Z4516 u100 100),Z7829,(R u79 (R u76 Z790 76) 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5319,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2505,Z6124,Z2505,Z2505⟩,⟨Z3417,Z6962,Z3417,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3500,Z7037,(R u65 Z26 65)⟩,⟨(R (R Z911 u84 84) u90 90),Z4680,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5352,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2538 113),(R Z6162 u118 118),(R u113 Z2538 113),(R u113 Z2538 113)⟩⟩,⟨⟨Z285,Z3701,Z7197,Z285⟩,⟨Z1107,(R Z4824 u90 90),Z1107,Z1107⟩,⟨Z1983,(R Z5471 u100 100),Z1983,Z1983⟩,⟨(R u127 Z2849 127),(R Z6288 u118 118),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u15 Z524 15),Z3885,(R Z7351 u118 118),(R u15 Z524 15)⟩,⟨Z1295,(R (R Z5105 u90 90) u100 100),Z1295,Z1295⟩,⟨(R u106 Z2172 106),(R Z5711 u100 100),(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨(R u116 Z3099 116),Z6516,(R u116 Z3099 116),(R u116 Z3099 116)⟩⟩,⟨⟨Z715,Z4322,(R Z7690 u98 98),Z715⟩,⟨Z1493,(R Z5245 u84 84),Z1493,Z1493⟩,⟨Z2364,Z6034,Z2364,Z2364⟩,⟨(R u127 Z3257 127),Z6652,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3572,Z7071,(R u68 (R u65 Z64 65) 68)⟩,⟨(R Z966 u84 84),Z4765,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1782,(R Z5381 u100 100),Z1782,Z1782⟩,⟨(R u116 (R u113 Z2621 113) 116),Z6191,(R u116 (R u113 Z2621 113) 116),(R u116 (R u113 Z2621 113) 116)⟩⟩,⟨⟨(R u79 Z334 79),Z3745,Z7233,(R u79 Z334 79)⟩,⟨(R Z1179 u88 88),(R Z4864 u100 100),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2028,(R Z5515 u90 90),Z2028,Z2028⟩,⟨(R u113 Z2940 113),Z6347,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u76 (R u68 Z602 68) 76),(R Z4136 u90 90),(R Z7448 u98 98),(R u76 (R u68 Z602 68) 76)⟩,⟨Z1314,(R Z5151 u100 100),Z1314,Z1314⟩,⟨Z2204,Z5748,Z2204,Z2204⟩,⟨(R u127 Z3153 127),(R Z6548 u98 98),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u15 Z741 15),(R Z4369 u90 90),(R Z7725 u118 118),(R u15 Z741 15)⟩,⟨Z1512,(R (R Z5272 u84 84) u100 100),Z1512,Z1512⟩,⟨(R u102 Z2389 102),Z6071,(R u102 Z2389 102),(R u102 Z2389 102)⟩,⟨(R u63 Z3274 63),(R Z6695 u118 118),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩⟩,⟨⟨⟨(R u76 (R u68 Z178 68) 76),Z3620,(R Z7118 u98 98),(R u76 (R u68 Z178 68) 76)⟩,⟨Z1053,Z4784,Z1053,Z1053⟩,⟨Z1823,Z5417,Z1823,Z1823⟩,⟨(R u116 (R (R Z2699 u84 84) u100 100) 116),Z6216,(R u116 (R (R Z2699 u84 84) u100 100) 116),(R u116 (R (R Z2699 u84 84) u100 100) 116)⟩⟩,⟨⟨(R Z403 u88 88),Z3811,(R Z7256 u98 98),(R Z403 u88 88)⟩,⟨(R u24 Z1196 24),Z4899,(R u24 Z1196 24),(R u24 Z1196 24)⟩,⟨(R Z2054 u38 38),(R (R Z5543 u90 90) u100 100),(R Z2054 u38 38),(R Z2054 u38 38)⟩,⟨Z2992,Z6435,Z2992,Z2992⟩⟩,⟨⟨(R u15 Z634 15),(R Z4212 u84 84),Z7583,(R u15 Z634 15)⟩,⟨Z1390,(R Z5202 u84 84),Z1390,Z1390⟩,⟨(R u106 Z2269 106),(R Z5781 u100 100),(R u106 Z2269 106),(R u106 Z2269 106)⟩,⟨Z3201,Z6579,Z3201,Z3201⟩⟩,⟨⟨Z758,(R Z4420 u90 90),Z7771,Z758⟩,⟨Z1541,(R Z5304 u84 84),Z1541,Z1541⟩,⟨Z2475,Z6100,Z2475,Z2475⟩,⟨Z3324,Z6906,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3661,Z7158,(R u65 Z239 65)⟩,⟨(R u24 Z1080 24),Z4802,(R u24 Z1080 24),(R u24 Z1080 24)⟩,⟨(R u102 Z1905 102),Z5442,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R Z2777 u38 38),(R Z6254 u98 98),(R Z2777 u38 38),(R Z2777 u38 38)⟩⟩,⟨⟨Z459,Z3860,Z7289,Z459⟩,⟨Z1259,(R Z5074 u90 90),Z1259,Z1259⟩,⟨(R Z2105 u42 42),(R Z5581 u90 90),(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R u127 Z3050 127),Z6480,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z692,Z4266,Z7638,Z692⟩,⟨(R u76 Z1430 76),(R Z5220 u84 84),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2328,Z5854,Z2328,Z2328⟩,⟨(R u63 Z3234 63),Z6614,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u79 Z794 79),Z4540,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5325,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2514 49),(R Z6130 u98 98),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3452,Z6975,Z3452,Z3452⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3462,(R Z6990 u118 118),(R u1 Z6 1)⟩,⟨(R u113 (R u65 Z847 65) 113),(R Z4568 u100 100),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨Z1629,(R Z5332 u90 90),Z1629,Z1629⟩,⟨(R u113 Z2526 113),Z6139,(R u113 Z2526 113),(R u113 Z2526 113)⟩⟩,⟨⟨(R Z270 u38 38),Z3680,Z7177,(R Z270 u38 38)⟩,⟨Z1086,Z4809,Z1086,Z1086⟩,⟨(R u102 Z1954 102),(R Z5454 u100 100),(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨(R u63 Z2815 63),Z6263,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R (R Z483 u12 12) u42 42),Z3866,Z7320,(R (R Z483 u12 12) u42 42)⟩,⟨(R Z1282 u90 90),Z5084,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u106 Z2112 106),(R Z5586 u90 90),(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨(R u127 Z3062 127),(R Z6494 u98 98),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z703,Z4284,(R Z7647 u98 98),Z703⟩,⟨Z1470,(R (R (R Z5225 u84 84) u90 90) u100 100),Z1470,Z1470⟩,⟨Z2339,Z5863,Z2339,Z2339⟩,⟨(R u63 Z3244 63),Z6627,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3524,(R Z7043 u98 98),(R u65 Z32 65)⟩,⟨Z922,Z4696,Z922,Z922⟩,⟨(R (R Z1733 u38 38) u42 42),Z5368,(R (R Z1733 u38 38) u42 42),(R (R Z1733 u38 38) u42 42)⟩,⟨(R u49 Z2547 49),Z6168,(R u49 Z2547 49),(R u49 Z2547 49)⟩⟩,⟨⟨Z290,Z3719,(R Z7217 u98 98),Z290⟩,⟨(R (R Z1124 u88 88) u118 118),Z4838,(R (R Z1124 u88 88) u118 118),(R (R Z1124 u88 88) u118 118)⟩,⟨Z2002,Z5495,Z2002,Z2002⟩,⟨(R u24 Z2875 24),Z6300,(R u24 Z2875 24),(R u24 Z2875 24)⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),(R Z3984 u84 84),Z7378,(R u79 (R u76 Z544 76) 79)⟩,⟨Z1300,(R Z5112 u90 90),Z1300,Z1300⟩,⟨(R u106 (R Z2183 u98 98) 106),Z5726,(R u106 (R Z2183 u98 98) 106),(R u106 (R Z2183 u98 98) 106)⟩,⟨(R u116 Z3112 116),(R Z6534 u98 98),(R u116 Z3112 116),(R u116 Z3112 116)⟩⟩,⟨⟨Z720,Z4338,(R Z7703 u118 118),Z720⟩,⟨Z1499,(R Z5256 u84 84),Z1499,Z1499⟩,⟨Z2377,Z6042,Z2377,Z2377⟩,⟨(R u127 Z3263 127),(R Z6668 u118 118),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3591,(R Z7097 u98 98),(R u1 Z104 1)⟩,⟨(R u24 Z981 24),(R Z4771 u84 84),(R u24 Z981 24),(R u24 Z981 24)⟩,⟨Z1789,Z5403,Z1789,Z1789⟩,⟨(R u113 Z2633 113),Z6198,(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨(R u79 Z344 79),Z3758,Z7239,(R u79 Z344 79)⟩,⟨(R u24 Z1185 24),Z4878,(R u24 Z1185 24),(R u24 Z1185 24)⟩,⟨Z2037,(R (R Z5522 u90 90) u100 100),Z2037,Z2037⟩,⟨(R u113 Z2953 113),Z6408,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u76 Z607 76),Z4176,(R Z7472 u118 118),(R u76 Z607 76)⟩,⟨Z1364,Z5168,Z1364,Z1364⟩,⟨Z2237,(R Z5762 u100 100),Z2237,Z2237⟩,⟨(R u127 Z3165 127),(R Z6556 u98 98),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z746 79),(R (R Z4384 u90 90) u100 100),(R Z7736 u98 98),(R u79 Z746 79)⟩,⟨Z1518,(R Z5287 u84 84),Z1518,Z1518⟩,⟨(R u102 Z2394 102),Z6080,(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨(R u127 Z3295 127),(R Z6712 u118 118),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3639,(R Z7126 u118 118),(R u1 Z200 1)⟩,⟨Z1065,(R Z4789 u100 100),Z1065,Z1065⟩,⟨Z1885,(R Z5423 u90 90),Z1885,Z1885⟩,⟨(R u113 Z2738 113),(R Z6227 u118 118),(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u1 Z426 1),Z3823,Z7264,(R u1 Z426 1)⟩,⟨(R u24 Z1201 24),(R Z5058 u84 84),(R u24 Z1201 24),(R u24 Z1201 24)⟩,⟨Z2064,(R (R Z5549 u90 90) u100 100),Z2064,Z2064⟩,⟨(R u106 Z3005 106),Z6448,(R u106 Z3005 106),(R u106 Z3005 106)⟩⟩,⟨⟨(R u79 Z656 79),(R Z4241 u84 84),(R Z7590 u98 98),(R u79 Z656 79)⟩,⟨Z1396,(R Z5207 u84 84),Z1396,Z1396⟩,⟨(R u106 Z2280 106),(R Z5788 u100 100),(R u106 Z2280 106),(R u106 Z2280 106)⟩,⟨Z3215,Z6588,Z3215,Z3215⟩⟩,⟨⟨(R u15 Z767 15),Z4458,Z7798,(R u15 Z767 15)⟩,⟨(R Z1549 u90 90),(R Z5310 u84 84),(R Z1549 u90 90),(R Z1549 u90 90)⟩,⟨Z2491,Z6107,Z2491,Z2491⟩,⟨Z3375,(R Z6915 u118 118),Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3488,(R Z7007 u118 118),(R u1 Z18 1)⟩,⟨Z864,(R Z4584 u100 100),Z864,Z864⟩,⟨(R Z1654 u88 88),Z5341,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u113 Z2530 113),Z6147,(R u113 Z2530 113),(R u113 Z2530 113)⟩⟩,⟨⟨Z275,Z3689,Z7187,Z275⟩,⟨(R u24 Z1090 24),(R Z4813 u90 90),(R u24 Z1090 24),(R u24 Z1090 24)⟩,⟨(R u102 (R Z1972 u98 98) 102),Z5460,(R u102 (R Z1972 u98 98) 102),(R u102 (R Z1972 u98 98) 102)⟩,⟨(R u63 Z2826 63),Z6272,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u106 (R u76 Z489 76) 106),Z3875,Z7332,(R u106 (R u76 Z489 76) 106)⟩,⟨Z1287,(R Z5088 u90 90),Z1287,Z1287⟩,⟨Z2121,(R Z5613 u100 100),Z2121,Z2121⟩,⟨Z3087,Z6499,Z3087,Z3087⟩⟩,⟨⟨Z707,Z4302,Z7668,Z707⟩,⟨Z1480,(R (R Z5232 u84 84) u90 90),Z1480,Z1480⟩,⟨Z2344,(R Z5914 u98 98),Z2344,Z2344⟩,⟨(R u127 Z3250 127),Z6634,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3551,(R Z7051 u118 118),(R u1 Z41 1)⟩,⟨Z937,Z4720,Z937,Z937⟩,⟨(R (R Z1737 u38 38) u42 42),Z5372,(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,⟨(R u49 Z2551 49),Z6176,(R u49 Z2551 49),(R u49 Z2551 49)⟩⟩,⟨⟨Z294,Z3726,Z7223,Z294⟩,⟨Z1129,Z4853,Z1129,Z1129⟩,⟨Z2009,Z5503,Z2009,Z2009⟩,⟨(R (R Z2909 u88 88) u118 118),(R Z6312 u98 98),(R (R Z2909 u88 88) u118 118),(R (R Z2909 u88 88) u118 118)⟩⟩,⟨⟨(R u79 Z555 79),Z4006,(R Z7397 u118 118),(R u79 Z555 79)⟩,⟨Z1304,Z5127,Z1304,Z1304⟩,⟨(R u106 (R Z2188 u98 98) 106),Z5738,(R u106 (R Z2188 u98 98) 106),(R u106 (R Z2188 u98 98) 106)⟩,⟨Z3120,(R Z6539 u98 98),Z3120,Z3120⟩⟩,⟨⟨(R u15 Z726 15),Z4350,(R Z7710 u118 118),(R u15 Z726 15)⟩,⟨Z1504,(R Z5263 u84 84),Z1504,Z1504⟩,⟨(R u102 Z2382 102),Z6054,(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨(R u63 Z3267 63),Z6674,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3602,(R Z7105 u118 118),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1031,(R Z4776 u84 84),Z1031,Z1031⟩,⟨(R Z1812 u100 100),Z5408,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u116 Z2678 116),Z6203,(R u116 Z2678 116),(R u116 Z2678 116)⟩⟩,⟨⟨(R u24 Z369 24),Z3762,Z7244,(R u24 Z369 24)⟩,⟨(R u24 Z1189 24),Z4882,(R u24 Z1189 24),(R u24 Z1189 24)⟩,⟨Z2047,(R Z5531 u90 90),Z2047,Z2047⟩,⟨Z2961,Z6416,Z2961,Z2961⟩⟩,⟨⟨(R u76 (R u68 Z611 68) 76),(R Z4192 u84 84),Z7482,(R u76 (R u68 Z611 68) 76)⟩,⟨Z1371,(R Z5193 u84 84),Z1371,Z1371⟩,⟨Z2242,(R Z5766 u100 100),Z2242,Z2242⟩,⟨Z3182,(R Z6566 u98 98),Z3182,Z3182⟩⟩,⟨⟨(R u79 Z750 79),(R Z4404 u90 90),(R Z7753 u98 98),(R u79 Z750 79)⟩,⟨Z1528,(R Z5291 u84 84),Z1528,Z1528⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6087,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3299 127),(R Z6891 u98 98),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3645,(R Z7136 u98 98),(R u65 Z225 65)⟩,⟨Z1072,Z4795,Z1072,Z1072⟩,⟨(R Z1893 u38 38),(R Z5429 u90 90),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u113 Z2745 113),Z6232,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u65 Z441 65),Z3842,Z7273,(R u65 Z441 65)⟩,⟨(R u24 Z1205 24),(R Z5067 u84 84),(R u24 Z1205 24),(R u24 Z1205 24)⟩,⟨(R u102 Z2071 102),(R Z5563 u90 90),(R u102 Z2071 102),(R u102 Z2071 102)⟩,⟨(R u63 Z3024 63),Z6459,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u79 Z660 79),(R Z4245 u84 84),Z7600,(R u79 Z660 79)⟩,⟨Z1403,(R Z5211 u84 84),Z1403,Z1403⟩,⟨Z2300,Z5827,Z2300,Z2300⟩,⟨(R Z3224 u118 118),Z6600,(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩,⟨⟨(R u79 Z787 79),Z4500,Z7823,(R u79 Z787 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5314,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2502,Z6118,Z2502,Z2502⟩,⟨Z3395,(R Z6936 u98 98),Z3395,Z3395⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3495,Z7021,(R u65 Z23 65)⟩,⟨Z887,Z4636,Z887,Z887⟩,⟨Z1659,Z5349,Z1659,Z1659⟩,⟨(R u113 Z2534 113),Z6152,(R u113 Z2534 113),(R u113 Z2534 113)⟩⟩,⟨⟨(R u102 Z282 102),Z3696,(R Z7192 u98 98),(R u102 Z282 102)⟩,⟨Z1094,(R Z4820 u90 90),Z1094,Z1094⟩,⟨Z1977,(R Z5467 u100 100),Z1977,Z1977⟩,⟨(R u127 Z2841 127),Z6280,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u106 (R u76 Z500 76) 106),Z3881,Z7338,(R u106 (R u76 Z500 76) 106)⟩,⟨Z1292,(R Z5102 u90 90),Z1292,Z1292⟩,⟨(R u106 Z2165 106),(R Z5668 u100 100),(R u106 Z2165 106),(R u106 Z2165 106)⟩,⟨(R Z3095 u52 52),Z6512,(R Z3095 u52 52),(R Z3095 u52 52)⟩⟩,⟨⟨Z712,(R Z4314 u90 90),Z7678,Z712⟩,⟨Z1490,(R (R Z5237 u84 84) u100 100),Z1490,Z1490⟩,⟨Z2351,Z6030,Z2351,Z2351⟩,⟨(R u127 Z3254 127),Z6640,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3564,Z7057,(R u1 Z45 1)⟩,⟨Z962,(R Z4754 u90 90),Z962,Z962⟩,⟨Z1772,(R Z5378 u100 100),Z1772,Z1772⟩,⟨Z2594,Z6188,Z2594,Z2594⟩⟩,⟨⟨(R u15 Z320 15),Z3739,(R Z7228 u98 98),(R u15 Z320 15)⟩,⟨Z1174,Z4857,Z1174,Z1174⟩,⟨Z2024,Z5507,Z2024,Z2024⟩,⟨(R u49 Z2921 49),Z6335,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u76 (R u68 Z599 68) 76),Z4040,Z7429,(R u76 (R u68 Z599 68) 76)⟩,⟨Z1308,Z5143,Z1308,Z1308⟩,⟨Z2193,Z5743,Z2193,Z2193⟩,⟨(R u63 Z3140 63),(R Z6544 u98 98),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u15 Z732 15),Z4360,Z7718,(R u15 Z732 15)⟩,⟨Z1509,(R Z5267 u84 84),Z1509,Z1509⟩,⟨(R u106 Z2386 106),Z6067,(R u106 Z2386 106),(R u106 Z2386 106)⟩,⟨(R u63 Z3271 63),Z6686,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3616,Z7113,(R u65 Z129 65)⟩,⟨Z1048,(R Z4781 u84 84),Z1048,Z1048⟩,⟨Z1817,Z5413,Z1817,Z1817⟩,⟨(R u116 (R (R Z2696 u84 84) u100 100) 116),Z6212,(R u116 (R (R Z2696 u84 84) u100 100) 116),(R u116 (R (R Z2696 u84 84) u100 100) 116)⟩⟩,⟨⟨(R u68 Z390 68),Z3773,(R Z7250 u98 98),(R u68 Z390 68)⟩,⟨(R u24 Z1193 24),Z4892,(R u24 Z1193 24),(R u24 Z1193 24)⟩,⟨(R Z2051 u38 38),(R Z5539 u90 90),(R Z2051 u38 38),(R Z2051 u38 38)⟩,⟨Z2980,Z6428,Z2980,Z2980⟩⟩,⟨⟨(R u15 Z620 15),(R (R Z4199 u84 84) u90 90),(R Z7576 u118 118),(R u15 Z620 15)⟩,⟨Z1382,(R Z5197 u84 84),Z1382,Z1382⟩,⟨Z2259,(R Z5777 u100 100),Z2259,Z2259⟩,⟨Z3196,Z6572,Z3196,Z3196⟩⟩,⟨⟨(R u79 Z754 79),(R Z4414 u90 90),(R Z7762 u98 98),(R u79 Z754 79)⟩,⟨Z1535,(R Z5301 u84 84),Z1535,Z1535⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6096 u118 118),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3318,Z6902,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3654,Z7151,(R u65 Z233 65)⟩,⟨(R u24 Z1077 24),(R Z4799 u90 90),(R u24 Z1077 24),(R u24 Z1077 24)⟩,⟨(R u102 Z1899 102),Z5439,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R Z2774 u38 38),Z6246,(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨(R u65 Z450 65),Z3854,Z7278,(R u65 Z450 65)⟩,⟨Z1241,(R Z5071 u84 84),Z1241,Z1241⟩,⟨Z2083,(R Z5576 u90 90),Z2083,Z2083⟩,⟨(R u63 Z3037 63),Z6468,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z689,Z4256,Z7626,Z689⟩,⟨Z1412,(R Z5217 u84 84),Z1412,Z1412⟩,⟨Z2321,Z5833,Z2321,Z2321⟩,⟨(R Z3229 u118 118),Z6610,(R Z3229 u118 118),(R Z3229 u118 118)⟩⟩,⟨⟨(R u79 (R u76 Z791 76) 79),Z4524,(R Z7832 u118 118),(R u79 (R u76 Z791 76) 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5321,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u49 Z2509 49),Z6125,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3418,(R Z6969 u118 118),Z3418,Z3418⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3505,Z7038,(R u65 Z27 65)⟩,⟨(R (R Z912 u84 84) u90 90),Z4684,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5360,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2539 113),(R Z6163 u118 118),(R u113 Z2539 113),(R u113 Z2539 113)⟩⟩,⟨⟨(R u102 Z286 102),Z3703,(R Z7200 u118 118),(R u102 Z286 102)⟩,⟨Z1108,(R Z4825 u90 90),Z1108,Z1108⟩,⟨Z1984,(R Z5472 u100 100),Z1984,Z1984⟩,⟨(R u127 Z2850 127),Z6290,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u15 Z529 15),Z3886,Z7352,(R u15 Z529 15)⟩,⟨Z1296,(R Z5107 u90 90),Z1296,Z1296⟩,⟨(R u106 Z2174 106),(R Z5713 u100 100),(R u106 Z2174 106),(R u106 Z2174 106)⟩,⟨(R u116 Z3105 116),Z6519,(R u116 Z3105 116),(R u116 Z3105 116)⟩⟩,⟨⟨Z716,Z4326,(R Z7692 u98 98),Z716⟩,⟨Z1494,(R Z5247 u84 84),Z1494,Z1494⟩,⟨(R (R Z2369 u38 38) u42 42),Z6035,(R (R Z2369 u38 38) u42 42),(R (R Z2369 u38 38) u42 42)⟩,⟨(R u127 Z3258 127),Z6654,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3575,Z7077,(R u65 Z66 65)⟩,⟨(R Z967 u84 84),Z4767,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1783,Z5393,Z1783,Z1783⟩,⟨(R u116 (R u113 Z2622 113) 116),Z6192,(R u116 (R u113 Z2622 113) 116),(R u116 (R u113 Z2622 113) 116)⟩⟩,⟨⟨(R u79 Z335 79),Z3746,Z7234,(R u79 Z335 79)⟩,⟨(R Z1180 u88 88),(R Z4865 u100 100),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2029,(R Z5517 u90 90),Z2029,Z2029⟩,⟨(R u113 Z2943 113),Z6348,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u76 Z603 76),Z4148,(R (R Z7451 u98 98) u118 118),(R u76 Z603 76)⟩,⟨Z1341,(R Z5152 u100 100),Z1341,Z1341⟩,⟨Z2212,Z5749,Z2212,Z2212⟩,⟨(R u127 Z3154 127),(R Z6551 u98 98),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u79 Z742 79),(R Z4374 u90 90),Z7726,(R u79 Z742 79)⟩,⟨Z1513,(R (R Z5273 u84 84) u100 100),Z1513,Z1513⟩,⟨Z2390,Z6072,Z2390,Z2390⟩,⟨(R u127 Z3291 127),(R Z6696 u118 118),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨(R (R (R u68 Z190 68) u84 84) u100 100),Z3632,Z7119,(R (R (R u68 Z190 68) u84 84) u100 100)⟩,⟨Z1057,(R Z4785 u90 90),Z1057,Z1057⟩,⟨Z1829,(R Z5418 u90 90),Z1829,Z1829⟩,⟨Z2700,Z6218,Z2700,Z2700⟩⟩,⟨⟨Z406,Z3813,Z7257,Z406⟩,⟨(R u24 Z1197 24),Z4900,(R u24 Z1197 24),(R u24 Z1197 24)⟩,⟨(R Z2056 u38 38),(R (R Z5545 u90 90) u100 100),(R Z2056 u38 38),(R Z2056 u38 38)⟩,⟨(R u106 Z2994 106),Z6436,(R u106 Z2994 106),(R u106 Z2994 106)⟩⟩,⟨⟨(R u79 Z645 79),(R (R Z4216 u84 84) u100 100),Z7584,(R u79 Z645 79)⟩,⟨Z1392,(R Z5203 u84 84),Z1392,Z1392⟩,⟨(R u106 Z2271 106),(R Z5782 u100 100),(R u106 Z2271 106),(R u106 Z2271 106)⟩,⟨Z3203,Z6580,Z3203,Z3203⟩⟩,⟨⟨(R u15 Z760 15),Z4428,Z7778,(R u15 Z760 15)⟩,⟨Z1542,(R Z5306 u84 84),Z1542,Z1542⟩,⟨Z2476,Z6102,Z2476,Z2476⟩,⟨Z3325,(R Z6907 u98 98),Z3325,Z3325⟩⟩⟩,⟨⟨⟨Z244,Z3663,Z7163,Z244⟩,⟨Z1081,(R Z4803 u100 100),Z1081,Z1081⟩,⟨(R u102 Z1906 102),Z5443,(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R Z2778 u38 38),(R Z6255 u98 98),(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨Z465,Z3861,(R Z7292 u118 118),Z465⟩,⟨Z1260,Z5075,Z1260,Z1260⟩,⟨(R Z2107 u42 42),(R Z5582 u90 90),(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u127 Z3051 127),(R Z6487 u118 118),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z694,Z4270,Z7639,Z694⟩,⟨(R u76 Z1439 76),(R Z5221 u84 84),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨Z2329,Z5855,Z2329,Z2329⟩,⟨(R u63 Z3235 63),Z6615,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z4542,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1606,Z5326,Z1606,Z1606⟩,⟨(R u49 Z2515 49),(R Z6131 u98 98),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3454,Z6977,Z3454,Z3454⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33544 ok33544)
