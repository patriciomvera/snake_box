import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1_H2_R1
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
private def s21086 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 1004411577950584844) (lf 155653) (lf 155653)) (node (lf 1400997) (lf 8117504218126684389388) (lf 1400997) (lf 1400997)) (lf 16443547813) (lf 3506491)) (node (node (lf 1155085) (lf 1004413778718703654) (lf 1155085) (lf 1155085)) (node (lf 4362543159) (lf 1044926379994775590) (lf 4362543159) (lf 4362543159)) (lf 7584211023) (lf 3539313)) (node (node (lf 1946329107) (lf 891820491177246788) (lf 1946329107) (lf 1946329107)) (node (lf 1712325) (lf 8707746009480191049784) (lf 1712325) (lf 1712325)) (lf 25233883240) (lf 131951865233436)) (node (node (lf 1315106069458231300) (lf 828752495148040200) (lf 1315106069458231300) (lf 1315106069458231300)) (lf 2801746) (lf 3293443) (lf 113262180548666))) (node (node (node (lf 4630585349) (lf 1004400583371014164) (lf 4630585349) (lf 4630585349)) (node (lf 61026049777679) (lf 9002947938064399990804) (lf 61026049777679) (lf 61026049777679)) (lf 16577781927) (lf 3211591)) (node (node (lf 5301723143) (lf 1004423674591936554) (lf 5301723143) (lf 5301723143)) (node (lf 11585104751532957909034) (lf 882798990016774186) (lf 11585104751532957909034) (lf 11585104751532957909034)) (lf 1974385) (lf 3359103)) (node (node (lf 3959644179) (lf 1004417079401119814) (lf 3959644179) (lf 3959644179)) (node (lf 1695823) (lf 8117504250012521594950) (lf 1695823) (lf 1695823)) (lf 16846250171) (lf 7600923341861002149928)) (node (node (lf 127005875364007) (lf 828755793682972680) (lf 127005875364007) (lf 127005875364007)) (lf 9224371956933029675162) (lf 3277077) (lf 122608700391487))) (node (node (node (lf 2617319431) (lf 1004396186398179364) (lf 2617319431) (lf 2617319431)) (node (lf 62125695639569) (lf 990882084149395492) (lf 62125695639569) (lf 62125695639569)) (lf 1925227) (lf 3539287)) (node (node (lf 26939175837705) (lf 115461539381296) (lf 26939175837705) (lf 26939175837705)) (node (lf 532543) (lf 990893079265738800) (lf 532543) (lf 532543)) (lf 1153054011731837160) (lf 95667175669776)) (node (node (lf 10537361557) (lf 1062960575552520266) (lf 10537361557) (lf 10537361557)) (lf 5436465169) (lf 17249050845) (lf 131953073193006)) (node (node (lf 57727112241161) (lf 1044936275599491080) (lf 57727112241161) (lf 57727112241161)) (lf 2883664) (lf 3178789) (lf 105015306240008))) (node (node (node (lf 2885787659) (lf 1004423674189283364) (lf 2885787659) (lf 2885787659)) (node (lf 1499191) (lf 8707755005684329529380) (lf 1499191) (lf 1499191)) (lf 1941613) (lf 3342691)) (node (node (lf 1812111379) (lf 1044957721042681906) (lf 1812111379) (lf 1812111379)) (node (lf 21744091205) (lf 990902974870536240) (lf 21744091205) (lf 21744091205)) (lf 16577880275) (lf 138548129792016)) (node (node (lf 1826977) (lf 1099005867393450088) (lf 1826977) (lf 1826977)) (lf 1728709) (lf 2023647) (lf 131954281152576)) (node (node (lf 101166412513444) (lf 6789149493632830849036) (lf 101166412513444) (lf 101166412513444)) (lf 7852597349) (lf 3326251) (lf 134153237331976)))) (node (node (node (node (lf 1161938600137375748) (lf 1044957718492545036) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 1941675) (lf 747678905225494548) (lf 1941675) (lf 1941675)) (lf 7449944167) (lf 3408193)) (node (node (lf 1206980094170578948) (lf 1004423674323501094) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 4362543145) (lf 7305739406784581795878) (lf 4362543145) (lf 4362543145)) (lf 7449731119) (lf 3375481)) (node (node (lf 10537312389) (lf 1004417079266902084) (lf 10537312389) (lf 10537312389)) (node (lf 127557309087940) (lf 8560226100085774745656) (lf 127557309087940) (lf 127557309087940)) (lf 2056315) (lf 95668786282536)) (node (node (lf 15369314469) (lf 1044925280483049480) (lf 15369314469) (lf 15369314469)) (lf 67626206978131) (lf 3178761) (lf 138551351017536))) (node (node (node (lf 2483200005) (lf 1004410478975811604) (lf 2483200005) (lf 2483200005)) (node (lf 855780147877691534) (lf 6789149506826970382372) (lf 855780147877691534) (lf 855780147877691534)) (lf 7047274537) (lf 3293515)) (node (node (lf 11745239183) (lf 1099000916034355242) (lf 11745239183) (lf 11745239183)) (node (lf 12550824091) (lf 7231952432688632627242) (lf 12550824091) (lf 12550824091)) (lf 62129722695761) (lf 3506559)) (node (node (lf 10537361547) (lf 1004423676470984774) (lf 10537361547) (lf 10537361547)) (lf 61028197556295) (lf 68727732084845) (lf 131952670539816)) (node (node (lf 1035927981128999046) (lf 107756703318024) (lf 1035927981128999046) (lf 1035927981128999046)) (lf 8389369947) (lf 3424537) (lf 122610311200831))) (node (node (node (lf 11208351879) (lf 1004400584444756004) (lf 11208351879) (lf 11208351879)) (node (lf 63225610002451) (lf 7231952429390097743908) (lf 63225610002451) (lf 63225610002451)) (lf 7449960523) (lf 3318163)) (node (node (lf 10035389073414974177288) (lf 127556167467056) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 1581247) (lf 891820483057057840) (lf 1581247) (lf 1581247)) (lf 1153054011597586640) (lf 100065222246416)) (node (node (lf 10805813389) (lf 990906280049344592) (lf 10805813389) (lf 10805813389)) (lf 14027448465) (lf 9445872513900345131228) (lf 1490998)) (node (node (lf 31338833158153) (lf 1044942872669356040) (lf 31338833158153) (lf 31338833158153)) (lf 876647) (lf 3309861) (lf 122608700391432))) (node (node (node (lf 5033385995) (lf 1062972118612672548) (lf 5033385995) (lf 5033385995)) (node (lf 1396149973103861798) (lf 9002947946860493013028) (lf 1396149973103861798) (lf 1396149973103861798)) (lf 1639371844329750628) (lf 3342697)) (node (node (lf 5570256915) (lf 891817741928415288) (lf 5570256915) (lf 5570256915)) (node (lf 178127595151364) (lf 1044949469739221040) (lf 178127595151364) (lf 178127595151364)) (lf 16309182643) (lf 7600815248872875294748)) (node (node (lf 1826971) (lf 747674506507681800) (lf 1826971) (lf 1826971)) (lf 14832787605) (lf 1827007) (lf 1966192)) (node (node (lf 127555698237604) (lf 828739301008605196) (lf 127555698237604) (lf 127555698237604)) (lf 7315693637) (lf 3162419) (lf 1004392886252634124)))) (node (node (node (node (lf 1138823) (lf 1099000914021089292) (lf 1138823) (lf 1138823)) (node (lf 15906152589) (lf 882786895388868628) (lf 15906152589) (lf 15906152589)) (lf 6912794663) (lf 3547567)) (node (node (lf 9731940485) (lf 1062972118746890278) (lf 9731940485) (lf 9731940485)) (node (lf 106115288719529) (lf 8707691956389057855526) (lf 106115288719529) (lf 106115288719529)) (lf 16175194319) (lf 3539321)) (node (node (lf 100065692762246) (lf 1004423676336767044) (lf 100065692762246) (lf 100065692762246)) (node (lf 1486246156383641610) (lf 8117504248913009967172) (lf 1486246156383641610) (lf 1486246156383641610)) (lf 8255266907) (lf 105564391079976)) (node (node (lf 10847144907794660253702) (lf 91262686642184) (lf 10847144907794660253702) (lf 10847144907794660253702)) (lf 67626072694811) (lf 3178765) (lf 131956025983066))) (node (node (node (lf 11074117765) (lf 1004418175557320724) (lf 11074117765) (lf 11074117765)) (node (lf 35737416622121) (lf 765702099828031524) (lf 35737416622121) (lf 35737416622121)) (lf 16175145191) (lf 3490127)) (node (node (lf 11745222791) (lf 107756703440944) (lf 11745222791) (lf 11745222791)) (node (lf 1581243) (lf 936846584397054000) (lf 1581243) (lf 1581243)) (lf 13577312605488510795824) (lf 85771570872336)) (node (node (lf 14698111115) (lf 1062972120894373958) (lf 14698111115) (lf 14698111115)) (lf 131405666967755) (lf 1711436586065690716) (lf 105564793733166)) (node (node (lf 31338833174565) (lf 120952453464072) (lf 31338833174565) (lf 31338833174565)) (lf 16980353243) (lf 3391773) (lf 122605478772744))) (node (node (node (lf 13356032135) (lf 891817740586237988) (lf 13356032135) (lf 13356032135)) (node (lf 102816619585683) (lf 8707691955289546227748) (lf 102816619585683) (lf 102816619585683)) (lf 16846266603) (lf 3473761)) (node (node (lf 114909770817677) (lf 134155384815664) (lf 114909770817677) (lf 114909770817677)) (node (lf 1581121) (lf 1044942872669356080) (lf 1581121) (lf 1581121)) (lf 7852679219) (lf 131951059927056)) (node (node (lf 14832345229) (lf 1044957723190165586) (lf 14832345229) (lf 14832345229)) (lf 1728595) (lf 2105583) (lf 1523770)) (node (node (lf 57728186064937) (lf 1062970465587003400) (lf 57728186064937) (lf 57728186064937)) (lf 1892581) (lf 3227943) (lf 122609103093768))) (node (node (node (lf 11476770955) (lf 105014500917286) (lf 11476770955) (lf 11476770955)) (node (lf 101717107859607) (lf 9003074047650059616292) (lf 101717107859607) (lf 101717107859607)) (lf 16175177963) (lf 3309933)) (node (node (lf 12013707411) (lf 945860937456959544) (lf 12013707411) (lf 12013707411)) (node (lf 1468229558850871302) (lf 1062970465587003440) (lf 1468229558850871302) (lf 1468229558850871302)) (lf 1675407238955417700) (lf 102265050841116)) (node (node (lf 1826959) (lf 990868890009567240) (lf 1826959) (lf 1826959)) (lf 2007261) (lf 141304157569216) (lf 131956025983066)) (node (node (lf 1342130966965346314) (lf 936825693676109836) (lf 1342130966965346314) (lf 1342130966965346314)) (lf 6778560549) (lf 3309875) (lf 1004396184787566604)))) (node (node (node (node (lf 1089541) (lf 1004393986301149204) (lf 1089541) (lf 1089541)) (node (lf 26941189349415) (lf 1062930883168043028) (lf 26941189349415) (lf 26941189349415)) (lf 15638257831) (lf 3260741)) (node (node (lf 1140973575) (lf 122606955397162) (lf 1140973575) (lf 1140973575)) (node (lf 12416630952) (lf 8117459196424061763622) (lf 12416630952) (lf 12416630952)) (lf 16040911055) (lf 3391869)) (node (node (lf 1946378259) (lf 1062972120760156228) (lf 1946378259) (lf 1946378259)) (node (lf 119860593516682) (lf 8707854102468317904964) (lf 119860593516682) (lf 119860593516682)) (lf 16980599003) (lf 138549740404776)) (node (node (lf 127005338443943) (lf 990883183660941320) (lf 127005338443943) (lf 127005338443943)) (lf 138003407855819) (lf 3408145) (lf 122605479125012))) (node (node (node (lf 13221798021) (lf 1099000914557960212) (lf 13221798021) (lf 13221798021)) (node (lf 62126769446959) (lf 891802890870849572) (lf 62126769446959) (lf 62126769446959)) (lf 132506789388457) (lf 3359063)) (node (node (lf 1187857) (lf 111063492804656) (lf 1187857) (lf 1187857)) (node (lf 2072769) (lf 891813885987192880) (lf 2072769) (lf 2072769)) (lf 141303419347177) (lf 7084306408210998558736)) (node (node (lf 51129237069837) (lf 1004418179181199434) (lf 51129237069837) (lf 51129237069837)) (lf 8781650092566125265038) (lf 16980599005) (lf 100067235512366)) (node (node (lf 26940786663433) (lf 882806686598234120) (lf 26940786663433) (lf 26940786663433)) (lf 1827023) (lf 3359007) (lf 122606686879752))) (node (node (node (lf 1140924421) (lf 1004417077119418404) (lf 1140924421) (lf 1140924421)) (node (lf 133053390700723) (lf 8560172045895129923620) (lf 133053390700723) (lf 133053390700723)) (lf 16846250187) (lf 3162467)) (node (node (lf 936836693155233932) (lf 891817741525762098) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 12953526433) (lf 990900775847247920) (lf 12953526433) (lf 12953526433)) (lf 16577896691) (lf 8855301925681393827856)) (node (node (lf 1319067) (lf 1099000919389798492) (lf 1319067) (lf 1319067)) (lf 14698569875) (lf 2056431) (lf 138550948364346)) (node (node (lf 101716168335525) (lf 9002677717688710758412) (lf 101716168335525) (lf 101716168335525)) (lf 1990887) (lf 3506473) (lf 127556167467016))) (node (node (node (lf 11476885643) (lf 1004403883113906214) (lf 11476885643) (lf 11476885643)) (node (lf 9076653869361651925142) (lf 882796790993518630) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 16980484325) (lf 3375473)) (node (node (lf 14161240211) (lf 1062954527768805432) (lf 14161240211) (lf 14161240211)) (node (lf 1630405) (lf 1099008059235991600) (lf 1630405) (lf 1630405)) (lf 16577880247) (lf 138548935098396)) (node (node (lf 12953329809) (lf 882786895388639240) (lf 12953329809) (lf 12953329809)) (lf 2007189) (lf 3219847) (lf 113261912113206)) (node (node (lf 12550758539) (lf 7231952416195958210572) (lf 12550758539) (lf 12550758539)) (lf 16443613413) (lf 3522871) (lf 860288693293219852))))) (node (node (node (node (node (lf 90119) (lf 1004418175020449804) (lf 90119) (lf 90119)) (node (lf 11476967565) (lf 8560280119092047478796) (lf 11476967565) (lf 11476967565)) (lf 15369543845) (lf 3522875)) (node (node (lf 15944059559941) (lf 1004417077253636134) (lf 15944059559941) (lf 15944059559941)) (node (lf 4362543159) (lf 1062940778772693030) (lf 4362543159) (lf 4362543159)) (lf 7584210991) (lf 3277173)) (node (node (lf 1946329093) (lf 1004411581708681284) (lf 1946329093) (lf 1946329093)) (node (lf 15638077637) (lf 7674737348549831868472) (lf 15638077637) (lf 15638077637)) (lf 25233883192) (lf 138548935098396)) (node (node (lf 1315106069458231300) (lf 882795691481792520) (lf 1315106069458231300) (lf 1315106069458231300)) (lf 2801734) (lf 3318163) (lf 113262583201856))) (node (node (node (lf 1409392645) (lf 860288693830090772) (lf 1409392645) (lf 1409392645)) (node (lf 91277957943850287122169870) (lf 9003056024455457079316) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (lf 15503777959) (lf 3293511)) (node (node (lf 5301985295) (lf 1044940128319766570) (lf 5301985295) (lf 5301985295)) (node (lf 11585104751532957909018) (lf 936842186350526506) (lf 11585104751532957909018) (lf 11585104751532957909018)) (lf 62129856946281) (lf 3383707)) (node (node (lf 6107127819) (lf 945864786217418822) (lf 6107127819) (lf 6107127819)) (node (lf 44535523139655) (lf 8560280156475442823248) (lf 44535523139655) (lf 44535523139655)) (lf 16846119099) (lf 8855301938875533361192)) (node (node (lf 819750800968704134) (lf 1044928579017981960) (lf 819750800968704134) (lf 819750800968704134)) (lf 9224371956933029609626) (lf 3293461) (lf 122608834625599))) (node (node (node (lf 4764803079) (lf 105014366699556) (lf 4764803079) (lf 4764803079)) (node (lf 62126769446929) (lf 1044925280483147812) (lf 62126769446929) (lf 62126769446929)) (lf 7449976939) (lf 3440987)) (node (node (lf 44531361882121) (lf 122609640030256) (lf 44531361882121) (lf 44531361882121)) (node (lf 516155) (lf 1044936275599491120) (lf 516155) (lf 516155)) (lf 1085498367919587536) (lf 7084333429808762830864)) (node (node (lf 10537361549) (lf 1099000918181838922) (lf 10537361549) (lf 10537361549)) (lf 62127843434513) (lf 16980549869) (lf 138550143057966)) (node (node (lf 31339370061861) (lf 1062950674377408520) (lf 31339370061861) (lf 31339370061861)) (lf 843877) (lf 3195173) (lf 105015708942344))) (node (node (node (lf 5033271307) (lf 1044940127917113380) (lf 5033271307) (lf 5033271307)) (node (lf 31339772796967) (lf 8117504231320823922724) (lf 31339772796967) (lf 31339772796967)) (lf 68727060930661) (lf 3178857)) (node (node (lf 3422724115) (lf 1062972119552196658) (lf 3422724115) (lf 3422724115)) (node (lf 21743837188) (lf 1044946171204288560) (lf 21743837188) (lf 21743837188)) (lf 16577880243) (lf 8043708236831480463376)) (node (node (lf 1269911) (lf 1099008064269221996) (lf 1269911) (lf 1269911)) (lf 2007251) (lf 2023615) (lf 138551351017536)) (node (node (lf 1044936279962468516) (lf 8560036924712169029644) (lf 1044936279962468516) (lf 1044936279962468516)) (lf 7047258181) (lf 3359023) (lf 134155384815624)))) (node (node (node (node (lf 1106053) (lf 1062954524816015372) (lf 1106053) (lf 1106053)) (node (lf 15906201741) (lf 765693303735009300) (lf 15906201741) (lf 15906201741)) (lf 7047274567) (lf 3440961)) (node (node (lf 1206980094371930116) (lf 1044940128051331110) (lf 1206980094371930116) (lf 1206980094371930116)) (node (lf 4362543145) (lf 7453313359374526644262) (lf 4362543145) (lf 4362543145)) (lf 110620845065368920025317422) (lf 3424633)) (node (node (lf 85771907383428) (lf 945863686705791044) (lf 85771907383428) (lf 85771907383428)) (node (lf 1663051) (lf 8707800052675719594040) (lf 1663051) (lf 1663051)) (lf 8389615731) (lf 8855220874082240544808)) (node (node (lf 125355601207428) (lf 1062939679260966920) (lf 125355601207428) (lf 125355601207428)) (lf 51133398278171) (lf 3211529) (lf 119860592590926))) (node (node (node (lf 4630683653) (lf 1004411578487455764) (lf 4630683653) (lf 4630683653)) (node (lf 1071961176664260774) (lf 7674593222366639472676) (lf 1071961176664260774) (lf 1071961176664260774)) (lf 7584161893) (lf 3342667)) (node (node (lf 13892722831) (lf 105015306240048) (lf 13892722831) (lf 13892722831)) (node (lf 16845856947) (lf 8560118005998136262698) (lf 16845856947) (lf 16845856947)) (lf 62129722695729) (lf 3539327)) (node (node (lf 14698127515) (lf 1044943978019749958) (lf 14698127515) (lf 14698127515)) (lf 43435743043599) (lf 68727329366109) (lf 138549740404776)) (node (node (lf 1035927981531652230) (lf 111055640854536) (lf 1035927981531652230) (lf 1035927981531652230)) (lf 6241869853) (lf 3490073) (lf 127558314950719))) (node (node (node (lf 13355835527) (lf 860288694903832612) (lf 13355835527) (lf 13355835527)) (node (lf 63225878437907) (lf 7305739405685070168100) (lf 63225878437907) (lf 63225878437907)) (lf 8255266891) (lf 3375457)) (node (node (lf 10035389090457605750796) (lf 129755190755376) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 1564859) (lf 909834881834975280) (lf 1564859) (lf 1564859)) (lf 1990771) (lf 102264245534736)) (node (node (lf 14832378013) (lf 1004423677142073424) (lf 14832378013) (lf 14832378013)) (lf 132505178595473) (lf 210014909087806) (lf 131953610063926)) (node (node (lf 57728185999397) (lf 990906273405468680) (lf 57728185999397) (lf 57728185999397)) (lf 942183) (lf 3326245) (lf 108864469516296))) (node (node (node (lf 5033517067) (lf 1098983323445657636) (lf 5033517067) (lf 5033517067)) (node (lf 101717107957927) (lf 8560280132286187012132) (lf 101717107957927) (lf 101717107957927)) (lf 1639378441600868458) (lf 3178861)) (node (node (lf 5570453523) (lf 1004411580903374904) (lf 5570453523) (lf 5570453523)) (node (lf 1630279) (lf 1062963868517138480) (lf 1630279) (lf 1630279)) (lf 9224480056519836713138) (lf 95667980976156)) (node (node (lf 1237135) (lf 76969035268104) (lf 1237135) (lf 1237135)) (lf 16443400389) (lf 9445859000902036996286) (lf 2064508)) (node (node (lf 1400875) (lf 882782497342357516) (lf 1400875) (lf 1400875)) (lf 7315693605) (lf 3195187) (lf 860278797688422412)))) (node (node (node (node (lf 1204359) (lf 860277698713649172) (lf 1204359) (lf 1204359)) (node (lf 1941645) (lf 936830091722620948) (lf 1941645) (lf 1941645)) (lf 16040927463) (lf 3178821)) (node (node (lf 10537279629) (lf 1098983323579875366) (lf 10537279629) (lf 10537279629)) (node (lf 105565532897448) (lf 8560172046994641551398) (lf 105565532897448) (lf 105565532897448)) (lf 16175194287) (lf 3187075)) (node (node (lf 3825377289) (lf 1044942878508122180) (lf 3825377289) (lf 3825377289)) (node (lf 1486246157188947978) (lf 8560226106682844512324) (lf 1486246157188947978) (lf 1486246157188947978)) (lf 8255135803) (lf 1376296)) (node (node (lf 10847144912192706764806) (lf 828753594659684360) (lf 10847144912192706764806) (lf 10847144912192706764806)) (lf 12765696388745191374874) (lf 3244301) (lf 138553095848026))) (node (node (node (lf 13221601413) (lf 1004423673115541524) (lf 13221601413) (lf 13221601413)) (node (lf 26941189333009) (lf 801730896981262372) (lf 26941189333009) (lf 26941189333009)) (lf 132506789404841) (lf 3539279)) (node (node (lf 13892706439) (lf 107764957872176) (lf 13892706439) (lf 13892706439)) (node (lf 1532061) (lf 990889780730806320) (lf 1532061) (lf 1532061)) (lf 13577312605488242360368) (lf 6420223621556246741008)) (node (node (lf 14698373275) (lf 1099000917913403462) (lf 14698373275) (lf 14698373275)) (lf 8781650092566125297862) (lf 139105067245805) (lf 1425454)) (node (node (lf 22542605918217) (lf 127550328537096) (lf 22542605918217) (lf 22542605918217)) (lf 14832853149) (lf 3473693) (lf 105014366601224))) (node (node (node (lf 891803995751956615) (lf 1004411579561197604) (lf 891803995751956615) (lf 891803995751956615)) (node (lf 133603213631667) (lf 9002839860469435924516) (lf 133603213631667) (lf 133603213631667)) (lf 15906726091) (lf 3490145)) (node (node (lf 87970662170764) (lf 860288695843356722) (lf 87970662170764) (lf 87970662170764)) (node (lf 175926223028280) (lf 1062957271447273520) (lf 175926223028280) (lf 175926223028280)) (lf 8255332435) (lf 138548129792016)) (node (node (lf 8117288054694580748428) (lf 1062972121699680338) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 7718264915) (lf 2105567) (lf 113262180548666)) (node (node (lf 57727649128457) (lf 1062977062656868360) (lf 57727649128457) (lf 57727649128457)) (lf 1925349) (lf 3260711) (lf 122609505796104))) (node (node (node (lf 13624254603) (lf 122606686961702) (lf 13624254603) (lf 13624254603)) (node (lf 135802102669479) (lf 765703199339659302) (lf 135802102669479) (lf 135802102669479)) (lf 16980484331) (lf 3342701)) (node (node (lf 14161191059) (lf 1004418177973239864) (lf 14161191059) (lf 14161191059)) (node (lf 13893165191) (lf 1098999263142838320) (lf 13893165191) (lf 13893165191)) (lf 16980549875) (lf 105563585773596)) (node (node (lf 8191210140627507527822) (lf 1044912086343319560) (lf 8191210140627507527822) (lf 8191210140627507527822)) (lf 1810581) (lf 3162371) (lf 138554572243056)) (node (node (lf 12550791339) (lf 990868890009862156) (lf 12550791339) (lf 12550791339)) (lf 15906709733) (lf 3359031) (lf 105012756086796)))) (node (node (node (node (lf 872488965) (lf 1004396185324437524) (lf 872488965) (lf 872488965)) (node (lf 26941189349391) (lf 1098959680723877908) (lf 26941189349391) (lf 26941189349391)) (lf 16040911047) (lf 3293509)) (node (node (lf 3154255887) (lf 860288695306485802) (lf 3154255887) (lf 3154255887)) (node (lf 105565532897448) (lf 8560226090190170095654) (lf 105565532897448) (lf 105565532897448)) (lf 16040911023) (lf 3416479)) (node (node (lf 1946378251) (lf 1098986074036666436) (lf 1946378251) (lf 1946378251)) (node (lf 128656686538890) (lf 8707908145663846449220) (lf 128656686538890) (lf 128656686538890)) (lf 16846315739) (lf 7084369471799921393704)) (node (node (lf 100616656707719) (lf 1044926379994693640) (lf 100616656707719) (lf 100616656707719)) (lf 120410684874907) (lf 3457297) (lf 122606552866852))) (node (node (node (lf 882795696851353733) (lf 860278799299035172) (lf 882795696851353733) (lf 882795696851353733)) (node (lf 62125695688721) (lf 909817289648767012) (lf 62125695688721) (lf 62125695688721)) (lf 15638241449) (lf 3424599)) (node (node (lf 9346855575561) (lf 122609103093808) (lf 9346855575561) (lf 9346855575561)) (node (lf 2072733) (lf 909828284765110320) (lf 2072733) (lf 2072733)) (lf 132507057856721) (lf 92368640737296)) (node (node (lf 51129237020685) (lf 1004423676739420234) (lf 51129237020685) (lf 51129237020685)) (lf 8781650092016033906830) (lf 141304224719085) (lf 105564793733166)) (node (node (lf 57727649128487) (lf 891813885987192840) (lf 57727649128487) (lf 57727649128487)) (lf 23623073872) (lf 3473695) (lf 122606955347976))) (node (node (node (lf 2751602697) (lf 945860936114782244) (lf 2751602697) (lf 2751602697)) (node (lf 133053122240658) (lf 8707745998485074772004) (lf 133053122240658) (lf 133053122240658)) (lf 16846250155) (lf 3195235)) (node (node (lf 114359947894926) (lf 1004411580500721714) (lf 114359947894926) (lf 114359947894926)) (node (lf 17248559289) (lf 1044943972181000240) (lf 17248559289) (lf 17248559289)) (lf 16846332147) (lf 113259361976336)) (node (node (lf 1319063) (lf 1062977068226936936) (lf 1319063) (lf 1319063)) (lf 16309182611) (lf 2056415) (lf 1572928)) (node (node (lf 128104447402149) (lf 7231862344203410636812) (lf 128104447402149) (lf 128104447402149)) (lf 1990891) (lf 3162411) (lf 127558314950664))) (node (node (node (lf 13624369291) (lf 882810541465698342) (lf 13624369291) (lf 13624369291)) (node (lf 9076653869361651826838) (lf 891803990382477350) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 1135039063399416036) (lf 3457393)) (node (node (lf 14161436819) (lf 1062972119954849848) (lf 14161436819) (lf 14161436819)) (node (lf 15637995717) (lf 7305793459875714990136) (lf 15637995717) (lf 15637995717)) (lf 16577781943) (lf 8855256896282189807644)) (node (node (lf 105563922071696) (lf 1098959680723648520) (lf 105563922071696) (lf 105563922071696)) (lf 16443285653) (lf 3252619) (lf 119858981978166)) (node (node (lf 15772115115) (lf 7674674273965792755724) (lf 15772115115) (lf 15772115115)) (lf 15906676933) (lf 3359035) (lf 1004403881369075724))))) (node (node (node (node (node (lf 155655) (lf 1004423672578670604) (lf 155655) (lf 155655)) (node (lf 15906201765) (lf 738671705970737172) (lf 15906201765) (lf 15906201765)) (lf 9003074085041038983332) (lf 3350935)) (node (node (lf 9887580933094851559428) (lf 1004418176765280294) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 3825655849) (lf 1098969576328527910) (lf 3825655849) (lf 3825655849)) (lf 7449960527) (lf 3309941)) (node (node (lf 1243008891726479364) (lf 1004413780731969604) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 1908933) (lf 8560181064089500958776) (lf 1908933) (lf 1908933)) (lf 25233784888) (lf 95668786282536)) (node (node (lf 160535408844804) (lf 936838887815544840) (lf 160535408844804) (lf 160535408844804)) (lf 1794139) (lf 3326211) (lf 119859653066816))) (node (node (node (lf 2483134469) (lf 1004403881905946644) (lf 2483134469) (lf 2483134469)) (node (lf 91277957943850287122137102) (lf 9003074038853966594068) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (lf 1908841) (lf 3162443)) (node (node (lf 9731956875) (lf 1044957720505810986) (lf 9731956875) (lf 9731956875)) (node (lf 11585104751532957843482) (lf 990885382684278826) (lf 11585104751532957843482) (lf 11585104751532957843482)) (lf 62129856946257) (lf 3408255)) (node (node (lf 6107389979) (lf 1004418178912763974) (lf 6107389979) (lf 6107389979)) (node (lf 61028331806795) (lf 9003002014245277368400) (lf 61028331806795) (lf 61028331806795)) (lf 9298289549712696230074) (lf 113260972589096)) (node (node (lf 1035927981531660455) (lf 97859890708488) (lf 1035927981531660455) (lf 1035927981531660455)) (lf 9224371956382669815962) (lf 3326229) (lf 122609103093823))) (node (node (node (lf 2617368583) (lf 122606552743972) (lf 2617368583) (lf 2617368583)) (node (lf 11216124826914795094032) (lf 1062939679261065252) (lf 11216124826914795094032) (lf 11216124826914795094032)) (lf 7315742795) (lf 3490139)) (node (node (lf 44533509398541) (lf 122610311200816) (lf 44533509398541) (lf 44533509398541)) (node (lf 516151) (lf 1062950674377408560) (lf 516151) (lf 516151)) (lf 1153054011731837136) (lf 95667175669776)) (node (node (lf 14832345243) (lf 945870283775557712) (lf 14832345243) (lf 14832345243)) (lf 7583965201) (lf 16980549853) (lf 102266795671606)) (node (node (lf 26940786647049) (lf 936856480001851400) (lf 26940786647049) (lf 26940786647049)) (lf 876645) (lf 3227941) (lf 122607894986760))) (node (node (node (lf 2885804043) (lf 1044957720103157796) (lf 2885804043) (lf 2885804043)) (node (lf 11437260579666835947558) (lf 8560226089090658467876) (lf 11437260579666835947558) (lf 11437260579666835947558)) (lf 13429788193594314408036) (lf 3211625)) (node (node (lf 5570207763) (lf 882810542673657912) (lf 5570207763) (lf 5570207763)) (node (lf 178127595151364) (lf 945870276460675120) (lf 178127595151364) (lf 178127595151364)) (lf 16846315731) (lf 92369446043676)) (node (node (lf 1269903) (lf 1099008066416705644) (lf 1269903) (lf 1269903)) (lf 1728661) (lf 1958111) (lf 1687630)) (node (node (lf 127554691580068) (lf 765688905688498188) (lf 127554691580068) (lf 127554691580068)) (lf 7047258149) (lf 3506479) (lf 1004384090159480844)))) (node (node (node (node (lf 1138821) (lf 1062972117002059788) (lf 1138821) (lf 1138821)) (node (lf 1351821) (lf 9002776801278559600660) (lf 1351821) (lf 1351821)) (lf 7047274535) (lf 3506497)) (node (node (lf 9731940491) (lf 1044957720237375526) (lf 9731940491) (lf 9731940491)) (node (lf 532537) (lf 7674674288259443916838) (lf 532537) (lf 532537)) (lf 16175194347) (lf 3449251)) (node (node (lf 12282159251) (lf 1004418178778546244) (lf 12282159251) (lf 12282159251)) (node (lf 58829979607051) (lf 8707908139066776682552) (lf 58829979607051) (lf 58829979607051)) (lf 8389615707) (lf 100066832859176)) (node (node (lf 1368103) (lf 1098968476816801800) (lf 1368103) (lf 1368103)) (lf 67626206978123) (lf 3293449) (lf 131955220676686))) (node (node (node (lf 4630814725) (lf 1004413777510744084) (lf 4630814725) (lf 4630814725)) (node (lf 1071961176664260750) (lf 8117315080136474017828) (lf 1071961176664260750) (lf 1071961176664260750)) (lf 7584161833) (lf 3359055)) (node (node (lf 11745222795) (lf 105015708942384) (lf 11745222795) (lf 11745222795)) (node (lf 16845856939) (lf 828760191729549360) (lf 16845856939) (lf 16845856939)) (lf 62129722499121) (lf 6198808649475800924176)) (node (node (lf 12550627475) (lf 1044957722384859206) (lf 12550627475) (lf 12550627475)) (lf 12322920481182758551566) (lf 14020088513050675347548) (lf 100067235512366)) (node (node (lf 1384489) (lf 114354578391048) (lf 1384489) (lf 1384489)) (lf 68725718605853) (lf 3522841) (lf 105012755791880))) (node (node (node (lf 11208417415) (lf 882810541331480612) (lf 11208417415) (lf 11208417415)) (node (lf 1378164161762451474) (lf 7674674287159932289060) (lf 1378164161762451474) (lf 1378164161762451474)) (lf 7181262891) (lf 3408225)) (node (node (lf 10035389090457605750792) (lf 129757338239024) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 1564855) (lf 936856480001851440) (lf 1564855) (lf 1564855)) (lf 8255348851) (lf 105562780467216)) (node (node (lf 10537312397) (lf 1044957723055947856) (lf 10537312397) (lf 10537312397)) (lf 16174948497) (lf 2105595) (lf 138550679928886)) (node (node (lf 57727112224777) (lf 1044949469739221000) (lf 57727112224777) (lf 57727112224777)) (lf 942187) (lf 3162407) (lf 122608834625544))) (node (node (node (lf 9597722763) (lf 1099000915631702052) (lf 9597722763) (lf 9597722763)) (node (lf 101717107957911) (lf 8707908128071660404772) (lf 101717107957911) (lf 101717107957911)) (lf 1639378441399517284) (lf 3195245)) (node (node (lf 10134659219) (lf 909832140437930040) (lf 10134659219) (lf 10134659219)) (node (lf 5302181895) (lf 1098992666072973360) (lf 5302181895) (lf 5302181895)) (lf 2007157) (lf 95667980976156)) (node (node (lf 1826967) (lf 828739301008310280) (lf 1826967) (lf 1826967)) (lf 16443400341) (lf 17249050865) (lf 131955220676686)) (node (node (lf 1342130966965370923) (lf 891789696731316236) (lf 1342130966965370923) (lf 1342130966965370923)) (lf 7852564549) (lf 3227955) (lf 1004393985764278284)))) (node (node (node (node (lf 1204363) (lf 1004392886789505044) (lf 1204363) (lf 1204363)) (node (lf 129753781928076) (lf 990873288056373268) (lf 129753781928076) (lf 129753781928076)) (lf 16577798375) (lf 3195205)) (node (node (lf 10537246853) (lf 1099000915765919782) (lf 10537246853) (lf 10537246853)) (node (lf 105565532897448) (lf 8707745999584586399782) (lf 105565532897448) (lf 105565532897448)) (lf 16040943823) (lf 3219847)) (node (node (lf 18790940692) (lf 1044957722250641476) (lf 18790940692) (lf 18790940692)) (node (lf 129207314800843) (lf 8707800059272789360708) (lf 129207314800843) (lf 129207314800843)) (lf 16980599027) (lf 119858042454056)) (node (node (lf 100617059377319) (lf 882796790993436680) (lf 100617059377319) (lf 100617059377319)) (lf 12765696388745191309338) (lf 3293453) (lf 138554572243056))) (node (node (node (lf 11074183301) (lf 1044957719029415956) (lf 11074183301) (lf 11074183301)) (node (lf 62125695688745) (lf 828752495148138532) (lf 62125695688745) (lf 62125695688745)) (lf 15638257833) (lf 3162451)) (node (node (lf 13892968591) (lf 122608700391472) (lf 13892968591) (lf 13892968591)) (node (lf 2072763) (lf 1062947375842476080) (lf 2072763) (lf 2072763)) (lf 132507192107241) (lf 92368640737296)) (node (node (lf 1286173) (lf 936859785985917002) (lf 1286173) (lf 1286173)) (lf 8191291231262545068174) (lf 16980599029) (lf 131953073193006)) (node (node (lf 57727112241189) (lf 129749620228104) (lf 57727112241189) (lf 57727112241189)) (lf 138553297944732) (lf 3490077) (lf 122606552645640))) (node (node (node (lf 1140924423) (lf 909832139095752740) (lf 1140924423) (lf 1140924423)) (node (lf 133602945163411) (lf 7674728330355460833316) (lf 133602945163411) (lf 133602945163411)) (lf 16040943819) (lf 3514795)) (node (node (lf 936836693155233932) (lf 882810542271004722) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 175926223028272) (lf 1098986069003108400) (lf 175926223028272) (lf 175926223028272)) (lf 8255332403) (lf 102264245534736)) (node (node (lf 221199) (lf 1044957723861254236) (lf 221199) (lf 221199)) (lf 1522279352254488594) (lf 2105535) (lf 119859250413626)) (node (node (lf 57728185999369) (lf 1099005860212703240) (lf 57728185999369) (lf 57728185999369)) (lf 1990885) (lf 3309863) (lf 122609640030216))) (node (node (node (lf 11476787339) (lf 1004400584578973734) (lf 11476787339) (lf 11476787339)) (node (lf 135801968418983) (lf 8560054953404329705510) (lf 135801968418983) (lf 135801968418983)) (lf 16175177957) (lf 3211631)) (node (node (lf 12013723795) (lf 1004423675531460664) (lf 12013723795) (lf 12013723795)) (node (lf 126457663250566) (lf 1062977062656868400) (lf 126457663250566) (lf 126457663250566)) (lf 16980549861) (lf 1277980)) (node (node (lf 10805813393) (lf 81367081844744) (lf 10805813393) (lf 10805813393)) (lf 2007237) (lf 3187075) (lf 102266795671606)) (node (node (lf 11745452171) (lf 1044912086343614476) (lf 11745452171) (lf 11745452171)) (lf 16443580645) (lf 3424567) (lf 122604942131212)))) (node (node (node (node (lf 1409359877) (lf 105013292957716) (lf 1409359877) (lf 1409359877)) (node (lf 61026184060943) (lf 9002893894868871446548) (lf 61026184060943) (lf 61026184060943)) (lf 16040911015) (lf 3342661)) (node (node (lf 5301739535) (lf 882810541734133802) (lf 5301739535) (lf 5301739535)) (node (lf 12886417576) (lf 8707908129171172032550) (lf 12886417576) (lf 12886417576)) (lf 16040714415) (lf 3506557)) (node (node (lf 3959660571) (lf 1099000917779185732) (lf 3959660571) (lf 3959660571)) (node (lf 128657491845258) (lf 9003056050843736145988) (lf 128657491845258) (lf 128657491845258)) (lf 16846315707) (lf 102265856147496)) (node (node (lf 127005875314855) (lf 1062940778772611080) (lf 127005875314855) (lf 127005875314855)) (lf 9224371956933029675210) (lf 3490065) (lf 122606687084582))) (node (node (node (lf 1105927) (lf 1004393987374891044) (lf 1105927) (lf 1105927)) (node (lf 35737416572945) (lf 936838887815643172) (lf 35737416572945) (lf 35737416572945)) (lf 16175145129) (lf 3473751)) (node (node (lf 26939175854093) (lf 114354578513968) (lf 26939175854093) (lf 26939175854093)) (node (lf 138551351525532) (lf 936849882931986480) (lf 138551351525532) (lf 138551351525532)) (lf 141303419347153) (lf 8855193839290336739344)) (node (node (lf 1279072873654468628) (lf 1044946177043005514) (lf 1279072873654468628) (lf 1279072873654468628)) (lf 1712209) (lf 17249050869) (lf 8855301942174068244526)) (node (node (lf 31338833174537) (lf 909828284765110280) (lf 31338833174537) (lf 31338833174537)) (lf 2883676) (lf 3490079) (lf 12818186248))) (node (node (node (lf 9740061023700435124228) (lf 1004418176631062564) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 133053390676114) (lf 9002893903664964468772) (lf 133053390676114) (lf 133053390676114)) (lf 15772246187) (lf 3228003)) (node (node (lf 114359947894924) (lf 1004423675128807474) (lf 114359947894924) (lf 114359947894924)) (node (lf 1153027620231119008) (lf 1062958370958917680) (lf 1153027620231119008) (lf 1153027620231119008)) (lf 16443662547) (lf 119856431841296)) (node (node (lf 1319055) (lf 1062977070374420584) (lf 1319055) (lf 1319055)) (lf 133055538421906) (lf 2056383) (lf 113262583201856)) (node (node (lf 128105521160359) (lf 8117306059743079727116) (lf 128105521160359) (lf 128105521160359)) (lf 133056612319460) (lf 3244331) (lf 129755190755336))) (node (node (node (lf 13624500363) (lf 1004410480183771174) (lf 13624500363) (lf 13624500363)) (node (lf 9076653868811560468630) (lf 936839987327270950) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 1957999) (lf 3482023)) (node (node (lf 7748434236364146507923) (lf 1098983324787834936) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1712327) (lf 7674728341350577111096) (lf 1712327) (lf 1712327)) (lf 135805928259766) (lf 105563585773596)) (node (node (lf 1351717) (lf 747687700647411720) (lf 1351717) (lf 1351717)) (lf 1098999269451923604) (lf 3260675) (lf 9298239977124063477814)) (node (node (lf 15771984011) (lf 8560117989505461846028) (lf 15771984011) (lf 15771984011)) (lf 15906676901) (lf 3391803) (lf 882810539720867852))))) (node (node (node (node (node (lf 155659) (lf 1044940126306500620) (lf 155659) (lf 155659)) (node (lf 1400973) (lf 9002749779680795328532) (lf 1400973) (lf 1400973)) (lf 1892455) (lf 3375425)) (node (node (lf 1206973497100812292) (lf 990896932522786854) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 466999) (lf 7231952430489609371686) (lf 466999) (lf 466999)) (lf 7449927727) (lf 3252619)) (node (node (lf 10537312403) (lf 936856487451033668) (lf 10537312403) (lf 10537312403)) (node (lf 1908945) (lf 8117504242315940200504) (lf 1908945) (lf 1908945)) (lf 206715971502136) (lf 7084333443002902364200)) (node (node (lf 11342749829) (lf 990882084149297160) (lf 11342749829) (lf 11342749829)) (lf 51133398278219) (lf 3350935) (lf 131954281152576))) (node (node (node (lf 4630618117) (lf 882810540257738772) (lf 4630618117) (lf 4630618117)) (node (lf 131403384971431) (lf 747687701318516772) (lf 131403384971431) (lf 131403384971431)) (lf 7584161895) (lf 3195211)) (node (node (lf 9731956871) (lf 1062972119015325738) (lf 9731956871) (lf 9731956871)) (node (lf 12550824107) (lf 1044928579018031146) (lf 12550824107) (lf 12550824107)) (lf 62129856913457) (lf 3441023)) (node (node (lf 10537361555) (lf 990900782491205702) (lf 10537361555) (lf 10537361555)) (node (lf 61028331806791) (lf 9003074085033454960744) (lf 61028331806791) (lf 61028331806791)) (lf 2072701) (lf 119858042454056)) (node (node (lf 1035923583082487942) (lf 101158828245000) (lf 1035923583082487942) (lf 1035923583082487942)) (lf 1810525) (lf 3375385) (lf 122609640030271))) (node (node (node (lf 4765048839) (lf 860285396368900132) (lf 4765048839) (lf 4765048839)) (node (lf 1466419) (lf 1098968476816900132) (lf 1466419) (lf 1466419)) (lf 7315742763) (lf 3539291)) (node (node (lf 44533509398537) (lf 127550328660016) (lf 44533509398537) (lf 44533509398537)) (node (lf 516143) (lf 1098979471933243440) (lf 516143) (lf 516143)) (lf 1153054011731804368) (lf 8855220860888101011472)) (node (node (lf 10805813397) (lf 1004418179583852624) (lf 10805813397) (lf 10805813397)) (lf 16174948559) (lf 16980484317) (lf 105565330604086)) (node (node (lf 57727649128485) (lf 990899676335603720) (lf 57727649128485) (lf 57727649128485)) (lf 942181) (lf 3260709) (lf 107764957872136))) (node (node (node (lf 2885902347) (lf 1062954526426628132) (lf 2885902347) (lf 2885902347)) (node (lf 1396149973103861810) (lf 8707800041680603316260) (lf 1396149973103861810) (lf 1396149973103861810)) (lf 13429788193594314408036) (lf 3309929)) (node (node (lf 3422773267) (lf 1004410481391730744) (lf 3422773267) (lf 3422773267)) (node (lf 178127595151364) (lf 990906273405468720) (lf 178127595151364) (lf 178127595151364)) (lf 16846315699) (lf 92369446043676)) (node (node (lf 1564827) (lf 738667307118723080) (lf 1564827) (lf 1564827)) (lf 14832787653) (lf 1958079) (lf 1785946)) (node (node (lf 127555698237606) (lf 6789167508031340363788) (lf 127555698237606) (lf 127555698237606)) (lf 7852630117) (lf 3244337) (lf 860277698176778252)))) (node (node (node (node (lf 1204357) (lf 1098983321835044876) (lf 1204357) (lf 1204357)) (node (lf 1941669) (lf 828743699055116308) (lf 1941669) (lf 1941669)) (lf 7449927751) (lf 3522881)) (node (node (lf 10537246859) (lf 1062954526560845862) (lf 10537246859) (lf 10537246859)) (node (lf 466985) (lf 8560118003799113007142) (lf 466985) (lf 466985)) (lf 16175194343) (lf 3506553)) (node (node (lf 12282159239) (lf 990899682979577924) (lf 12282159239) (lf 12282159239)) (node (lf 1486246157188972619) (lf 8117459212916736180292) (lf 1486246157188972619) (lf 1486246157188972619)) (lf 8389615675) (lf 102265856147496)) (node (node (lf 10847144912193109426215) (lf 765703198936973320) (lf 10847144912193109426215) (lf 10847144912193109426215)) (lf 51133398212635) (lf 3326217) (lf 138552290541646))) (node (node (node (lf 10000375941) (lf 1004417076045676564) (lf 10000375941) (lf 10000375941)) (node (lf 1071961176664227982) (lf 8560036937906308562980) (lf 1071961176664227982) (lf 1071961176664227982)) (lf 13282160193960349040680) (lf 3457359)) (node (node (lf 13892706443) (lf 122607894986800) (lf 13892706443) (lf 13892706443)) (node (lf 9224227823600260169882) (lf 882803388063301680) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 62129454063665) (lf 85771570872336)) (node (node (lf 14698111123) (lf 1062958376529264710) (lf 14698111123) (lf 14698111123)) (lf 12322920481182758518798) (lf 1711436586065756252) (lf 102266258800686)) (node (node (lf 26940786663461) (lf 115454224236552) (lf 26940786663461) (lf 26940786663461)) (lf 8389369885) (lf 3375389) (lf 122604941836296))) (node (node (node (lf 13355901063) (lf 1004410480049553444) (lf 13355901063) (lf 13355901063)) (node (lf 1378164162030886930) (lf 8560118002699601379364) (lf 1378164162030886930) (lf 1378164162030886930)) (lf 16040960235) (lf 3440993)) (node (node (lf 114908697059469) (lf 134153237332016) (lf 114908697059469) (lf 114908697059469)) (node (lf 1564847) (lf 990899676335603760) (lf 1564847) (lf 1564847)) (lf 7852679251) (lf 1179664)) (node (node (lf 14832345237) (lf 1004423677276291154) (lf 14832345237) (lf 14832345237)) (lf 131955422773392) (lf 2105591) (lf 105565599039546)) (node (node (lf 31339370061833) (lf 1044956066809085960) (lf 31339370061833) (lf 31339370061833)) (lf 1594336947366314084) (lf 3211559) (lf 111063492804616))) (node (node (node (lf 10403029131) (lf 860280998456541222) (lf 10403029131) (lf 10403029131)) (node (lf 135802102669491) (lf 9003056033251550101540) (lf 135802102669491) (lf 135802102669491)) (lf 1639378441600868452) (lf 3244397)) (node (node (lf 10403094675) (lf 936853738202202168) (lf 10403094675) (lf 10403094675)) (node (lf 6912794631) (lf 1044956066809086000) (lf 6912794631) (lf 6912794631)) (lf 8389566565) (lf 100066027552796)) (node (node (lf 1564815) (lf 882782497342062600) (lf 1564815) (lf 1564815)) (lf 1810629) (lf 17248952513) (lf 138552290541646)) (node (node (lf 1342130966160039946) (lf 909804095509233676) (lf 1342130966160039946) (lf 1342130966160039946)) (lf 7852564517) (lf 3277107) (lf 860280996711710732)))) (node (node (node (node (lf 80273610948740) (lf 860278798225293332) (lf 80273610948740) (lf 80273610948740)) (node (lf 1433647) (lf 1044916484390125588) (lf 1433647) (lf 1433647)) (lf 15638257863) (lf 3227973)) (node (node (lf 702640716170477700) (lf 105014769352746) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 12886417590) (lf 7674737338654227218470) (lf 12886417590) (lf 12886417590)) (lf 16040943791) (lf 3375485)) (node (node (lf 18790940680) (lf 1062957277017636932) (lf 18790940680) (lf 18790940680)) (node (lf 128657491869899) (lf 8560280149878373056580) (lf 128657491869899) (lf 128657491869899)) (lf 16980599019) (lf 131952670539816)) (node (node (lf 96218610196615) (lf 936839987327189000) (lf 96218610196615) (lf 96218610196615)) (lf 121510733439179) (lf 3326221) (lf 8855419053356566134862))) (node (node (node (lf 13221666949) (lf 1062972117538930708) (lf 13221666949) (lf 13221666949)) (node (lf 35737416622097) (lf 882795691481890852) (lf 35737416622097) (lf 35737416622097)) (lf 16175145189) (lf 3293523)) (node (node (lf 7600842263877932630150) (lf 122608834625584) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 1581213) (lf 882806686598234160) (lf 1581213) (lf 1581213)) (lf 132507192107217) (lf 6862945479326081286160)) (node (node (lf 15944730714125) (lf 1004417079669555274) (lf 15944730714125) (lf 15944730714125)) (lf 8781650092566125297806) (lf 16980599021) (lf 138550143057966)) (node (node (lf 31339370061863) (lf 134148203610120) (lf 31339370061863) (lf 31339370061863)) (lf 1827035) (lf 3522845) (lf 105014500835336))) (node (node (node (lf 22541129293831) (lf 1004413778584485924) (lf 22541129293831) (lf 22541129293831)) (node (lf 102266796662930) (lf 8117450188125295378468) (lf 102266796662930) (lf 102266796662930)) (lf 16040943787) (lf 3539297)) (node (node (lf 114358941237388) (lf 1004410480989077554) (lf 114358941237388) (lf 114358941237388)) (node (lf 1441187619047669808) (lf 936857579513495600) (lf 1441187619047669808) (lf 1441187619047669808)) (lf 7718199347) (lf 105562780467216)) (node (node (lf 157234323734542) (lf 1062972122370768988) (lf 157234323734542) (lf 157234323734542)) (lf 16309248211) (lf 2056439) (lf 131953878499386)) (node (node (lf 89464347826477860678582308) (lf 666609713886167052) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 1925351) (lf 3326247) (lf 122610311200776))) (node (node (node (lf 13624270987) (lf 860288695038050342) (lf 13624270987) (lf 13624270987)) (node (lf 9076653869361651925158) (lf 828753594659766310) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 16980517101) (lf 3285391)) (node (node (lf 12013756563) (lf 1044940129259290680) (lf 12013756563) (lf 12013756563)) (node (lf 14027382981) (lf 1099005860212703280) (lf 14027382981) (lf 14027382981)) (lf 138554908754148) (lf 131951865233436)) (node (node (lf 12953329821) (lf 828743699054886920) (lf 12953329821) (lf 12953329821)) (lf 1613973) (lf 3195139) (lf 105565330604086)) (node (node (lf 15772016811) (lf 1062926485121531916) (lf 15772016811) (lf 15772016811)) (lf 15638241445) (lf 3506487) (lf 1004400582834143244)))) (node (node (node (node (lf 2483101701) (lf 122605479002132) (lf 2483101701) (lf 2483101701)) (node (lf 61026049810471) (lf 9002902902068126203924) (lf 61026049810471) (lf 61026049810471)) (lf 16577781959) (lf 3162439)) (node (node (lf 5301723147) (lf 1004410480452206634) (lf 5301723147) (lf 5301723147)) (node (lf 1531963) (lf 828755793683021866) (lf 1531963) (lf 1531963)) (lf 8855513644349823500462) (lf 3539325)) (node (node (lf 6107144219) (lf 1004413780866187334) (lf 6107144219) (lf 6107144219)) (node (lf 1053962173398212746) (lf 9003074065242245660740) (lf 1053962173398212746) (lf 1053962173398212746)) (lf 16846250203) (lf 105564391079976)) (node (node (lf 100617059360903) (lf 93461709930504) (lf 100617059360903) (lf 100617059360903)) (lf 8191345281055680184474) (lf 3178773) (lf 14965792816))) (node (node (node (lf 1006706695) (lf 860280998322323492) (lf 1006706695) (lf 1006706695)) (node (lf 62126769446953) (lf 945846087204601892) (lf 62126769446953) (lf 62126769446953)) (lf 1080992019110461608) (lf 3490135)) (node (node (lf 26939175854089) (lf 122609505796144) (lf 26939175854089) (lf 26939175854089)) (node (lf 1564735) (lf 945857082320945200) (lf 1564735) (lf 1564735)) (lf 9445818464107210014928) (lf 9297915697060171284496)) (node (node (lf 1279072873654468620) (lf 1044957722653294666) (lf 1279072873654468620) (lf 1279072873654468620)) (lf 7583965263) (lf 17249050861) (lf 113261375242286)) (node (node (lf 57728185999399) (lf 936849882931986440) (lf 57728185999399) (lf 57728185999399)) (lf 23623073872) (lf 3522847) (lf 14965669896))) (node (node (node (lf 1138699) (lf 990896932388569124) (lf 1138699) (lf 1138699)) (node (lf 1089973376620322962) (lf 8117459195324550135844) (lf 1089973376620322962) (lf 1089973376620322962)) (lf 9224444023324234301610) (lf 3309923)) (node (node (lf 1204243) (lf 1044940128856637490) (lf 1204243) (lf 1204243)) (node (lf 1613893) (lf 936859778536783920) (lf 1613893) (lf 1613893)) (lf 16443662515) (lf 131951059927056)) (node (node (lf 1564833) (lf 1099005865245966440) (lf 1564833) (lf 1564833)) (lf 1810643) (lf 2023663) (lf 119859653066816)) (node (node (lf 128105521160357) (lf 747674507178983436) (lf 128105521160357) (lf 128105521160357)) (lf 7315726437) (lf 3309867) (lf 129757338238984))) (node (node (node (lf 7453250302387237781643) (lf 1004411579695415334) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1515577) (lf 990883183661023270) (lf 1515577) (lf 1515577)) (lf 7584211047) (lf 3506545)) (node (node (lf 1220629) (lf 1099000916973879352) (lf 1220629) (lf 1220629)) (node (lf 1908935) (lf 8560172056890246201400) (lf 1908935) (lf 1908935)) (lf 7852597305) (lf 119857237147676)) (node (node (lf 160531382312964) (lf 90163174998024) (lf 160531382312964) (lf 160531382312964)) (lf 22951903302) (lf 3285391) (lf 105565599039546)) (node (node (lf 1053944579064422538) (lf 8117450174931155845132) (lf 1053944579064422538) (lf 1053944579064422538)) (lf 16443547845) (lf 3440955) (lf 1004410478438940684))))))
set_option maxRecDepth 524288 in
private def p21086 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2d3e1a684c29687124c1154b33854a1b0e30186568d5703ec274825c8d5314bc1f385308d4f029459946a597ba069a351c2cf17c91a8600f8b7a8d370f9c5b6469985822e42314c2870c511a560108bde8a2f145c5c34693858e2fa2346c2410d851a1e0158bc88bd311342f4467d8ade131232ac15f168519260148b4e8c8b00ac5be461187ca2daa111c2c7044509a61628268844b0b1c1124265858a0992150c2c305410b4e16082d28b7318442dc460f8c22183a301c6110c0517e630885f88b5b18442d641578caa055a2dac6550b6918c632a86308c0b1954322459d8caa16722d5c6550b55002630280088b9718142e545978c0a165a2c7c6050b1d160632485808b2b19242ca46378c9218da33dc67d0cf518be33e862e8c771a3431d46838d361a622fec69b0bf91976351865c8b0b1a8c2c246398d4618e2316c6a30c5917ee35185fa8be71a8c2f946778cee1a0a2f3c6870bcd164e343859289171a5424546598d2619622b9c6930ae518d634986348a971aac2a546758d4a152a330c6a90a95197e353854a8cbb1a842a5448b8cea122a1e7c65d079d196e32d83ce8cb319641e745bf8cc20f3a2dec65f079d055e2de81568b7716ec0ab45b98b7e055a2c2c5b902ad00262c280088b031604004457d8afa00222bbc577001115ce2b9800885470b0c15142a585860a92235c3b708d52cbe2118b2e979f11345e74bb789d22eda5b1c3eb16c52e4e1db8b9296830b3c5a0422b859e08aa19dc3b906750e761db839c866b0ee419a433387720cca19cc3b9067109de166827684f70b3413d427d859a09f2157c2cb055d09e61668278874b0edc1d243a1876e0e821cfc3b7073d0e8e1db83a2981f100458f4c0d87ea13da605c30101ad302606d8049034d301e08a8c058c9e16a634685a8845b068c0d4841d0459300e1fa843f18030f6427b4bff8bee18fe32a863e8beb1a342fa4bfd892613025fdc1a3034a002c1e8818a8d0b0b9c201868485eb014421182f4815b02c40568016827b047409e4bf98cae04f42dbc6110b6d2fde247848d07b91a2e346868a8e370a3c14682870e352fd620c843e97e7153c2ab854897e315b45c3842107b92fbe2238061079e07bc33085e18c0a1782210c421083a15aa5c3c56d170d2fb6333858d8c9216325f5c41903492fa604d8224845f0b3c1174be781821acc35c82390d792f961158be38936125c1ee4be180c207c25efc3e305cd2f760ec827903552f6e5ed89a7018627a25edc0c5018e25b25ecc287051a1d1a5ebc03502151e463c883a90f29278e0e981b913c526764ce89b50376274a5eaca7903822b425e9c2cb09b6137c1574bd1804e0b925e7c06b03e1186e1f4844700c2009c0f885db8bb60ba2201c6490c3500e6201803903152f3620084f68b4719242d14bcb87f2150c27b4bc982762f1e5aa8b7d178b18742d2c6050b492f0e1eb83d90a492f061e983d50a492efe24182c70476026c1114bbd868a0efa172c3e905c919be030866e9777189c2e04bb987720bd22f4c06b03dd037634985e881af03740ae80d6963f00d40c546c3846a08fc3614a5b94b60fbc1f58b1e94b7296c1f38a5c976f03ec1ae4267858a099a5dac58b0c290b5e16082d6976700841724bb1809602d417a4b9587722e544414b2f84d62cba5d7c07306312eb61a2833f0db52eae30385e38d46178a5d4c64d0b631a6c2d845158a2e14541ee4ba782f202a406d4ba5947a29f40d989ac9747115424f4ba180e60c6a16ec2c905b92e7e1fa843e82ab05540654b9d82f2036c02580ab05e92e6e0bc80dc9733120c11a84b2866f0ee405a8336972f01cc18e4b9580a20bd25c9c51b06ae0e825c8c2d7171f0efc5c6c60d0ca719543294b8b82f2036a5c4c2cb0a422e1e246856a970b0edc16585230ad52e0e27480fb04b52e060548b7f82f2034a5b3c3cf16ce11b25bec0e30209060e1f2818296f706cc5bcc18116ef01742e1858b8d2a162a5bac49309892dce5ac85c496e318e435185a696df07340c04b6d8a5611b2337c01b0186021a2bdc57b0cde11a25b5c1c703012da61e78b678cd61a4c32c4b658a5613c25b1c02503092d86223846896bf0b945aec46d16b7185c5acc6870cdd176e5ac85da8aff15fc34184f096b31a4c3094b57827602225aac3ed16a700ac1744b5181ca04125a7c3ef03092d360ab83bd0b721a8c3254599819a1a6434d8598969704142e385a18cee16825a4c117168f14142d586550d1d2d1624884c4968705740ad822f0abe09ea5a0c493045d18a616282690a0a11be2f986a30d1111ae28c83a0878b11bc1e2846a899318a408544c3898615442644b3f888a11b259ec45d00fa0c6a314c0ef01da05ca2e6c6290b990cde24e833696770b3c1164b398772127419d45d787720cda2c3c5870bad188e32486228c4b152c25986a10d4619e230fc6930c4915d62ba861e8ccb187c314c6930cc5189e34985da8bd717ac313462188160bc22bcc5790cc917be2bf85ee8bd715e431045cf8b9e1a542f54229859e08a22c1c5830c512cde34985cc8bbb1a1c2ee459b8cfa166a59ac10f021a005a599c3b70156029c00b835907420e7c22c831a966313141f984c6965f01440d446978bf61a8c34b42d585820b52586c4af095a2c32596c26b052d2cae1ec825303552ca6024804d02e5) (ReplayFast.packedGroup 6 0x172445cc403176521de20580431116159c0b782bf003e22e448b818310ee17042e485c3113a15d42c68579126a188402e842f067602e42508343069e241a447c01f111d24d616582cf124f117403e81fe924712ac21748b9805a2ecc447c61d0b96060a43bc40b0086111c0c085c10b861f3e2ba86590af2188426b84d5085e1f2e2408781870218fc330477b803e060a10ec40b0aea1964310844d088e0c8418d894082cf111c32c4125843a053c44587cb060205bc2b3833906c20dbc0b38877024a1f3a3bcc24304761cea2fbc1d9163d17ce36b86c504721b7a10ec14f1116159c0b783010672223c1808305029e222c166836106de059c2f98125124e248c1c3877b17fe16d2092c14f111605bc2b38339059a04943c5877b0b6a0c8c61685f6824b053c445816f0ace0ce410e81248be724d449e856702de15540af84c701b622e406384af0dbd08761918944824b0b2c15f82cd059e0b243c187810ef21cfc0928513050616d42fb85f30bea055c303865f043a0b5a4a2c949070e251265ac3230db5315e1ec825e912716042e4488f90ee059e2ae816706c20dbc1d0488b859a0b3c443c42300a206aa43bc2cd059e0c5c18c83d7002206aa438c453172d21be00880969077315c0c247eb85960b3407d84e904bd1ede229847a829f053c41d87eb00361eda41dccb7041a20ea142c4ab08d1053e0a78cb71076083414248178ec208dc39a4285997e0a1443b881702261eda142c7eb10e2223c65b883b050a159c0b7855502be077c3db80d31116130406084ab0da10dee26f8258829f32dc41d888706f6224c1f3814f059632dc41d82c9057a149c65a820d10de21c43f5844700c211b433586710c4e16540f78087046e0b243ad414f996e20ec0a78887841e223a0a7c37b196a21bc65b883b026a224c223820d029e1fac44380610d3619cc0444cb5996e080441d487b80c202221bdccbf111e32f465b883b06f621ec1f482e50c2e2d6410682010fd621bc0308447196933061f48b5e997f32dc107883a997b32dc41d820f111e165c30e837b05ca21ea2c9c5930b8932de65b8cbb859a0b2414b4cb98276041265bc28502fa078265ac2cb059211b40448cb38a4e04d415e429385960b3412c825707aa003c0c54285850a0b3416782c90e8e1c34659872c850b0b34164829305092ffe5ff8382850b0b2443b828505021c42659c23110e132c6200818a96f70d2c5bd4caf8586143c32e4cad8be6181a655c02d195331641704c6d89ce31b2298c50f0a61321e00b80ad190d329e27984f517c5066659d822f03ee06641ee4c6f814631ba648c54f0abe13022d5c09d19220f022d3c1150b4e16a42d586390c9e1a3c1c183c10a0a0bac19e84250611329609985230741328e05280a7002d0a8e08e850f0545032632586510b0a166c09b80c899432bd44e981c514d9327e0e48a42993b0fc41734c9b9936327452781c5158532760e981cd1469326e4d389c1038e2602614c64f183f1a2c28245f9878216d42fc865697330c1c0f44b33823e0eac61483bc8cf70a1c6024609823a31942878b328b6b0a1c13445b3885a307a24ec49d016a0ce22d7c2a50bfa18221cac513072912c632e84b08b3b120c04d85af0b66178c2cd867b173105562ce85b502a932660ab85f704cd02c6058819f045d16ee2dd80ca97bb2f741e04c93992604bc12b4c978082064a645c49d191532560b5827c99272e0c12c84e707413246196862f0ca1323e0788256991b02b41174c8b816a08ba644c013021518ce2dc8632990b04bc0b945b785220b742a78551190904fe2db813e8d3f0474287869f027d321e0fa8b3a9907065411582290abe320a642c195045e320e0b5827a983302d460c4c81810e31fe2cb861c98fb07c40208c7b8b02177a63cc5790c29305660a83bc98ef059406d4c7588ee131262bcc5705cd31ce2b6847716e919e631c864b078115f60ba809301a504a62f7857c824f049c09480168b77166c2dd44b18cf212c2638c46d0ce7165c3394c6f89120cb2636c4e30ad531ae2bc85c298d315cc2e0818498cf121c632c3af077d2e665cc869303820332631c11d0a1e0a92630c56f098d317e32f863b070530161e08c05022d317608e8c5b827e16c432683ba98b3060462bc5cb0c39315604880d698a72cd413d432f81460cba628c5230749313e21e84c6988f0d346234c4d988a130a625c47507b92e6e048808d002d1aa61068b9a890f143c08e82c3075e192c32685fb0b621a0c15282a3027e14c429786a900c2111c26884690cd6189c32c81ef090e1972624c34504862e3a623cc3b188b084c06b4c43814e036a620c0a9187f07cc59d469f8a6216de2db869e987b0cf406b4c3b887a130a1cac1250729305e60b83be82ab055409f4c398832069a61bc12b074530d633f84b0986704cc29183a298630b54617c60d185b194c1e04c2b81522cea614cba9027d309e0548c1a971f2e3c16a4c25823a04fa340c60f0d0119fe33f83c0984716ac3064c2185120b4a60fc481096519fe329867e983b02a40f98c1b89262cea60cc49d1675305e2988c158d061932609c1c114853046306865307792fa620185bc97cb00d45efc3f703152f762c2864a979305dc16e4b918b0216f25c3c3f3087d2df60ab866096f7124419c4b6d87e62fd25b5c3af0779)) (q (ReplayFast.packedGroup 6 0x1742141c293101e0a0a2e7c6890a090a0e1498283024a0b3416488d50ffa209c2e782630f81173e092889d0052038c09288130b9d19c61f784d10302093406e85c08b9f19c42e08181078e0f0c12685cf031d19c659b80dd0ce1204e103885a901718742e5880a901f0fc441d47f981d61fe2405c3f1005a06123fcc4d706a91fbe11d81908fcf140c16b87ad8c1e1a42149c283052632ec42546858d0a13c2022c065008a0022149c7e7108e049413182cd059e081c3968293107d161e2c3861c8ce3063c1e5824c8507226c40782830fce213416582cd059e0b2412b8c8f04b2005440983db09be07fc435883f0f5a0af40a882130ce2217c29588668f5b21ac42688130a4e19c61098867088e1eb4338846c8f5b100c5aa42938432210a141c2cb059a095c12c83db059e00540ff8125052608343f787f304320b3416782c90e5a0a0c398429385960b3412b825907b60b3c00a81ff09960a4c405880f0f5a08343fe47ad841a04943fc87ef03be111c3d688070d2a10345f4480b841e0834405480f9136203c1f683e7109a1ff41088916901f226c44783e911a621ac407821112c5226e123889b07e20fbc48d48df801e005404b48d985d22d6c234489b913622cc65548d385960b341bd48b3824a06cc0d787bc9137222c44d8826913b06bc459489b824a22cc0d780290fd6242c0c085c70cee17242d185c10c6a039444784cf16a213c41aa81350a4e0e141d683b5121d223e123891a91170b2c1668c8e90b7227410c88b290ab111c34d4823870e0c4a2bdc4450af51f862058043085e01741a182f08fbb2dcc23447d981120eb459f47c380ba2fb421745eb895e10ba1b6c40b085d092633885950ee908762f58310829f03945a884f1075a0d52092c14f024a087442d8248849700841738bb500b9092616682cf17d6077447282cd059e2fac0ee88ad0f86076c425802d035a10640d5803d07e206042e4858d00ba031c18388ee843b04940a7888b043a1f74124885b10aa06b40ec88e50f8623a4661840b11a61f6412584410cb2134426b88fd06c623c2125c88b11d21f0c02188e500421f8447e824b00be15cc07588f106da038c411424b91d215d417883210c4e0b2c16781ff111e0c6c44d865911da01ac5e7824b0ae51f8644588e90f86010c2ba88e50042134446c88230cb2223c3e1888b11d2010c472802100be15cc075836511e11f6601085890cc61f8410887d891b3134407182e70c2615d432c857300be223e16582cf03fe23a444d82f1089a0c8418d88ec90ef0304368485b859a0b245ec4855859a0b3c5fd47e191d222b43fc804310a91f6647c88e9081621da124c7e10fba244c42d88a3111624ac3ec804300420b3416788d9111e06b40d181a512be00441eb840711be092449e831b0642251417848d98fba244c3ec80210b1e1874174488f911624ac3ec804300420174447820d100d223e3ec80c11191216e445892b0fb2010c010816f02be0b3c1648935127a08144ad844505d2187430b858f16b2080c23488071192034c34688548fbb1f7448983e90fc3083c4ad47dd87be0f8c1078916843b049410e87dd07ca0f8c42647dd92260fc4431421d824a08740a747cf87ae11ea317c62f0c79188e250842e843b087416682c917b20a5c425421d843a1f1c31182cd05922f6414b88f68c4732ec01689070fc213fc3e1421d843a188c01687cf0fba010c4288cbb11ee07240c085c904261634464880710ab030402e4851839a223c34a47dd805a222c483892a8f9f1f643118cab039632ec3e146238a86188a3e3c2cd05922f643e0c29711c9188e489888b12021f1c00f840b07f207340c085c30af210bc250862188f60afe1ed84f684bf0b341648294843b222c10e89011226213448b840b0f8e073400f8cc703010876310888b043a097c41d885084bf32dc12f88670fba00b4483425f996e102c26882cb059a0b3c41d87b30086008412f81ad0346069400883d703fe20fc22382490b7a215431189490635097e20582bf0f9e215449a883f088e22e42de421d8c42087443188df005a257c0d68ca8843b222c10e885111b224bc016895f035a06042e4840305c908763e0895f035a08746558866843b257c0d687eb08160b2c16682cf1956216c267821d03560f5c1ec825f002a03c40ff8813107e00ac2238be905cd087616582cd059e00f4008801304be1ecc1ed869503fe184c10e883e92bf0b2c16682cf034606940098c568c431884662895e998f170c2bc842f095622ca3e0c7c111a9331648d8cc30f83211c01687c1120f07344834cc385960b341678cbf84b2095c1ec8cbd802606aa48dc2cb059a246c1bd88d492bf0b2c166895f06f6237a310c621122632de65b87d880e301c40ff4cb790c600b446481c5120f241c0c0494986420bc23bac061010d1886310877510761f1a4a2c5751283184c1744877924622b241dc02d10751dd63d9862191160b2c16682cf10ee06b40e681a3034a21344288867007a00441eb8407004207fc41f824910aa0c6c19086210aea184c5d94249888e0b2c166806b05d2184c32c8573049609243ba4877911621dc4808cab10a121de15f8877109a219c3e7894110a91f3e010840b0086111417486130f9e18524a0c40b057e24d441f84471172199c2de842f09ae13542518780920f) (q (ReplayFast.packedGroup 6 0xf241dc85110716027c3fe891f05ea220402081c10322092c217848301762df204fc7a5090a0e2c288802707c60ba430e85970cba19843258157013e1e841e0454b8b5a152a3d0c02707560d040424611894a0e1c1db87668b070d940048905123a24341f084cf0f2e184441185830b791e5e1dc840d081618fe43e82f5120518463d084490896198431f865307060bac184833d078117860e388b4871f0e3c1c68b7c897f0ee444a82f512651296192800912b212941bb808112220f8417486150af2103c0b8816107721f5c25f842f0bc20bf44a580d517591786004832512b20f84207891105d218542bc87d712520c2402185018772092c21780b909420d3a25fc1d31189129601383771221103e1dc840d08160f1e44482f512510dae30f8940864b00241bc8833105a0c9441b83c706d620a41f1802705d218742e5820f103e184440a43c7906620c41c3820f102a0f9401282091036178440f4393838e207a1c4c3870ff10c96031800907be11141c4883106d620a401382e90c26187430b861f0b2e2d641924389888a0024411861f0cd611141ef8285850a207a1a9c4df064f03c412e43258626018c3ec400987260d4c1938b3f122a0e2443283f10012202401383c7064a0ba21e3c37107250e261c983710712103c41a8b3f122a00244048027072625541b18951064a2f44174895d078e23c4102893f10ce2292192c009081e255441a8b3f122a2024013861d0b2e0c9404488a500c62caa207c37907250e261c9832706a70de441a4327801220241c9813b06e22552192c00910122cfc48a8027027621ea022c87b18fe0b92004c39306e225541b1895105da24fc1c38045129a0bb449f800905fa24b2176c3b707722eba004c39306c6254459f891506f220d401582e30c2618d407283550c3a0bbc176800909a61eac187c06912250bbe1db83b90f15011659f891507260de441a802b06e2255417186130c6a187c1b1895101ca0114177893f070e0c8c1aa83cd061d0bbe59f891507260de441a802b06e2255417180450c2618d430e836312a203943d5845d114a0c9419383cb05de0d54004838b00ca16e2193cb3f122a0edc438895d07d2117445284470aca0cf42a984bf07260d8c4a88379106a00ac17180450c2613b43d583530cb2134c193865d0d121402193c3b707720c9c1c44325967e24541db887112ba0fa422e88a5088e159419e8553097e0e4c1b1895106f220d4015837112aa0b8c02286130c6a03943d583b9064a0d4c32c84d312de152c1c4c4a50f2d0c961e5840f06aa0e242a540458c3a0e4c1b8895506c625444968325070e24fc022864107050c9649686130c6a187c30e839306f220d41b1895101ca1eac1aa83cd09a60e0c320863f008a24fc18783250cc101161dc82f5111a2cfc48a839306f220d4015836312a203943d5845d114a01143ed80410b72019c004435387260dc44aa836312a22cfc48a83b7070e0d4c49f845d10e222944ae844707d2196259fc37507252cae22e893e92df0c9c2a54961808e10441784393872624544b7836f12aa0d844a88301129a0edc1dc8baf127e0e1c1db83b912c21e2a4b7c393122a1f6c1b78955101205c40b0816906ee20d40a9813b0602253406a80c30d61258619182f9125924f606a860381861b6a1c9c393005a2194013820d10110e4e4b083930c0603fc1a882df127a0df24afcc29077924f626783ed05d2186433b861d0b4a248e1db88e196a2191e2788643826a245a301c9610726133c49e83ed05d2186433b883509e2257c1c3852b124624fa1c9c93d12c20fb417486190cee184c06e861d0f560edc4a88bb711c20e4c1b28834872713442d283ed0c8a038c278811f09aa093c12683ad0726190c32385f50c0616e42da804518c524f64b083ed05d2186433b861d0b4a0edc49e8951176e2384268835f12aa0d9441a89638c8a0ebc278493d92c20fb417486130c6a133c1aa80e5106a24f44afc37312a9251660383bc927b25841f682e90c3219dc267893d128a25724a4c28f169125161f682e90c2618d4267835501ca18742e582df041e21940c0828f0b4d24f61f68b648aff15fc30c49358dea0eac3b346e381860c8c371492f876e0ee418c8317002a0f6c1ae445d876e0ee403e845d063d24ae26f825c924723c44ae491b8a8a0ed248bc5270769244e195832916f9028604f80a10ae5243e1db8bb68bef156c0b685530ac2083c5eb854901e2100415c85f7121709f414b481398fe204a483c3fd163d23de47b880892030edc06f80e501c6200c3fb84e906b923f60788bd691ef23dc10787e9038e1fd23f7c42f0fde017247bc8f707c60ba430e85cb041e06043f448f990020bd43f648f7805a083c3f448f1876e0ee4229c453062d23be22288ed87d2236226ac4d50a1e093a474c3470671239663c842e91ab074c491489d84d62cac12d489b808e0642447c4190f81208e031882290d70f341aa486781ca04ec1c3887b06aa18d42c8485f96962d8a41dcb69107518ae18281e88bc3113403083130c5617842cb85cb03de021c119818090b714641ce484d88a60c6a425c3010985211e1eb81a6907f117418e483b895211a2413c1d3148d204e03180868ffb102c02182f08f8309ac0d445e7881a325a2e8c26b04b50a4e012801f12dd09160c882450bce) (ReplayFast.packedGroup 6 0xddc17740bb8816103421484bf080e1e5c34d840907860f2c00e80bb02722dbc2e085c70c6a19dc33083610c651986072835509e2143462f40bb881a102c05d84070f2e103e17c840f10fd10a620383750f2d103e0ec8038880f19b4015840b081a02ec13f83c307960ee433084bf05ce184c30e86350b4a101c17a871510ea243c31980e506aa103c08244078cda00ac1e180bb0816103433084bf05ce18742e5861301ba09fc1e5840710fe1a8438a88db09be096c0098429035206040ec81388e2b00ac173861301ba038c134c24d17fe09a2350c26104d6236c071824c8cc319b401586610272102c20680bb08120f0c1e5840708521a8443f8bb905fa2e5401e86110496031c43946a180560b9c30c867709e209fc34d83b905ea0764350865f0bea1b8c46d826504d61c32371c02b05ce184c06e80e30b6a0932350c1d9076e143438a469b87721e8c17a879c8cc30f0c330466d878610940c78139005a1986173842918b1196e46d82f510e918ce1dc888505ea24922fbc425079d103e1b883ab081d02ee2fb80bb081610342f581130c230ee43e682f50f7117de1bc840d081617ac27f84be8bd70ee447582f510f1160e0e6877a8ab70ee447c4465966e1622213c2ef01e2109c224c02f029a042a213c2ef000a23dc1bb87fe82730ee409c43cf86f20bba1c9c1c7039a1efa177c18f001220541c982ee871b09ac12c42ef800a1f941c688370012063c2138829102a00b441c82ef07ca0b9c1db8871105a0f9405d8613079e1962213c30110720bbc004818f102a0f9405d882f084e196c2bc881f07ca071c2f54427876e00143f2838d106e21c441683cf889a082c40d438d831e2054224842710720bbc00480bb07ca16f4201838d105e0c04414802d05d10e3622480bb10720bbc1e78b59095211941c6852b10520dbc4194467876e0ee4039831e88931114223882d08ba206a213c18f102a00241c9c39306ea20a21c9c3e5005a0ba430e85cb072606020c7c20d031d0e362de840305c10bbe1db84cf09a220c45db8820850b05c40b080da81130dcc044418f811200141b987e482cf0f7c0b34089800a00242ad85530772083c04482850a4e15246078201041a06b415a82bb0fe220343fa8353088e0f7c25587f708ce19ac3368b370af217dc3fd818f0fda0bd440087af081623520c7c40d0432098c0c74285841e001400485650aa61304142820d10090a1614282ef0956083440642ef876e1e42142c20d0fe90226002820d0fc9001600288f1000a117400482ef07be022405d881b088e0a141af837106de20c441c858310510a16044800508ba206c17780091066111c05d83df071a20e41ba882917a2185c5ac8284871b111c2a5852b10520d84224883081130bbc1c68005084e002422e884106e621840448377109d0226223806107be009c2a5886d06ca21745e8861b0c26187430b829f0c6a165c5ac8353011211b442483ad0ff1109e177800506e6109a2d6c0b9069d160e2678be917a1109e1bb800907be11741b28379084e227c486879712222474223852b0893133c5b3442787be117401382e90c3a185c2cb8b59084e228445483b707721a6c220831f00be0054044813517ad109e01384270892111c01383df16be0ba430e8597075e21ea224c44912b1109e01383650a96253c26784268a9721545ad8bd08893111c1ef8b5f084e149c2658bcc884f111c1ef82e90c26185c32c8b59084e11a2177c009106e0bbc1f1837712310bbe0048005106e24bc4a9845d114e0bbc1db83b9062e11041bb8919004e11244a0451184320912177c3b9081a102c17744a5802a042a224c6270cb22f8426b84cf053e238c1a98964871f0104350438d800a23c4002845d02fa020410a436b81e2042a04fc32312c100160028373013d0c96206804103820642188c3e516dd0bbe49882f5112104e6206840b01d320f417a885281ab304416b409f800a20b404f80d500120dc441c84ff0b4d0356180882f064620bc3d8808102e205841dc893c813f20ac04f82f91051027e004882b004e0f8c1dc82f5103202ec17486150af2027c3d8804104961404061882e813f06ec40f400580120c940028833105a1e6441c806307c2027c414802705d2184c30f80d50626112422584ff0a96045206ac0bb07c2009c17486130f320edc1c3838d10622edc41084d10cb211243c040bb87721034205881905ea20aa04fc36110620e1c180882f010205c40b083b707720be441587b101aa1b8a002c377094a0c9400483650b060f8c0138005013e24e44a184cf05d2184c32c83b9081a102c44082f5123d027e00483e306ca0ee403180e90f4e02ec34a809f0c26185459b861f0af20c4c188838d02720bbc49282f5110a10340208191085e120c1c742ef86521e0209cc1d3118503a6013836b104502ee1b287d4800b1294192858300120d94002893900c6112422587d506ca02ec06088c28177027c01383e305d218742cb87a7010a04e45be409f804e0f8c174861d0b2e02ea002c3cd079212941928583004e00241f183b905d2184c30e86350b2e18443d287d1013e1fe41aa8007000a03a417784850a22220417a85ad0c6602ee05d80868c6718cc19645ad867a0c22288c613166e07042f38191050e028c64c409f8f4a009c1f182e90c2a15e43098b370aea)))) (q (q (ReplayFast.packedGroup 6 0x82c2e08310841703a402183b710e224142b9806b0416227a187c00506ea05a442780bb0f9219c445a416986ea10940c78139000a0c4c3e481690226239a116c13b06e224420b4c7c90aca05c42a981610712076401887ff041e05a410088b501a6130459d8be68273001409c822d0f92074c45a422d835a00e209cc00506ea1784427408b978a0412002c425079e00141168387061e0f8c01580e505ce18742d285cb0302022a002c00504fe0e1c18783e3084a063c01580e505ce18742d281130f5e0dc465c8138845b0f34002408b820a0edc09a891b045900160458005035a0a741898005035a022c1b8842506f20bbc01583e305ce18742d2838701ca0c3c0b48391038e1fd465c88c4872321140e987b482d305a42b4856502e205b42b083890016080415c8b3b179a0f64352422d8fd204ec430416989be09ac12d8259002608b2045c3cb000b001401683e31951001618780e907c6109400287e9031e00ac3d782e70c26187430a85750b1e15e42074005870e03a404587c501760f8c212800500460b9c30a8579085e18742c786130c6a187c2ba80e509da010c3fe87e104961204281809d06e21a3c09c8631094e0cb2045c0e901760f8c212800500460b9c30a8579085e184c31a8575070e0394276808b0f361ed402187fd04961204281809d0d121a442dc865d0722134c1aa408b81d202ec1f18425000a008c17386150af210bc30e85970b1e184c31a861f0aea0e1c07280ff061e0c4c0b081690772076420783710fae054c09d84a70dd2022c240833f0b55103e27687e1080f140c616868e870f0c3c1b184ed10060e1c1c083938a0618e43444387884a001408987d4861f03a418785f700560d8c1c387d507c60b9c30a85790c3a163c30985750176010c0e987e10a02251a1c3c36311850c3e2fb8407070e109c187840f10d10c3e01580e907c60b9c30986350c3e03942038393061e0dc4430430f876e21c442b879b061d0e4e1c384070726109e10983e300560b9c30e85cb030221a2207c1c71199101e1c38313084a063c018838904221f7c08988fa87131004203438786260e241c384010062101e0ec818a870f10941bc82ef00560f8c17386150af218742e585a501ca020423084250aca154c26083b7020a0e1c2168b330ee10e1e05d838687130e241e583cd83aa07443df43cb915e074c3e2438987c602ec2128389031e00ac17386150af210bc25588af02261efa1c4c3e3017610941bc82ef00560b9c30e86150b9615e41c3c42f095606044224313884a0c4c17780050fda063c41e8365110a0f9405d8387112a133c1bb887d07960b9c30983730c6a196444484410cb6119c4488881084e0e2443a4387884a0f3c189c42910fa10941e583e305ce186433b861d0b4a103c442831311120dc444a84cf12450c4e074842910fa10941e583e305ce18742cb86130c6a187c2078885080e1e741db83b9061e220418c8baf00be2d5c3f6430f876e0ee41c383550f160f34269830f0625129e1c3886b104510a6180840f110a0dd444a84cf07c20dbc44480e901760edc1dc88830852220418b88f1088220ec4484429876e0ee419183870f15103e207836110f9103e21283e307960b9c30c86770c3a16941db8bb710ea0d7c1b18889112a13444b14407876e03940718885176e21d21e5c02b005a063c41e42698c922eec2f4422d84d615a40b8822c827323d408987d681d303a41f084bf07c6197a074c611084a10a4074818f0272044c20785ea827309a4319836304d218cc1dc813905ea18fc30886950c3219dc30e8425085203a40c7855b06be2222134c2690c2210a40748425031e18fc34a861d0b4a0ee409c82f5080e00740828371094e2222134c3510c7e184434a86190cee18742d28425085203a40c7801d01fe0edc25f837d0796238209cc63f0c221a5430c86770c3a109421480e9031e101c26b855b12520d7c3198269027221fc3088425085203a40c781130bd60764135829884d31a5430980dd022609a22adc4bf0b4a18fc07f83b7074e0df45db83cb12c604e226bc87f0c7e184434a8613084a10a4074818f017610041b1863306e224a408985eb03b2062c00684d7053209ac09c44d78c6a0edc1dc84d70712196448f8441063d129e09d820d0ab503a61dc80e88853184400f83e516de188c3198429097e133c3368611039a0f9434d80bb084a17042e485c70b8618d420186770af21a54217863f094e0ddc33082ee8ce3007c1f288d50cd2172c1884429884a10a41e7466d877222dc17a88728853101c31186330c22007c0e683e5022610a409c81810b82037413444298c220f9405d83b909be0dd431f86950c2a15e45e5842905ea22dc46a89308cbf0dd431f442989be2f2c1f28611017621cc44888d518d610a2311c62306c612fa311c3b7176e04e43368611039a1dec2e38677003e101c33885c30af2170406e84d107ca1a6c05d83b909e2188c2da84d505ea17d445b865f094e10ba336c42506ca0bba32dc441088a119c440463f877218fa134c4d704d1101e07280e3080e18cc27481388c4721fc30881cd003e0f940c085c908060b9c17c887c8853160c308422d854e08b2203c3b701be03941ae863287970edc26784d10c662edc09c43c38c460d3a09cc3b90cb502ee205840d084a101c3cb86110176) (q (ReplayFast.packedGroup 6 0x12ac215805d0496162454a8b370bc1040e13f80b9035a154423e810309320ae437a876b11121d22213c35907490cbe2fc8c5b0ddd040e13f833d0ee20d24180833d017206b423e86f30782192c2d3810102063014398832f0eb9099645481ad0ace15642b285510abe1094269830708760c1417f80d70aee2294049893d03b607743748265057a18a4213827912461aac22a83a50e7224e444a87608e73035c2a886e90126020405c8739051a1d7a39cc8f5095a2c0452886fb87e232aa314c18d17b21e5c314874684cb0ad4132446f89be096a132c55f060e035c2bb893d03ba22a4237842504c911be213827904a22e6a132c5510dd2063406b8093114a2f6413287610c521e0437d83af0ef909965ec8559040e0abc12387390a0a11bc132493f81560cd249ec30701ae083417f83070aee24fc06b8093010222942a885670aca156426988a90abe078449e8ba31736250424c827d01f609441d282bd04fe10944a684ed0a0e1a4430782d30ebd253613f824d128f0e9c4a1c7810ebd2506454893d03c209fc14b887d0562096418380d705fe15dc49f8b9b060e22942bb8305128203f407f85a6928310942e7c3510b9e0e0249fc0a700a524f60f0830701ae15dc17f843b0aa2159c2b2855909a6157c24a80ab1716014c14b892304f922462ac855f06b6224249cc28d0ec124ce47e82b3064d24be00f8b78841712b4105417f803e2ddc0bf491388ae07fa3bbc0a70f161ddc0f481e7125e061c49988cc8eef1e2c2b385590aca15442af82970eee10840ec89128eef07943bb8187126709446514755823e04743aa478b82b61e2a498c0110016066c59a8052921723340f247779216079a39cc77704721ce2497c5670abe22bc35281e6925b15642af81e503d2233400b826b01fa0de41bb84eb124b10141c3492387ba09545cd457782b615da48fc215056607fa48dc29703b209f248ac1890809244e24f8457042923ee3c3833f0f0523e610681e08ebf1d7c59986f2912b1e0416983a70c160934345889491ef13d412648f5937e2c2c57e8b0311d7010c474c3e9049523362b385590aca154446648e5855e0af2471c4550635238626f8bcc91b701bc036817291ab140435d42a981ee0aa412b48cd884206aa457c413083a079a454c34d187522960ac8c7691370dc41af8428912b13b428346978d2e14c2448c4f309d51a9e05586a6911b0ea43b3486b876621aa444c50b1045221661483c091070a6416e4881932e0714515487f887a07a243ec3d907b6127a43cc11d0b0918b613c8277021e069a2bbc16b01b50cbe163862d01460cbc6378585008601a42bb465d89e61522285c2c5075e0ef4327864b0b5217d4657865d022a099c2da850b02020074127804100ba16342f84875805e042a439c413087d21c600f8b770b05126614886e8870f12641c3486b86ae119a32ac4e907b916de14885b7032a19522e7c6390b9d07460e881cf193521a61a680d690cf079417a83088543143c1504865982a14c241ec1c7035e266a41bc8371079217e1a68437098520f653281af153520ee08e8b7c906f071c0dd8a2a906b074c0dc81c5145d20ce1a0873e8777301c1dd483186be0e921dfcbf9077d20b61be83510271208e33d8117095e2d1a410cb71022d206e1468770903329640e289c88b1720640e981c7130915de02e858b0aed206653281c51399204e0f281e9032a0a5a331c66306d9203602187158e2a0db2404c2870a09200607b81728ff714a432e47f7803e160c0218b768cc7198c59b87f68ff300b40c047f78822226a3fac0f70f491dee3bd83be8b2700943ba859303011fc608d85808fdf0bd45d882288fdb1db41a086d08fcb0a1c36447e1961a2c2c2558b088fb71f6c4e081bb13251f6e0e981b9151d06de0e781b712f91f66355827c8f9b0ebc3c047c582660aba3dcc051034d1eae4be81bb1311173620683250b9a10ba3d3c7810ec11e96154825c8f4712ac58a47a196b60b923cec7a1095a1e723d0ca6d095e299a3cec4ab14c91e6e2da8cad05a51e662438b6a8f2f0b4c60f860a8f1b301c1e0478b82d6034a3c0c3bd0ef72e341694771985e0b4a38acbed00b91ba60bc82dc8d4f0d2406d46a183a6267234dc331167919e6013881317a119c605482288cdb089c24f466182b20594069465f89a2038c127465b91ca0ba2324c17501a505a607181688b1f0104309861d0c2a2cdc2c785790fdd18fe0b286a68c67009442f419997c606622cec2330b3918c61ef88d48b570d042d54623804a0602308c029030117de1f18b528bd7009c17445e78ade0b72213c10f084d17860e085e68ad312444744293805a0a4a044c0ff0111156e0558b7a86270c4c44641d19936070c0e889888a030d0439244d780c2111c0f744d3882610542b544bf83c20fdc0f3446782560e82214c55f0ab213ac5fb416382c6056c0a9404b809605ca213c19b04f5103e0e781d5193d0f3e11b82d717561a4a1e6c175014e05ca187c0e3061d0f2e2068190872331b412e4389877202ac0b94387892a0f72126c5510ab21522116c3b71909082e191878c82d3134412641398cf20e02002c425079e0dd40028169109e0f941b1890d0272039410587ff045a0c3a188c4df09ed0c3e0148b4b0301082e002816906ea213c1b1890d061e246401480e50f92) (ReplayFast.packedGroup 6 0x12bc462458d92f225bc004858d07720d3c3eb80b9078e21c24bcc997060a24422c6c997122216341f28305001116362508997122225e44ce80090606252c3eb801f078e06042e4858d00ba031c462499d817610bc33485cb0b061f5a4bcc9790fad265e3eb83f112f232aa4c4c0870eea018c450845d127525f66408bb292f3071446243c78772010402183c6929f0394071894e92df00240e388c492cb1344267894f91ba243c4a7496381ca257626783548f6f0fec3db49558066025a4a8c56f0981147e35e8b8d05ad04c6098851e827f04fc297494d8a360f7418a83a289b7136c26e84668a3f04bc00b41338266314228dc51b0a3e0f724a4c0ab067107c60198073012d0486313806703e204842b949418b96160a310c40d0c260a1c59b8c9687f30fe4310493f81c2038c64c493d82f21a9a499c471189524b602d8948907f01f441f4925965206aa48dcc6d04b1139627284e10ad51996332836c922710640d444d989b613642b5481788e6205a485c2eb093923d61038c2685af090c16b472391ea0412385cc2305ad1af61a283c08d671acc38586bd046e1c8a20fc41f0ad51c1e5608ac50a562b1a359c707048608e435947078e0e08ec35c48798ab21534260486b886210dc28a48678ab215342624439853a09e2219c43308721452002c00500111c5602184ab07be074c38a466d88ae19b2378c4610de1099e14382668c470fac311483d8a3621aa3dcc4230f7120de11f870984721c223c7c28f0f1d0b865ad82e0836b20dc0da47ab947a203c566474184621d02392c7250e5106d651e8ae9036a29f23aac7ab0ea919b620e866c906b269c56181c114ed208e4da81cd14891c9619f87248fe3011c5c847ab906a20f43d547e587da29ba0bfc1c502fd1eb601088ee8f1f0a3438f476f839226420eac3ef15f1072e0ea81cb131225f40df898083971dbc0e581b113351dbe3b789c083ab1e3c0ea81bd039228ba3c7c78f14520704527478f839a06cc5474779883a069a3b7c1b513251d563b789b30eaa25fa3b7c76f1826289a3b7c1cd03662a023acc9b3039625fa3aac1cd036a26423a9c4cf09e11d3e5848a8d038226fa39fc495172e24fa39bc043008229ea397c02912f11be6223806118e2021a378c3e914b51b0e0218041152d104e20982d68d0330bc16b467b8d020b522eac0a90af9109e0978426848b1044122447d840207921d8c45506620c5a081c5670aca115c0ff826500ea05ca073c3b10a9102fe07382bb0206039c15b80bf09221cfc073867b10360f0432582b708fa175233dc2b301cf039c15c80bf01ce11dc21e84c3067a1624243c7710eb5104e3d6850684af095c00a8412825327ec06089be81cf1b0c05f849102061be443380e70782192c23e82b1195e1bc2073c3c10aa202fc24884a10ab211f42af80e704fe0a1c16e82b102b2056c3a782c701361fc42d5830b025219ec13c4129890e1d12073c3c10aa202fc250855908fa157c397809d0b560c2c073812905220b74158815902b61d3c13c82c70cf71aac1d2875517b904a6250848705621d12073c3c10c9e1a2c2fa864b058a19ec1338caf0a06161402a805909a2039c127811b02511cbe24884a1090e0ac43a946f9820602fc24887370e5e1be239bc3410f1d1cbe08186c3017e12443b78737013a0b1c1588759023a2f72375c2b10d55040e08186ce8327011c0c946c3817e124408186c30eb61cfc40d46c38f4a142e36682d30c1a194c3708b6b0d6102fe05f82b70ef102fe08185510abe02fc3bc829105ba0ac415c815b04f2091c361850b0dd608ec37b450b8a161dcc3cc87568a1708ec39b850b0e5d1b0e35786cb0da6142e15186c316d502fe08181ad0ef20ac415c850b017e1d2c11d872c817f1da41438345017d142e36486d108fa1f9441186af0a161b4a34bc69718c502fe1e0864b017e1d2c37b87350eae0b1404d88788827095c009841291eb16943344895841a0792448c1e904e20792444c291041a242a437c44f08f5219e1a087648fe3121c3a9473f86821cfc11b87828e9f1bac633872e8bab1d8c657874e817f0f04327868b0bea192c11d86eb0e5a0b1441185f904ce14143c680bf00aa016419280e30b0a1fc42ea481788f20f72209c0b70825200646f88748f4b0a34366477d868a1e1a3bcc1030be717cc3bc88168eef0b740ad827a8ebf0a4415882568e73002c43746f391be097232ec5590aa21972354c5670aca157c13e817308261e92122c0470489169e1d788648827159c2b280f51001099603c89128207040c13284b7188909961328c4502050996081844f0692127c209841d041e0792081c8a90ed2099408180d70b4e18a610681e88b4f099408185510b4e12645c586a9014e242a2d3c2650206035c4528297040e024c2ac820d03ca2cb40cd82af057a169c2ac855110ce0dbc1ba85488b4f035c10680d7011a22942bb8c550c52169c184462981ae0234452857718aa0be45cd892d11220d8c49245a786c224b2081c0b9035a154419e830102061ba42c483c10c9e18ec3458505180a0e0c255842b0086092c5804589851a1d6a081c8a9069221f4180833d04ca02e40d6855f04fe040c0ba82b7012615f414b86610f1602943bb8261122608540ec891b1266054c1d383bd0b4e193c602863b0d1600741c185050086))) (q (ReplayFast.packedGroup 6 0x41409a85f68b1f1b74002835f06e211040c7802b041e002448b86130c3a1694441845d0f7603a42c788a712a60394034458f8882002410786dd000a0dc41af89170c261eec07486150af2063c01580bb0c62163c072806911311eee05d87e30faa1f7c3dd893b899e059a48bc69517a21f7a441c441031e002410786dd000a0dc42c783e30176220c3f187df0fa2133c5e8844517d1220e01580e501d21a5430980691106080445348838d2a18542bc802b01ca041409a86dd000a0dc405d863111a217de34a86190cee0f8c36e8005076e245c3a9458f8dba00141af820f0882002405d87d512a61a5430a85790c62230a220c3f70316003c220820f0aca154c183858f098a0f6421f458f82c205b42a98561053a0ac412e827d110511060b883f70316002c2b2855318722cec102893b17e9107e36e836f00090c7e0dd8b0a808f011c07280bb076e0ee42fb894b0c26163c22086350ae6107c02f830d063e1f42586c30710b1048e091879a903f031c40f488f83ba223a585c58f0d292c0e36e8371000920e60058c888c3f23fc54d8838894f187c31a84a696030fdc0ed8b1e9537044c3f147b1953600ac01087b0953720a400e87c8921f098412d4849923212ac45a4793818625f23c2c4cf09a221744878848837b06f434a46dd95360aec58043a98dc20ea436e47278f0a0ea43c447038e560ea439346ff87561c0c1d486fe87570eac1d7879296030edc446c88d0ed52a6e1db8934952f0c1c0044a95860e2422074c041008603a24a0c9410cd1235e26784d1121a243c46b4a7b8ada31d2515c3f71455112607884488d0b0fc4016868494cf0fb4295857f05c929962c8887a809f0d1c5a2404b809e012a528c12702a528be05980169457077c58f441f81ca0d5220dc41b083d0d6e1ad84df01f922ce513880f14f10f3e24183ce8c4311ac15e44b38ab2131a128c483096506c60d781b0837b06f431040e78a32039a096c12d04a113be45984ee939b0fb42f542e387e20b8a4cec56f16e9265e1628b7c8e7f1cfc4a44989851a1e5a438c1cd10e11e6e1628c9885030a043cd47ef98321fba4bcc4d5144e28d40de897e92df0b545d582249127224c2c14965887a0792128c251055d14460218411037214424acc3f107c6290a3f8c4110fe11ace223802119811a3634686b28e170fcc23d41158e1604524abc3ed05cd253e021858c89ab06c426a42d7851a0b5a4a5c3e30bee102c5f4493b860e13123e6c28b0f9924ae51a86fb156d0e161c283b49253085415881fe896708e4259413382660ed2488c3f10bd51fe61f887f8804b00940318c6891e30fb412541938822064a46ec55f0455231609a83b49143143c22d46bd96ea0c1c5fe40cd819a19462cd86510d7921862488332908f02d459c473d92561aac07b846a8e771cf439d82330dad20ee37387cd0e551c261a584c288b70ebc60b42ad88b60ab40ff44518e221c2438b444f889e11442b54117850e045a3e7c7110d6a08dc38247a987a21f3a366c6cd0ec21ea436846cd90761b341208710907708fc12186b4857f0f4c15f47a38e960a043b044af907612bc3d1483b962612b458d47a9847a1c5a36ccbd1004e3202213c42707691b1e1ed87a88d1b1a3436c86c68e7b08f411886c48db308cc11886d88d8f1b1c11e873c906f009c410c3e3081a196a402c493017d1fde2a7855f098d022e04582e88c5f20841c144818be62af21a1c0a9045d0cb61a18481013a0cb431783808fcb0d244a447dd83f61f5e29082ae8f5307dc351431d863a1ea442347b3803625ba3d4c83f18320c623b7c1a917d6012459d4741839a1fda394c21909ad19161ea847a88cb065414e412f825e0d641cf405d882201742328c968a5b0b142dc44ef824a1ecc0dc884288c713bc231852c8b5f0b5408e85ae8c4715bc3744603808216361f1824a836306c40d989a689ab1dbc53b446d851e1c4a1e3c29d04f50cae195871f0e7608d43c3432b906e1d04394432987e20f9457f42f187d20f8c1f68b2685c70f8c3f2420b87e611ec1eb83d3087d06465fb84c081b30fac3ee86228113111c23640058b1a218410680050112002446284af0aca154c19e84c702e2058440280d9018a1b7a044c8c5000a022440280c503222444013820b0c3a165c4c4420b832224440448805004e0b8a044c58d10c2022400288c5032224441f4820b095a185c5ac858d10c2080c5b088a08417064448883e917661f5a0c8c005067a15940b8855302c2064417688f1100a255c46280d9098a031425686de832324ec0c8895705f624a4002833d0aca154c1dc88c5098a082a0c8c58d10c2084417d8929000a0c8c19e817102c20ee440280d90c061f5a044c21112ad00163eb894b06022444183800907c61634430818f00560ba4309894f078e001449d845d05da2284402806980c215ca002c3c712960c04488830700120f8c2c68861031e00ac17486150af2184c59b894f01761ea40448005038206442b9824b085e026c0318069047616ea044c61d0b4a0c04488858d10c20c1c0c7808905e2191446e890f06f90bc61e3895912ca186433b861301ba15d42c68861060e063c4a7800901760c0448883e301121ea4278837d05fa243c49488dd05e20ca419584d51076093a4b7c0c10e2916364bc800907ca25bc4ce858d1296) (q (ReplayFast.packedGroup 6 0xb8423447af91ee1eba074c12501d11ebe32e8bf68f3f0d84214468782620e7a244c553010d018e0318c9a889b20ec38f443f93e22b345768a1315621a1c5734323925e28da10ec1c1087d028e0bc8c08813f028c244896e80d711340358323043a027a316c2cd07ba15ac0b8862c81ab03543ad4793801a0c6a3c2c81b0e21105620a84fc8f07328c324475980562812390c2790e3a153c2af8b3083ab0fac0ea471d8ad609e2378c30713391b7664a8b4082ef05dc2f346db838a06e451646b982e62e7a290c3ed07e21bc4538451d855e147429045a5844e0782070c2cb017603842d2445f8aae117c2b546858a461f1230fc56d0981154e008855284b7187c12d466382be05bc069465b8c8606aa259c54d0965191e16f8bcc8c870a440f44633802a02da318c17502a5187e13a826f03cd15062ab82ab04f914e6074828481a314e42a040cf81a2033c04346118ad602ea213c427002d17de1d789448b7f1dc438845b58dce182438e45ab81fa005a2d2c51d07b9167e1d786f486830d043c145918c9e17d42da874c8b1f1fbc18445819856154437445218a420f722a0c541017515ae27d84f907b9159628d856182620e8a22cc4590175154e00a81108a2f0e7c5e0450d83a6113a274c02107c62032272c30701ad13660c6812502e209d418983dc89a70ed428d88308993102c227445d92820db2227c3e30cb5110610c8662887f010420687c2884303a40d5413f81e2005a08fc11f0a1a04fa20fc4890b55106e2a7855f0989103e1f7861081b3111406c43d58eea01a42c8425b82e2096a1e6c51b07450416072813b0046129c2cf810487970b242b78172878702ec2a482cb05790c7e0e286fa821b043407e417d82fa0c7c0e281c713a90ee615386aa809b0134024808681f703ec27485d0876f00843c940b5816a15a218fca4715ee07344db431986360c6422c83a08097021c093831e800b00140254391800a106a1aac00512350c7e00284c886270014227430d800a0e42177c00511b50bb600284e485bf001426c4285800a24920c7c005079905ce00284d282e300146364161800a145a09bc00517e103a6002842081c300145c440bb800a15aa043c00502e5018e13f840f03a21d62000c0070002021a023c0e1026e0412012c4a916c100262088658800b011c0128005083e213a002c047004a1ed405d87e901d2002417f885300860c4c40a801b0dba00141b8835f10da21744ab80e50c2601a4420845d10ae018c2b940e98626205416f801b05d9009640786dd000a0094074837305dd03a61828313105100960b0801f0176011c36e8005076e0ee40b88453083e1ffc482806306e20d7c48e890d07de0394012800901d2224a012c3b9076e114c48282ff1206010c01241718dba00141db837106de0d7c3ff8919123a296c4868b6311ae03942e386330cee191a0b0c6dd000a05841b787c882c302ec3d7880b122102ee05d86dd000a0d7c3ea83710fc6133c1b787c9008e1ed434286dd000a0edc2938151076902ee0b886dd000a0dbc0238285001202ec484885110b102ee0238171031e0a1400480e901761b74002836f06261ec417782ed07ca160c0b085c10b92172c31a86dd000a0dc41af891d121a235c07283550b7e0c342c042ed8dba00141db884f07c60dc41af869510da217430e86190f0a03942d2867709e2190c0824285961a1b74002836f152a0bb4142805b0df50c4e36e837300090bb617f8043060e2482142c30707e224bc0e288be831f0bb436e800506de011c3e8890510ae24dc54b816187e203a40e6892f017205820b8c17105da1f4402388570dba00141b782ed120a1bec0e288ba82e30cf436e800506de011c2b28553077205c4263830905ea1d540f2872482e31b74002836f008e0bfc0b887c9109e240c02188b5018e05fa0b8c04702e2203c3da4171808e05c40c780c7101e21120c7c2ff0772063c65a8852831f1bec0e282ff031e0c8c45b418f87721b6a0b8c33d050905861f883b9017607342c185c30af20f0a08dc3d5087d011e02386dd06be0012023c047023623cc36e8005076e2c0c023811b11fe133c1b788e707da0dcc3d889570c3219dc27885270bee209208dc6dd000a0dcc1b7811b1606011c089861f031e20a417f83ed1056010c147824b060e207c417411b96061f8c08d84ff0011046e08d804702e2154c0b083b905ba0c1c06d87d302db0a3c14686b906821c8208dc0470aa6058416e8b03008e05b42b08bd904f6076c004818f09fe2a6a023c6dd000a0dc422081ad03be063c0ec83130b1e046c00483e3005602ec18f87e30b1e11040ef800907c6076418981ad031e046c01580bb063e09fc36e800506be1f5426783e3005602ec18f80470c5d046e00483e3005602ec13f86dd000a1efc3cf80e9160623444ab824b0c26187430c8615166e18d42d286770af20f2c2f0842f0906026c49f8573020a0d7c08d88c316fa1d4c286895c8b1f107c22088b502e215940ec822f03be0c4c00485530b1e084426088490e6a0864101889e8b1f22d43e4817102c2034c3ff80c10d9d1106220820d0b1e083c01c87c90ffe00242b281710aa6058406988b50982212443b458f841a163a2fbc0e50c3a169446281048b1f1104004818f00561b74002837106be163c3d789011022200c34a861d0b4a) (ReplayFast.packedGroup 6 0xa5a24fc0e9093d1446275881689f305cc5c344e985c60fbc1f28b1c89ab01841db44c582560e7a216c42d185112ee40f871710661c1212cc25910fa0d5219bc387066d110627985330722205a1e2c28d0eb90bb609486b4848b1c6c45640f78f420f1205bc013016e03da10ec7190e1e1e6437240eb81d608740f3878f0bce056c41a84f904f5087621e821d0f1e03aa10ec0eb0ade08741f98471041e078441a856b0eed0876075843d0ade20d4183841b0eed08664d68a3d15d2214456640eb898a128407587db106e0bb425d857b05fa135410c89b9048a27e210cc3e30432264c4dd8441134108661f1821d0182278410c89e6843b00841f184e9043a2a2226ac9c1151e27f45828aab0182144225dc7db0942083c25d42ed83ce083c17644bb956e29dc5618a3512b210343dd40eb898a014425d84b5097210f4218857b168620dc094893301d60d2c23b846100a20adc158820f09aa1ab435f85a70d6d20de10984c48af70824262c4c50af6079c3ed84c308730cf43c24219843210e2122c0c1048915ee21284c500a210f4183857b0252262436b457b841a081c5a180510696105a122c8690489131626281e70fb61c4a262c56f094210f418384c5168a1c4c26a886910da2f945ef885307d2003417488e30c2e15ec43b474f804e23b2227c44711d90bb60e5805109420bb435d874f089e030c4dc88371325113e4b689f90042113c4f0474f9382030c4fe444f881a27f422789f885db1d3c5848afd151a20dc4fd417186b2119a075cab7115a269c53b8abd13d22a7c1768171004201045ed8abf01d62ab2449c4f309ea0f720e7c2ef012d02c624980b08387070c0e78984910700c45ef487795762a2c0dc89bc90db270c54881b9158921a655b89b903722a1a42fc8d51109217605d8173093d216640789a883930ce40598c38836f28f44d681c9157906c64bc84d5036206da094cbdb02522af242bc6fb12fd1dbe20c876e84ef15ac13b45ad864216b2429c021005625da427c04311e120ce2418c34904b329441246c590661b12385c3130e15212644680d4866f14ec2998426829715c41894145866e0bd2043c14b028a021a422c51b074121060a48143010d117e2af845e90770f446004835851e0a1c3864831856e025a186c25d10fa0c3207bc0f501ed012e138804a905f04ac417481190221c3a417c3b30c61202e40582149057071c37d47118d021c42414c045153d209623382bc88b3080455142df90fa0b7a22ac45508b1207e35a83450e2d206e2238a30902b095413e473b8e7600ac01389d690231c642d386e4901b1d9419f87688fdb2eb43f6480b83e60af211ac2350e2e1ad411d8704846b08d411982410e6908d636882350d811ffe19a8333093a05740b581028fc71da436782410e2518463b483450d9d109e166861080ff04c41d1807f084d1f3e2b88b8482370f6408d47c98f0223ea117cbe3045d1cee4f58023142102c60588c868e132b345588aed0d4e284a035c0a3101e2b245658a79159a01ac55046ed8d4e28ca134cacb142228dc550826915a9041655f89e915762b040828a0e8d8f15ac629464587b61912170c44505c1116e37a845b0ed513e627c84fb12663242012c3df00491a9e0158bc6808f008c023462387d60222273c3d30d8d011601380448557139c15545cd805a3272074c18d01d1156e010897c887307042e64417956e203c51a43cb86821b5a1b3c23d0d010d363b587510b4e1bd21a5c73b0f9d084605b8086814728e451d8a27147a01ac518405190d2084c6238869040e309c5a78431069a084420d80510aee09f40518438826f1e241d786fc813f0e941b383a280a3027c623855b042212443f187090696106c33e813707961ee43ff8051082e202c43443cb84f6056c353413784d609b41e3409f84221f8c43483cb0f92188c0468091166a024c62382cd069a10dc433841b04f606344068c1d04a604dc04f4231937e0714526409f8e261d943ad8c210c1a194c04f8b6b0ed5027e3768231013d20361e58211188e1f24434808d01222cd43f1834d083609ec21b88670126188c16682bd0ada04dc26f8549074e1c4c14787d287970d34623829d0f9205e443482110fc6219c06d867d0796029c246880b886e248a401c78f08991fa600881a68c5b12d425c84190c591f4e3c0875a848b091455442118fa610f4108424595f6091454342118fa6084445447d584022392108c7d30faa21a410881e88fa71f54311871b10d21f4c3f4880317d6024423b87d50c460d34218885f14f612340c584d507ba19741d387810e3d200e1a68c728fa71f4c3f4c7e911ea21a23f4c7e90faa188c38d47e990d2083440180930faa188c3f448038f922fac3ea84d481ef03dc04345b58b6a1caa3ffc1f7184d03ae07583d48fdf1bfc3bd47db8fb620d23f4c71b089908c611886fc8fc7084c43442318dce08c437647df910e07923eacc4705311f4e23b8b4e8fa30e9c09786fe80f301e40ff46db8db626c453f81b314811f261a68c4c8f8b20c41da47c3838a29aa3dfc2ad042906d60da8712886710cc05d4245843209123ddc42f18d61fe226ac1b1146a26040dc8a28836313540d881c50386264a155c2ab04b11ed602681a68f630d7c1b9810c8db71b6c4cc81af130d11a63dc8308849309245b042e187d2))))) (q (q (q (ReplayFast.packedGroup 6 0xbcc3ae84890a2e1e7a070c4bd08ea11c425b80e1056e0a5c2138509067a09fc08d843d041e11840f2819d0a3622343bd851081c312dc25e811b087a11c423a820f0f760a5c15e856b01c206740f2411b841206d4094820b08ee0ae4239853f0a6e0fcc08d887309f21a342138244836f06dc0e18230841704a40da820904160c1c18283f308e210c425c84b501d61dbc31684d9183605ac39041298e220adc0da820f00c6084c3c786b5025211840da820f00c61c4415b82ed04120d3c60c868d09751c460da820f00c6084c38888110572229a408c711036a083c0318213114e06d4107806310211c460da820f00c61c4415c84388e230bb40da820f00c6221c3c7833d0e21221e0da820f00c6221a176c1b5041e018c44f82b704261e3c176833d113e0adc0da878f041e018c2df489f836a227c107806304262284453c78f05d922860da820f00c611dc408c4610562204244fc1b5067a083c031878508ee221e158833d08c21f6a43bc477110d1f0e5e982bc88f71f0c4e743fb875e1b82189c2330e6506d618981b5110e082a189c1b5110e21dc1fd81b508f60a6414e82cd041e0b6c189827311331d5438948878572150c0a541b590ee0c1414e8877110e3184248829907f6083c1ba8361085209ac0da875511a9221e180887690fb0adc14e4877809611dc230829d056e0ac41a6486d91aa14ca2d5c0e90355049e09385aa90d31dc409b448986ea0c2203ac1ff00f201d424448658ef61d6a3e0c88d01aa163e432875a818b163c06287c090cb08dc39948478da6219436547d7908e1f5a0b8c3b302e11f4e2c487d284b7153c12d411f875a047a286c0210a19214e3f688168a2b10d41ee4423886a0c2421181e4894b2b3c50a86a715650bce28a81e4815f0bcc0574109801a1292083c109020e005a062c0c7018a25c2428c2ff03d1135655b89e9153e269c56384d515791df63be86d68a3f2f6428f484997c62cea41bc78f040a2f62351c4690395046e5fa811b0d451c463668710905f018c5fa81b0840b320c0ca820503c120ae0ce827a8e630a3439848278ed21b3c121875a902f29344078afc826704cc15e4815860a1d52155c1c11411052e025830502950aa615582a90a711f5e1998335009223321c9c3010095052e14e820f029505761c98382829707940c6812500960fec14b826b04e606740a5836102b9052e0a5847a8f8326c406189f286d70dac3e04197832e321a3e0c10b057a03bc3eb44e98ba20f643e042e389d20b8c52e83e114b10ce651c86fb159102be05783388fff2b4437d8a428fdf0b6c2b846458c2217cc3d5404b84262054025820b00961fbc148881505920b6c32241af837206bc4c247d98fb20df2385c9270ffd191632284150e15205615c82130fdf012c272827f0a3d05fe0bf8a5511e229a20bec17d14de209c4c647df85920a4414281e48fb71b9438c88a10e1d16463d087770782169c2c8404b80960ae43e8c2b70f770ac4230834c8f6310b41e047a18bf21bba3c1c1d3038e261a3bbc5f90e891d7614887de8e0b1d7438247639482203c567475d81821ada382c9c7101e261a35bc9dd140620ac4ff458f95ce280406089ca8a8f074c0e38982828b0514184404b8412012a229c453162d14ee51b8ad1039a26a228fc7690d9e147c3ad4525811e025400b451784d632fa025c213009511962328296815b21d440080ed01de033a025c20f00961984056854306e22f2c5e983790c620af222dc6fb08a72c3c3a089c686bb09cc14b40ad8096116c05680d7067a198c13f829706920a742b881e5032a2cb41398313093e11ec284853b0c8a118415e8685076a114c1be835d0fde1f44288cc170ec502b622d803b0a2e11e423985370a7e0a5c056829d017e109a22dc04b0a221adc15e80d7067a1984230829d03ca2cb4157850908b5145e02585170a4a035c19e866308c20a5c1a4829d0ae207940ca82730626127c23d850908b614ee159882f1781149628b803b0096035c331847908e614dc29f8297069202b414e81e50ad6127a28bc04b06e60d9428886b7057a329413f88488a2b221c1844399948e1bec56a4211809a09c4108433783b22cba0aec8170a2a13aa025c33707f2012a0a3c56b0d7d050651e86fb159902b614b829d032a02b2043c29d00ef06540f2404b866e1ea4107853b0a8e0acc025803b0c8a0a5c2b8829d059a07940cd889104d609cc0938313010e0c2417a807706fa29440ae8141017e02ec2eb83990a49050630887aa810f049c19e834f105a01de16680870f6202ba025c2b3041e0cdc08381090282051c1b28373052e15c414e82cd03ca066c139804b002e0c4c057807708f6145c24f4547866e083c15e827f053a079459686850dfe1f4a29dcc19069e163a220c2290d590cde23c84730a8e14ec19b829706120b342204547841e1c1423984790a6e151c29f82bb052e109c1be829d035a07940ce8195102e02fc1ab89350d591c1610785108b0f161c2f046bf91fa2f5c076827c8a230d9429b847308f20a7414b81e50ad606741358510815b237405646b7820e04243c1458b8b1628f457481cd13591ab652086fb159d08a65208aef039a26c2056c6a3045205ac40a80ac8af7261440789c489ab0fb426a449f893e02ea057c0af145d14ce58886fb14c50cde279834f066e) (ReplayFast.packedGroup 6 0x9640f280d104d605e45d380f881a303f412c80d081fb084c01d825901fa0a4415e88a5040e07940cd819d173614740868361080903f601d8259011a15dc4528c55052e05e45d38b8b0fbe0e2465183d7063603f41b081448263156404f410395d228f44d6874115ad00ee01d8051072503e616d82a8807700ec148817904b2079407c86611702034c02683a505b6108207cc093010200ec15c829104b207940c682b1067a1e843bb811d03f60cba078ca6d14c2253c4c5403b80760c040488093010209640f2827f052e22440cd80cf173604c407c894706f9034659681e480770c0412c81e502060854330805105e6096414b8273033a066c13f840500760cf41a48b3d01a2159407840d181a2134a081c2150f1619840f2805102ea192415d85d5056602941d28103123e0f5c14282730fde02ea213c3a50a710bce1a4866c84cb09b421389d10956273a12cc20d041e096415b866104b2095c3184259981609fc0d681d905e605e415c80d30cc21e2c5c080d705fa096413281870c7d099606b833d01721bfc6028265084f0bc4214425985b60a441af8179071201440c382b11946096407e42f381ae09fc213833d05e510a6125804300822a62213c2b50f1619840ec8297084e0fcc3ec4427874e035c19e827f10c90fce2ab826f17e61f521d9cb8f0eb506be0d78880874b02943df4357847e1bf218ac20d0505094e4068252861f1c942df42e3861e14ea132c265159d0aae2298a5684db2b3c58b84ab163109964e38b0f13fe2c5c3d98b1884ab285c155897484a72c8c4e58b210e82298a115c52114b501ee03d831a83fb2bd44e981b9153907ee2cf876a82e31bec22d8b1682c70e7437f411b862a0f72078c93510c903560258214818b0fb42bf40b1994a188204ac5130b5d023e3c1847a80ff128c3fd407995a62be455a86a7143101c63ce86fb095d014e56986fb1489012602480e106e6014c035c56d0a9221ac43c4053809201ac0788053087a0d941b980e104fe21e43af8297165a20940f2818701620352035c04900f2014c21e836506e6038448a8879192210a42758951052e209403581e5042a066c0ce807107b901e60a6880080e307f40fd8107057901ae648827f03b21b7406a405380920d9402980e1053a0a644ce82b70cfa130c084848d091e10dc515892907ba10a412a887480a70124183829d01c22544247848d0ade2ff46488299056e200441c80790ef21afa024c04900a6038415c8c3b0539014e02480e1098610f414e82b700a6012407084c3087a0a742b78b45133a1bfc1da806b0e72220c61c86db10d901ae06286ce80a7012407084c3086e10f414e856f10ce106c12f80bb17ee0d5c41e80e1098610f414c841b086e0a742b7886704be02ec5fb84eb04da09ac129848d168a267417f84a100a6220c5d0807100fe235403586cf04661b1203fc3f30f55014e07084c3087a0a742b78b4510ce106c12f80bb00a62cf44718215001a2f7a029c0e1098610f414e856f168a219c20d825f0176267417f8425094209fc1d2885f02ca0994029807f003210c436286cf0466016c21340778062062a03ac1c115ed012603a82bb01c20c1c03a82b7053a21e414b82fd04fe046c047809500ee03540b880171262012444a4077853a0a5c249846500ee080c115411b81c20c1c03a82b7053a324443c81ad052e04d41a384710766058c1be82b30d5609f40ec819b05c6085401d811b167a158444687050d9d0ece13f83b301a911c615b829d052e124c2328077040208aa06ac7c10d9d01d6070830700ea0a746488879052e0b3413f84710ada152406883a7100a0352238c075067a09fc179c8690fa5095e1d387d280eb0c1c1a380e10ade25445fe847100ea1ce4444407585622544402873b052206b415c848d0ade2ff416484a104ae0df416c8075042a06240ec82f314fe2bbc4108ace84af0a4424682c905b201d410a818904ae226a03cc2c9060e085416c82b100f21ed444c4471867a09fc2384473888e1d3a213c9b5135623bc4d443f387e6109c365811d0d5d11c63898431980a016c36743f3884e0fcc3574427862608721f9c6cb0d821b4c161860904362f72187c54710310bce15b89510dfe0d5c5fb42ed92b228dc1f28ad0848b065464542318e6e092a0a2c2f3028a0792105c8571351046e08d8a3714220c3c557411b8df6046c523420586320e7a0e1c25d0c661aa20a0c4a515e504a64b581c113bd046e37d86ed1409038607088770236083c315811b01c221dc0a082050412306409482b908ee083c5ec8852836b1624495414181c214fc29b820f023604a423c8473057211dc0a040af8016004c0574141835a06d405f8611028106d6213851e8253038423b81288297163c36740e1841e046c0a5862b036a038410487d10386306432241c38fa2083c08d814b0c5606d4070820f0fda205c41b864482970384025837501c2012c182820f023607940c682f90f6e06d40a582b705620a443eb84610fda16420dac0e10253046c10783931731038608d843d041e07a40948297023610f4070827f041e0794135819d1266084c10481b505661a1428583b50dfe03120dac2bd107a046c21e84b30fee084c23081c306e206d20e1c83d09d60d7c0dac88d018a211a094c11b01c2083c23a82b1087a3184249829103ca)) (q (ReplayFast.packedGroup 6 0x83c2b385550116109426083c2811704940c6838f051e022c079825f041a198c07583a481e70a0c0408663059e0b242f982cf0506020433182c9087a0d2a045c28f103a0e3c092818d059a0bcc0408663011622ac165825f115a098c3de80eb01e6030c36442cb87261f1a045c7c705960b243f588d31182233c07283ed16aa186433b808b19661d4a12fc1df04bd0bce18a87f2851f1f1c1c7828f05e60e4e1c9884285e70bcc1c7828f0fe6222c45587c7024a0fdc1078a2b163e232c456820101620fa43de8263112e01841db80f2851f0bcc33182cf05920a3c1fb8b1f016217ca147c4ef059e0b241e4843d051d0f2617983c38cc60e9616782c90be50e4e27786fa871f1f1c1c7880f10c50e3e3e3838f004e232409282cb0592083c100895b11460fa439485df0c4e1654335887b196602221c7c80706d30bcc18a40f3859a0b3c164872d0e8e03cc3a542a5900a2542062c2b9053900fe1f384d1003a03145aa85290c2600fc30a422180560312050c049069d00fe35380dd0cbe04740b484d101c600ac05082a5088e196401f83690812265a01fc03f00ca15ca050c2c501c600ac2ff86010bfa17d434581570cea1b8c40480a10812128c221822109150e0e08e85310d3e1a5c34e8069007e055a1b4c52d0d2220221b3c23d0da903160628956867f0cfc1e0435584d611ba197c26102d1068e0d483d907a221240d14211859a084212dc55f04b50cb60d6882e8437047416385a7169a12b410d860886530384260431f90f215b42a484f3032108be0e0812914e611cc53c420588761452043c087052d080e054822e83fb0bfc51c419990ee06620e2c213181506660cc81c5041e07a20e2c19901c20ae43c780b9038a2b0c2a1820f042608245638063146a27a454f83e10b25071615c878f08ee0cac107820900c63064187419984a2038209fc0a903310426084813e818f0c7c06381c5144a2884102897b143612b40fe40c79442035c4bd81c5144a031c50e8a1b095a080a18fc97b05fa287c1aa81c5144a031c50e82051436008425587150b5a0cba0e2c0c7143a083c503802d07e207140c085c9080617ac10989d8838b083c5038a1b038a25ea125c3e30495031e18280c684932e4c4a640c792f6286c12480c7063d0926511824913b20ca43a0836886530be450f431f86022882124ca2304922894040830105ef035c07042498f66287c25580c10102081417b80d70dbd08164bd80ad144a286c1b389d90492288c26187b3143e0814194424992f6286c1828a1d04920c7c503424b8496000c2ad4249860a12840568a2514360d9c4ec897b0036030450e832d07d209221b5c0ad10950d9e1b38369841a281a1b3c367143a0c14056897b0942288c26181cd05ee287a1b3ca1b063e25ea1aac30714450cbe1f181d30cca1ff2101c3e9004223642238a0d0406281c18f8a1a865b0804506432985ee2872191c5550ace131a102c02104090bce1b9814d06f215742b385550ac60b2410983c285e332ec092818d060a079a155c0ad09810aa665d88ac844f07d4113855f0b4a061c629428f86960144228408b8056022a144ca8314e6277c0228a7884fb1bec4c08a4b109e294a139c2731302293c5248603145109ce19486fb13720e3c543426d80760a72132c30106f9096601d81e884a3084c272423180c610640d8420b86da0cb43fe41cd87ca073422e404b815a012a102c4ab07be14341e488d883fb031c36f41f98d461c920edc611090102c60ef80b0835f0a5c498829c833b2b144f48829156d066e43d86730111063e2b78bfc82ff2e0c6528c92809301440244171835e2e920a3c60d05a504e60a283c10c9e18ec1c1868b02723014442878d0a0601641f0836d01ca1c8a0a2c05b051e3012099c28906cd04b614687e681fb0cfc33f85b281f3115442e40f3847219ec12840f1842a07e415e40ed817609bc1aa40b183b603aa056c05101c101c635081fc807700ec03884e4807701c406b8051072601c43c58661007602c405681d901da0ae414b86bf06e60fca076c03b00e219843c580b1015a08040c4803503b206b40768b7f06e602e431f86ff06020bf4078826504da26c4178823081e301443b440ed806a0a5c1b581468163063c2be80a5020d02b619e827f015a0ae424340ad80e208540f28661007601443f780ad06d202c40bc829116fe2e0421340b1876a0a5c15e813304e61a6c5c240ad807604240388661035a02e4180834906ca0bf410286ff08820aac0b88a5f0d6e03c453587b3130d01c601d81ad029a21d408480ad01e603bc076820d00e205e415882b9071202c40288373060a0512058c2db02f20e245d3829103ca03e429c8bc306e60812038c14d042621d4076883908920a5c03881dd025a09f41b98bf280e306b40a6887501e603bc106821304fe01441b98377016224d435680710f4d00ee01d84e5007607740ef81ad042605fc0cd893d04560c1c17f80fc828b07ec406853281fb014405c8145101a03f20cdc03b084a09fc3cb875a82ff0c1401d412d840e024c14b82bd0a8204b45cd414584161cdc118832281fb15ec361817e81a31a043ad403b8076035c04980d081f322940bc8ba70fbd034612c81e501a20ae4596825903ca00ec45280d10572020413f829703362e6c0868359126a250a068c0fd0076) (q (ReplayFast.packedGroup 6 0x33a026c08b0099001604580048297022c1c8412981160bba064c08b050903060458388817b022c0b940bb8116058205bc08b0d4902a604580ba80eb090c1a28c3080e30ebc6328ba91849016e045830d002a02da02bc08b0d7214d460140078152001c3ad4031801a005403a40078062001c02d8057032a2d0c038847c80af001c02d843d01522f6402b407180b610f40034057800e01440388770800f00c405480070baa209a003c0570152001c3ad80bd031a0a0205ec0a90eb60a34028876905a61834329803119160cfc3b24057800e00c402d87490152162412280510ed21d6c3b282d30c1a194c19f40078152209c00380310926016c21e805703f5001e0548129000e0cf405e8007067a02a42c48770817b1bf43bf86d70586047462e83bd077e030405e80c88253016c094813981c230ea094c0a900b600c40f98b43032a124c15a8297187e0594070843d10f20abc5c180a900b607a447e88e104ae0992003c007087a016a054c2b1056e0ae402d80310b6e1d24143876b0ea21bd40fd8799069a12ac4af409199060654113834280eb065c646405b80b604e419e809100ea0ac43c781290e3e1ec43c3409180b600c42ea82b70d9901d605481eb02720cf4048814b057201d42da414b815204e419e809102521c7c03ac30700e904a63c78770815304e419e809100b600c460c834f015215f42c08c2b0f1e04a42a885590936125c0a5819910ca0e9c449854882971e3c02d814b02ce1dc4632842d0f0d04e602d803102722e9c3f1413980b61b3406b8031015215f43c78091041a081c1098c19185604a40db81d1065a1f241fa83a7049a06e2094c78f061d024614e808b006204a45c0808102f202a414c857d0122023409c86f5166a2e6c1168b330ecd04e60cf82070ce104a6389812900b7016c2b780310926014419480ad00b615bc0de803080b706fc0e0878f00a207242b6803100b606ec0f982b3183204dc1e5886480b715b43c484a100b61e6437e405b826a014436b84a10062016c09c862f067a242c1a041c980a215b42a6828b047a1b843e686b10f020b4c1d383a90c16119c31d835107010706018878f00a21aec2b6871f0a9a11343c085bf05a60e9c38185010c16119c05a863b06a20bac1bf41bf80a2038435e8030837b0c1c5ba41bb86ce1dfa0b3c1670f1106e60a58137075e059a0a5c14b0dcd059e3ca823f0e55052e1ab870082531b3c1208768811315b423b84c080eb0804031403180620ae4094808900ea0144370874304661caa094c03100ea014421e80e105490226044807500a21b3c1898712811300c403a856f094202fc627833d010b0adc15886f518ce1d4203ac031056e1bd43b4803105721dac01883af0e660ac410d875080e30cf4003405788ee324404584770ada10cc260403180621ccc3ad82390ed100c6028814a804b022c0b980e903cd006626187ec800f038426140018eaa000400c8007004e009401881bb041e01c4255844f0402263a018c755000200944cd80070032083c0388bd10c26189c39482011345009600081d303721d5400c80070182009c1078a9d17a218742cb8775040229d200cc0010eaa06b400c81d3037200e4549401980021d540d68019037600e44ca40198eaa06b401c89c8800f001c0008755003206ec106896880331d541068972800f00043aa820d13c500063aa8001000e08344fa400780022a0400c81ad0eaa00e45ea820f15ea2f4430b8b590c3a165c309862707d2231c0108201154e19bc30d84d7089e0224287821f0c49000600c81ad0eaa00e45ea81c10d2a184c30e86270b2e001c12a8907181e2a0c03a8031025208040128a73051208bc000854b0cde186c26b859d027900c61068754800f00643aa81c1000e08344ef4007803206b43aa803917aa1a5430e85970c26070402d80250042001c0808084804b00841008a7300d2015c3ba40198eaa006410789b4803326cc3aa81ad02ce26dc6588031025200646078255007226a41f18bd10c26187430b86270b2e2d64100899f008a186c26b87750112009409d850f0a5e026c2cc4167835a1d544d98039135206f40078031025206fc4da81670996134426789a5135e097414f861b0772267a0dfc20f0ea9059e4d98755037a00c409481ad132200e44d4840d17a2184c0b3899f04021d520dec755037a08344b541bd8eaa06b44c889b303160ff44da8039135210345e88613037e059c0de41bf8eaa06b40c583fd136a00e44d48bd10c2606fc4d784d1134a1aac100829f0c36267a0dfc9b3132210343aa893b037b08044cf4075936e01d4542416f892212740e4415f87d2176c2f44125811600cc0e740f395d2102c56b40db959e0fa457840d5811600ec0f3405d84c213b402880b900ba104c47d405d935a1b0c56b8a7d003e0172045c0d5011605bc0af82cf05920494079830101b60c8c346412585e2022a06ac2a901aa2324079c3050115035606a88ab11a603ca06ac0f301aa049413181bf084a09fc0c682cd037a078c38641bd84fe04940c681e7181d03ce27f88ce81ab207408987bc8117022c09280d5197622b43e381bd0f79035606a808106d1035612f80d5024a06340458425059a0b2423e829481ab097c07980d5011610942b385550555097e0458425024a063416782c903ce03ac331868c81e7) (ReplayFast.packedGroup 6 0x2ba401a83f7159a26b40c58b01035a048c53e4017860a0ddc1b784ed002d008e276806900ee0ddc1b78305002f036c00b8ae71426051c01140778b92100c4d68acd0042255a034c5c9080626b451e801f07de01a41748acc80d30fbc4d6801f0b8e19dc2e485a30b8218d457284cf06ee0dbc509814f15cd01161bc8a13080201dc034804482af0c14574412383b62ba45158abd0042255c3098b37050e2ba40c982ff15ad010656689ad0042109445e83090d2a07cc30980dd040a284c11484ed02ae0e9c0208ab10e12038c268865f044200fc1c140418d2a184c31a8b3704fe00842128247066e08b453e800115ca066c020832501ca258c2c685730136048a0abc425061207cc56689ad0d2a184c31a8205142608a459b827f15ce055c1238337045a29f40008ae50336010419289630b1a026c1c5879a82af2b9c5098acd156213440ab8220845b2e0c19b82610bc229f2114caed06e208340348022840b076c56689ad07c61a5430c867706ca2b94267837315ce055c27841f3935a2af40f98113142507ce55e84ff03b70de4576419b8b0e1a52011c04515ce2bb44f880230336083c5768ae713e22b344e6861716b203fc21f8aeb10aa2a8c1dc837c833700e40ef81570402083c5748aa315d60f7c0cd404593e2008c1b18ae501ca0dc41ba8ae7080227c4566820f15d60b9402286f50c262a8c15d84a709ee2b7c26d883e80d303fc0a3837115cd00ae5728aed03b61eac07289ad159a00ac1fb81df05fe01dc56b89f116aa010c309806908b1076e4d681c182262af20abc52b041e2baa007c00f0621051e11789f0812316dc3b082c1032a076c37b80910da2322c0e08c830eda07cc04e8757023a055c0a341db838216dc3b081950576320c273877303d607cc3ab82d30c0e17ec1508247097e09da0e0c5b71271067e11b82d480e701cc18284c3015a01ca04bc227000101ce308804d81ae00ce1b78305060200cc261804d01c100ce00b8305041a07a40268033002e0c14031881f00e500ce04b819f041a0d8400b830500c60e7417c8301009a076c00b8375060a08b438182bb0065067e00b83050c51025e00b83050c52025a06dcabd15d213fc5764097802e0c1404b80cf841a018a04bc04d05f20c042ac83330fda0dd400b830506c208b401982bb098a1c0a019c0330e721a1c38182b90f0901ce019807310621e12026c20d0602084c028801706ea0c1417c808b00c6013415c878f03821f8438b404d802e0c14031837501160c040288093009a1c940558b8b100501361808017060a018c1ba808b114a0be41b0836f012e1c0c116401786de0c04026801705f222941b08096811f023c114409787420e7c2ac807312920c62026c301002e0dd401d8039060a0be41b7829d057222341024017841a0ddc1b0803301b6025c18280cf03ca050c0a482b7009a0a5c086801681b70c140678011002a06e40cf803305b2036a0cfc305019e01b40dc815b0c86067c0bd410d84d604320dcc1291122154a067c233006606e443e80ce83730b6415b81b8846705ac180803900660c1417c887d03e2025c10983350aa6006413881710e2508b65838b2309fe2c92102c0b900a21cfc12941db91aa218440f41cb842619820e1c49d0e15027e1da8879013d068e0038a0e82ef009c010802d12cd052e13f81770b11051605684c282730dc40244111887a11dc30f88f7063d043e0288138820b0144070867c81eb082461540ed8346000206dc5250222033e0bd81b8817b139c36340b186b613da051c01f0e5d01761fd86b080b70d140a24013839609ca007c00f0466137c3fa801300b6033c07a810f1735016e119800f00260834028805b015209bc13a84fb03c22e7c031871280b714f400785350466004c106837509ea137c1c38be300b609fc135805d03ca0c2414e814b173901762af805109be109405e8b9f05fe081407c81ad093202fc22b805d0145016e2bb855f00a21ba413d80e900b62e7c19680bf0369016e0f484688027003c6058007001e0aec1bc80b909be1fd42a285430a4e1cec009805b08d620fc05880ed01b61bd2076c83f13ee27ac4f283e905ca111c5ae40db8276036c55286f915e102c639d8a191416275c50883e90df1016e15a86aa80270d8c2a2800f06f214f400986e900b5004e00784ed04fe035c19e8406801f08cc29e853509be0aec15a82b904ba004c07a800f071a03b427a8ca7070e05ec0e1400f8a860ad42a2873d0d560d4c15c822d001e085441f805b800e1624082400f8a86137c15a825d001e0ae41ba82330a7a1004100818b190602c402d81e7060e16240ed405b89be150c29e837508020ad412e800f031602c415c82bb046614d4074827507ba02a424a817b00b502c6058819084670ad41bd422f8276284a116c2b509be0aec379422781d2069a054c53d0a6a02a210fc1e906ba079200cc33d003100a60148759146d00a601680291421086e00383b283c70d240704057980614f402b41d193721bec4c041cf85fe0c140b780ea839319843ea41c195722b1455e89a7158628d425481cc818f031c27f8a168117022c12c41bf811609b207cc08b01f100ee045803a81db022c07641bb81161ed20dcc08b039d06de045849e833f022c4204197811611520b9c08b05bd059e045864682c3022c12d40cf8116)))) (q (q (ReplayFast.packedGroup 6 0x1f41ec805709ed01f6069883f00fa04241ec80fd00ae010c0288123027e00ec0ff88af0f9d048e069883f00fa042402181bf07b203f407d866100ae010c180812302fe1c6c0a3820303fe148c3ea813a828f0c040218057083a051c0a7cc410579051e38d8bfb027708c401b892a824703f407d878b0e3a09ec0d082a703fd034e08480fb002608540218057057a034c3428ca502fe03f43c583630246062c006813786920c6a091c03b1055034e02b80d2821303f407d866100ae010c1ee810909ba211441f87c2821303f407d83dd0cc2015c0218301172620fc15e851d0caa01741be40ff866206da07ec0fb00ae010c02880fd0cc2015c02181090fba03fa08ac05700860452084c66107a60f5c1e683db00ae010c19e8109064e045605e82bc82130acc081c6ff043503fe15e80b5816a15f207ec571032d034e37f80f480af034c021800704fe015a069c00701a6010c3c7805681a7010c2c480d281eb010c19e821a81bf080406040d3835a149c0098301000e0304100892a8183001c55b89a7158a1acc54f40ad83d202b202bc33d01a1010e00380b90602004c18380f501f603f4060817901a61c4c0f48201030e328c06f82fd008626a44b58057133d010e07f80431592092c56d40438036010c1ea88e9154103fe4f588eb13d903f656989b515ea092c4fb40c185b605e407d80d3014a1e2c33080c1170203d4009805105721c4c01d82bf02e62f3449440fb81ea0cf407d827f0e2600ec276840681f703d418386290e2503d6003834900a21d9407e876881e3003c01d407b857e20ec18b807b1089023604680a516fe03c205ec1750afa024c0b28152810f021c65040b180c231ec26b405780c21b6201bc32b00a20d2a016c02d0309008e14e80ea801f0c1c1fa8057086a02f401b827f0b12003c0114037817a0c1c1fa8037057205e406b8577114a310c1bc80b1173500de05e8057009610f407982ff07ea13b421280f511f6141c3f280370d1e194c1de83a70cba0e9c09b84db0e4d03d600384ed084a104a05ec057087a18440794057884a02f402b40f3800e0c1c00b40c9869e0322076cb7303090386143850281b704ec50840c98fda007a061c45f082902d60ba8165014a029c083815280e7106c21e82ff039e02d42b48073168a05ac2b783c7053501ce21e87b900e502f621e80510d9e24b4389404b8026038201ecc8303ea02f201ac0510655004e02880c307f2071410780c300a2032401a801310de03d4025825103d202b419e81f8806b030c025825108c20ac415b820f006a018c1098c3d0fb5004e0258c4505fa09441fe81e900a2030c3d480db007a06940f480b9106a004a01ec251009607a410480b90b02018c338871b035209f40e8803d15fe21c452440db81b6012c12883fd03d2014406187a90412072c07681790b0206ea076c25100960ff40f480630872311206dc04b04a20ff40f480b904261e2c13d854f00261ba43c740c986923112061cc4500960cf415c8251041e2e64056c0630f09012e023804a81471a4c63e8222813b06b4076409580660c22043c82303a6071c4c540778c22005a039c43d02dd01a61f58b60805b00b4051405d9072002c084404d800e0c040398016808f0c040264037870e1f9201ac05107f2022a017c81511a9002e017800d0016041a017c373005e00d403b821506f201a4003803706ca011c183801701ae017415a824d038629ec3f6405d81ae005c10a805d00921fb40e182b1194a1bfc3e9405d810e06b42368ac1134e01744f4408783f61ab2023c007006e00d42208365005e01dc02381fb194a085415c885b012a021c49340478dea08540f58046812b018c0da4077800e00d401b802f001a038417b81e3033219844268365060e0e7c37f844080d300d4003803700d2105c428846c80d309fc00380ff00d20ae408a875a80d31bd42fb876a80bb005c06b80c300b9011e3b380470ed60eb43b1404785720ad43ad80950ea101160bb82931306006c4ed40418926123c24887e911c500ae00389a6804705e45d380d70aee229437488f90a9e09e4064401f800e005e00b83610056008c509801f135a010457481df038100ae00b802b0f56007c0d68023142628f420785c30af217042ba83ef135a005c1a888bd008e2b5c1828ae9008a1ff41b684cd0f95011e17c87aa808b26b45748a3d0b06170c2bc85c10aea0f942c5801706a222f456b80f302061ff41b6865904161214222844b0961007e00f8a1300470d9400b401f935a044c55e801d002e008c022801f05320a74576861304c203740b486eb1561008e4d68113157a008c00b8a3d060a2b3437d817106c62bb40348a3d0df605c400b89ad15d600fc07d8ab0804726b400b8351117a2ba40568a3d004601dc2d08ad70b06040c2e085750ffa0e0404e863d0c82166c2dc8047019502b601c804080ef0be410c402b86c62bb2011c6190b8e26b451e80230b06055a011c5cd1599007e00f8aed0072255c566401f86c6005e4d6801715da0de450981c1002e2bb41ba801f00822ba40ef8044803f005c57683750f55005e0118017147a007c1bb8a13081e0c142c5401f802e008c57284cf09da007c509802b0431007e10c837315ce26b451e8acd003e1fe453381ad02e22bac034c0ad16d9005e276801700822ba40158a130082) (q (ReplayFast.packedGroup 6 0x14a016c03b005a00bc37a84ed041a000410380950102047c3b38685006900ee01680070002083404a808103ca012c0d68053031a00ec0d58423067a1bd41cc87330ed2011c295809b090608940aa85e4807709fc14887330ed2011c1e7875a805b083400382ed016a00040d68207005900be1068001040e001c05a852705da06b4016c04b004b00a402980250df6206c6604025805228dc0178aa08003001c0004013801601bc03680a700260ed4098833a800300043894013801601bc053809f0075002617f8a37009629141f3897f14722d5401f861314662cdc00481930996243a000c013041a00940008371148d000605a820d004a28144bf804b148a081c03b8095005a0004027800b146e00fc2748a32809f0004036809d04e204a416c806a805b08340258025148a0f9c4bf80b5140a00741038a31088e004c04a802d144e021c02f835f147e013c07284cf05f61fc451c4087841a009404a8013040e28c405a8a05005a002c1af804f944e012c52283e7088e28fc267804f0b7a10440fe404f946e22e44bf402d884a012c5228447074e09fc0c68c39111e244c0eb8217146609842ec81690c0a17c42f686370bba17a40f781ed14760e5402f831d12c60e5c51f40258066083405a801306e2025402581d510b206cc01685c101ba22cc40782e314222b544478913065e2aba009c29d004a004c106804b05721c4c043808f011a05f2012c0130066081c025829d004a012418380ab009d009660c86f10049002e00589548173002c3be40b58016200200cc00b003102ce005816c8143002c05040af80161842056c00b042102ae00582348153002c40f40a7801607c204bc00b0f490256005873880ef002c46f406b801605ea028c00b0da1011e00586ce8077002c1a7401380260ac414e40138016003c39c804b0026031415e82db004a12845fe80970439009600580c88027002c1038739018a30640078024800b00ec15b8013007605341be83590256052429280b3000a06ba01dc04b00a230ec009803b041a081c60c804f017e011c211824908761012028c00b0096081c60c829d05b62d1411a804f801601da023c1650736175a01dc00b10020df2009c00b001e0d8c10680130e72081c60c803b018a009641d8024807732940f280350a3214f442d84f509e603a408d403583ca20ec32d82bc804b069c000871280270d8c09584670ab221f41b18379015e003c10682b70a4a0a5c08681e48017009400580f100260254175803b09da09fc0ae402f81da188a005c02500160a72012c02f001700940058051171602ac406402f806a16240038047082d008e55b8a9f089e2b1200fc06b041a008c2b6804b037a0aec01180510e7210f461c804f005e007a027c56d0096013a00fc43d00a203ac0d8830311aa007a017c04b0ada0aec01180510e7210f461c80490606007c5a2802e8047008c035c54500d5008e0538023021e08340248b98814f0aec02880230e72012c43c856d17fa0ae4106896510fe16ac138817b0249008e0198022812f012c43c809680470ae402580510ada2ff415d873910f2089c011406b82220ae414e805100960aec39c8207014e03ac0f8806b0ada012c1ff87af09e6064406180a8814f15b402580ad0a6a029c11340ad809601aa053c00f17f902960258c90812b002c04a40698b8a2d642e4840309520b940348aa08127012c10a408d8a561daa021c47f17dd009e4f48ab7004e010a045c2ed0ffe10bc33386690806172c1738183146d01f65778acf1362008456c84c9159d018e52089b115de073456c405d887a079a02bc2f905ea03aa021cab91586132455b403d95ba25845414037830e06240ca803c806b083400940258016007a009c0d700170c1c031855700ae010c0468013006a02b4012800b016900d604680630abe153c02b816700260174012c013004a01f4031855f00ae010c180829d0f1e022c0d18c41006a2b1c55b8abf06fa2d543098635070a258a009c0ad008606fc01285d50126010c3c78135011a004c1808201006e0672012c08d00fa061c01280b9012615f43c580a5014e041c09340b98172009603185570a9e02b401d8025011a03540c484e304ea058409f8cbc81730234106808d00c6155c02b8043039102d608580ef0fa902b604680630abe153c02b8166811b018c021821f00860234276833d0f1e101a046c04300260c04202833d00a20a74196878480fb010c19e808d060e02b4106807c811b018c270855f0a9e015c02181bf053a059c606821e80fb018c2af8057008601f42ea814e8117010c02b82bc80fb01f4021878f067a00d4068407d86c6010c0df83070cc2018c2ab854f00ae079c012808b00fa09d41af8365017a1f5203ec4e109f9018e03183a701e9018e07d805700260c0405c8063000e02d403e800b021604bc37f8ae1159e2bc433c89f280fb015c021833d022a30cc081406381fa018c2be80a5026d018e03e806301a602340098043060206fc3c780df000e1c1a046c07d00c603ec02b804300260c0410a880b011a10141568057008601442b8834901f1034e009830108762452031c07d01fa03ec02b8043002601441fa8401042a202c04682bd055a20fc03181e50ae203fc5c2406381f601f4200804307ea0a7400980570086202c18080630f1e00d4495407d8212) (ReplayFast.packedGroup 5 0x1284018821503ee0c6c0298015146e23bc51d40158df627ac06c8aca8023043c1808003004200540148189002201241b1837100f500a659e8092802b008421e8089014a043c24780150761008608782fd000e004413f8021021e0cf415c80d08043128421e8007002200640d68021009200941b1816300f90086250843d000e004400c81ad004a01f461b888c8023001c087801106020bf4013814b0052043c19e82fd060210f400c81ad094200b40ac85e7004100b63e283a30dfe01f2014c10f067a0ae4010cc310eb500562b6804b005a039a008c10f06020044001810f0616001c17e8029004d0046087800310fe017421e80a5003215bc15c8bc905ba007c074815b11c6004400a80b717ae0bf44708301087a001c0108027018e13fc08989b680531cc404b841f0789009e21e81ad0942009a010c007000610f402584a115ea00a40178ad111da00844d94029888e00a2017c301021d00a62228aa7167a2b8a00bc0070e0e0302009c48301360b1c1e080131066005c325805500b2178c5df844700c216140908a650136047408c80a2800b0ebc5de864d0d0616c43258657068a0b0c298811d184a182400280290b0900b605d889280530264058402586de04e200fc04b12a100660258878802f0d1432880ca80270d14066400b8096063a001c34700050026387871900e21b92002c2c7013616e2001c04b00e60512000c00700020adc0018005028a0d1c00081430292083414e82970372204c05681e4800b00cc0008151029a001419e882d067a13b413f8406800b000c0198001057605440a681350096005c00c8005001213b409682b701710026025827f06fa0d445db838100f2050431c87910d1212a42824003806600040a8814d04fe109400785cf06f900060038001035a02d4106820700ee012c001800f087a07740198029045600240c085c10b9215d4201830705fe005c4068321007a0b94564896114f10026007804b148a28c45028a47144e111c0044003800e00040d680b5041a012c00184a1003e30ec43c82fd004a029c005801300de0e8c37f8062804b128401487ff0116102c19c40038066001c00081ad041a012c0168053042e081c60c820d00020794017800705da02d401481ad0102012c001803514622814519897f02be28ec5d083d307b6009429384f7007e291a01ac081040e083405a8001035a001c37d800385da00a44588a37154226a45688181088e170431381ef0006019c032887100d216ea017c0b5041a001c0148001035a081c03b802f0ba20d541ed8ba104d21bec518815f147500b6106800100ee025401681e5113a145a017c1ad0096))) (q (ReplayFast.packedGroup 4 0x6540f0400180021c5a008c0010121003e00087a2801b000439a400b80020142004c0010ee5001e00080a90011000e0578001801a002c14e82b9056e1bd40108007001a000c00084a10092003c00882e1002a27bc00d89aa8023000400889ea802b001c00184a111de00544d5400f801a003c00c8003009600941b18af1073a0eaa00ac007001a000c25080f70f5a0ebc0128ae080230124012837901b62b3a006c04d000e000c008804b094200ac55d8ab70f5a2b12001c003001a2cf40008092801b007400688e3002e0054082401780160a7400b401d802e002c5ef8cb1007202840a240178042005c00580eb0082007400f83070209007e0108017001603ac020801d016603ca00ec00b003e1e3a00bc021001603ac02080270112005c200818b057e1e4a00bc021167a012c00b83730042012c59e802b0942068c00e80070045009e0108b3d001e0c1c000800709a90086182836a802b0c1c00f4001800200440038033002a002c4418416802b001c019804b0942000c02b801100562adc5628ac315720fa45d986150af2033c1b6401188da002e008887f041a002a008c0010017001c21e801100161d6c087833d002a079c13f8680802b043c17e843d0022002c017801503b206545ec8026802b000c003802f008a004424981ad0096) (q (ReplayFast.packedGroup 3 0x2c00682b70e321c3c0008bbd0c9a16c400386e5010604f40808004801b016c000400b8016000400185b70eb6090c34c827f0029002e005800d0e9a003e15c8009000100360008bbd0016195c307864d0d0616c4325821700060b5c3ad82b10e8a0adc00686ee8017002c00185f8801b17ec612850f054614c4657860908c614bc26880428017000410b8003058a2ef432686830c9e1a2c2fa85a90c960a1c13381170776038440484d101c610ac19285d30cee17bc278824f00fe14c2004cc490eb5000600180010eb60ae404280088003002c1e081330cae00043b8860f05a2002c13f800f0022067c0064015806e) (ReplayFast.packedGroup 1 0x47000a1ccc00080030476004a002c005000e0adc15c81fa800f1d6c03a8000800b000400482b1001e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21086 : (runProg 6 (evenMask 217) (s21086,get4 s21086 0) p21086).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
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
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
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
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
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
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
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
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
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
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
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
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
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
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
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
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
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
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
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
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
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
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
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
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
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
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4385 := (m.poolC true [25, 37] [16] 0 0 (by decide))
  have Z4386 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4387 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5898 := (m.poolC false [23] [30, 46] 0 1 (by decide))
  have Z5914 := (m.poolC false [33] [30, 46] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [30, 46] 0 1 (by decide))
  have Z5930 := (m.poolC false [40] [30, 46] 0 1 (by decide))
  have Z5938 := (m.poolC false [45] [30, 46] 0 1 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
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
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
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
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6296 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6361 := (m.poolC false [23, 33] [30] 0 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6373 := (m.poolC false [23, 39] [30] 0 0 (by decide))
  have Z6376 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6389 := (m.poolC false [23, 51] [30] 0 0 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [18, 34, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h26 h38 h68 h86 h88 h90 h94 h100 h102 h106 h108
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u30 := (R u94 Z1500 94)
  have u36 := (R u100 Z1818 100)
  have u42 := (R u106 Z2136 106)
  have u44 := (R u108 Z2242 108)
  have u107 := (R u108 (R u106 (R u100 Z2270 100) 106) 108)
  have u112 := (R u108 (R u106 (R u100 Z2279 100) 106) 108)
  have u124 := (R u108 (R u106 (R u100 Z2282 100) 106) 108)
  have u76 := (R u108 (R u106 (R u100 Z2283 100) 106) 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u17 := (R (R (R (R Z4385 u26 26) u38 38) u90 90) u102 102)
  have u81 := (R (R (R (R Z4386 u26 26) u38 38) u90 90) u102 102)
  have u33 := (R (R (R (R Z4387 u26 26) u38 38) u90 90) u102 102)
  have u97 := (R (R (R (R Z4388 u26 26) u38 38) u90 90) u102 102)
  have u12 := (R (R (R (R (R Z4970 u26 26) u38 38) u76 76) u90 90) u102 102)
  have u43 := (R (R (R (R (R Z5553 u26 26) u38 38) u90 90) u102 102) u107 107)
  have u48 := (R (R (R (R (R Z5555 u26 26) u38 38) u90 90) u102 102) u112 112)
  have u60 := (R (R (R (R (R Z5557 u26 26) u38 38) u90 90) u102 102) u124 124)
  have u11 := (R u43 (R u15 (R u12 Z519 12) 15) 43)
  have u16 := (R u48 (R u15 (R u12 Z765 12) 15) 48)
  have u47 := (R u63 (R u48 (R u15 Z2411 15) 48) 63)
  have u59 := (R u63 (R u60 (R u43 Z3024 43) 60) 63)
  have u64 := (R u63 (R u60 (R u48 Z3270 48) 60) 63)
  have good : Claims4 f s21086 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z6068,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u94 (R u86 Z1107 86) 94),Z7018,(R u94 (R u86 Z1107 86) 94),(R u94 (R u86 Z1107 86) 94)⟩,(R u113 Z2576 113),Z3595⟩,⟨⟨Z247,Z6264,Z247,Z247⟩,⟨(R u12 Z1400 12),(R Z7317 u88 88),(R u12 Z1400 12),(R u12 Z1400 12)⟩,(R u63 Z2814 63),Z3832⟩,⟨⟨(R u12 Z460 12),Z6534,(R u12 Z460 12),(R u12 Z460 12)⟩,⟨(R u108 (R u100 Z1855 100) 108),Z7650,(R u108 (R u100 Z1855 100) 108),(R u108 (R u100 Z1855 100) 108)⟩,(R (R u60 (R (R Z3092 u44 44) u59 59) 60) u64 64),(R (R Z5162 u38 38) u102 102)⟩,⟨⟨(R (R Z887 u17 17) u22 22),(R Z6752 u68 68),(R (R Z887 u17 17) u22 22),(R (R Z887 u17 17) u22 22)⟩,(R (R (R (R u43 (R Z2212 u11 11) 43) u44 44) u47 47) u59 59),Z3325,(R (R Z5672 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z6120,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1148,Z7157,Z1148,Z1148⟩,(R u113 Z2635 113),Z3644⟩,⟨⟨(R u15 Z318 15),Z6336,(R u15 Z318 15),(R u15 Z318 15)⟩,⟨(R Z1469 u30 30),(R Z7401 u88 88),(R Z1469 u30 30),(R Z1469 u30 30)⟩,Z2859,Z3880⟩,⟨⟨(R u15 Z630 15),Z6576,(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1977,Z7778,Z1977,Z1977⟩,(R u127 Z3165 127),Z5260⟩,⟨⟨Z961,(R Z6781 u68 68),Z961,Z961⟩,Z2344,Z3417,Z5914⟩⟩,⟨⟨⟨(R u1 Z91 1),Z6176,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1201,(R Z7211 u88 88),Z1201,Z1201⟩,Z2700,Z3724⟩,⟨⟨Z365,(R Z6378 u88 88),Z365,Z365⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z7508 u88 88),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,(R Z2907 u88 88),(R (R Z4799 u26 26) u90 90)⟩,⟨⟨(R u94 Z703 94),Z6622,(R u94 Z703 94),(R u94 Z703 94)⟩,(R u48 Z2039 48),(R u94 Z3219 94),(R (R Z5478 u38 38) u102 102)⟩,⟨⟨Z980,(R Z6826 u68 68),Z980,Z980⟩,(R (R u48 (R (R (R Z2479 u16 16) u44 44) u47 47) 48) u64 64),Z3488,(R Z5978 u68 68)⟩⟩,⟨⟨⟨(R u1 Z200 1),Z6220,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1341,Z7263,Z1341,Z1341⟩,Z2753,Z3774⟩,⟨⟨(R u1 Z411 1),Z6440,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R (R (R (R Z1733 u33 33) u36 36) u38 38) u42 42),(R Z7542 u88 88),(R (R (R (R Z1733 u33 33) u36 36) u38 38) u42 42),(R (R (R (R Z1733 u33 33) u36 36) u38 38) u42 42)⟩,(R u113 Z2952 113),(R (R Z4875 u38 38) u102 102)⟩,⟨⟨(R u79 Z746 79),Z6708,(R u79 Z746 79),(R u79 Z746 79)⟩,(R u108 (R u106 Z2164 106) 108),(R u127 Z3258 127),(R (R Z5539 u26 26) u90 90)⟩,⟨⟨(R (R Z1017 u68 68) u88 88),Z6920,(R (R Z1017 u68 68) u88 88),(R (R Z1017 u68 68) u88 88)⟩,(R u49 Z2543 49),Z3525,(R Z6026 u68 68)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z6092,(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨(R u94 (R u86 Z1111 86) 94),(R Z7054 u88 88),(R u94 (R u86 Z1111 86) 94),(R u94 (R u86 Z1111 86) 94)⟩,(R u49 Z2595 49),Z3615⟩,⟨⟨(R (R Z272 u22 22) u38 38),Z6280,(R (R Z272 u22 22) u38 38),(R (R Z272 u22 22) u38 38)⟩,⟨(R u12 Z1411 12),Z7334,(R u12 Z1411 12),(R u12 Z1411 12)⟩,(R u63 Z2826 63),Z3858⟩,⟨⟨(R u106 Z503 106),Z6544,(R u106 Z503 106),(R u106 Z503 106)⟩,⟨(R u100 (R Z1867 u68 68) 100),Z7670,(R u100 (R Z1867 u68 68) 100),(R u100 (R Z1867 u68 68) 100)⟩,Z3124,(R (R Z5213 u38 38) u102 102)⟩,⟨⟨(R u86 Z903 86),(R Z6761 u68 68),(R u86 Z903 86),(R u86 Z903 86)⟩,Z2301,Z3351,(R (R Z5724 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z6132,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1176 u88 88),Z7176,(R Z1176 u88 88),(R Z1176 u88 88)⟩,(R u60 Z2656 60),Z3668⟩,⟨⟨(R u79 Z334 79),Z6348,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R u94 Z1479 94),Z7424,(R u94 Z1479 94),(R u94 Z1479 94)⟩,Z2871,Z3885⟩,⟨⟨(R u79 Z646 79),Z6588,(R u79 Z646 79),(R u79 Z646 79)⟩,Z1989,Z3182,(R (R Z5282 u38 38) u102 102)⟩,⟨⟨(R Z967 u81 81),(R (R Z6796 u68 68) u88 88),(R Z967 u81 81),(R Z967 u81 81)⟩,(R u48 Z2351 48),Z3434,Z5938⟩⟩,⟨⟨⟨(R u65 Z126 65),Z6184,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1251,Z7228,Z1251,Z1251⟩,(R u49 Z2712 49),Z3756⟩,⟨⟨(R Z375 u16 16),(R Z6390 u88 88),(R Z375 u16 16),(R Z375 u16 16)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z7522 u88 88),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,(R Z2911 u88 88),(R (R Z4813 u26 26) u90 90)⟩,⟨⟨(R u94 Z711 94),Z6638,(R u94 Z711 94),(R u94 Z711 94)⟩,(R u100 Z2063 100),Z3224,(R (R (R (R Z5512 u26 26) u38 38) u90 90) u102 102)⟩,⟨⟨Z984,(R Z6845 u68 68),Z984,Z984⟩,(R u49 Z2514 49),Z3495,(R Z5992 u68 68)⟩⟩,⟨⟨⟨(R u1 Z212 1),Z6228,(R u1 Z212 1),(R u1 Z212 1)⟩,⟨(R (R Z1366 u11 11) u59 59),Z7277,(R (R Z1366 u11 11) u59 59),(R (R Z1366 u11 11) u59 59)⟩,(R (R Z2776 u22 22) u38 38),Z3800⟩,⟨⟨(R u1 Z424 1),Z6458,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R (R (R Z1737 u33 33) u38 38) u42 42),(R Z7549 u88 88),(R (R (R Z1737 u33 33) u38 38) u42 42),(R (R (R Z1737 u33 33) u38 38) u42 42)⟩,(R u113 Z2958 113),Z5065⟩,⟨⟨(R u79 Z750 79),(R Z6715 u68 68),(R u79 Z750 79),(R u79 Z750 79)⟩,(R u106 Z2169 106),(R u127 Z3262 127),(R (R (R (R Z5556 u26 26) u38 38) u90 90) u102 102)⟩,⟨⟨(R (R Z1022 u68 68) u88 88),(R Z6947 u88 88),(R (R Z1022 u68 68) u88 88),(R (R Z1022 u68 68) u88 88)⟩,(R u49 Z2547 49),Z3553,Z6036⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z6100,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u86 Z1121 86),(R Z7085 u88 88),(R u86 Z1121 86),(R u86 Z1121 86)⟩,(R u49 Z2610 49),Z3620⟩,⟨⟨(R u86 Z285 86),Z6288,(R u86 Z285 86),(R u86 Z285 86)⟩,⟨Z1425,Z7341,Z1425,Z1425⟩,(R u127 Z2840 127),Z3864⟩,⟨⟨(R (R Z562 u76 76) u107 107),Z6556,(R (R Z562 u76 76) u107 107),(R (R Z562 u76 76) u107 107)⟩,⟨(R (R Z1894 u33 33) u38 38),Z7750,(R (R Z1894 u33 33) u38 38),(R (R Z1894 u33 33) u38 38)⟩,(R u63 Z3138 63),(R (R Z5224 u26 26) u90 90)⟩,⟨⟨(R Z940 u17 17),(R (R Z6765 u68 68) u88 88),(R Z940 u17 17),(R Z940 u17 17)⟩,Z2314,Z3372,(R (R Z5808 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z6148,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1187,(R Z7188 u88 88),Z1187,Z1187⟩,(R u100 Z2679 100),Z3686⟩,⟨⟨(R u79 Z343 79),(R Z6361 u88 88),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u94 (R u86 Z1528 86) 94),(R Z7494 u88 88),(R u94 (R u86 Z1528 86) 94),(R u94 (R u86 Z1528 86) 94)⟩,(R Z2883 u64 64),(R (R Z4759 u38 38) u102 102)⟩,⟨⟨(R u79 Z659 79),Z6596,(R u79 Z659 79),(R u79 Z659 79)⟩,Z2006,(R (R Z3201 u30 30) u64 64),(R (R Z5420 u26 26) u90 90)⟩,⟨⟨Z972,(R (R Z6802 u68 68) u88 88),Z972,Z972⟩,(R u106 Z2380 106),Z3452,(R Z5960 u68 68)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z6198,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1273,Z7236,Z1273,Z1273⟩,(R u113 Z2731 113),Z3761⟩,⟨⟨Z394,(R Z6400 u88 88),Z394,Z394⟩,⟨Z1606,(R Z7528 u88 88),Z1606,Z1606⟩,(R u49 Z2921 49),(R (R Z4823 u26 26) u90 90)⟩,⟨⟨(R u94 Z717 94),Z6664,(R u94 Z717 94),(R u94 Z717 94)⟩,Z2083,(R u127 Z3250 127),(R (R (R (R Z5523 u26 26) u38 38) u90 90) u102 102)⟩,⟨⟨Z988,(R Z6879 u68 68),Z988,Z988⟩,(R u113 Z2525 113),Z3501,(R Z6000 u68 68)⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z6238 u88 88),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1375,Z7292,Z1375,Z1375⟩,(R u86 Z2783 86),Z3816⟩,⟨⟨(R u65 Z440 65),Z6470,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R (R Z1788 u33 33) u36 36),(R Z7562 u88 88),(R (R Z1788 u33 33) u36 36),(R (R Z1788 u33 33) u36 36)⟩,(R (R Z2990 u26 26) u42 42),(R (R Z5103 u26 26) u90 90)⟩,⟨⟨(R u79 Z755 79),(R Z6727 u68 68),(R u79 Z755 79),(R u79 Z755 79)⟩,(R u108 (R u106 Z2174 106) 108),(R (R Z3316 u112 112) u124 124),(R (R Z5578 u26 26) u90 90)⟩,⟨⟨(R (R Z1048 u17 17) u22 22),(R Z6952 u88 88),(R (R Z1048 u17 17) u22 22),(R (R Z1048 u17 17) u22 22)⟩,(R u49 Z2551 49),Z3560,Z6044⟩⟩⟩,⟨⟨⟨⟨Z35,Z6108,Z35,Z35⟩,⟨Z1130,(R Z7093 u88 88),Z1130,Z1130⟩,(R u113 Z2624 113),Z3637⟩,⟨⟨(R u15 Z305 15),(R Z6296 u88 88),(R u15 Z305 15),(R u15 Z305 15)⟩,⟨(R (R (R Z1444 u76 76) u90 90) u124 124),Z7366,(R (R (R Z1444 u76 76) u90 90) u124 124),(R (R (R Z1444 u76 76) u90 90) u124 124)⟩,(R u127 Z2849 127),Z3874⟩,⟨⟨(R u15 Z619 15),Z6564,(R u15 Z619 15),(R u15 Z619 15)⟩,⟨(R (R Z1919 u97 97) u102 102),Z7764,(R (R Z1919 u97 97) u102 102),(R (R Z1919 u97 97) u102 102)⟩,(R u127 Z3153 127),(R (R Z5234 u26 26) u90 90)⟩,⟨⟨Z950,(R Z6775 u68 68),Z950,Z950⟩,Z2338,Z3393,Z5882⟩⟩,⟨⟨⟨(R u65 Z71 65),Z6168,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1191,(R Z7206 u88 88),Z1191,Z1191⟩,Z2686,Z3716⟩,⟨⟨Z353,(R Z6370 u88 88),Z353,Z353⟩,⟨(R u94 (R u86 Z1541 86) 94),(R Z7503 u88 88),(R u94 (R u86 Z1541 86) 94),(R u94 (R u86 Z1541 86) 94)⟩,Z2896,Z4773⟩,⟨⟨Z680,Z6608,Z680,Z680⟩,Z2028,(R u94 Z3213 94),(R (R Z5434 u38 38) u102 102)⟩,⟨⟨Z976,(R Z6819 u68 68),Z976,Z976⟩,(R u127 (R u79 Z2447 79) 127),Z3460,(R Z5968 u68 68)⟩⟩,⟨⟨⟨(R u12 Z152 12),Z6208,(R u12 Z152 12),(R u12 Z152 12)⟩,⟨(R (R Z1283 u81 81) u90 90),Z7254,(R (R Z1283 u81 81) u90 90),(R (R Z1283 u81 81) u90 90)⟩,(R u113 Z2743 113),Z3765⟩,⟨⟨(R Z403 u88 88),Z6414,(R Z403 u88 88),(R Z403 u88 88)⟩,⟨(R u94 Z1644 94),(R Z7535 u88 88),(R u94 Z1644 94),(R u94 Z1644 94)⟩,(R u113 Z2940 113),Z4856⟩,⟨⟨(R u79 Z742 79),Z6700,(R u79 Z742 79),(R u79 Z742 79)⟩,(R u106 Z2116 106),(R u127 Z3254 127),(R (R Z5531 u26 26) u90 90)⟩,⟨⟨Z998,Z6900,Z998,Z998⟩,(R u113 Z2531 113),Z3514,(R Z6018 u68 68)⟩⟩,⟨⟨⟨(R u65 Z237 65),Z6248,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1390,(R Z7310 u88 88),Z1390,Z1390⟩,(R u86 Z2797 86),Z3826⟩,⟨⟨(R u65 Z450 65),Z6486,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u108 (R u100 Z1846 100) 108),(R Z7566 u88 88),(R u108 (R u100 Z1846 100) 108),(R u108 (R u100 Z1846 100) 108)⟩,(R u127 Z3057 127),(R (R Z5114 u26 26) u90 90)⟩,⟨⟨(R u79 Z792 79),(R Z6738 u68 68),(R u79 Z792 79),(R u79 Z792 79)⟩,(R u108 (R u106 Z2178 106) 108),Z3320,(R (R Z5617 u38 38) u102 102)⟩,⟨⟨(R u86 Z1057 86),Z6972,(R u86 Z1057 86),(R u86 Z1057 86)⟩,(R u113 Z2572 113),Z3579,Z6054⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z6080,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u86 Z1108 86),Z7031,(R u86 Z1108 86),(R u86 Z1108 86)⟩,(R u113 Z2577 113),Z3596⟩,⟨⟨Z258,Z6268,Z258,Z258⟩,⟨(R u60 Z1401 60),(R Z7318 u88 88),(R u60 Z1401 60),(R u60 Z1401 60)⟩,(R u63 Z2815 63),Z3847⟩,⟨⟨(R u12 Z470 12),Z6536,(R u12 Z470 12),(R u12 Z470 12)⟩,⟨(R u100 Z1856 100),Z7653,(R u100 Z1856 100),(R u100 Z1856 100)⟩,(R (R u60 (R (R Z3094 u44 44) u59 59) 60) u64 64),(R (R Z5164 u38 38) u102 102)⟩,⟨⟨(R (R Z888 u17 17) u26 26),(R Z6754 u68 68),(R (R Z888 u17 17) u26 26),(R (R Z888 u17 17) u26 26)⟩,(R (R (R (R u43 (R Z2214 u11 11) 43) u44 44) u47 47) u59 59),Z3326,(R (R Z5717 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z6122,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1153,Z7171,Z1153,Z1153⟩,(R u113 Z2636 113),Z3649⟩,⟨⟨(R u15 Z320 15),Z6338,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R Z1470 u30 30),(R Z7404 u88 88),(R Z1470 u30 30),(R Z1470 u30 30)⟩,Z2860,Z3881⟩,⟨⟨(R u15 Z633 15),Z6578,(R u15 Z633 15),(R u15 Z633 15)⟩,⟨Z1978,Z7827,Z1978,Z1978⟩,(R u127 Z3166 127),Z5265⟩,⟨⟨(R Z964 u81 81),(R Z6790 u68 68),(R Z964 u81 81),(R Z964 u81 81)⟩,Z2345,Z3418,Z5918⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z6178 u88 88),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1202,(R Z7212 u88 88),Z1202,Z1202⟩,(R u49 Z2701 49),Z3737⟩,⟨⟨Z366,(R Z6380 u88 88),Z366,Z366⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z7509 u88 88),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,(R Z2908 u88 88),Z4802⟩,⟨⟨(R u94 Z705 94),Z6628,(R u94 Z705 94),(R u94 Z705 94)⟩,Z2040,(R u94 Z3221 94),(R (R Z5480 u38 38) u102 102)⟩,⟨⟨Z981,(R Z6827 u68 68),Z981,Z981⟩,(R u49 Z2509 49),Z3489,(R Z5982 u68 68)⟩⟩,⟨⟨⟨(R u1 Z201 1),Z6222,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1343,Z7274,Z1343,Z1343⟩,Z2764,Z3793⟩,⟨⟨(R u1 Z414 1),Z6444,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R (R (R (R Z1734 u33 33) u36 36) u38 38) u42 42),(R Z7543 u88 88),(R (R (R (R Z1734 u33 33) u36 36) u38 38) u42 42),(R (R (R (R Z1734 u33 33) u36 36) u38 38) u42 42)⟩,(R u113 Z2953 113),Z4878⟩,⟨⟨(R u79 Z747 79),Z6710,(R u79 Z747 79),(R u79 Z747 79)⟩,(R u108 (R u106 Z2165 106) 108),(R u127 Z3259 127),(R (R Z5541 u26 26) u90 90)⟩,⟨⟨(R Z1018 u88 88),Z6929,(R Z1018 u88 88),(R Z1018 u88 88)⟩,(R u49 Z2544 49),Z3536,(R Z6028 u68 68)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z6094,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u86 Z1112 86),(R Z7068 u88 88),(R u86 Z1112 86),(R u86 Z1112 86)⟩,(R u49 Z2597 49),Z3616⟩,⟨⟨(R (R Z273 u22 22) u38 38),Z6282,(R (R Z273 u22 22) u38 38),(R (R Z273 u22 22) u38 38)⟩,⟨(R u60 Z1412 60),Z7335,(R u60 Z1412 60),(R u60 Z1412 60)⟩,Z2829,Z3860⟩,⟨⟨(R (R Z506 u76 76) u90 90),Z6546,(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,⟨Z1871,Z7671,Z1871,Z1871⟩,(R u63 Z3125 63),Z5219⟩,⟨⟨(R (R Z914 u81 81) u90 90),(R Z6762 u68 68),(R (R Z914 u81 81) u90 90),(R (R Z914 u81 81) u90 90)⟩,Z2302,Z3352,(R (R Z5791 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z6136,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1177 u88 88),Z7181,(R Z1177 u88 88),(R Z1177 u88 88)⟩,(R u60 Z2658 60),Z3670⟩,⟨⟨(R u79 Z335 79),(R Z6350 u88 88),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R u94 Z1480 94),Z7431,(R u94 Z1480 94),(R u94 Z1480 94)⟩,Z2872,Z3886⟩,⟨⟨(R u79 Z648 79),Z6590,(R u79 Z648 79),(R u79 Z648 79)⟩,Z1990,Z3194,(R (R Z5284 u38 38) u102 102)⟩,⟨⟨(R Z969 u81 81),(R (R Z6798 u68 68) u88 88),(R Z969 u81 81),(R Z969 u81 81)⟩,(R u48 Z2352 48),Z3437,Z5942⟩⟩,⟨⟨⟨(R u65 Z127 65),Z6186,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1254,Z7229,Z1254,Z1254⟩,(R u49 Z2717 49),Z3758⟩,⟨⟨(R Z377 u16 16),(R Z6394 u88 88),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z7523 u88 88),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,Z2912,(R (R Z4814 u26 26) u90 90)⟩,⟨⟨(R u94 Z713 94),Z6640,(R u94 Z713 94),(R u94 Z713 94)⟩,Z2066,(R (R u63 (R (R Z3247 u47 47) u59 59) 63) u64 64),(R (R Z5518 u26 26) u90 90)⟩,⟨⟨Z985,(R Z6865 u68 68),Z985,Z985⟩,(R u49 Z2515 49),Z3496,(R Z5994 u68 68)⟩⟩,⟨⟨⟨(R u1 Z213 1),Z6230,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1369,Z7287,Z1369,Z1369⟩,(R (R Z2777 u22 22) u38 38),Z3810⟩,⟨⟨(R u1 Z426 1),Z6460,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1765,(R Z7550 u88 88),Z1765,Z1765⟩,Z2961,(R (R Z5088 u26 26) u90 90)⟩,⟨⟨(R u79 Z751 79),(R (R Z6717 u68 68) u88 88),(R u79 Z751 79),(R u79 Z751 79)⟩,(R u106 Z2170 106),(R u127 Z3263 127),(R (R (R (R Z5558 u26 26) u38 38) u90 90) u102 102)⟩,⟨⟨Z1023,(R Z6949 u88 88),Z1023,Z1023⟩,(R u49 Z2548 49),Z3555,Z6038⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z6102,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u94 (R u86 Z1122 86) 94),(R Z7088 u88 88),(R u94 (R u86 Z1122 86) 94),(R u94 (R u86 Z1122 86) 94)⟩,(R u113 Z2621 113),Z3632⟩,⟨⟨(R u86 Z287 86),Z6290,(R u86 Z287 86),(R u86 Z287 86)⟩,⟨(R (R Z1441 u76 76) u90 90),Z7359,(R (R Z1441 u76 76) u90 90),(R (R Z1441 u76 76) u90 90)⟩,(R u127 Z2841 127),Z3866⟩,⟨⟨(R u12 Z579 12),Z6558,(R u12 Z579 12),(R u12 Z579 12)⟩,⟨(R (R Z1896 u33 33) u38 38),Z7751,(R (R Z1896 u33 33) u38 38),(R (R Z1896 u33 33) u38 38)⟩,(R u63 Z3140 63),(R (R (R (R Z5226 u26 26) u38 38) u90 90) u102 102)⟩,⟨⟨(R Z941 u17 17),(R Z6767 u68 68),(R Z941 u17 17),(R Z941 u17 17)⟩,(R Z2318 u47 47),Z3375,(R (R Z5810 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z6156,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1188,(R Z7202 u88 88),Z1188,Z1188⟩,Z2680,Z3688⟩,⟨⟨(R u79 Z344 79),(R Z6362 u88 88),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u94 (R u86 Z1534 86) 94),(R Z7497 u88 88),(R u94 (R u86 Z1534 86) 94),(R u94 (R u86 Z1534 86) 94)⟩,(R Z2884 u64 64),Z4769⟩,⟨⟨(R u79 Z660 79),Z6600,(R u79 Z660 79),(R u79 Z660 79)⟩,Z2024,Z3208,(R (R (R (R Z5422 u26 26) u38 38) u90 90) u102 102)⟩,⟨⟨Z973,(R (R Z6803 u68 68) u88 88),Z973,Z973⟩,(R u106 Z2381 106),Z3455,(R Z5962 u68 68)⟩⟩,⟨⟨⟨(R Z139 u68 68),Z6200,(R Z139 u68 68),(R Z139 u68 68)⟩,⟨Z1274,Z7237,Z1274,Z1274⟩,(R u113 Z2732 113),Z3762⟩,⟨⟨(R (R Z400 u68 68) u88 88),Z6402,(R (R Z400 u68 68) u88 88),(R (R Z400 u68 68) u88 88)⟩,⟨(R (R (R Z1629 u16 16) u30 30) u64 64),(R Z7529 u88 88),(R (R (R Z1629 u16 16) u30 30) u64 64),(R (R (R Z1629 u16 16) u30 30) u64 64)⟩,(R u49 Z2929 49),(R (R Z4825 u26 26) u90 90)⟩,⟨⟨Z719,Z6668,Z719,Z719⟩,(R u43 Z2095 43),(R u127 Z3251 127),(R (R Z5524 u26 26) u90 90)⟩,⟨⟨Z989,(R Z6881 u68 68),Z989,Z989⟩,(R u113 Z2526 113),Z3503,(R Z6004 u68 68)⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z6240 u88 88),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1376,(R Z7293 u88 88),Z1376,Z1376⟩,(R u86 Z2788 86),Z3817⟩,⟨⟨(R u65 Z441 65),Z6472,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u100 Z1798 100),(R Z7563 u88 88),(R u100 Z1798 100),(R u100 Z1798 100)⟩,(R u106 Z2997 106),(R (R Z5104 u26 26) u90 90)⟩,⟨⟨(R u79 Z757 79),(R Z6728 u68 68),(R u79 Z757 79),(R u79 Z757 79)⟩,(R u108 (R u106 Z2175 106) 108),Z3317,(R (R Z5585 u26 26) u90 90)⟩,⟨⟨(R u86 Z1051 86),(R Z6955 u88 88),(R u86 Z1051 86),(R u86 Z1051 86)⟩,(R u113 Z2568 113),Z3572,(R Z6046 u88 88)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z6112,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1132,(R Z7094 u88 88),Z1132,Z1132⟩,(R u113 Z2632 113),Z3639⟩,⟨⟨(R u15 Z308 15),Z6302,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R (R Z1445 u76 76) u124 124),Z7380,(R (R Z1445 u76 76) u124 124),(R (R Z1445 u76 76) u124 124)⟩,(R u127 Z2850 127),Z3875⟩,⟨⟨(R u15 Z620 15),Z6566,(R u15 Z620 15),(R u15 Z620 15)⟩,⟨(R (R Z1920 u97 97) u102 102),Z7766,(R (R Z1920 u97 97) u102 102),(R (R Z1920 u97 97) u102 102)⟩,(R u127 Z3162 127),Z5236⟩,⟨⟨Z951,(R Z6776 u68 68),Z951,Z951⟩,Z2339,Z3395,Z5886⟩⟩,⟨⟨⟨(R Z87 u68 68),Z6170,(R Z87 u68 68),(R Z87 u68 68)⟩,⟨Z1192,(R Z7207 u88 88),Z1192,Z1192⟩,(R u100 Z2689 100),Z3719⟩,⟨⟨Z354,(R Z6372 u88 88),Z354,Z354⟩,⟨(R u94 (R u86 Z1546 86) 94),(R Z7504 u88 88),(R u94 (R u86 Z1546 86) 94),(R u94 (R u86 Z1546 86) 94)⟩,Z2897,(R (R Z4775 u38 38) u102 102)⟩,⟨⟨Z689,Z6616,Z689,Z689⟩,Z2029,Z3214,(R (R Z5455 u38 38) u102 102)⟩,⟨⟨Z977,(R Z6820 u68 68),Z977,Z977⟩,(R u48 (R (R (R Z2476 u16 16) u44 44) u47 47) 48),Z3464,(R Z5972 u68 68)⟩⟩,⟨⟨⟨(R u12 Z158 12),Z6210,(R u12 Z158 12),(R u12 Z158 12)⟩,⟨(R (R Z1285 u81 81) u90 90),Z7255,(R (R Z1285 u81 81) u90 90),(R (R Z1285 u81 81) u90 90)⟩,(R u113 Z2744 113),Z3767⟩,⟨⟨(R (R Z404 u68 68) u88 88),Z6416,(R (R Z404 u68 68) u88 88),(R (R Z404 u68 68) u88 88)⟩,⟨(R u94 Z1645 94),(R Z7536 u88 88),(R u94 Z1645 94),(R u94 Z1645 94)⟩,(R u113 Z2943 113),(R (R Z4868 u38 38) u102 102)⟩,⟨⟨(R u79 Z743 79),Z6702,(R u79 Z743 79),(R u79 Z743 79)⟩,(R u106 Z2119 106),(R u127 Z3255 127),(R (R (R (R Z5533 u26 26) u38 38) u90 90) u102 102)⟩,⟨⟨Z1000,Z6907,Z1000,Z1000⟩,(R u113 Z2534 113),Z3517,(R Z6020 u68 68)⟩⟩,⟨⟨⟨(R u65 Z238 65),Z6254,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1392,(R Z7311 u88 88),Z1392,Z1392⟩,(R Z2800 u102 102),Z3829⟩,⟨⟨(R u65 Z452 65),Z6488,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u100 Z1847 100),Z7643,(R u100 Z1847 100),(R u100 Z1847 100)⟩,(R u127 Z3062 127),Z5124⟩,⟨⟨(R (R Z810 u76 76) u112 112),(R Z6747 u68 68),(R (R Z810 u76 76) u112 112),(R (R Z810 u76 76) u112 112)⟩,(R u106 Z2182 106),Z3322,(R (R Z5620 u38 38) u102 102)⟩,⟨⟨(R u86 Z1058 86),Z6975,(R u86 Z1058 86),(R u86 Z1058 86)⟩,(R u113 Z2573 113),Z3589,Z6056⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z6088,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u86 Z1109 86),(R Z7039 u88 88),(R u86 Z1109 86),(R u86 Z1109 86)⟩,Z2593,Z3613⟩,⟨⟨(R Z269 u38 38),Z6272,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R u12 Z1402 12),(R Z7319 u88 88),(R u12 Z1402 12),(R u12 Z1402 12)⟩,(R u63 Z2820 63),Z3848⟩,⟨⟨(R (R Z484 u26 26) u42 42),Z6540,(R (R Z484 u26 26) u42 42),(R (R Z484 u26 26) u42 42)⟩,⟨(R u108 (R u100 Z1858 100) 108),Z7657,(R u108 (R u100 Z1858 100) 108),(R u108 (R u100 Z1858 100) 108)⟩,(R (R u60 (R (R Z3096 u44 44) u59 59) 60) u64 64),(R (R Z5208 u26 26) u90 90)⟩,⟨⟨(R (R (R Z889 u17 17) u22 22) u26 26),(R Z6757 u68 68),(R (R (R Z889 u17 17) u22 22) u26 26),(R (R (R Z889 u17 17) u22 22) u26 26)⟩,Z2295,Z3327,(R (R Z5720 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z6124,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1154,Z7172,Z1154,Z1154⟩,Z2647,Z3661⟩,⟨⟨(R u79 Z328 79),Z6340,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R Z1471 u30 30),(R Z7407 u88 88),(R Z1471 u30 30),(R Z1471 u30 30)⟩,Z2862,Z3882⟩,⟨⟨(R u15 Z634 15),Z6580,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1980,Z7829,Z1980,Z1980⟩,Z3175,(R (R Z5277 u38 38) u102 102)⟩,⟨⟨(R Z965 u81 81),(R (R Z6793 u68 68) u88 88),(R Z965 u81 81),(R Z965 u81 81)⟩,Z2347,Z3420,Z5922⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z6180 u88 88),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z1205 u22 22),(R Z7213 u88 88),(R Z1205 u22 22),(R Z1205 u22 22)⟩,(R u49 Z2706 49),Z3739⟩,⟨⟨Z369,(R Z6388 u88 88),Z369,Z369⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z7510 u88 88),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,(R Z2909 u88 88),(R (R Z4804 u38 38) u102 102)⟩,⟨⟨(R u94 Z707 94),Z6630,(R u94 Z707 94),(R u94 Z707 94)⟩,(R u48 Z2050 48),(R u94 Z3222 94),(R (R Z5509 u26 26) u90 90)⟩,⟨⟨Z982,(R Z6841 u68 68),Z982,Z982⟩,(R u49 Z2510 49),Z3491,(R Z5984 u68 68)⟩⟩,⟨⟨⟨(R u1 Z206 1),Z6224,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R Z1363 u59 59),Z7275,(R Z1363 u59 59),(R Z1363 u59 59)⟩,(R Z2774 u38 38),Z3794⟩,⟨⟨(R u1 Z415 1),Z6454,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R (R (R Z1735 u33 33) u36 36) u38 38),(R Z7546 u88 88),(R (R (R Z1735 u33 33) u36 36) u38 38),(R (R (R Z1735 u33 33) u36 36) u38 38)⟩,(R u113 Z2955 113),(R (R Z5059 u26 26) u90 90)⟩,⟨⟨(R u79 Z748 79),Z6712,(R u79 Z748 79),(R u79 Z748 79)⟩,(R u108 (R u106 Z2166 106) 108),(R u127 Z3260 127),(R (R (R (R Z5551 u26 26) u38 38) u90 90) u102 102)⟩,⟨⟨(R (R Z1019 u68 68) u88 88),(R Z6932 u88 88),(R (R Z1019 u68 68) u88 88),(R (R Z1019 u68 68) u88 88)⟩,(R u49 Z2545 49),Z3542,Z6032⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z6096,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u94 (R u86 Z1119 86) 94),Z7081,(R u94 (R u86 Z1119 86) 94),(R u94 (R u86 Z1119 86) 94)⟩,(R u49 Z2598 49),Z3618⟩,⟨⟨(R u86 Z276 86),Z6284,(R u86 Z276 86),(R u86 Z276 86)⟩,⟨(R u60 (R u12 Z1413 12) 60),Z7336,(R u60 (R u12 Z1413 12) 60),(R u60 (R u12 Z1413 12) 60)⟩,(R u127 Z2834 127),Z3861⟩,⟨⟨(R u79 Z550 79),Z6548,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1891,Z7685,Z1891,Z1891⟩,(R u63 Z3127 63),(R (R Z5222 u26 26) u90 90)⟩,⟨⟨Z917,(R Z6763 u68 68),Z917,Z917⟩,Z2303,Z3357,(R (R Z5793 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z6140,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1179 u88 88),Z7184,(R Z1179 u88 88),(R Z1179 u88 88)⟩,(R u60 Z2665 60),Z3680⟩,⟨⟨(R u79 Z340 79),(R Z6354 u88 88),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u94 Z1482 94),(R Z7489 u88 88),(R u94 Z1482 94),(R u94 Z1482 94)⟩,Z2875,Z4751⟩,⟨⟨(R u79 Z656 79),Z6592,(R u79 Z656 79),(R u79 Z656 79)⟩,(R Z2001 u47 47),(R Z3198 u64 64),(R (R Z5418 u26 26) u90 90)⟩,⟨⟨Z970,(R (R Z6799 u68 68) u88 88),Z970,Z970⟩,Z2358,Z3439,(R Z5954 u68 68)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z6194,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R (R Z1259 u17 17) u26 26),Z7231,(R (R Z1259 u17 17) u26 26),(R (R Z1259 u17 17) u26 26)⟩,(R u49 Z2719 49),Z3759⟩,⟨⟨(R Z378 u16 16),(R Z6396 u88 88),(R Z378 u16 16),(R Z378 u16 16)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z7524 u88 88),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,(R u49 Z2917 49),(R (R Z4815 u26 26) u90 90)⟩,⟨⟨(R u94 Z714 94),Z6644,(R u94 Z714 94),(R u94 Z714 94)⟩,(R u100 Z2075 100),(R u127 Z3248 127),(R (R Z5520 u26 26) u90 90)⟩,⟨⟨Z986,(R Z6866 u68 68),Z986,Z986⟩,(R u49 Z2518 49),Z3498,(R Z5996 u68 68)⟩⟩,⟨⟨⟨(R u65 Z221 65),Z6232,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1370,Z7290,Z1370,Z1370⟩,(R (R Z2778 u22 22) u38 38),Z3811⟩,⟨⟨(R u65 Z434 65),Z6462,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u43 Z1783 43),(R Z7551 u88 88),(R u43 Z1783 43),(R u43 Z1783 43)⟩,Z2965,(R (R Z5093 u38 38) u102 102)⟩,⟨⟨(R u79 Z753 79),(R Z6719 u68 68),(R u79 Z753 79),(R u79 Z753 79)⟩,(R u106 Z2172 106),(R u127 Z3292 127),(R (R Z5563 u26 26) u90 90)⟩,⟨⟨(R (R Z1045 u17 17) u22 22),(R Z6950 u88 88),(R (R Z1045 u17 17) u22 22),(R (R Z1045 u17 17) u22 22)⟩,(R u49 Z2549 49),Z3557,Z6040⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z6104,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R u86 Z1125 86) u88 88),(R Z7091 u88 88),(R (R u86 Z1125 86) u88 88),(R (R u86 Z1125 86) u88 88)⟩,(R u113 Z2622 113),Z3633⟩,⟨⟨(R u86 Z290 86),Z6292,(R u86 Z290 86),(R u86 Z290 86)⟩,⟨(R (R Z1442 u90 90) u124 124),Z7360,(R (R Z1442 u90 90) u124 124),(R (R Z1442 u90 90) u124 124)⟩,(R u127 Z2846 127),Z3868⟩,⟨⟨(R (R (R u12 (R Z588 u11 11) 12) u16 16) u44 44),Z6560,(R (R (R u12 (R Z588 u11 11) 12) u16 16) u44 44),(R (R (R u12 (R Z588 u11 11) 12) u16 16) u44 44)⟩,⟨Z1911,Z7752,Z1911,Z1911⟩,(R u127 Z3151 127),(R (R Z5230 u26 26) u90 90)⟩,⟨⟨Z948,(R Z6769 u68 68),Z948,Z948⟩,(R Z2319 u47 47),Z3378,(R (R Z5815 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z6160,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1189,(R Z7203 u88 88),Z1189,Z1189⟩,(R u100 Z2683 100),Z3697⟩,⟨⟨(R u79 Z346 79),(R Z6364 u88 88),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u94 (R u86 Z1535 86) 94),(R Z7499 u88 88),(R u94 (R u86 Z1535 86) 94),(R u94 (R u86 Z1535 86) 94)⟩,Z2886,(R (R Z4770 u26 26) u90 90)⟩,⟨⟨Z671,Z6602,Z671,Z671⟩,Z2025,(R u94 Z3210 94),(R (R Z5428 u26 26) u90 90)⟩,⟨⟨Z974,(R (R Z6804 u68 68) u88 88),Z974,Z974⟩,(R (R Z2398 u102 102) u112 112),Z3456,(R Z5964 u68 68)⟩⟩,⟨⟨⟨(R u12 Z146 12),Z6202,(R u12 Z146 12),(R u12 Z146 12)⟩,⟨Z1277,Z7250,Z1277,Z1277⟩,(R u113 Z2738 113),Z3763⟩,⟨⟨(R Z401 u68 68),Z6410,(R Z401 u68 68),(R Z401 u68 68)⟩,⟨(R (R (R Z1630 u16 16) u30 30) u64 64),(R Z7530 u88 88),(R (R (R Z1630 u16 16) u30 30) u64 64),(R (R (R Z1630 u16 16) u30 30) u64 64)⟩,(R u49 Z2930 49),(R (R Z4840 u38 38) u102 102)⟩,⟨⟨(R u15 Z732 15),Z6692,(R u15 Z732 15),(R u15 Z732 15)⟩,(R (R Z2108 u33 33) u42 42),(R u127 Z3252 127),(R (R Z5527 u26 26) u90 90)⟩,⟨⟨Z990,(R Z6882 u68 68),Z990,Z990⟩,(R u113 Z2527 113),Z3505,(R Z6008 u68 68)⟩⟩,⟨⟨⟨(R u65 Z232 65),Z6244,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1382,Z7304,Z1382,Z1382⟩,(R u86 Z2792 86),Z3820⟩,⟨⟨(R u65 Z446 65),Z6480,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R (R Z1817 u97 97) u107 107),(R Z7564 u88 88),(R (R Z1817 u97 97) u107 107),(R (R Z1817 u97 97) u107 107)⟩,(R u106 Z3008 106),(R (R (R (R Z5106 u26 26) u38 38) u90 90) u102 102)⟩,⟨⟨(R u79 Z786 79),(R (R Z6734 u68 68) u88 88),(R u79 Z786 79),(R u79 Z786 79)⟩,(R u108 (R u106 Z2176 106) 108),Z3318,(R (R Z5589 u38 38) u102 102)⟩,⟨⟨(R u86 Z1052 86),(R Z6956 u88 88),(R u86 Z1052 86),(R u86 Z1052 86)⟩,(R u113 Z2569 113),Z3575,(R Z6048 u88 88)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R Z6114 u88 88),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1139,Z7136,Z1139,Z1139⟩,(R u113 Z2633 113),Z3641⟩,⟨⟨(R u15 Z309 15),Z6310,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R (R (R Z1446 u76 76) u90 90) u124 124),Z7395,(R (R (R Z1446 u76 76) u90 90) u124 124),(R (R (R Z1446 u76 76) u90 90) u124 124)⟩,(R u127 Z2852 127),Z3878⟩,⟨⟨(R u15 Z621 15),Z6568,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R (R Z1922 u97 97) u102 102),Z7767,(R (R Z1922 u97 97) u102 102),(R (R Z1922 u97 97) u102 102)⟩,(R u127 Z3163 127),(R (R Z5249 u38 38) u102 102)⟩,⟨⟨Z952,(R Z6777 u68 68),Z952,Z952⟩,Z2342,Z3397,Z5890⟩⟩,⟨⟨⟨Z88,Z6172,Z88,Z88⟩,⟨Z1199,(R Z7208 u88 88),Z1199,Z1199⟩,(R u100 Z2692 100),Z3721⟩,⟨⟨Z356,(R Z6373 u88 88),Z356,Z356⟩,⟨(R u94 (R Z1549 u90 90) 94),(R Z7505 u88 88),(R u94 (R Z1549 u90 90) 94),(R u94 (R Z1549 u90 90) 94)⟩,Z2899,Z4781⟩,⟨⟨(R (R Z694 u16 16) u30 30),Z6618,(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,Z2030,(R u94 Z3216 94),Z5461⟩,⟨⟨Z978,(R Z6821 u68 68),Z978,Z978⟩,(R (R u48 (R (R (R Z2477 u16 16) u44 44) u47 47) 48) u64 64),Z3465,(R (R Z5974 u68 68) u88 88)⟩⟩,⟨⟨⟨(R Z164 u36 36),Z6212,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨(R (R Z1286 u81 81) u90 90),Z7256,(R (R Z1286 u81 81) u90 90),(R (R Z1286 u81 81) u90 90)⟩,(R u113 Z2745 113),Z3769⟩,⟨⟨(R (R Z405 u68 68) u88 88),Z6436,(R (R Z405 u68 68) u88 88),(R (R Z405 u68 68) u88 88)⟩,⟨(R Z1657 u88 88),(R Z7537 u88 88),(R Z1657 u88 88),(R Z1657 u88 88)⟩,(R u113 Z2946 113),(R (R Z4871 u38 38) u102 102)⟩,⟨⟨(R u79 Z744 79),Z6704,(R u79 Z744 79),(R u79 Z744 79)⟩,(R (R Z2135 u97 97) u107 107),(R u127 Z3256 127),(R (R Z5534 u26 26) u90 90)⟩,⟨⟨Z1005,Z6913,Z1005,Z1005⟩,(R u113 (R (R Z2540 u81 81) u97 97) 113),Z3521,(R Z6022 u68 68)⟩⟩,⟨⟨⟨(R u65 Z239 65),Z6256,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1393,(R Z7313 u88 88),Z1393,Z1393⟩,Z2806,Z3830⟩,⟨⟨Z455,Z6490,Z455,Z455⟩,⟨(R u108 (R u100 Z1849 100) 108),Z7645,(R u108 (R u100 Z1849 100) 108),(R u108 (R u100 Z1849 100) 108)⟩,(R (R Z3068 u107 107) u124 124),(R (R Z5139 u38 38) u102 102)⟩,⟨⟨Z864,(R Z6748 u68 68),Z864,Z864⟩,(R u106 Z2187 106),Z3323,Z5651⟩,⟨⟨(R u86 Z1059 86),Z6979,(R u86 Z1059 86),(R u86 Z1059 86)⟩,(R u113 Z2574 113),Z3591,Z6062⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z6090,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u94 (R u86 Z1110 86) 94),Z7052,(R u94 (R u86 Z1110 86) 94),(R u94 (R u86 Z1110 86) 94)⟩,Z2594,Z3614⟩,⟨⟨(R (R Z270 u22 22) u38 38),Z6278,(R (R Z270 u22 22) u38 38),(R (R Z270 u22 22) u38 38)⟩,⟨(R u60 (R u12 Z1404 12) 60),Z7333,(R u60 (R u12 Z1404 12) 60),(R u60 (R u12 Z1404 12) 60)⟩,(R u63 Z2824 63),Z3854⟩,⟨⟨(R u106 Z492 106),Z6542,(R u106 Z492 106),(R u106 Z492 106)⟩,⟨(R u108 (R u100 Z1861 100) 108),Z7669,(R u108 (R u100 Z1861 100) 108),(R u108 (R u100 Z1861 100) 108)⟩,(R (R u60 (R Z3097 u44 44) 60) u64 64),Z5211⟩,⟨⟨(R u86 Z902 86),(R Z6760 u68 68),(R u86 Z902 86),(R u86 Z902 86)⟩,Z2300,Z3328,(R (R Z5722 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z6130,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1168,(R Z7174 u88 88),Z1168,Z1168⟩,(R u60 Z2652 60),Z3663⟩,⟨⟨(R u79 Z331 79),Z6344,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R u94 Z1478 94),(R Z7408 u88 88),(R u94 Z1478 94),(R u94 Z1478 94)⟩,Z2866,Z3883⟩,⟨⟨(R u79 Z645 79),Z6586,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1983,Z7852,Z1983,Z1983⟩,Z3177,(R (R Z5280 u38 38) u102 102)⟩,⟨⟨(R Z966 u81 81),(R (R Z6794 u68 68) u88 88),(R Z966 u81 81),(R Z966 u81 81)⟩,Z2348,Z3432,Z5930⟩⟩,⟨⟨⟨(R u1 Z104 1),Z6182,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1235,(R Z7214 u88 88),Z1235,Z1235⟩,(R u49 Z2707 49),Z3741⟩,⟨⟨Z372,(R Z6389 u88 88),Z372,Z372⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z7511 u88 88),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,(R Z2910 u88 88),Z4810⟩,⟨⟨(R u94 Z709 94),Z6632,(R u94 Z709 94),(R u94 Z709 94)⟩,(R u100 Z2062 100),(R u94 Z3223 94),(R (R Z5510 u26 26) u90 90)⟩,⟨⟨Z983,(R Z6844 u68 68),Z983,Z983⟩,(R u49 Z2511 49),Z3493,(R Z5990 u68 68)⟩⟩,⟨⟨⟨(R u1 Z211 1),Z6226,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨(R (R Z1364 u11 11) u59 59),Z7276,(R (R Z1364 u11 11) u59 59),(R (R Z1364 u11 11) u59 59)⟩,(R Z2775 u22 22),Z3799⟩,⟨⟨(R u1 Z423 1),Z6456,(R u1 Z423 1),(R u1 Z423 1)⟩,⟨(R (R (R Z1736 u33 33) u36 36) u42 42),(R Z7548 u88 88),(R (R (R Z1736 u33 33) u36 36) u42 42),(R (R (R Z1736 u33 33) u36 36) u42 42)⟩,(R u113 Z2956 113),(R (R Z5064 u38 38) u102 102)⟩,⟨⟨(R u79 Z749 79),(R Z6714 u68 68),(R u79 Z749 79),(R u79 Z749 79)⟩,(R u106 Z2167 106),(R u127 Z3261 127),(R (R (R (R Z5554 u26 26) u38 38) u90 90) u102 102)⟩,⟨⟨(R (R Z1021 u68 68) u88 88),Z6934,(R (R Z1021 u68 68) u88 88),(R (R Z1021 u68 68) u88 88)⟩,(R u49 Z2546 49),Z3547,Z6034⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z6098,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u94 (R u86 Z1120 86) 94),(R Z7083 u88 88),(R u94 (R u86 Z1120 86) 94),(R u94 (R u86 Z1120 86) 94)⟩,(R u49 Z2606 49),Z3619⟩,⟨⟨(R u86 Z281 86),Z6286,(R u86 Z281 86),(R u86 Z281 86)⟩,⟨(R u60 (R u12 Z1414 12) 60),Z7340,(R u60 (R u12 Z1414 12) 60),(R u60 (R u12 Z1414 12) 60)⟩,(R u127 Z2837 127),Z3863⟩,⟨⟨(R u79 Z555 79),Z6554,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R (R Z1892 u33 33) u38 38),Z7737,(R (R Z1892 u33 33) u38 38),(R (R Z1892 u33 33) u38 38)⟩,(R u63 Z3128 63),(R (R Z5223 u26 26) u90 90)⟩,⟨⟨(R Z939 u17 17),(R Z6764 u68 68),(R Z939 u17 17),(R Z939 u17 17)⟩,Z2304,Z3359,(R (R Z5795 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z6144,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1180 u88 88),Z7185,(R Z1180 u88 88),(R Z1180 u88 88)⟩,(R Z2670 u36 36),Z3684⟩,⟨⟨(R u79 Z341 79),(R Z6356 u88 88),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1499,(R Z7491 u88 88),Z1499,Z1499⟩,Z2878,(R (R Z4754 u26 26) u90 90)⟩,⟨⟨(R u79 Z657 79),Z6594,(R u79 Z657 79),(R u79 Z657 79)⟩,(R Z2002 u47 47),(R (R Z3200 u30 30) u64 64),(R (R Z5419 u26 26) u90 90)⟩,⟨⟨Z971,(R (R Z6800 u68 68) u88 88),Z971,Z971⟩,(R u48 Z2364 48),Z3451,(R Z5956 u68 68)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z6196,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R (R Z1260 u17 17) u26 26),Z7235,(R (R Z1260 u17 17) u26 26),(R (R Z1260 u17 17) u26 26)⟩,(R u113 Z2727 113),Z3760⟩,⟨⟨Z383,(R Z6398 u88 88),Z383,Z383⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z7527 u88 88),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,(R u49 Z2920 49),(R (R (R (R Z4817 u26 26) u38 38) u90 90) u102 102)⟩,⟨⟨(R u94 Z716 94),Z6660,(R u94 Z716 94),(R u94 Z716 94)⟩,(R (R Z2080 u102 102) u112 112),(R u127 Z3249 127),(R (R Z5521 u26 26) u90 90)⟩,⟨⟨Z987,(R Z6878 u68 68),Z987,Z987⟩,(R u49 (R (R Z2524 u17 17) u33 33) 49),Z3500,(R Z5998 u68 68)⟩⟩,⟨⟨⟨(R u65 Z225 65),Z6234,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1371,Z7291,Z1371,Z1371⟩,(R (R Z2779 u22 22) u38 38),Z3813⟩,⟨⟨(R u65 Z437 65),Z6466,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u43 Z1785 43),(R Z7561 u88 88),(R u43 Z1785 43),(R u43 Z1785 43)⟩,(R u60 Z2976 60),(R (R Z5102 u26 26) u90 90)⟩,⟨⟨(R u79 Z754 79),(R Z6721 u68 68),(R u79 Z754 79),(R u79 Z754 79)⟩,(R u108 (R u106 Z2173 106) 108),(R u127 Z3299 127),(R (R Z5565 u26 26) u90 90)⟩,⟨⟨(R (R Z1046 u17 17) u22 22),(R Z6951 u88 88),(R (R Z1046 u17 17) u22 22),(R (R Z1046 u17 17) u22 22)⟩,(R u49 Z2550 49),Z3559,Z6042⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),Z6106,(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨Z1129,(R Z7092 u88 88),Z1129,Z1129⟩,(R u113 Z2623 113),Z3635⟩,⟨⟨(R Z295 u102 102),(R Z6294 u88 88),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R (R (R Z1443 u76 76) u90 90) u124 124),Z7363,(R (R (R Z1443 u76 76) u90 90) u124 124),(R (R (R Z1443 u76 76) u90 90) u124 124)⟩,(R u127 Z2847 127),Z3873⟩,⟨⟨(R (R (R u12 (R Z590 u11 11) 12) u16 16) u44 44),Z6562,(R (R (R u12 (R Z590 u11 11) 12) u16 16) u44 44),(R (R (R u12 (R Z590 u11 11) 12) u16 16) u44 44)⟩,⟨(R (R Z1918 u97 97) u102 102),Z7763,(R (R Z1918 u97 97) u102 102),(R (R Z1918 u97 97) u102 102)⟩,(R u127 Z3152 127),(R (R Z5232 u26 26) u90 90)⟩,⟨⟨Z949,(R Z6772 u68 68),Z949,Z949⟩,Z2326,Z3380,Z5829⟩⟩,⟨⟨⟨(R u65 Z70 65),Z6164,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1190,(R Z7205 u88 88),Z1190,Z1190⟩,(R u100 Z2685 100),Z3704⟩,⟨⟨Z349,(R Z6368 u88 88),Z349,Z349⟩,⟨(R u94 (R u86 Z1540 86) 94),(R Z7502 u88 88),(R u94 (R u86 Z1540 86) 94),(R u94 (R u86 Z1540 86) 94)⟩,Z2888,Z4772⟩,⟨⟨Z676,Z6604,Z676,Z676⟩,Z2027,(R u94 Z3212 94),(R (R Z5430 u26 26) u90 90)⟩,⟨⟨Z975,(R (R Z6805 u68 68) u88 88),Z975,Z975⟩,(R u127 (R u79 Z2443 79) 127),Z3458,(R Z5966 u68 68)⟩⟩,⟨⟨⟨Z147,Z6204,Z147,Z147⟩,⟨(R (R Z1282 u81 81) u90 90),Z7253,(R (R Z1282 u81 81) u90 90),(R (R Z1282 u81 81) u90 90)⟩,(R u113 Z2739 113),Z3764⟩,⟨⟨(R (R Z402 u68 68) u88 88),Z6412,(R (R Z402 u68 68) u88 88),(R (R Z402 u68 68) u88 88)⟩,⟨(R (R Z1631 u16 16) u64 64),(R Z7532 u88 88),(R (R Z1631 u16 16) u64 64),(R (R Z1631 u16 16) u64 64)⟩,(R u49 Z2932 49),(R (R Z4850 u38 38) u102 102)⟩,⟨⟨(R (R (R u15 (R Z741 u11 11) 15) u16 16) u47 47),Z6696,(R (R (R u15 (R Z741 u11 11) 15) u16 16) u47 47),(R (R (R u15 (R Z741 u11 11) 15) u16 16) u47 47)⟩,(R u106 Z2115 106),(R u127 Z3253 127),(R (R Z5529 u26 26) u90 90)⟩,⟨⟨Z992,(R Z6887 u88 88),Z992,Z992⟩,(R u113 Z2530 113),Z3506,(R Z6016 u68 68)⟩⟩,⟨⟨⟨(R u65 Z233 65),Z6246,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1389,(R Z7308 u88 88),Z1389,Z1389⟩,(R u86 Z2794 86),Z3823⟩,⟨⟨(R u65 Z449 65),Z6482,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u100 Z1845 100),(R Z7565 u88 88),(R u100 Z1845 100),(R u100 Z1845 100)⟩,(R (R Z3013 u90 90) u124 124),(R (R Z5112 u26 26) u90 90)⟩,⟨⟨(R u79 Z787 79),(R Z6736 u68 68),(R u79 Z787 79),(R u79 Z787 79)⟩,(R u108 (R u106 Z2177 106) 108),Z3319,(R (R Z5599 u38 38) u102 102)⟩,⟨⟨(R u86 Z1053 86),(R Z6957 u88 88),(R u86 Z1053 86),(R u86 Z1053 86)⟩,(R u113 Z2571 113),Z3578,Z6052⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R Z6116 u88 88),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1142,Z7144,Z1142,Z1142⟩,(R u113 Z2634 113),Z3642⟩,⟨⟨(R u15 Z315 15),Z6312,(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1447,(R Z7399 u88 88),Z1447,Z1447⟩,Z2855,Z3879⟩,⟨⟨(R u15 Z622 15),Z6572,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R Z1923 u97 97),Z7768,(R Z1923 u97 97),(R Z1923 u97 97)⟩,(R u127 Z3164 127),(R (R Z5259 u38 38) u102 102)⟩,⟨⟨Z960,(R (R Z6779 u68 68) u88 88),Z960,Z960⟩,Z2343,Z3412,(R Z5898 u88 88)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z6174,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1200,(R Z7209 u88 88),Z1200,Z1200⟩,(R Z2695 u124 124),Z3722⟩,⟨⟨Z359,(R Z6376 u88 88),Z359,Z359⟩,⟨Z1553,(R Z7506 u88 88),Z1553,Z1553⟩,Z2906,Z4783⟩,⟨⟨(R (R Z695 u16 16) u30 30),Z6620,(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,(R u48 Z2038 48),(R u94 Z3218 94),(R (R Z5473 u38 38) u102 102)⟩,⟨⟨Z979,(R Z6822 u68 68),Z979,Z979⟩,(R (R u48 (R (R Z2478 u16 16) u47 47) 48) u64 64),Z3467,(R (R Z5976 u68 68) u88 88)⟩⟩,⟨⟨⟨Z194,Z6218,Z194,Z194⟩,⟨(R Z1287 u81 81),Z7261,(R Z1287 u81 81),(R Z1287 u81 81)⟩,Z2750,Z3773⟩,⟨⟨Z406,Z6438,Z406,Z406⟩,⟨Z1712,(R Z7539 u88 88),Z1712,Z1712⟩,(R u113 Z2947 113),(R (R Z4873 u38 38) u102 102)⟩,⟨⟨(R u79 Z745 79),Z6706,(R u79 Z745 79),(R u79 Z745 79)⟩,(R u108 (R u106 Z2163 106) 108),(R u127 Z3257 127),(R (R Z5537 u26 26) u90 90)⟩,⟨⟨Z1011,(R Z6918 u88 88),Z1011,Z1011⟩,(R u49 Z2542 49),Z3524,(R Z6024 u68 68)⟩⟩,⟨⟨⟨Z244,Z6260,Z244,Z244⟩,⟨Z1394,(R Z7316 u88 88),Z1394,Z1394⟩,(R u63 Z2811 63),Z3831⟩,⟨⟨Z459,Z6492,Z459,Z459⟩,⟨(R u108 (R u100 Z1852 100) 108),Z7649,(R u108 (R u100 Z1852 100) 108),(R u108 (R u100 Z1852 100) 108)⟩,(R u60 Z3086 60),(R (R Z5160 u38 38) u102 102)⟩,⟨⟨(R (R (R Z885 u17 17) u22 22) u26 26),(R (R Z6750 u68 68) u88 88),(R (R (R Z885 u17 17) u22 22) u26 26),(R (R (R Z885 u17 17) u22 22) u26 26)⟩,(R (R (R (R u43 Z2210 43) u44 44) u47 47) u59 59),Z3324,(R (R Z5654 u38 38) u102 102)⟩,⟨⟨(R Z1075 u81 81),Z6997,(R Z1075 u81 81),(R Z1075 u81 81)⟩,(R u113 Z2575 113),Z3593,Z6064⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21086 ok21086)
