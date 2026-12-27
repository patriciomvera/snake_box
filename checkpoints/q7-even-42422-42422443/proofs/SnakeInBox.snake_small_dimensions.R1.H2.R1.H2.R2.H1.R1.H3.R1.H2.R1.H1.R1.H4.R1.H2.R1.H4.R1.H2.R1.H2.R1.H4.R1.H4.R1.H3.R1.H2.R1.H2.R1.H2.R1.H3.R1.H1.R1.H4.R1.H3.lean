import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1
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
private def s33520 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3375433) (lf 1044912086343680012) (lf 90117)) (node (lf 26940786663433) (lf 9297942718657935556624) (lf 945859281344397372) (lf 26940786663433)) (node (lf 6510223439) (lf 8043744292016778559552) (lf 6510223439) (lf 6510223439)) (node (lf 141303419347177) (lf 122610042732600) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 15944059559947) (lf 3277173) (lf 909808493958610964) (lf 15944059559947)) (node (lf 11289668611578869858322) (lf 963870381587218456) (lf 8707908156658962727000) (lf 11289668611578869858322)) (node (lf 8191327264458147414166) (lf 122604673761288) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 66527500640313) (lf 1062972120894373958) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 1243008891726479364) (lf 878297595318222876) (lf 1044932977064558640) (lf 1243008891726479364)) (node (lf 12953559227) (lf 9298023790048298139676) (lf 12953559227) (lf 12953559227)) (node (lf 1843423) (lf 1099000914021089292) (lf 1843423) (lf 1843423)) (node (lf 1007711) (lf 1099008059235991647) (lf 1007711) (lf 1007711))) (node (node (lf 8117414155484147122316) (lf 1080971125838446656) (lf 1098976173398360114) (lf 8117414155484147122316)) (node (lf 5973352519) (lf 1135030259721961512) (lf 5973352519) (lf 5973352519)) (node (lf 136355549880550) (lf 93464864358442) (lf 136355549880550) (lf 136355549880550)) (node (lf 3178773) (lf 7453331357280361742344) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1409392645) (lf 3162451) (lf 9002758786880050085908) (lf 1409392645)) (node (lf 11745452171) (lf 7896134284241535614992) (lf 8560181070686570725444) (lf 11745452171)) (node (lf 12470512451469747699730) (lf 8855401038958056620110) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 16577896691) (lf 122608163618876) (lf 16577896691) (lf 16577896691))) (node (node (lf 5301723143) (lf 3539325) (lf 882796790993518630) (lf 5301723143)) (node (lf 16443138197) (lf 963883575726948376) (lf 16443138197) (lf 16443138197)) (node (lf 16711885015) (lf 972852292678778888) (lf 16711885015) (lf 16711885015)) (node (lf 1121531563521933528) (lf 115455096930384) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 14429905047) (lf 105557411561507) (lf 945859281344233520) (lf 14429905047)) (node (lf 16980091037) (lf 9298239962830412316700) (lf 16980091037) (lf 16980091037)) (node (lf 1153045214564909216) (lf 1004410478975811604) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 2023615) (lf 666607517010395144) (lf 2023615) (lf 2023615))) (node (node (lf 1826971) (lf 1080987068958376032) (lf 103359462211640) (lf 1826971)) (node (lf 12101532530699875680264) (lf 8265069182209072152622) (lf 12101532530699875680264) (lf 12101532530699875680264)) (node (lf 16846250187) (lf 107764957872176) (lf 16846250187) (lf 16846250187)) (node (lf 3490079) (lf 7748524298456525225992) (lf 3490079) (lf 3490079)))) (node (node (node (lf 13355901063) (lf 3277149) (lf 1098959680723877908) (lf 13355901063)) (node (lf 129754989936780) (lf 9150666003643397701648) (lf 990900775847329862) (lf 129754989936780)) (node (lf 14832787605) (lf 8855446079352376918102) (lf 14832787605) (lf 14832787605)) (node (lf 1675405039932162148) (lf 122608700489796) (lf 1675405039932162148) (lf 1675405039932162148))) (node (node (lf 26939175837705) (lf 79167186206736) (lf 972868784883367974) (lf 26939175837705)) (node (lf 9076653868811560468630) (lf 1135030259721961496) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9224371956933029609626) (lf 1004396184787566604) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 16846250203) (lf 972892974609006674) (lf 16846250203) (lf 16846250203))) (node (node (lf 6107127827) (lf 878304193596047406) (lf 990900775847247920) (lf 6107127827)) (node (lf 96718788228421268019740704) (lf 1080963973643681832) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 7047258181) (lf 1062930883168428052) (lf 7047258181) (lf 7047258181)) (node (lf 17249050865) (lf 765686707202113544) (lf 17249050865) (lf 17249050865))) (node (node (lf 6509830161) (lf 981863889643962384) (lf 1044943972181000248) (lf 6509830161)) (node (lf 129207314800843) (lf 8043645207327418089526) (lf 129207314800843) (lf 129207314800843)) (node (lf 1941739) (lf 129755190755376) (lf 1941739) (lf 1941739)) (node (lf 3162419) (lf 8117540244724680163336) (lf 3162419) (lf 3162419)))) (node (node (node (lf 1179785) (lf 3211625) (lf 846758099175309332) (lf 1179785)) (node (lf 8781505959233624260750) (lf 105557411561496) (lf 1098989367538090058) (lf 8781505959233624260750)) (node (lf 1098999269854691476) (lf 115461539487826) (lf 1098999269854691476) (lf 1098999269854691476)) (node (lf 7986798647) (lf 1098986069003329604) (lf 7986798647) (lf 7986798647))) (node (node (lf 5570207763) (lf 1116999919636250640) (lf 882798990016839722) (lf 5570207763)) (node (lf 67623924949035) (lf 7895990175650529263644) (lf 67623924949035) (lf 67623924949035)) (node (lf 16980353243) (lf 76972189941772) (lf 16980353243) (lf 16980353243)) (node (lf 114852675792889672658288700) (lf 1062968272133914712) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 33537051025429) (lf 1008913531129298998) (lf 1062964968028782640) (lf 33537051025429)) (node (lf 1630279) (lf 981897974504865832) (lf 1630279) (lf 1630279)) (node (lf 15638257831) (lf 1004418176765280294) (lf 15638257831) (lf 15638257831)) (node (lf 3293443) (lf 6936777487219280986120) (lf 3293443) (lf 3293443))) (node (node (lf 30239724199943) (lf 837748699420753936) (lf 1098997064119550008) (lf 30239724199943)) (node (lf 1062970471896088716) (lf 7896071256936496496698) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 16040943823) (lf 1062972119552196658) (lf 16040943823) (lf 16040943823)) (node (lf 3326269) (lf 76969572433932) (lf 3326269) (lf 3326269))))) (node (node (node (node (lf 90119) (lf 3195211) (lf 891789697402585100) (lf 90119)) (node (lf 57727112241161) (lf 8855256889685120040976) (lf 1062952873400860732) (lf 57727112241161)) (node (lf 53331750412305) (lf 9298122889031309770816) (lf 53331750412305) (lf 53331750412305)) (node (lf 140753663541484) (lf 127558314950712) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 1206980094170578948) (lf 3375481) (lf 972858889278717972) (lf 1206980094170578948)) (node (lf 12282388627) (lf 1116992771199516696) (lf 12282388627) (lf 12282388627)) (node (lf 1777753) (lf 882810539452432392) (lf 1777753) (lf 1777753)) (node (lf 113643491687329514818043960) (lf 122609103142986) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 1286293) (lf 927848736091652124) (lf 107756703383600) (lf 1286293)) (node (lf 16980091067) (lf 9298086840443081441308) (lf 16980091067) (lf 16980091067)) (node (lf 1843297) (lf 860280997248581652) (lf 1843297) (lf 1843297)) (node (lf 115457138689183988937637950) (lf 630578718380752904) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 221199) (lf 1008919579315667022) (lf 9002857882564526833714) (lf 221199)) (node (lf 5973270537) (lf 6863008546213539004462) (lf 5973270537) (lf 5973270537)) (node (lf 1925227) (lf 1004421475568648234) (lf 1925227) (lf 1925227)) (node (lf 3326229) (lf 8117414143935113560072) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1006706695) (lf 3293523) (lf 8117333085738890510356) (lf 1006706695)) (node (lf 102816082649227) (lf 9150512881256066826256) (lf 1044942872669454404) (lf 102816082649227)) (node (lf 14430134419) (lf 8855419053356566134862) (lf 14430134419) (lf 14430134419)) (node (lf 16577880275) (lf 1004423675799896124) (lf 16577880275) (lf 16577880275))) (node (node (lf 11745239183) (lf 3473791) (lf 1044926379994775590) (lf 11745239183)) (node (lf 2007189) (lf 1117005965339246616) (lf 2007189) (lf 2007189)) (node (lf 1794139) (lf 1044940126038065160) (lf 1794139) (lf 1794139)) (node (lf 8389615731) (lf 120959097602128) (lf 8389615731) (lf 8389615731))) (node (node (lf 31337759285257) (lf 117660831105064) (lf 1062952873400696880) (lf 31337759285257)) (node (lf 516151) (lf 864786790262095912) (lf 516151) (lf 516151)) (node (lf 942183) (lf 81370236452884) (lf 942183) (lf 942183)) (node (lf 2105473) (lf 747672308155727880) (lf 2105473) (lf 2105473))) (node (node (lf 1564815) (lf 1117024662070427760) (lf 1062952873400696888) (lf 1564815)) (node (lf 1663051) (lf 8265123225404600696878) (lf 1663051) (lf 1663051)) (node (lf 1941613) (lf 111063492804656) (lf 1941613) (lf 1941613)) (node (lf 3227943) (lf 8707754990291166740488) (lf 3227943) (lf 3227943)))) (node (node (node (lf 13745036271623) (lf 3375457) (lf 882786895388934164) (lf 13745036271623)) (node (lf 61026184060971) (lf 837755296490422296) (lf 8560262136579375169606) (lf 61026184060971)) (node (lf 14832836805) (lf 8855446081551400173658) (lf 14832836805) (lf 14832836805)) (node (lf 16712114419) (lf 972885278027612228) (lf 16712114419) (lf 16712114419))) (node (node (lf 82209907356971112272592904) (lf 79169333821456) (lf 1098969576328790054) (lf 82209907356971112272592904)) (node (lf 31339772715033) (lf 819740897712603164) (lf 31339772715033) (lf 31339772715033)) (node (lf 53332555816989) (lf 1004400582834143244) (lf 53332555816989) (lf 53332555816989)) (node (lf 2072701) (lf 1044950569250971730) (lf 2072701) (lf 2072701))) (node (node (lf 10537361555) (lf 927848737299611694) (lf 111056043720752) (lf 10537361555)) (node (lf 140750441922720) (lf 1008908577555300392) (lf 140750441922720) (lf 140750441922720)) (node (lf 1892455) (lf 860280998456541222) (lf 1892455) (lf 1892455)) (node (lf 17249018081) (lf 846751500763267080) (lf 17249018081) (lf 17249018081))) (node (node (lf 15100813469) (lf 1134986279256260624) (lf 990902974870536248) (lf 15100813469)) (node (lf 13624713357) (lf 9298023804341949300790) (lf 13624713357) (lf 13624713357)) (node (lf 2072813) (lf 134155384815664) (lf 2072813) (lf 2072813)) (node (lf 3309875) (lf 9003001974662858768392) (lf 3309875) (lf 3309875)))) (node (node (node (lf 2885787659) (lf 3260781) (lf 8560136008302017871892) (lf 2885787659)) (node (lf 35737416622097) (lf 123151745089560) (lf 1062964968028782672) (lf 35737416622097)) (node (lf 1761367) (lf 1004384089891045384) (lf 1761367) (lf 1761367)) (node (lf 16712130775) (lf 108858027147334) (lf 16712130775) (lf 16712130775))) (node (node (lf 14161191059) (lf 107214061027352) (lf 1098971775351849002) (lf 14161191059)) (node (lf 138001260109979) (lf 6863008536317934354460) (lf 138001260109979) (lf 138001260109979)) (node (lf 15101304989) (lf 1004418175020449804) (lf 15101304989) (lf 15101304989)) (node (lf 141304224719085) (lf 1098997064119607384) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 51129237020685) (lf 878307492936286266) (lf 1062968266563715120) (lf 51129237020685)) (node (lf 127008023109831) (lf 1135020364117164072) (lf 127008023109831) (lf 127008023109831)) (node (lf 15503777959) (lf 1062954526560845862) (lf 15503777959) (lf 15503777959)) (node (lf 3211529) (lf 882780298319167496) (lf 3211529) (lf 3211529))) (node (node (lf 88859811084653856798556166) (lf 1008885487810969616) (lf 1062977062656868408) (lf 88859811084653856798556166)) (node (lf 61028331806791) (lf 9298023806540972556346) (lf 61028331806791) (lf 61028331806791)) (node (lf 16040714415) (lf 122608163455032) (lf 16040714415) (lf 16040714415)) (node (lf 3440961) (lf 972854491231944716) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 1204359) (lf 3359055) (lf 972854491232206860) (lf 1204359)) (node (lf 57728185999369) (lf 9297996761853464100880) (lf 9002983988851651575868) (lf 57728185999369)) (node (lf 7583965201) (lf 8855446067257749012544) (lf 7583965201) (lf 7583965201)) (node (lf 7986913395) (lf 134153237332024) (lf 7986913395) (lf 7986913395))) (node (node (lf 10537279629) (lf 3506553) (lf 8117513229723985657876) (lf 10537279629)) (node (lf 16308920467) (lf 1135009369000722456) (lf 16308920467) (lf 16308920467)) (node (lf 8120901719) (lf 1004411577682149384) (lf 8120901719) (lf 8120901719)) (node (lf 136905775456473) (lf 972888576562495562) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 3691192343) (lf 1080971123422527516) (lf 115454224302128) (lf 3691192343)) (node (lf 1581245) (lf 9150548916650155622428) (lf 1581245) (lf 1581245)) (node (lf 106390194929471084095537184) (lf 1004400583371014164) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 2105567) (lf 7969624018563054534664) (lf 2105567) (lf 2105567))) (node (node (lf 1319067) (lf 981902379597906006) (lf 990889780731052082) (lf 1319067)) (node (lf 5436383241) (lf 8855274920576303972398) (lf 5436383241) (lf 5436383241)) (node (lf 7315742763) (lf 1062954526829281322) (lf 7315742763) (lf 7315742763)) (node (lf 3375389) (lf 7305793433487435923464) (lf 3375389) (lf 3375389)))) (node (node (node (lf 4765048839) (lf 3490135) (lf 882786895388868628) (lf 4765048839)) (node (lf 1941675) (lf 9150548910053085855760) (lf 8560262135479863541828) (lf 1941675)) (node (lf 133605361377491) (lf 9150593980134220103758) (lf 133605361377491) (lf 133605361377491)) (node (lf 16309182643) (lf 1099000917242314812) (lf 16309182643) (lf 16309182643))) (node (node (lf 11745222791) (lf 107212852977692) (lf 882796790993584166) (lf 11745222791)) (node (lf 31339772796951) (lf 1080981565829988376) (lf 31339772796951) (lf 31339772796951)) (node (lf 104576584825608357357895706) (lf 1098953083654496264) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 8255332443) (lf 127550328922192) (lf 8255332443) (lf 8255332443))) (node (node (lf 84628054144109948558278664) (lf 131948911853603) (lf 107757508788272) (lf 84628054144109948558278664)) (node (lf 1564855) (lf 1080959575597105192) (lf 1564855) (lf 1564855)) (node (lf 1990887) (lf 972882532805312532) (lf 1990887) (lf 1990887)) (node (lf 8658067521) (lf 7305658325498614562824) (lf 8658067521) (lf 8658067521))) (node (node (lf 2214830105) (lf 702640708586242064) (lf 972885277557686328) (lf 2214830105)) (node (lf 12175328513094792527882) (lf 9150666020136072118318) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 1639371844329750628) (lf 14965932080) (lf 1639371844329750628) (lf 1639371844329750628)) (node (lf 3195179) (lf 945830694042075144) (lf 3195179) (lf 3195179)))) (node (node (node (lf 1677860873) (lf 3490145) (lf 972858889278521364) (lf 1677860873)) (node (lf 91277957943850287122169894) (lf 981870486713761816) (lf 9003002008747719229510) (lf 91277957943850287122169894)) (node (lf 14564237461) (lf 9298239996915272777818) (lf 14564237461) (lf 14564237461)) (node (lf 16980582645) (lf 1004423676336767044) (lf 16980582645) (lf 16980582645))) (node (node (lf 720655664502898824) (lf 878301992559493136) (lf 882798990016774186) (lf 720655664502898824)) (node (lf 66524816023593) (lf 963856087935942684) (lf 66524816023593) (lf 66524816023593)) (node (lf 1567305453124927516) (lf 846753702135431180) (lf 1567305453124927516) (lf 1567305453124927516)) (node (lf 70926889558109) (lf 1098993765584724050) (lf 70926889558109) (lf 70926889558109))) (node (node (lf 12550627475) (lf 1080971124630487086) (lf 115454224498736) (lf 12550627475)) (node (lf 614467) (lf 927847081589604392) (lf 614467) (lf 614467)) (node (lf 7449927751) (lf 1004400584578973734) (lf 7449927751) (lf 7449927751)) (node (lf 17248821441) (lf 74772159791112) (lf 17248821441) (lf 17248821441))) (node (node (lf 1008911880453062800) (lf 7084252365015470014480) (lf 120952453726264) (lf 1008911880453062800)) (node (lf 15906611397) (lf 8265105215404137693238) (lf 15906611397) (lf 15906611397)) (node (lf 7449960495) (lf 1004410480989077554) (lf 7449960495) (lf 7449960495)) (node (lf 3506487) (lf 666609713886167052) (lf 3506487) (lf 3506487)))) (node (node (node (lf 2885902347) (lf 3441009) (lf 7748515297854340235284) (lf 2885902347)) (node (lf 62126769446953) (lf 819750793317302296) (lf 1062968266563715152) (lf 62126769446953)) (node (lf 47834326425623) (lf 765686709819359240) (lf 47834326425623) (lf 47834326425623)) (node (lf 16577781975) (lf 972886383981690950) (lf 16577781975) (lf 16577781975))) (node (node (lf 14161436819) (lf 113262784528408) (lf 972870983906623530) (lf 14161436819)) (node (lf 9224227824150619963546) (lf 8264979100320919928860) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1810589) (lf 1004423672578670604) (lf 1810589) (lf 1810589)) (node (lf 9445872513900345000124) (lf 1062970465587028060) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 85837127663781805736280084) (lf 1008913531397734458) (lf 1098999263142838320) (lf 85837127663781805736280084)) (node (lf 963883583311200390) (lf 1117010363385823272) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 8121032805) (lf 860285396771553322) (lf 8121032805) (lf 8121032805)) (node (lf 3244301) (lf 945830694041878536) (lf 3244301) (lf 3244301))) (node (node (lf 127005338427527) (lf 6715398548333900709904) (lf 882808886426894396) (lf 127005338427527)) (node (lf 100949364644900102929432590) (lf 9298239979323086733370) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 62129722499121) (lf 122608834625592) (lf 62129722499121) (lf 62129722499121)) (node (lf 3547567) (lf 801717704855011340) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 106662426919046) (lf 3539279) (lf 1098955282677628940) (lf 106662426919046)) (node (lf 10994736881380318601250) (lf 8265006115321614434320) (lf 891820483728162884) (lf 10994736881380318601250)) (node (lf 63228026216531) (lf 9298239982621621616704) (lf 63228026216531) (lf 63228026216531)) (node (lf 7986896979) (lf 1004410481660166204) (lf 7986896979) (lf 7986896979))) (node (node (lf 1140973575) (lf 3375485) (lf 9003056024455457079316) (lf 1140973575)) (node (lf 1548467) (lf 1008911876090232856) (lf 1548467) (lf 1548467)) (node (lf 6510288921) (lf 74773166686216) (lf 6510288921) (lf 6510288921)) (node (lf 141303956185305) (lf 1062960569982378058) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 12282159251) (lf 95662008287272) (lf 129749620293680) (lf 12282159251)) (node (lf 16980123837) (lf 8855446047466539712540) (lf 16980123837) (lf 16980123837)) (node (lf 1153045214564942040) (lf 860290892853379092) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 2056415) (lf 6124985639985762959368) (lf 2056415) (lf 2056415))) (node (node (lf 1826977) (lf 1135024766928781398) (lf 9003056040948131495986) (lf 1826977)) (node (lf 7047159889) (lf 8265006131814288850990) (lf 7047159889) (lf 7047159889)) (node (lf 15906726091) (lf 122607492284464) (lf 15906726091) (lf 15906726091)) (node (lf 3522845) (lf 8707745983091911983112) (lf 3522845) (lf 3522845)))) (node (node (node (lf 13355786375) (lf 3539291) (lf 972858889278455828) (lf 13355786375)) (node (lf 1548429) (lf 9298140877041540218896) (lf 9003056050843736145988) (lf 1548429)) (node (lf 16443449555) (lf 8265123247394833252438) (lf 16443449555) (lf 16443449555)) (node (lf 68727597867109) (lf 909834889686761540) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 9346855575561) (lf 117660831105059) (lf 1044926379994841126) (lf 9346855575561)) (node (lf 855784546461073558) (lf 1117012562409111576) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 120410684874907) (lf 1004384090159480844) (lf 120410684874907) (lf 120410684874907)) (node (lf 16980599003) (lf 129757338239056) (lf 16980599003) (lf 16980599003))) (node (node (lf 1946378259) (lf 136347495456808) (lf 1062957271447273520) (lf 1946378259)) (node (lf 35737953509409) (lf 864791188308672552) (lf 35737953509409) (lf 35737953509409)) (node (lf 1990851) (lf 1004423673115541524) (lf 1990851) (lf 1990851)) (node (lf 8657969249) (lf 8560036922513145774088) (lf 8657969249) (lf 8657969249))) (node (node (lf 2214797329) (lf 837748699420622864) (lf 1098986069003108408) (lf 2214797329)) (node (lf 15772278987) (lf 9150422830154240180278) (lf 15772278987) (lf 15772278987)) (node (lf 16175177963) (lf 118753631862832) (lf 16175177963) (lf 16175177963)) (node (lf 3326251) (lf 1062924286098538504) (lf 3326251) (lf 3326251)))) (node (node (node (lf 9664798854) (lf 3228003) (lf 1098959680723943444) (lf 9664798854)) (node (lf 855780147877691534) (lf 1134992876326060056) (lf 972888576092667978) (lf 855780147877691534)) (node (lf 16443482261) (lf 9298276029010826690656) (lf 16443482261) (lf 16443482261)) (node (lf 8121147479) (lf 1062957277017636932) (lf 8121147479) (lf 8121147479))) (node (node (lf 87970662154376) (lf 963877532305375248) (lf 1098971775351783466) (lf 87970662154376)) (node (lf 11511308769138242289688) (lf 1116978477548240924) (lf 11511308769138242289688) (lf 11511308769138242289688)) (node (lf 15101305051) (lf 1004410478438940684) (lf 15101305051) (lf 15101305051)) (node (lf 68727329235005) (lf 1004423677678944344) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 14698373275) (lf 878307492667850806) (lf 129749620490288) (lf 14698373275)) (node (lf 1663171) (lf 1080969471201902632) (lf 1663171) (lf 1663171)) (node (lf 6912794663) (lf 1004410480183771174) (lf 6912794663) (lf 6912794663)) (node (lf 3219847) (lf 1044909887320358920) (lf 3219847) (lf 3219847))) (node (node (lf 1368103) (lf 8855139796094808195088) (lf 972892974139195448) (lf 1368103)) (node (lf 129757137682628) (lf 9150593966940080570422) (lf 129757137682628) (lf 129757137682628)) (node (lf 16175194347) (lf 1004421476105519154) (lf 16175194347) (lf 16175194347)) (node (lf 3359035) (lf 9002677717688710758412) (lf 3359035) (lf 3359035)))) (node (node (node (lf 13624369291) (lf 3539313) (lf 7748524305053594992660) (lf 13624369291)) (node (lf 11216124835161333678120) (lf 1080959575597105176) (lf 1098999263142838352) (lf 11216124835161333678120)) (node (lf 119311441748167) (lf 122604673695752) (lf 119311441748167) (lf 119311441748167)) (node (lf 66528440393785) (lf 1004423676470984774) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 15944596496389) (lf 131954482479128) (lf 846774590507466800) (lf 15944596496389)) (node (lf 68723839311931) (lf 7896071240443822080028) (lf 68723839311931) (lf 68723839311931)) (node (lf 794719) (lf 1062926485121916940) (lf 794719) (lf 794719)) (node (lf 1056887) (lf 1062977062656868447) (lf 1056887) (lf 1056887))) (node (node (lf 6936696433977169445004) (lf 927848738507571264) (lf 97861904039986) (lf 6936696433977169445004)) (node (lf 5436399685) (lf 1117012562409111592) (lf 5436399685) (lf 5436399685)) (node (lf 8121032745) (lf 882810541734133802) (lf 8121032745) (lf 8121032745)) (node (lf 3375377) (lf 1062924286098341896) (lf 3375377) (lf 3375377))) (node (node (lf 126455515504774) (lf 7895990169053459496976) (lf 7969885255928744820796) (lf 126455515504774)) (node (lf 999912930287337614) (lf 8265069192104676802624) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 111225898279995991998988336) (lf 115461539381304) (lf 111225898279995991998988336) (lf 111225898279995991998988336)) (node (lf 3293509) (lf 891789696731381772) (lf 3293509) (lf 3293509)))))) (node (node (node (node (node (lf 155653) (lf 3424585) (lf 1098955282677432332) (lf 155653)) (node (lf 57727649128487) (lf 6863008529720864587792) (lf 972880879511273532) (lf 57727649128487)) (node (lf 7583965263) (lf 8265105220901695832128) (lf 7583965263) (lf 7583965263)) (node (lf 1153054011731837160) (lf 120952453587000) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 15944059559941) (lf 3309941) (lf 8117477200926966628372) (lf 15944059559941)) (node (lf 11289920813158002606098) (lf 981884780365135896) (lf 9003074078436385194076) (lf 11289920813158002606098)) (node (lf 9076798002144061571222) (lf 846751500964691976) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 113643749955258445950943320) (lf 1098987168514957382) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 1243008891927830532) (lf 878301993364799516) (lf 1062947375842476080) (lf 1243008891927830532)) (node (lf 12953559227) (lf 8043708243428550230044) (lf 12953559227) (lf 12953559227)) (node (lf 1827035) (lf 860278798225293332) (lf 1827035) (lf 1827035)) (node (lf 974959) (lf 1099008066416705644) (lf 974959) (lf 974959))) (node (node (lf 8117414157133615890572) (lf 1116999922857476160) (lf 7231970451485188653106) (lf 8117414157133615890572)) (node (lf 7047094343) (lf 1117024657037197352) (lf 7047094343) (lf 7047094343)) (node (lf 16108036326) (lf 945860936517435434) (lf 16108036326) (lf 16108036326)) (node (lf 3195157) (lf 846751502105542664) (lf 3195157) (lf 3195157)))) (node (node (node (lf 4630618117) (lf 3195219) (lf 765693303735009300) (lf 4630618117)) (node (lf 15772016811) (lf 8043708236831480463376) (lf 8707755023276515573828) (lf 15772016811)) (node (lf 12470512453668770955282) (lf 9150548944137946316878) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 16846332147) (lf 945860937725395004) (lf 16846332147) (lf 16846332147))) (node (node (lf 5301985295) (lf 3359103) (lf 91264834207782) (lf 5301985295)) (node (lf 1548437) (lf 981897974504865816) (lf 1548437) (lf 1548437)) (node (lf 136904298930391) (lf 1004421473286946824) (lf 136904298930391) (lf 136904298930391)) (node (lf 1153058410315186392) (lf 122609640030288) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 13745439023113) (lf 105557613084712) (lf 972880879511109680) (lf 13745439023113)) (node (lf 1564735) (lf 9298275991627431346204) (lf 1564735) (lf 1564735)) (node (lf 876645) (lf 1004411578487455764) (lf 876645) (lf 876645)) (node (lf 1958111) (lf 8117233999950018412552) (lf 1958111) (lf 1958111))) (node (node (lf 1237135) (lf 1117015865977405536) (lf 972880879511109688) (lf 1237135)) (node (lf 12101532535097922191368) (lf 8855364992568851546158) (lf 12101532535097922191368) (lf 12101532535097922191368)) (node (lf 16846250155) (lf 107758515421232) (lf 16846250155) (lf 16846250155)) (node (lf 3522847) (lf 7969885227341442498568) (lf 3522847) (lf 3522847)))) (node (node (node (lf 13356032135) (lf 3293533) (lf 8117369114535909539860) (lf 13356032135)) (node (lf 1433647) (lf 9298239956233342550032) (lf 1044943972181082182) (lf 1433647)) (node (lf 16443400389) (lf 9150593984532266614870) (lf 16443400389) (lf 16443400389)) (node (lf 1675407238955417700) (lf 945863686705791044) (lf 1675407238955417700) (lf 1675407238955417700))) (node (node (lf 44531361882121) (lf 79169333690384) (lf 990883183661285414) (lf 44531361882121)) (node (lf 35737953558569) (lf 1117024657037197336) (lf 35737953558569) (lf 35737953558569)) (node (lf 9224371956382669815962) (lf 105012756086796) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 16846250171) (lf 1004421478253002834) (lf 16846250171) (lf 16846250171))) (node (node (lf 3959644171) (lf 864786790262095907) (lf 1044943972181000240) (lf 3959644171)) (node (lf 106115624304800) (lf 1116992771199516712) (lf 106115624304800) (lf 106115624304800)) (node (lf 7852630117) (lf 1062972117538930708) (lf 7852630117) (lf 7852630117)) (node (lf 17249050849) (lf 6936741458422261956616) (lf 17249050849) (lf 17249050849))) (node (node (lf 6510092321) (lf 1008885487810838544) (lf 1098987168514752568) (lf 6510092321)) (node (lf 8634058124478159274122) (lf 8265006136212335362102) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16980517101) (lf 129757338239024) (lf 16980517101) (lf 16980517101)) (node (lf 3195187) (lf 8560262102494514708488) (lf 3195187) (lf 3195187)))) (node (node (node (lf 1138699) (lf 3178861) (lf 7748479269057321205780) (lf 1138699)) (node (lf 35737416622121) (lf 113254932480024) (lf 972892974139195472) (lf 35737416622121)) (node (lf 1098997070428668052) (lf 118760074371160) (lf 1098997070428668052) (lf 1098997070428668052)) (node (lf 7986667575) (lf 1099000917779185732) (lf 7986667575) (lf 7986667575))) (node (node (lf 5570224147) (lf 1135014318145765392) (lf 93463857528874) (lf 5570224147)) (node (lf 94905178124558541550665754) (lf 8264925057125391384604) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 14832853149) (lf 122604942393356) (lf 14832853149) (lf 14832853149)) (node (lf 114852675792889672121417788) (lf 1062968266563772504) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 51129237069845) (lf 1080971125167358006) (lf 1098993765584617520) (lf 51129237069845)) (node (lf 5839118407) (lf 1008919572671741992) (lf 5839118407) (lf 5839118407)) (node (lf 16040911047) (lf 1004421475300212774) (lf 16040911047) (lf 16040911047)) (node (lf 3318163) (lf 801715505831755784) (lf 3318163) (lf 3318163))) (node (node (lf 56628540203047) (lf 864770297587630096) (lf 1044956066809086008) (lf 56628540203047)) (node (lf 129757137633420) (lf 8265006138411358617658) (lf 129757137633420) (lf 129757137633420)) (node (lf 16040943791) (lf 1098983324385181746) (lf 16040943791) (lf 16040943791)) (node (lf 3350935) (lf 846753699786522636) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 155659) (lf 3244363) (lf 9002902897670079692812) (lf 155659)) (node (lf 31339370061833) (lf 9150404794865009737744) (lf 1098981670956695612) (lf 31339370061833)) (node (lf 62127843434513) (lf 8265123235300205346880) (lf 62127843434513) (lf 62127843434513)) (node (lf 140753663541480) (lf 129755190755384) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 1206980094371930116) (lf 3408249) (lf 990873288056635412) (lf 1206980094371930116)) (node (lf 16308953267) (lf 1135007169977434136) (lf 16308953267) (lf 16308953267)) (node (lf 6510288983) (lf 882780300131205128) (lf 6510288983) (lf 6510288983)) (node (lf 113643749955258445145505848) (lf 945866978798223434) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 1237015) (lf 963877533110681628) (lf 108856349229104) (lf 1237015)) (node (lf 12685107357) (lf 8043744272225569259548) (lf 12685107357) (lf 12685107357)) (node (lf 53332555800657) (lf 1004396185324437524) (lf 53332555800657) (lf 53332555800657)) (node (lf 2105595) (lf 6936606350433440595976) (lf 2105595) (lf 2105595))) (node (node (lf 188431) (lf 1080977173353726030) (lf 9002893911361545863218) (lf 188431)) (node (lf 7047012361) (lf 7084369475098456277038) (lf 7047012361) (lf 7047012361)) (node (lf 7449976939) (lf 1004423674591936554) (lf 7449976939) (lf 7449976939)) (node (lf 3375385) (lf 8560136001704948105224) (lf 3375385) (lf 3375385)))) (node (node (node (lf 2617319431) (lf 3342675) (lf 9002776801278559600660) (lf 2617319431)) (node (lf 1053944579064422538) (lf 9298086833846011674640) (lf 1062957271447371844) (lf 1053944579064422538)) (node (lf 16309248211) (lf 9150566958536455831630) (lf 16309248211) (lf 16309248211)) (node (lf 16577880243) (lf 1062954528037240892) (lf 16577880243) (lf 16577880243))) (node (node (lf 13892722831) (lf 3506559) (lf 1062940778772693030) (lf 13892722831)) (node (lf 134153036513428) (lf 1135020364117164056) (lf 134153036513428) (lf 134153036513428)) (node (lf 51133398278219) (lf 1044909887320743944) (lf 51133398278219) (lf 51133398278219)) (node (lf 8389615723) (lf 120952655151184) (lf 8389615723) (lf 8389615723))) (node (node (lf 48929945329673) (lf 119859854393384) (lf 1098981670956531760) (lf 48929945329673)) (node (lf 516143) (lf 927837185984806952) (lf 516143) (lf 516143)) (node (lf 942187) (lf 122605479264276) (lf 942187) (lf 942187)) (node (lf 8658067577) (lf 747672308692598792) (lf 8658067577) (lf 8658067577))) (node (node (lf 1826959) (lf 1135039060579942512) (lf 1098981670956531768) (lf 1826959)) (node (lf 58829979639883) (lf 9298140893534214635566) (lf 58829979639883) (lf 58829979639883)) (node (lf 68727060930667) (lf 122609103093808) (lf 68727060930667) (lf 68727060930667)) (node (lf 3309863) (lf 9002902895471056437256) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1677795335) (lf 3408225) (lf 909808493555810324) (lf 1677795335)) (node (lf 61026184060967) (lf 864776894657298456) (lf 9002983994349209714758) (lf 61026184060967)) (node (lf 16443482329) (lf 9150593986731289870426) (lf 16443482329) (lf 16443482329)) (node (lf 16980549875) (lf 1004421477313478724) (lf 16980549875) (lf 16980549875))) (node (node (lf 82209907429036952849072140) (lf 107212047712272) (lf 9003074048749571244070) (lf 82209907429036952849072140)) (node (lf 66524279136297) (lf 837755296490520604) (lf 66524279136297) (lf 66524279136297)) (node (lf 68725718605853) (lf 105012756152332) (lf 68725718605853) (lf 68725718605853)) (node (lf 68727732084845) (lf 1044957723190165586) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 10537361547) (lf 963877534318641198) (lf 972888576092618800) (lf 10537361547)) (node (lf 1597507) (lf 1080966172666970152) (lf 1597507) (lf 1597507)) (node (lf 7449944167) (lf 105014500917286) (lf 7449944167) (lf 7449944167)) (node (lf 17249018049) (lf 882780298319101960) (lf 17249018049) (lf 17249018049))) (node (node (lf 12953329809) (lf 702640709391581200) (lf 1098989367538040888) (lf 12953329809)) (node (lf 15906611403) (lf 8265069186607118663734) (lf 15906611403) (lf 15906611403)) (node (lf 1957999) (lf 122607492333618) (lf 1957999) (lf 1957999)) (node (lf 3326259) (lf 8707908112678497615880) (lf 3326259) (lf 3326259)))) (node (node (node (lf 5033271307) (lf 3309933) (lf 8707709960891962720276) (lf 5033271307)) (node (lf 62126769446959) (lf 131948911853592) (lf 1098993765584617552) (lf 62126769446959)) (node (lf 48934106587207) (lf 747672311309844488) (lf 48934106587207) (lf 48934106587207)) (node (lf 16712130743) (lf 122608834707526) (lf 16712130743) (lf 16712130743))) (node (node (lf 14161207443) (lf 107214597963800) (lf 7231970447087142141994) (lf 14161207443)) (node (lf 7010609527555859234970) (lf 7084369465202851627036) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 16980386013) (lf 972882532268441612) (lf 16980386013) (lf 16980386013)) (node (lf 141304224653533) (lf 1099000919121363032) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 51131384569877) (lf 927848738104918074) (lf 1098997064119550000) (lf 51131384569877)) (node (lf 118211393151111) (lf 981902372551442472) (lf 118211393151111) (lf 118211393151111)) (node (lf 9076870068535266164902) (lf 1098983323579875366) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3227913) (lf 891787497708126216) (lf 3227913) (lf 3227913))) (node (node (lf 88859811120682653817520134) (lf 1080943082922639376) (lf 1099005860212703288) (lf 88859811120682653817520134)) (node (lf 61028197556295) (lf 7896134307331279798330) (lf 61028197556295) (lf 61028197556295)) (node (lf 1974385) (lf 107764957872184) (lf 1974385) (lf 1974385)) (node (lf 3473729) (lf 990868890009862156) (lf 3473729) (lf 3473729))))) (node (node (node (node (lf 1597575) (lf 3440975) (lf 990868890010124300) (lf 1597575)) (node (lf 10920940896786378440712) (lf 7600923328666862616592) (lf 8707908141265799938108) (lf 10920940896786378440712)) (node (lf 62128917192721) (lf 9150593972437638709312) (lf 62128917192721) (lf 62128917192721)) (node (lf 8255348851) (lf 134155384815672) (lf 8255348851) (lf 8255348851))) (node (node (lf 1187981) (lf 3539321) (lf 9002956945263654748180) (lf 1187981)) (node (lf 133602945163411) (lf 927847081589604376) (lf 133602945163411) (lf 133602945163411)) (node (lf 5973401625) (lf 909832137216704520) (lf 5973401625) (lf 5973401625)) (node (lf 141303956283625) (lf 1004421477716131914) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 5838675991) (lf 1116999920441557020) (lf 118753161838640) (lf 5838675991)) (node (lf 12953559197) (lf 8265123215508996046876) (lf 12953559197) (lf 12953559197)) (node (lf 106390194929471084095471648) (lf 105013293023252) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 2105535) (lf 8117197971152999383048) (lf 2105535) (lf 2105535))) (node (node (lf 1319063) (lf 1008923977362178134) (lf 1098976173398556722) (lf 1319063)) (node (lf 7047159877) (lf 9297996778346138517550) (lf 7047159877) (lf 7047159877)) (node (lf 7181262891) (lf 1098983323848310826) (lf 7181262891) (lf 7181262891)) (node (lf 3391773) (lf 882780299124572168) (lf 3391773) (lf 3391773)))) (node (node (node (lf 9597689991) (lf 3359067) (lf 891794094777827348) (lf 9597689991)) (node (lf 12684976269) (lf 8265123208911926280208) (lf 8560280149878373056580) (lf 12684976269)) (node (lf 8929206034056095482002) (lf 9298167932724164952142) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 9224480056519836713138) (lf 891820491177246788) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 13892706439) (lf 107214061027363) (lf 91264834273318) (lf 13892706439)) (node (lf 65424767508531) (lf 1117010363385823256) (lf 65424767508531) (lf 65424767508531)) (node (lf 121510733439179) (lf 1099000913752653832) (lf 121510733439179) (lf 121510733439179)) (node (lf 8255135803) (lf 127558314950736) (lf 8255135803) (lf 8255135803))) (node (node (lf 84628054252200188107210772) (lf 131948912074792) (lf 972885277557686320) (lf 84628054252200188107210772)) (node (lf 1564847) (lf 1116988373152940072) (lf 1564847) (lf 1564847)) (node (lf 1892547) (lf 972858889748545556) (lf 1892547) (lf 1892547)) (node (lf 8658034801) (lf 747672310303211528) (lf 8658034801) (lf 8658034801))) (node (node (lf 2214830097) (lf 79167521751056) (lf 990899676335603768) (lf 2214830097)) (node (lf 12175328519691862294538) (lf 9298239972726016966702) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 1639378441600868458) (lf 115461539381296) (lf 1639378441600868458) (lf 1639378441600868458)) (node (lf 3244331) (lf 972852292208951304) (lf 3244331) (lf 3244331)))) (node (node (node (lf 2751602697) (lf 3514795) (lf 990873288056438804) (lf 2751602697)) (node (lf 91277957943850287122169870) (lf 1008892084880637976) (lf 8707908146763358076998) (lf 91277957943850287122169870)) (node (lf 16443449493) (lf 9298276025712291807322) (lf 16443449493) (lf 16443449493)) (node (lf 2040053) (lf 1044942878508122180) (lf 2040053) (lf 2040053))) (node (node (lf 79724123619464) (lf 878304191582781456) (lf 909820588183650346) (lf 79724123619464)) (node (lf 66524816023577) (lf 981870486713860124) (lf 66524816023577) (lf 66524816023577)) (node (lf 1567320846287716380) (lf 1004406080392364044) (lf 1567320846287716380) (lf 1567320846287716380)) (node (lf 70926889558077) (lf 1099000918718709842) (lf 70926889558077) (lf 70926889558077))) (node (node (lf 14698111123) (lf 1116999921649516590) (lf 118753162035248) (lf 14698111123)) (node (lf 680003) (lf 963875879145439272) (lf 680003) (lf 680003)) (node (lf 7449927719) (lf 105014500982822) (lf 7449927719) (lf 7449927719)) (node (lf 9482761497348356702400) (lf 945830694041813000) (lf 9482761497348356702400) (lf 9482761497348356702400))) (node (node (lf 319523) (lf 7600761199080276983824) (lf 127550328799288) (lf 319523)) (node (lf 14832672909) (lf 8265123229802647207990) (lf 14832672909) (lf 14832672909)) (node (lf 7449927759) (lf 1004411580500721714) (lf 7449927759) (lf 7449927759)) (node (lf 3522871) (lf 666609714423037964) (lf 3522871) (lf 3522871)))) (node (node (node (lf 5033517067) (lf 3457393) (lf 8117450179329202356244) (lf 5033517067)) (node (lf 62125695639569) (lf 864786790262095896) (lf 1098997064119550032) (lf 62125695639569)) (node (lf 65426781003799) (lf 1004396184519131144) (lf 65426781003799) (lf 65426781003799)) (node (lf 16577781943) (lf 972886377539240006) (lf 16577781943) (lf 16577781943))) (node (node (lf 7748434236364146507923) (lf 117660831105048) (lf 1062942977796210730) (lf 7748434236364146507923)) (node (lf 9224227823600260169882) (lf 8855274910680699322396) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 16980353181) (lf 1044912086343999500) (lf 16980353181) (lf 16980353181)) (node (lf 9445872513899808129212) (lf 1062972122370768988) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 85837127663781805736280076) (lf 1080971125435793466) (lf 1062977062656868400) (lf 85837127663781805736280076)) (node (lf 1035941177349128326) (lf 1135024762163740712) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 8121098345) (lf 105014769418282) (lf 8121098345) (lf 8121098345)) (node (lf 3260685) (lf 972852292208754696) (lf 3260685) (lf 3260685))) (node (node (lf 127005875298439) (lf 6862972500923845558288) (lf 8117450201319434911804) (lf 127005875298439)) (node (lf 100949364644899552838074382) (lf 9298276008120105762874) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 62129454063665) (lf 122609103093816) (lf 62129454063665) (lf 62129454063665)) (node (lf 3178821) (lf 9002812825677532119052) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 872488965) (lf 3211601) (lf 747678905225494548) (lf 872488965)) (node (lf 10994736874783047434250) (lf 8855301925681393827856) (lf 7748524331441874059332) (lf 10994736874783047434250)) (node (lf 50033618214931) (lf 9298276011418640646208) (lf 50033618214931) (lf 50033618214931)) (node (lf 7986896947) (lf 1004411581171810364) (lf 7986896947) (lf 7986896947))) (node (node (lf 3154255887) (lf 3391869) (lf 9003074038853966594068) (lf 3154255887)) (node (lf 16443220147) (lf 1080969471201902616) (lf 16443220147) (lf 16443220147)) (node (lf 66526963769369) (lf 122604673957896) (lf 66526963769369) (lf 66526963769369)) (node (lf 9445854497302812360920) (lf 1062972121162809418) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 14429642899) (lf 107214061027368) (lf 134148203675696) (lf 14429642899)) (node (lf 139101174472861) (lf 9150593952646429409308) (lf 139101174472861) (lf 139101174472861)) (node (lf 1013431976714764448) (lf 1004406080929234964) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 2056383) (lf 666607514862911496) (lf 2056383) (lf 2056383))) (node (node (lf 1269911) (lf 1008926176385433690) (lf 9003074055346641010738) (lf 1269911)) (node (lf 5973352457) (lf 8855301942174068244526) (lf 5973352457) (lf 5973352457)) (node (lf 15906726059) (lf 12818251824) (lf 15906726059) (lf 15906726059)) (node (lf 3359007) (lf 9002893888271801679880) (lf 3359007) (lf 3359007)))) (node (node (node (lf 11208351879) (lf 3178845) (lf 990873288056373268) (lf 11208351879)) (node (lf 1941693) (lf 8855446040869469945872) (lf 909835981749305414) (lf 1941693)) (node (lf 14564352149) (lf 8855419057754612645974) (lf 14564352149) (lf 14564352149)) (node (lf 13724936103172250681444) (lf 909834883244310596) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 26939175854093) (lf 119859854393379) (lf 1062940778772758566) (lf 26939175854093)) (node (lf 1107989974220161190) (lf 1135026961187029016) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 9224371956933029675210) (lf 860278797688422412) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 16980598971) (lf 134148203995216) (lf 16980598971) (lf 16980598971))) (node (node (lf 3959660571) (lf 136352529055784) (lf 1098986069003108400) (lf 3959660571)) (node (lf 70922862534705) (lf 927841584031383592) (lf 70922862534705) (lf 70922862534705)) (node (lf 133056612319426) (lf 1044916484390510612) (lf 133056612319426) (lf 133056612319426)) (node (lf 8657969217) (lf 8707610875103090622472) (lf 8657969217) (lf 8657969217))) (node (node (lf 4362346521) (lf 864770297587499024) (lf 108857020432440) (lf 4362346521)) (node (lf 13893197963) (lf 9297996782744185028662) (lf 13893197963) (lf 13893197963)) (node (lf 16175177963) (lf 122610042732592) (lf 16175177963) (lf 16175177963)) (node (lf 3359023) (lf 1098953083654373384) (lf 3359023) (lf 3359023)))) (node (node (node (lf 9664798854) (lf 3260771) (lf 7231970434992514236436) (lf 9664798854)) (node (lf 1071961176664260774) (lf 95660598951960) (lf 990902974870585418) (lf 1071961176664260774)) (node (lf 16443285653) (lf 9298276037806919712880) (lf 16443285653) (lf 16443285653)) (node (lf 8121147447) (lf 1062957271447494724) (lf 8121147447) (lf 8121147447))) (node (node (lf 1204243) (lf 981891930814890000) (lf 801734197529428010) (lf 1204243)) (node (lf 1531963) (lf 1134992876326158364) (lf 1531963) (lf 1531963)) (node (lf 1810651) (lf 1004411577950584844) (lf 1810651) (lf 1810651)) (node (lf 68726792364093) (lf 1044953873624399960) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 8043618171440365453450) (lf 927848737836482614) (lf 134148203872304) (lf 8043618171440365453450)) (node (lf 1728707) (lf 1116998268757737512) (lf 1728707) (lf 1728707)) (node (lf 16040927463) (lf 1004411579695415334) (lf 16040927463) (lf 16040927463)) (node (lf 3227907) (lf 1062924286098276360) (lf 3227907) (lf 3227907))) (node (node (lf 30239724216359) (lf 9297861653864642740240) (lf 990910671452045368) (lf 30239724216359)) (node (lf 120959836651660) (lf 9150666024534118629430) (lf 120959836651660) (lf 120959836651660)) (node (lf 16175194343) (lf 1004423675128807474) (lf 16175194343) (lf 16175194343)) (node (lf 3391803) (lf 747674507178983436) (lf 3391803) (lf 3391803)))) (node (node (node (lf 13624500363) (lf 3178869) (lf 7969885233938512265236) (lf 13624500363)) (node (lf 11216124826914795094032) (lf 1116988373152940056) (lf 1062977062656868432) (lf 11216124826914795094032)) (node (lf 135804250415303) (lf 860285394489851912) (lf 135804250415303) (lf 135804250415303)) (node (lf 66528306077785) (lf 1044943978019749958) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 10182728842672787832836) (lf 136352529055768) (lf 97861903990832) (lf 10182728842672787832836)) (node (lf 68723570860061) (lf 8265006121918684200988) (lf 68723570860061) (lf 68723570860061)) (node (lf 778331) (lf 1062972117002059788) (lf 778331) (lf 778331)) (node (lf 1056879) (lf 1062977070374420584) (lf 1056879) (lf 1056879))) (node (node (lf 8117288054694580748428) (lf 963877535526600768) (lf 972875381952938034) (lf 8117288054694580748428)) (node (lf 5973270597) (lf 1135026961187029032) (lf 5973270597) (lf 5973270597)) (node (lf 108807751488355205487820840) (lf 1004410480452206634) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3457297) (lf 1098953083654176776) (lf 3457297) (lf 3457297))) (node (node (lf 126456052375686) (lf 8264925050528321617936) (lf 8560181066288524214332) (lf 126456052375686)) (node (lf 1071978770998050958) (lf 8855365002464456196160) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 111225898279995991730552880) (lf 122609640030264) (lf 111225898279995991730552880) (lf 111225898279995991730552880)) (node (lf 3342661) (lf 76971183112204) (lf 3342661) (lf 3342661)))))) (node (node (node (node (node (lf 286725) (lf 3457353) (lf 846753701128798220) (lf 286725)) (node (lf 31338833174537) (lf 7084369458605781860368) (lf 990895278289190972) (lf 31338833174537)) (node (lf 5436465169) (lf 8855401031261475225664) (lf 5436465169) (lf 5436465169)) (node (lf 1153054011731837160) (lf 120952655151160) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 1206973497100812292) (lf 3342709) (lf 9002920916466635718676) (lf 1206973497100812292)) (node (lf 11289920815357025861650) (lf 1008906378532012056) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 9076798002144061472918) (lf 860290892048072712) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 113643749955258445950943288) (lf 1099000917913403462) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 10537312403) (lf 878304192388087836) (lf 1098976173398310960) (lf 10537312403)) (node (lf 1548475) (lf 8265069172313467502620) (lf 1548475) (lf 1548475)) (node (lf 1827031) (lf 747678908379611156) (lf 1827031) (lf 1827031)) (node (lf 974943) (lf 5460866824533992112136) (lf 974943) (lf 974943))) (node (node (lf 270363) (lf 1135014321366990912) (lf 7305757427780161077298) (lf 270363)) (node (lf 5436399625) (lf 1135039055815114792) (lf 5436399625) (lf 5436399625)) (node (lf 16644907238) (lf 1004418177033715754) (lf 16644907238) (lf 16644907238)) (node (lf 3277077) (lf 7748479262460251439112) (lf 3277077) (lf 3277077)))) (node (node (node (lf 4630683653) (lf 3227987) (lf 765693304271880212) (lf 4630683653)) (node (lf 12550758539) (lf 8265069165716397735952) (lf 9002902928456405270596) (lf 12550758539)) (node (lf 14698602707) (lf 9298122896727891165262) (lf 14698602707) (lf 14698602707)) (node (lf 16443662547) (lf 972882535489667132) (lf 16443662547) (lf 16443662547))) (node (node (lf 9731956875) (lf 3383707) (lf 972868784883105830) (lf 9731956875)) (node (lf 2007229) (lf 1008919572671741976) (lf 2007229) (lf 2007229)) (node (lf 16711950553) (lf 990866691188293640) (lf 16711950553) (lf 16711950553)) (node (lf 1153058410180968664) (lf 118753631862864) (lf 1153058410180968664) (lf 1153058410180968664))) (node (node (lf 31337759301653) (lf 107215269134376) (lf 990895278289027120) (lf 31337759301653)) (node (lf 532543) (lf 819750793317302312) (lf 532543) (lf 532543)) (node (lf 942181) (lf 909808494965243924) (lf 942181) (lf 942181)) (node (lf 1958079) (lf 8559955857719852957704) (lf 1958079) (lf 1958079))) (node (node (lf 1564823) (lf 1135030264486920288) (lf 990895278289027128) (lf 1564823)) (node (lf 12101532535098593296392) (lf 8265105211006091182126) (lf 12101532535098593296392) (lf 12101532535098593296392)) (node (lf 15772246187) (lf 122608700391472) (lf 15772246187) (lf 15772246187)) (node (lf 3162407) (lf 8117459179931387346952) (lf 3162407) (lf 3162407)))) (node (node (node (lf 7305658333200028598407) (lf 3342685) (lf 9002812830075578630164) (lf 7305658333200028598407)) (node (lf 26941189349415) (lf 85764591550488) (lf 1062958370958999622) (lf 26941189349415)) (node (lf 14161584277) (lf 9298167937122211463254) (lf 14161584277) (lf 14161584277)) (node (lf 1675407239156768868) (lf 945863680263340100) (lf 1675407239156768868) (lf 1675407239156768868))) (node (node (lf 44533509398541) (lf 107212047581200) (lf 1044926379995037734) (lf 44533509398541)) (node (lf 35737953558553) (lf 1135043453861691416) (lf 35737953558553) (lf 35737953558553)) (node (lf 1810525) (lf 122604942131212) (lf 1810525) (lf 1810525)) (node (lf 16846119099) (lf 990907373118521426) (lf 16846119099) (lf 16846119099))) (node (node (lf 6107127819) (lf 864786790463569966) (lf 1062958370958917680) (lf 6107127819)) (node (lf 140750441922748) (lf 1135007169977434152) (lf 140750441922748) (lf 140750441922748)) (node (lf 7315693637) (lf 1098959680724262932) (lf 7315693637) (lf 7315693637)) (node (lf 17249050817) (lf 801715503818473480) (lf 17249050817) (lf 17249050817))) (node (node (lf 10805813393) (lf 1080943082922508304) (lf 111056043720760) (lf 10805813393)) (node (lf 14832722117) (lf 8855301946572114755638) (lf 14832722117) (lf 14832722117)) (node (lf 16980517101) (lf 134153237332016) (lf 16980517101) (lf 16980517101)) (node (lf 3227955) (lf 9002983960264349253640) (lf 3227955) (lf 3227955)))) (node (node (node (lf 1006739467) (lf 3195245) (lf 7969840197942238478356) (lf 1006739467)) (node (lf 26941189333009) (lf 117653515862040) (lf 990907372917112912) (lf 26941189333009)) (node (lf 1098999269451923604) (lf 127558314950719) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 16712130803) (lf 1004413780866187334) (lf 16712130803) (lf 16712130803))) (node (node (lf 5570453523) (lf 107212852920344) (lf 972870983906426922) (lf 5570453523)) (node (lf 94905178124558541550600218) (lf 8855220867485170778140) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1843421) (lf 945860934504169484) (lf 1843421) (lf 1843421)) (node (lf 114852675792886373586534460) (lf 1062972122102333528) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 18143888187405) (lf 1116999922186387510) (lf 990910671452045360) (lf 18143888187405)) (node (lf 47834057990151) (lf 1080977167783411752) (lf 47834057990151) (lf 47834057990151)) (node (lf 16040911015) (lf 1004423674323501094) (lf 16040911015) (lf 16040911015)) (node (lf 3326211) (lf 9002812823478508863496) (lf 3326211) (lf 3326211))) (node (node (lf 56628003266567) (lf 927820693310341136) (lf 1062970465587003448) (lf 56628003266567)) (node (lf 1695823) (lf 8855301948771138011194) (lf 1695823) (lf 1695823)) (node (lf 16040911055) (lf 1099000916571226162) (lf 16040911055) (lf 16040911055)) (node (lf 3375425) (lf 882782497342357516) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3260747) (lf 909804095912099852) (lf 77978150488493595035746308)) (node (lf 57728186064937) (lf 7084387473004291375120) (lf 8117513251714218213436) (lf 57728186064937)) (node (lf 7584096337) (lf 9150566950839874437184) (lf 7584096337) (lf 7584096337)) (node (lf 140753663525096) (lf 129749620613176) (lf 140753663525096) (lf 140753663525096))) (node (node (lf 1155211) (lf 3424633) (lf 1062930883168305172) (lf 1155211)) (node (lf 12550824083) (lf 864793387331960856) (lf 12550824083) (lf 12550824083)) (node (lf 66526963769431) (lf 1004410478170505224) (lf 66526963769431) (lf 66526963769431)) (node (lf 113643749955257345633878072) (lf 1004418179181199434) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 1677910035) (lf 981891931620196380) (lf 111055640920112) (lf 1677910035)) (node (lf 16980091067) (lf 8265105201110486532124) (lf 16980091067) (lf 16980091067)) (node (lf 106390194929471084095537232) (lf 105013292957716) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (node (lf 2105591) (lf 7305541231908302716936) (lf 2105591) (lf 2105591))) (node (node (lf 778263) (lf 1117005970372755534) (lf 9002902918560800620594) (lf 778263)) (node (lf 5973352517) (lf 8855256906177794457646) (lf 5973352517) (lf 5973352517)) (node (lf 8255283307) (lf 1044940128319766570) (lf 8255283307) (lf 8255283307)) (node (lf 3424537) (lf 8707709954294892953608) (lf 3424537) (lf 3424537)))) (node (node (node (lf 4764803079) (lf 3359063) (lf 81367618945044) (lf 4764803079)) (node (lf 1548459) (lf 8043744265628499492880) (lf 1098986069003206724) (lf 1548459)) (node (lf 14698569875) (lf 9298140911126400680014) (lf 14698569875) (lf 14698569875)) (node (lf 16846315731) (lf 1062972120223285308) (lf 16846315731) (lf 16846315731))) (node (node (lf 11745222795) (lf 3539327) (lf 9002812839971183280166) (lf 11745222795)) (node (lf 1499191) (lf 981902372551442456) (lf 1499191) (lf 1499191)) (node (lf 67626072694859) (lf 1044957718224109576) (lf 67626072694859) (lf 67626072694859)) (node (lf 8389615707) (lf 122610311200848) (lf 8389615707) (lf 8389615707))) (node (node (lf 48932092846101) (lf 123151745089571) (lf 891820483057057840) (lf 48932092846101)) (node (lf 1581247) (lf 963865983540641832) (lf 1581247) (lf 1581247)) (node (lf 106994141370981130044981282) (lf 945837291984273428) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 8658067569) (lf 6936723444023752441864) (lf 8658067569) (lf 8658067569))) (node (node (lf 8191210140627507527822) (lf 1135043453861691459) (lf 891820483057057848) (lf 8191210140627507527822)) (node (lf 12175328519692063694914) (lf 8855446057362144362542) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 68727060930661) (lf 12818448432) (lf 68727060930661) (lf 68727060930661)) (node (lf 3424553) (lf 909801896888844296) (lf 3424553) (lf 3424553)))) (node (node (node (lf 13745036271621) (lf 3440993) (lf 81369229623316) (lf 13745036271621)) (node (lf 25841409253391) (lf 927827290380009496) (lf 8560280150977884684358) (lf 25841409253391)) (node (lf 14832836757) (lf 9298167939321234718810) (lf 14832836757) (lf 14832836757)) (node (lf 2007283) (lf 990899676335603775) (lf 2007283) (lf 2007283))) (node (node (lf 82209907429036952849072136) (lf 783705504496336912) (lf 93462246850602) (lf 82209907429036952849072136)) (node (lf 66524279136281) (lf 864776894657396764) (lf 66524279136281) (lf 66524279136281)) (node (lf 68725987057693) (lf 122604942196748) (lf 68725987057693) (lf 68725987057693)) (node (lf 68727732019261) (lf 1062964968028889170) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 12550643867) (lf 981891932828155950) (lf 1062960569982206000) (lf 12550643867)) (node (lf 565315) (lf 1116994970222805032) (lf 565315) (lf 565315)) (node (lf 7047274567) (lf 122606686961702) (lf 7047274567) (lf 7047274567)) (node (lf 17248952545) (lf 891787497708060680) (lf 17248952545) (lf 17248952545))) (node (node (lf 15100813457) (lf 6420169578360718196752) (lf 115454224498744) (lf 15100813457)) (node (lf 14832722061) (lf 8855364996966898057270) (lf 14832722061) (lf 14832722061)) (node (lf 7584211023) (lf 1004406082942500914) (lf 7584211023) (lf 7584211023)) (node (lf 3359031) (lf 9003056017858387312648) (lf 3359031) (lf 3359031)))) (node (node (node (lf 2885804043) (lf 3342701) (lf 9002857866071852417044) (lf 2885804043)) (node (lf 62125695688721) (lf 136347495235608) (lf 990910671452045392) (lf 62125695688721)) (node (lf 65426915254355) (lf 1004393985495842824) (lf 65426915254355) (lf 65426915254355)) (node (lf 16577880279) (lf 945864779774967878) (lf 16577880279) (lf 16577880279))) (node (node (lf 12013756563) (lf 107214866432024) (lf 846770193803214890) (lf 12013756563)) (node (lf 9224227824150620029098) (lf 9150404801462079504412) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 15101304989) (lf 972854491702034444) (lf 15101304989) (lf 15101304989)) (node (lf 9445872513900345131228) (lf 1044956066809110620) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 51131384569869) (lf 963877535123947578) (lf 1044956066809086000) (lf 51131384569869)) (node (lf 127007486173319) (lf 1008923970718318632) (lf 127007486173319) (lf 127007486173319)) (node (lf 1908841) (lf 1099000915765919782) (lf 1908841) (lf 1908841)) (node (lf 3178765) (lf 909801896486043656) (lf 3178765) (lf 3178765))) (node (node (lf 100617059360903) (lf 1116971880478474256) (lf 1099008059235991608) (lf 100617059360903)) (node (lf 43435743043599) (lf 8265123232001670463546) (lf 43435743043599) (lf 43435743043599)) (node (lf 62129722695761) (lf 107758515421240) (lf 62129722695761) (lf 62129722695761)) (node (lf 3506497) (lf 1044912086343614476) (lf 3506497) (lf 3506497))))) (node (node (node (node (lf 1204363) (lf 3457359) (lf 1044912086343876620) (lf 1204363)) (node (lf 1400875) (lf 7896071233846752313360) (lf 9003056046445689634876) (lf 1400875)) (node (lf 12396716473473078771728) (lf 9298167925027583557696) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 7852679251) (lf 882810542942093372) (lf 7852679251) (lf 7852679251))) (node (node (lf 1286285) (lf 3187075) (lf 9002983966861419020308) (lf 1286285)) (node (lf 133603213598867) (lf 963875879145439256) (lf 133603213598867) (lf 133603213598867)) (node (lf 66526426882073) (lf 1004413776705437704) (lf 66526426882073) (lf 66526426882073)) (node (lf 141303956283609) (lf 990902975072010314) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 3691175955) (lf 1135014318951071772) (lf 120952453529648) (lf 3691175955)) (node (lf 16980123837) (lf 8855419025868775440412) (lf 16980123837) (lf 16980123837)) (node (lf 106390194929471083827036192) (lf 122605479067668) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (node (lf 2056439) (lf 8559919828922833928200) (lf 2056439) (lf 2056439))) (node (node (lf 1319055) (lf 1080981571400237142) (lf 9002983983354093436978) (lf 1319055)) (node (lf 5973254153) (lf 7600923345159537033262) (lf 5973254153) (lf 5973254153)) (node (lf 16040960235) (lf 1099000916034355242) (lf 16040960235) (lf 16040960235)) (node (lf 3473693) (lf 7969876220142187741192) (lf 3473693) (lf 3473693)))) (node (node (node (lf 10134560903) (lf 3391835) (lf 81369229557780) (lf 10134560903)) (node (lf 15906349227) (lf 8855419019271705673744) (lf 8707854102468317904964) (lf 15906349227)) (node (lf 14832836819) (lf 9150666037728258162766) (lf 14832836819) (lf 14832836819)) (node (lf 2007157) (lf 891820484734795844) (lf 2007157) (lf 2007157))) (node (node (lf 13892968591) (lf 107214597963811) (lf 972868784883171366) (lf 13892968591)) (node (lf 93696104730989123407855638) (lf 1135024762163740696) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 138003542139083) (lf 860268902083624972) (lf 138003542139083) (lf 138003542139083)) (node (lf 16980599027) (lf 129755190755408) (lf 16980599027) (lf 16980599027))) (node (node (lf 84628054252200188107210760) (lf 131954482479144) (lf 990899676335603760) (lf 84628054252200188107210760)) (node (lf 1581121) (lf 1135002771930857512) (lf 1581121) (lf 1581121)) (node (lf 1990891) (lf 1004421474092253204) (lf 1990891) (lf 1990891)) (node (lf 8658034785) (lf 7969741112153366380552) (lf 8658034785) (lf 8658034785))) (node (node (lf 4362346525) (lf 783705503086870544) (lf 1044942872669356088) (lf 4362346525)) (node (lf 99740291233317385788735498) (lf 7084387493895012302902) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1639378441399517284) (lf 122609640030256) (lf 1639378441399517284) (lf 1639378441399517284)) (node (lf 3260715) (lf 990866690986868744) (lf 3260715) (lf 3260715)))) (node (node (node (lf 2751668233) (lf 3539297) (lf 1044916484390191124) (lf 2751668233)) (node (lf 91277957943850287122137102) (lf 1080949679992307736) (lf 9003056051943247773766) (lf 91277957943850287122137102)) (node (lf 16443482309) (lf 9150666047623862812768) (lf 16443482309) (lf 16443482309)) (node (lf 2072821) (lf 1044942872669577284) (lf 2072821) (lf 2072821))) (node (node (lf 87970662170764) (lf 878307490117713936) (lf 972870983906361386) (lf 87970662170764)) (node (lf 66524279021593) (lf 1008892084880736284) (lf 66524279021593) (lf 66524279021593)) (node (lf 1567320846489067548) (lf 882810539720867852) (lf 1567320846489067548) (lf 1567320846489067548)) (node (lf 68727329366109) (lf 990910678095855704) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 12550627467) (lf 1135014320159031342) (lf 120952453726256) (lf 12550627467)) (node (lf 1614019) (lf 981890277923356712) (lf 1614019) (lf 1614019)) (node (lf 7986798663) (lf 122606687027238) (lf 7986798663) (lf 7986798663)) (node (lf 3162371) (lf 972852292208689160) (lf 3162371) (lf 3162371))) (node (node (lf 352291) (lf 8043483056850111528976) (lf 129749620490296) (lf 352291)) (node (lf 15906414733) (lf 9298140897932261146678) (lf 15906414733) (lf 15906414733)) (node (lf 7449927727) (lf 105015306485810) (lf 7449927727) (lf 7449927727)) (node (lf 3178809) (lf 6936642381429482881036) (lf 3178809) (lf 3178809)))) (node (node (node (lf 9597722763) (lf 3482023) (lf 9002893894868871446548) (lf 9597722763)) (node (lf 62126769446929) (lf 963865983540641816) (lf 1044956066809086032) (lf 62126769446929)) (node (lf 103367511432038939215151126) (lf 105012487651336) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16577650871) (lf 1004421477447696454) (lf 16577650871) (lf 16577650871))) (node (node (lf 1220629) (lf 119859854393368) (lf 1098971775352045610) (lf 1220629)) (node (lf 1548349) (lf 9150422815860589019164) (lf 1548349) (lf 1548349)) (node (lf 16980353181) (lf 1044957718492545036) (lf 16980353181) (lf 16980353181)) (node (lf 9335178535360133824700) (lf 1098999263142862940) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 121506572230805) (lf 1116999922454822970) (lf 1099005860212703280) (lf 121506572230805)) (node (lf 1035945575395639430) (lf 1008926169741606952) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 66528037642281) (lf 122606955462698) (lf 66528037642281) (lf 66528037642281)) (node (lf 3293453) (lf 990866690986672136) (lf 3293453) (lf 3293453))) (node (node (lf 100067236438150) (lf 7084333429808762830864) (lf 8560172059089269456956) (lf 100067236438150)) (node (lf 113813078204559) (lf 7896134310629814681664) (lf 113813078204559) (lf 113813078204559)) (node (lf 111225898279995991999184976) (lf 12818448440) (lf 111225898279995991999184976) (lf 111225898279995991999184976)) (node (lf 3227973) (lf 846753699786588172) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 1409359877) (lf 3244369) (lf 747678905762365460) (lf 1409359877)) (node (lf 10994736881380117200906) (lf 9150449830861283524624) (lf 7969885260326791331908) (lf 10994736881380117200906)) (node (lf 12470512453668972421186) (lf 8043744299713359953998) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 8255332403) (lf 105015977574460) (lf 8255332403) (lf 8255332403))) (node (node (lf 5301739535) (lf 3416479) (lf 91263223595046) (lf 5301739535)) (node (lf 1466517) (lf 1116998268757737496) (lf 1466517) (lf 1466517)) (node (lf 8120901657) (lf 1004418174752014344) (lf 8120901657) (lf 8120901657)) (node (lf 1153058410315284712) (lf 1098989367538212938) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 12282159239) (lf 107214597963816) (lf 882808885621522480) (lf 12282159239)) (node (lf 1548445) (lf 9298167905236374257692) (lf 1548445) (lf 1548445)) (node (lf 9445746397716005191840) (lf 882810540257738772) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 2023663) (lf 666607515399782408) (lf 2023663) (lf 2023663))) (node (node (lf 1269903) (lf 1117012567442522202) (lf 882808885621522488) (lf 1269903)) (node (lf 7047094281) (lf 9150449847353957941294) (lf 7047094281) (lf 7047094281)) (node (lf 16040943819) (lf 105015977410608) (lf 16040943819) (lf 16040943819)) (node (lf 3408159) (lf 7453376393276635529224) (lf 3408159) (lf 3408159)))) (node (node (node (lf 13355835527) (lf 3195229) (lf 1044916484390125588) (lf 13355835527)) (node (lf 1941645) (lf 9150593946049359642640) (lf 945864778902536262) (lf 1941645)) (node (lf 14832787653) (lf 9150566962934502342742) (lf 14832787653) (lf 14832787653)) (node (lf 13724936103172250681444) (lf 1004413780731969604) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 44531361898509) (lf 123158389325859) (lf 846767994779959334) (lf 44531361898509)) (node (lf 1107989974220161174) (lf 1080987063388209176) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 8191345281055680184474) (lf 860280996711710732) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 16846315739) (lf 134155384815696) (lf 16846315739) (lf 16846315739))) (node (node (lf 6107144219) (lf 138551552344104) (lf 108857020432432) (lf 6107144219)) (node (lf 96718788228421268288241696) (lf 963870381587218472) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 7315726437) (lf 1044957719029415956) (lf 7315726437) (lf 7315726437)) (node (lf 8657838145) (lf 9002758780282980319240) (lf 8657838145) (lf 8657838145))) (node (node (lf 6509830169) (lf 927820693310210064) (lf 972886377069330488) (lf 6509830169)) (node (lf 15772377291) (lf 7600923349557583544374) (lf 15772377291) (lf 15772377291)) (node (lf 16980484331) (lf 120959097602096) (lf 16980484331) (lf 16980484331)) (node (lf 3211569) (lf 8560235080896750436360) (lf 3211569) (lf 3211569)))) (node (node (node (lf 9664798854) (lf 3309923) (lf 7305757411287486660628) (lf 9664798854)) (node (lf 1071961176664260750) (lf 100059182333976) (lf 1044946171204337738) (lf 1071961176664260750)) (node (lf 1098999269854691524) (lf 105014501302310) (lf 1098999269854691524) (lf 1098999269854691524)) (node (lf 7986896951) (lf 1062972120760156228) (lf 7986896951) (lf 7986896951))) (node (node (lf 1812111379) (lf 1008913528579162128) (lf 9002812842170206535722) (lf 1812111379)) (node (lf 33539064487979) (lf 6862972507520915324956) (lf 33539064487979) (lf 33539064487979)) (node (lf 16980353243) (lf 909804096918732812) (lf 16980353243) (lf 16980353243)) (node (lf 114852675792889672658419804) (lf 1044953867785855064) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 1286173) (lf 963877534855512118) (lf 972892974139195440) (lf 1286173)) (node (lf 1613893) (lf 1135012667535654952) (lf 1613893) (lf 1613893)) (node (lf 16577798375) (lf 91265841102886) (lf 16577798375) (lf 16577798375)) (node (lf 3260675) (lf 1098953083654111240) (lf 3260675) (lf 3260675))) (node (node (lf 30239321546759) (lf 783705503087001616) (lf 1044953867785797688) (lf 30239321546759)) (node (lf 129755929673868) (lf 9298276005921082507318) (lf 129755929673868) (lf 129755929673868)) (node (lf 16175194319) (lf 1044957721042681906) (lf 16175194319) (lf 16175194319)) (node (lf 3506491) (lf 747674509326467084) (lf 3506491) (lf 3506491)))) (node (node (node (lf 7453250302387237781643) (lf 3195253) (lf 8117459186528457113620) (lf 7453250302387237781643)) (node (lf 11216124835161333628944) (lf 864791188308672536) (lf 1099005860212703312) (lf 11216124835161333628944)) (node (lf 119311441649815) (lf 1004400582565707784) (lf 119311441649815) (lf 119311441649815)) (node (lf 66528306077753) (lf 1044943972181205062) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 1243008891927830546) (lf 138551552344088) (lf 972875381952888880) (lf 1243008891927830546)) (node (lf 68723839311901) (lf 8855301932278463594524) (lf 68723839311901) (lf 68723839311901)) (node (lf 778327) (lf 1098983321835044876) (lf 778327) (lf 778327)) (node (lf 1056863) (lf 1099005867393450088) (lf 1056863) (lf 1056863))) (node (node (lf 8117414157133615939732) (lf 981891934036115520) (lf 990889780730855474) (lf 8117414157133615939732)) (node (lf 7047012421) (lf 1080987063388209192) (lf 7047012421) (lf 7047012421)) (node (lf 136905372803303) (lf 1004413778987139114) (lf 136905372803303) (lf 136905372803303)) (node (lf 3490065) (lf 7231970428395444469768) (lf 3490065) (lf 3490065))) (node (node (lf 1035927981531652230) (lf 8855220860888101011472) (lf 8707755018878469062716) (lf 1035927981531652230)) (node (lf 1071978770998018190) (lf 9150512907644345892928) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 111225898279994892218925104) (lf 118760074313784) (lf 111225898279994892218925104) (lf 111225898279994892218925104)) (node (lf 3162439) (lf 972854491232010252) (lf 3162439) (lf 3162439)))))) (node (node (node (node (node (lf 548869) (lf 3162443) (lf 882782498147827724) (lf 548869)) (node (lf 57728185999399) (lf 8264961079325340647440) (lf 1044938474622943292) (lf 57728185999399)) (node (lf 62128917192783) (lf 9150548936441364922432) (lf 62128917192783) (lf 62128917192783)) (node (lf 132507124990184) (lf 127550328922168) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 1206980094371930122) (lf 3252619) (lf 945837291111841812) (lf 1206980094371930122)) (node (lf 12550856883) (lf 1080963973643681816) (lf 12550856883) (lf 12550856883)) (node (lf 9076798001593970114710) (lf 1004406080123928584) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 113643749955258445950812216) (lf 111057050402890) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 1220755) (lf 878307490923020316) (lf 103358120001584) (lf 1220755)) (node (lf 12685107357) (lf 8855364982673246896156) (lf 12685107357) (lf 12685107357)) (node (lf 1827023) (lf 1004393986301149204) (lf 1827023) (lf 1827023)) (node (lf 909375) (lf 630578717843881992) (lf 909375) (lf 909375))) (node (node (lf 778273) (lf 963883583041880142) (lf 846774591849726002) (lf 778273)) (node (lf 7047159879) (lf 1135043453861691432) (lf 7047159879) (lf 7047159879)) (node (lf 16644964585) (lf 972882534281707562) (lf 16644964585) (lf 16644964585)) (node (lf 3293461) (lf 7969840191345168711688) (lf 3293461) (lf 3293461)))) (node (node (node (lf 1105927) (lf 3277139) (lf 765693305882492948) (lf 1105927)) (node (lf 15772115115) (lf 8855364976076177129488) (lf 972885277557784644) (lf 15772115115)) (node (lf 16309215443) (lf 8265123242996786741326) (lf 16309215443) (lf 16309215443)) (node (lf 16443662515) (lf 1004421476776607804) (lf 16443662515) (lf 16443662515))) (node (node (lf 9731956871) (lf 3408255) (lf 990883183661023270) (lf 9731956871)) (node (lf 16443220117) (lf 1080977167783411736) (lf 16443220117) (lf 16443220117)) (node (lf 136354476007638) (lf 1004423672310235144) (lf 136354476007638) (lf 136354476007638)) (node (lf 2056315) (lf 122610042732624) (lf 2056315) (lf 2056315))) (node (node (lf 31338296188949) (lf 113262784528424) (lf 1044938474622779440) (lf 31338296188949)) (node (lf 516155) (lf 837765192095219752) (lf 516155) (lf 516155)) (node (lf 876647) (lf 1004413777510744084) (lf 876647) (lf 876647)) (node (lf 9445859000902036996286) (lf 9002677715489687502856) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 1826967) (lf 1117024657037197347) (lf 1044938474622779448) (lf 1826967)) (node (lf 12101532535098593280008) (lf 9150548926545760272430) (lf 12101532535098593280008) (lf 12101532535098593280008)) (node (lf 9224444023324234301610) (lf 122608834625584) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3211559) (lf 8560181037701221892104) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1122313) (lf 3318163) (lf 846758097833099284) (lf 1122313)) (node (lf 26941189349391) (lf 819740897712504856) (lf 1098987168514834502) (lf 26941189349391)) (node (lf 16443400341) (lf 9150666042126304673878) (lf 16443400341) (lf 16443400341)) (node (lf 16712114419) (lf 1004418178778546244) (lf 16712114419) (lf 16712114419))) (node (node (lf 44533509398537) (lf 878287698908119056) (lf 1062940778772955174) (lf 44533509398537)) (node (lf 66524816023607) (lf 783712100156768284) (lf 66524816023607) (lf 66524816023607)) (node (lf 68725987057755) (lf 860285394758287372) (lf 68725987057755) (lf 68725987057755)) (node (lf 9298289549712696230074) (lf 1004423677276291154) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 6107389979) (lf 878307492130979886) (lf 1098987168514752560) (lf 6107389979)) (node (lf 1153027620231151776) (lf 864793387331960872) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 7852564549) (lf 1099000914557960212) (lf 7852564549) (lf 7852564549)) (node (lf 17249018097) (lf 74770549178376) (lf 17249018097) (lf 17249018097))) (node (node (lf 12953329821) (lf 1116971880478343184) (lf 972888576092618808) (lf 12953329821)) (node (lf 15906463941) (lf 9150449851752004452406) (lf 15906463941) (lf 15906463941)) (node (lf 1974509) (lf 134148203995184) (lf 1974509) (lf 1974509)) (node (lf 3277107) (lf 8560280116893024223240) (lf 3277107) (lf 3277107)))) (node (node (node (lf 1812045835) (lf 3244397) (lf 8117414150532183326740) (lf 1812045835)) (node (lf 62125695688745) (lf 119852807553048) (lf 1044950569250865232) (lf 62125695688745)) (node (lf 1098999269854576788) (lf 1004379691844468744) (lf 1098999269854576788) (lf 1098999269854576788)) (node (lf 16712130791) (lf 108864469598278) (lf 16712130791) (lf 16712130791))) (node (node (lf 12013707411) (lf 13086556184) (lf 990885382684344362) (lf 12013707411)) (node (lf 103916399648939) (lf 9297942725255005323292) (lf 103916399648939) (lf 103916399648939)) (node (lf 16980386013) (lf 945832893937762316) (lf 16980386013) (lf 16980386013)) (node (lf 139105067180253) (lf 1098997069152944216) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 33537050976269) (lf 1135014320695902262) (lf 1044953867785797680) (lf 33537050976269)) (node (lf 98531217821735768159698950) (lf 1117005965339246632) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16577781927) (lf 1044957720237375526) (lf 16577781927) (lf 16577781927)) (node (lf 3350935) (lf 846751500763332616) (lf 3350935) (lf 3350935))) (node (node (lf 56628540137479) (lf 963849490866176016) (lf 1098999263142838328) (lf 56628540137479)) (node (lf 44535523139655) (lf 9150449853951027707962) (lf 44535523139655) (lf 44535523139655)) (node (lf 16040911023) (lf 105015977410616) (lf 16040911023) (lf 16040911023)) (node (lf 3408193) (lf 76971183046668) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 1138823) (lf 3293515) (lf 945832893065330700) (lf 1138823)) (node (lf 57727649128457) (lf 8855274904083629555728) (lf 8560262131081817030716) (lf 57727649128457)) (node (lf 6510223377) (lf 9298140903429819285568) (lf 6510223377) (lf 6510223377)) (node (lf 1990771) (lf 129757338239032) (lf 1990771) (lf 1990771))) (node (node (lf 10537279629) (lf 3449251) (lf 1098959680724140052) (lf 10537279629)) (node (lf 16308986035) (lf 1008908577555300376) (lf 16308986035) (lf 16308986035)) (node (lf 53332287348761) (lf 891817738707189768) (lf 53332287348761) (lf 53332287348761)) (node (lf 136905775554793) (lf 972888583004946506) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 1677910023) (lf 1008913529384468508) (lf 5369167920) (lf 1677910023)) (node (lf 139100906021021) (lf 8855401011470265925660) (lf 139100906021021) (lf 139100906021021)) (node (lf 106389051217826615441096736) (lf 122605479002132) (lf 106389051217826615441096736) (lf 106389051217826615441096736)) (node (lf 2105583) (lf 630578719991365640) (lf 2105583) (lf 2105583))) (node (node (lf 86441664369572614215221262) (lf 1135020368882270286) (lf 972875381953134642) (lf 86441664369572614215221262)) (node (lf 7047094341) (lf 7084387489496965791790) (lf 7047094341) (lf 7047094341)) (node (lf 7315742795) (lf 1044957720505810986) (lf 7315742795) (lf 7315742795)) (node (lf 3490073) (lf 9002857859474782650376) (lf 3490073) (lf 3490073)))) (node (node (node (lf 2617368583) (lf 3424599) (lf 846758097833033748) (lf 2617368583)) (node (lf 1400973) (lf 8265105194513416765456) (lf 8117513256112264724548) (lf 1400973)) (node (lf 16309182611) (lf 8855446074954330406990) (lf 16309182611) (lf 16309182611)) (node (lf 16846315699) (lf 1098983325056270396) (lf 16846315699) (lf 16846315699))) (node (node (lf 13892706443) (lf 13086515224) (lf 846767993437749286) (lf 13892706443)) (node (lf 31339772796967) (lf 1008923970718318616) (lf 31339772796967) (lf 31339772796967)) (node (lf 104576584825608357357961242) (lf 1062972116733624328) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 8389615675) (lf 127556167467088) (lf 8389615675) (lf 8389615675))) (node (node (lf 48932092846089) (lf 123158389325864) (lf 909834881834975280) (lf 48932092846089)) (node (lf 1564859) (lf 1008901980485435432) (lf 1564859) (lf 1564859)) (node (lf 1925351) (lf 1004418175557320724) (lf 1925351) (lf 1925351)) (node (lf 8658067553) (lf 7231871349203642138632) (lf 8658067553) (lf 8658067553))) (node (node (lf 1318945) (lf 1135043458626453624) (lf 107757508788280) (lf 1318945)) (node (lf 12175256455500754599946) (lf 9150593962542034059310) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 13429788193594314408036) (lf 6375997488) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3162411) (lf 8560199052099731406856) (lf 3162411) (lf 3162411)))) (node (node (node (lf 22541666230281) (lf 3473761) (lf 945837291111645204) (lf 22541666230281)) (node (lf 61026049777679) (lf 963856087935844376) (lf 8707854103567829532742) (lf 61026049777679)) (node (lf 16443449541) (lf 9150666044325327929434) (lf 16443449541) (lf 16443449541)) (node (lf 16980582645) (lf 990899676537126980) (lf 16980582645) (lf 16980582645))) (node (node (lf 720655664502898824) (lf 878297594512916496) (lf 846770192460939306) (lf 720655664502898824)) (node (lf 35737953443865) (lf 927827290380107804) (lf 35737953443865) (lf 35737953443865)) (node (lf 1567320846489067610) (lf 860290892316508172) (lf 1567320846489067610) (lf 1567320846489067610)) (node (lf 70926889558125) (lf 1062972121699680338) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 14698127515) (lf 1008913530592428078) (lf 1098989367538040880) (lf 14698127515)) (node (lf 581699) (lf 1135009369000722472) (lf 581699) (lf 581699)) (node (lf 7047274535) (lf 860285396503117862) (lf 7047274535) (lf 7047274535)) (node (lf 17248952513) (lf 909801896485978120) (lf 17248952513) (lf 17248952513))) (node (node (lf 15101075617) (lf 6862891436130552741904) (lf 118753162035256) (lf 15101075617)) (node (lf 15906463885) (lf 9150512902146787754038) (lf 15906463885) (lf 15906463885)) (node (lf 7584210991) (lf 882810542271004722) (lf 7584210991) (lf 7584210991)) (node (lf 3424567) (lf 9003074032256896827400) (lf 3424567) (lf 3424567)))) (node (node (node (lf 5033287691) (lf 3285391) (lf 882786896194338836) (lf 5033287691)) (node (lf 35737416572945) (lf 138546786926616) (lf 1044953867785797712) (lf 35737416572945)) (node (lf 65426781003847) (lf 860280996443275272) (lf 65426781003847) (lf 65426781003847)) (node (lf 16577880247) (lf 1004418178912763974) (lf 16577880247) (lf 16577880247))) (node (node (lf 14161240211) (lf 107215269134360) (lf 882798990822244394) (lf 14161240211)) (node (lf 9224227824150620029082) (lf 9297978754052024352796) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 2072797) (lf 990868890211549196) (lf 2072797) (lf 2072797)) (node (lf 9445872513900345131196) (lf 1044957723861254236) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 85837127537679366701088780) (lf 981891933633462330) (lf 1062970465587003440) (lf 85837127537679366701088780)) (node (lf 1035945575865442498) (lf 1080981565829988392) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 66528037642341) (lf 105014769352746) (lf 66528037642341) (lf 66528037642341)) (node (lf 3195149) (lf 74772159856648) (lf 3195149) (lf 3195149))) (node (node (lf 127005875364007) (lf 1134986279256391696) (lf 7305793462074738245692) (lf 127005875364007)) (node (lf 100949364644900102929465358) (lf 9298167921729048674362) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 62129722695729) (lf 122608700391480) (lf 62129722695729) (lf 62129722695729)) (node (lf 3522881) (lf 1062926485121531916) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 1597579) (lf 3490127) (lf 1062926485121794060) (lf 1597579)) (node (lf 32438747488267) (lf 8043645186436697161744) (lf 9003074060844199149628) (lf 32438747488267)) (node (lf 1728595) (lf 9150666030031676768320) (lf 1728595) (lf 1728595)) (node (lf 7852679219) (lf 882808887433527356) (lf 7852679219) (lf 7852679219))) (node (node (lf 1171471) (lf 3219847) (lf 9003001981259928535060) (lf 1171471)) (node (lf 1089973376620322962) (lf 981890277923356696) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 8120967257) (lf 105012487913480) (lf 8120967257) (lf 8120967257)) (node (lf 136905641238745) (lf 1044957722653294666) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 5838921751) (lf 95660598951971) (lf 127550328602672) (lf 5838921751)) (node (lf 12953559197) (lf 9150566931048665137180) (lf 12953559197) (lf 12953559197)) (node (lf 141302345474265) (lf 846758098034458644) (lf 141302345474265) (lf 141302345474265)) (node (lf 2056431) (lf 9002641686692668473352) (lf 2056431) (lf 2056431))) (node (node (lf 1564833) (lf 1117010368419266646) (lf 9003001997752602951730) (lf 1564833)) (node (lf 7046995977) (lf 7896071250339426730030) (lf 7046995977) (lf 7046995977)) (node (lf 16846266603) (lf 105015306240048) (lf 16846266603) (lf 16846266603)) (node (lf 3490077) (lf 8560172030501967134728) (lf 3490077) (lf 3490077)))) (node (node (node (lf 11208302727) (lf 3490139) (lf 945837291111579668) (lf 11208302727)) (node (lf 15906201741) (lf 9150566924451595370512) (lf 8707908145663846449220) (lf 15906201741)) (node (lf 14564352197) (lf 9298239990318203011150) (lf 14564352197) (lf 14564352197)) (node (lf 68727597867123) (lf 1004411581708681284) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 1187857) (lf 107215269134371) (lf 990883183661088806) (lf 1187857)) (node (lf 93696104730989123407757334) (lf 1008926169741606936) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 138003407855819) (lf 666609717040283660) (lf 138003407855819) (lf 138003407855819)) (node (lf 16980599019) (lf 129749620613200) (lf 16980599019) (lf 16980599019))) (node (node (lf 1269787) (lf 136347495235619) (lf 1044942872669356080) (lf 1269787)) (node (lf 35738222010417) (lf 837769590141796392) (lf 35738222010417) (lf 35738222010417)) (node (lf 1925315) (lf 990873288056496148) (lf 1925315) (lf 1925315)) (node (lf 8658034753) (lf 8117315064743311228936) (lf 8658034753) (lf 8658034753))) (node (node (lf 6509830173) (lf 819734300642705424) (lf 1062957271447273528) (lf 6509830173)) (node (lf 14698537163) (lf 8855274924974350483510) (lf 14698537163) (lf 14698537163)) (node (lf 1639378441600868452) (lf 118760074313776) (lf 1639378441600868452) (lf 1639378441600868452)) (node (lf 3309867) (lf 1044909887320621064) (lf 3309867) (lf 3309867)))) (node (node (node (lf 79790579942186610048679940) (lf 3162467) (lf 1062930883168108564) (lf 79790579942186610048679940)) (node (lf 131403384971431) (lf 1116978477548142616) (lf 9003074066341757288518) (lf 131403384971431)) (node (lf 14832672917) (lf 9298240000213807661152) (lf 14832672917) (lf 14832672917)) (node (lf 2023543) (lf 1044957722250641476) (lf 2023543) (lf 2023543))) (node (node (lf 87970662170760) (lf 927848735286345744) (lf 990885382684278826) (lf 87970662170760)) (node (lf 11511308765289750265880) (lf 1080949679992406044) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 15101305051) (lf 882782499154460684) (lf 15101305051) (lf 15101305051)) (node (lf 68727329366077) (lf 990910671653404760) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 14698111115) (lf 878304194132918326) (lf 127550328799280) (lf 14698111115)) (node (lf 1630403) (lf 1008911876090232872) (lf 1630403) (lf 1630403)) (node (lf 7986798631) (lf 860290894061338662) (lf 7986798631) (lf 7986798631)) (node (lf 3187075) (lf 990866690986606600) (lf 3187075) (lf 3187075))) (node (node (lf 417827) (lf 8264843985735028801552) (lf 134148203872312) (lf 417827)) (node (lf 15906611341) (lf 8855446061760190873654) (lf 15906611341) (lf 15906611341)) (node (lf 7449731119) (lf 972882534818578482) (lf 7449731119) (lf 7449731119)) (node (lf 3326265) (lf 666609716033650700) (lf 3326265) (lf 3326265)))) (node (node (node (lf 11476770955) (lf 3506545) (lf 891794095449096212) (lf 11476770955)) (node (lf 11215908654132681310224) (lf 1008901980485435416) (lf 1062970465587003472) (lf 11215908654132681310224)) (node (lf 103367511432038939215052822) (lf 74773166424072) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 2039929) (lf 990900776048754758) (lf 2039929) (lf 2039929))) (node (node (lf 15944596496403) (lf 123158389325848) (lf 97860293378096) (lf 15944596496403)) (node (lf 35738222026781) (lf 7600923335263932383260) (lf 35738222026781) (lf 35738222026781)) (node (lf 1826911) (lf 1062954524816015372) (lf 1826911) (lf 1826911)) (node (lf 9445872510601273245884) (lf 1099000919389798492) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 121506840682645) (lf 1135014320964337722) (lf 1099008059235991600) (lf 121506840682645)) (node (lf 8486466157489704943750) (lf 1080983764853276712) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7584161833) (lf 860290894329774122) (lf 7584161833) (lf 7584161833)) (node (lf 3326221) (lf 1044909887320424456) (lf 3326221) (lf 3326221))) (node (node (lf 126456052433063) (lf 7600842263873569800208) (lf 891816085681651772) (lf 126456052433063)) (node (lf 1071978770998051014) (lf 8043708263219759530048) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 111225344864161882050265136) (lf 14965932088) (lf 111225344864161882050265136) (lf 111225344864161882050265136)) (node (lf 3260741) (lf 882782497342423052) (lf 3260741) (lf 3260741))))) (node (node (node (node (lf 4630585349) (lf 3260753) (lf 747678907372978196) (lf 4630585349)) (node (lf 12550791339) (lf 9298023783451228373008) (lf 8117459212916736180292) (lf 12550791339)) (node (lf 12470404365078690807826) (lf 8265105228598277226574) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 7718199347) (lf 103360469008444) (lf 7718199347) (lf 7718199347))) (node (node (lf 5301723147) (lf 3506557) (lf 846767993437683750) (lf 5301723147)) (node (lf 2007219) (lf 1135012667535654936) (lf 2007219) (lf 2007219)) (node (lf 15101272279) (lf 972882532000006152) (lf 15101272279) (lf 15101272279)) (node (lf 1153058410315284696) (lf 1099000918181838922) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 14429642887) (lf 107214866432040) (lf 103359462211632) (lf 14429642887)) (node (lf 2072765) (lf 9150666010240467468316) (lf 2072765) (lf 2072765)) (node (lf 1153045214564941984) (lf 882786897200971796) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 2023647) (lf 6936642379230459625480) (lf 2023647) (lf 2023647))) (node (node (lf 1564827) (lf 1135026965952036954) (lf 891816085010481208) (lf 1564827)) (node (lf 7047159817) (lf 9298023799943902789678) (lf 7047159817) (lf 7047159817)) (node (lf 16040943787) (lf 122608163455024) (lf 16040943787) (lf 16040943787)) (node (lf 3440927) (lf 891787498379329544) (lf 3440927) (lf 3440927)))) (node (node (node (lf 11208417415) (lf 3244381) (lf 1062930883168043028) (lf 11208417415)) (node (lf 15906349197) (lf 9298167898639304491024) (lf 972886377069412422) (lf 15906349197)) (node (lf 16443482323) (lf 9298140915524447191126) (lf 16443482323) (lf 16443482323)) (node (lf 1675407239156768882) (lf 107758515519556) (lf 1675407239156768882) (lf 1675407239156768882))) (node (node (lf 26939175854089) (lf 136352529055779) (lf 882796791798988838) (lf 26939175854089)) (node (lf 1107989974220062870) (lf 1117015860944044056) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 9224371956933029675162) (lf 765688908842614796) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 16846315707) (lf 972892981051457618) (lf 16846315707) (lf 16846315707))) (node (node (lf 3959644179) (lf 878301994572759086) (lf 972886377069330480) (lf 3959644179)) (node (lf 96718788228421268288176160) (lf 1008906378532012072) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 7852597349) (lf 1062954525352886292) (lf 7852597349) (lf 7852597349)) (node (lf 17249050873) (lf 765686706665242632) (lf 17249050873) (lf 17249050873))) (node (node (lf 4362346513) (lf 963849490866044944) (lf 990900775847247928) (lf 4362346513)) (node (lf 14698504331) (lf 7896071254737473241142) (lf 14698504331) (lf 14698504331)) (node (lf 16980484331) (lf 122610311200816) (lf 16980484331) (lf 16980484331)) (node (lf 3244337) (lf 9002956938666584981512) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1122438) (lf 3342691) (lf 7453331363877431509012) (lf 1122438)) (node (lf 1071961176664227982) (lf 102258474024984) (lf 1062960569982255178) (lf 1071961176664227982)) (node (lf 990910679371776148) (lf 107764958093380) (lf 990910679371776148) (lf 990910679371776148)) (node (lf 7986798679) (lf 1098986074036666436) (lf 7986798679) (lf 7986798679))) (node (node (lf 3422724115) (lf 1080971122617221136) (lf 846770192461004842) (lf 3422724115)) (node (lf 32439015923739) (lf 7084333436405832597532) (lf 32439015923739) (lf 32439015923739)) (node (lf 14832853149) (lf 105012756348940) (lf 14832853149) (lf 14832853149)) (node (lf 114852675792889672658419772) (lf 1044957723592818776) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 15944730714125) (lf 981891933365026870) (lf 1044950569250865200) (lf 15944730714125)) (node (lf 1459221259480481796) (lf 963883575726948392) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 15638257863) (lf 122606687223846) (lf 15638257863) (lf 15638257863)) (node (lf 3285391) (lf 801715504221143048) (lf 3285391) (lf 3285391))) (node (node (lf 56628540153895) (lf 819734300642836496) (lf 1062968266563715128) (lf 56628540153895)) (node (lf 129757137682572) (lf 7600923351756606799930) (lf 129757137682572) (lf 129757137682572)) (node (lf 16175194287) (lf 1062954527366152242) (lf 16175194287) (lf 16175194287)) (node (lf 3522875) (lf 765688906225369100) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1155085) (lf 3228021) (lf 9002902902068126203924) (lf 1155085)) (node (lf 1466419) (lf 927841584031383576) (lf 1099008059235991632) (lf 1466419)) (node (lf 9076798002144061571270) (lf 105012487716872) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 66528305946681) (lf 1044957722384859206) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 1243006692703223812) (lf 107212853018652) (lf 990889780730806320) (lf 1243006692703223812)) (node (lf 1423205656265465884) (lf 9150449837458353291292) (lf 1423205656265465884) (lf 1423205656265465884)) (node (lf 778319) (lf 1098955282677751820) (lf 778319) (lf 778319)) (node (lf 1007735) (lf 1099008064269221996) (lf 1007735) (lf 1007735))) (node (node (lf 8117414157133615939724) (lf 1008913531800387648) (lf 1062947375842525234) (lf 8117414157133615939724)) (node (lf 4765294601) (lf 1117015860944044072) (lf 4765294601) (lf 4765294601)) (node (lf 136355549880550) (lf 105014769614890) (lf 136355549880550) (lf 136355549880550)) (node (lf 3522833) (lf 7305757404690416893960) (lf 3522833) (lf 3522833))) (node (node (lf 31339370061863) (lf 9150368766067990708240) (lf 8117477222917199183932) (lf 31339370061863)) (node (lf 8781650092016033906830) (lf 9298086860234290741312) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 132507192107241) (lf 118753631862840) (lf 132507192107241) (lf 132507192107241)) (node (lf 3211591) (lf 990868890009927692) (lf 3211591) (lf 3211591)))))))
set_option maxRecDepth 524288 in
private def p33520 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xdd2243c505090d121628284848907141424142b986620ae215ec33105790dde1ab837686e70d5c1b9436f86ae0dba1b8c35706e111fe282847e890314142404345865a0d121a1c32d06851476280851c8987140c26144bf8a0612fa25ec5030979130628184c08a37140428d45198a02146228fc5010a3d4e361ab938ca653071c99452d58a0a4b5296fc33125bd4e8643d8640a73f04cc9cec84d0f1b223c3c6405984b202c405480588f3b1e740c74787908e1e1c07f47ad911e1eb2418c85310611f3e44787cea737446436b911aa7334e4c32053978bbe18129cac04f1e914e4e3fc8882a7234ccc441538f8ace158434e538d808615a41bb538b816202b400c53898a66004c0fc538789f21cf42885385a07644940b38feaa7070ccc05492bea70306d417b937f827605c29bec1b710aa05c43ccc7f10f314dae0e1936aa6f71aec176451589f214529bcc5610b094dde2ed85d90a754dce426888d911e2232792cf2526e629841638a5ca6e70b4c1668b389e4b0b5416582d114f93c8e79188e705a62492791c2d505a223ba78acf8b1e2a059c7924f05a6e63c8c0b5816d1e093c8e79181671e254dd62b08580a6e73c7c78581691f114d7e38687150dd92d0e5a1935ea6e30d6c1aa8462a6d34da4489536f8e821714377536d9276260c16788faa6d713e439e8511260a0cfa9b4c98305ee25d29b3c3590b4a14ea9b2c533002607ea177c32f05dd4d8e01b8058978f1644034852d0436217c3dcc7e30f712d0e5e382cf058a2d0a5e3cb5b05922f1a9b0ca5715b20b24576535f951229b41618a9ca6bb004c02c535b806e07ea9acc5670aca1c9a9abc21f05d90a0e0eb8282a6ab1aec1775353924e23c41678978a6a30afc08e805ea69f0d5c2af8372a69b15840fb425581360952178c32f05e14d2e19786bb05e14d260e2808f01a9097e199825ea68f03049a2c9dd13c609ac4f5534384b6178e2f385e30a754d069a09231071648729a0c39706fe49221a4c75106914cfe959876ca67b4cf47a380c31fc14cf606280c71e114cee8168f470256444a99cc72d0dc14ab61a88593255a4cd299bc02306bd4cd60ea807304390d7e2a2835e8f5f15142c8834d03aa01a4011821d0f5e0d7a3fcc8470ff14cce4238786a6630b5432047898fc61e2294ac52f0a621b1a3ddc56925291ece3a8851e8ef71d1437941158826070439c84f90b9e0cac04d82db1092213c45288750f361eec451877b10e64cb412a80cb019a17e42fd82150a9e00ac034801b0b2214f410e87b70f66211c443876110b21ea4006852d03d6045432e818f0e1204dc35382f0a65f1d440e78346a65b173c195826d0136094a995c0a901a94ca618d93278e8a0d1a992c73106794c8e27c87390826144a990c1cb068d4bde03492f68faf150c3eb531f8c2e037c07f8283263b03643c045218ea2148298dc12b01fd1f06039821a81b322543e040d381b20654069531984ce09c44fa45218a02073c290531781560342916d22d2456151c93f522d8a861514916531581e210ca15ac3290569060e1928182a1b707540eb90da8527006494c829305794c0e192873926064c243f29313914a1eea95ec84b0f2722743c946b789364af235ac6b70d6a14ea988c32d0e960d22987c32d06914c3609e84b0a617173c13385faa613173c0ed825487f7141c05a83faa60f1af421584bea60b1fb4428c85310a14c0e19482c30307070c1a04181830206440c152f38a5a4bcc2da530181be04023b4c8970ed11a962ef86088d431a9438686a0a5ff1d0437652fd8b5e14ac32152fb905a22943c552f98daa16d297bc01b0186021297ac52d25e7218c44a8856a5e317bc2d852ef8daa190a976c5ed25d7163c2d852e9869a0d7a973c5910b614b961be91b0a5c716d4970c7f510cf221c43352dd8dae190a3d7d2dd0f5d1d7e3af88810c854b7e33a81210579201e40392dd912a1fca96dc547004a0d7a96cc6010bfe1c9a96bc0e102014b5633a812109054b4e0db818f0a221e6c4528848a5a30d4c30a80e108451e164378784a59f201c44a876ca59b1a3c3498726a59705a404552c982261964963c135258b1a2c961c78f10a62242960c5dd0c114afe2ef825ea57b0ca4088865b056e1a2c3e688a51111183628085208b6f1a4434c87268b6716dc29185b28c0f181c387860ca577163c2da5059a08e0a9482c52b9854a0a6482246c38d860bb295bc7c1112a21ea1fdc5e907f50976199825c8def141c2f483fe8deb1bd438586f6a56b141c1fd480f901e1eba3fec895100d1d5e3ab87fca56722543d752af8b224aba430c0050002164410d47d78dae16d23b3c7670fad209e3af88268eb31d6443047c78ebe1f1a3ffc7590ffd4ac6405888710494abe43185b4a55b0ec4955c7630f6d4aa62da92a7900e203e44a88628f4f225c3d34259866609623b1c763101d4a9639986868f4b22543d252a38f8a4a8644387b2a53f213c94ec8750ef54a6e08d811f00314a6608e811900310d1e1968346a52f026c13480cca52b010c0fd52938fb2229444c433f864a0cfa948c5f30be247a2947c7110e1e0d5c1ac83fea51b0df41cb83931f454a2e389870b029a0bba943d287130223541368946a50f4a1c4a8826911bd4a2694485f10bda449a944d1290be6484a943c26b04ea233a942c1c30679) (ReplayFast.packedGroup 6 0x51ae0ce84c08ec70fc41f7854d0ec60ecaa34c56900860dd2a2ac30328a94ece05a93b2a8cf02143bb87faa8cb087401594638ec21edaa30c71b0de54c5e0489316a8bf4e9c28840d7833a035aa2ec5c50c11516e3c98172a793070c9e4433f867e05cc3cb87eca8b30274065531f8b9a027498f54578e9a4bbaa2ad42b043e0d1c0c8819528494fde38b93f6a8a71d3c990534b843e4d2aa11c10f021a0a0c3e3875c829704eca1141498292052c00c542385f6508aa28c1110269513e1f883870bf54c9e0e59326a75f15dc02993aea89b16d4a25c77710d951263368726a88f175c1f7462b8c561c9aa22c74f068d510e2eb8252a8831c3c12f543f8fda50f64288514a84f0534a1347638ec61e82a1dc03900b550e604d85cf263d50de10f93f7033a4d2aa1ac2fd0e620cfaa19c803074950c60d9942f0bab0bec2ea542f899a50b63978512a857087c385870f05e206749fb5429909e21cc94e8849262609cc04d85cf2616095410480cc822b09b408a5427843e50969fb871705e1508e35782e4a7471d349d15421867e1b8ca0fc8810fcd50763f184aea8370e9ca0cc805109d505e2168018a82b20bc23b541380a20332a08d3bf0bf1503e28a939d02694ea639c93a9264550363a184eb27814ef619e93bd0269502e94c82bea813028c1f854078d8a130a11fc23f01a550161b186632807045c23b54018b8e181a2eac6af02760c9c266872f036e13e4424884b0fb21e4c44082e505c605c40b986e30dc24b2c03485910c2e037c2d888632566036442b821b050619842ea885aa7ff104c13a93c8a7fb1d3427293c0a7f709a404d82f3867e4f5c06542958d7e054414a82f2a7eb173c13593f4a7f302a49fbc21f04b94fd69ee88790bf14fce37187998f3222829f8c0a926914fbe9d48512a7db15840fc53eb89d6147a9d1c1c927454fa62af83f6a7cf17341f753e5833a03429f1c13d09964f8635684b0a7a306dc9e853df876e0fea37dc1590d8a13022fec09301a917de2fe86fb0bed4f760da93db8e760cfa9ecc0ab01a94f5e3be87eca7ab1cf419f53d382d240f29e8d323279f4af40b953cd827a05ca9e5c0a927694f2639e833f278f4c1428953c590e617ea9e1c09307c521e63f78878a783073428f53bfa77214529dec78f0fd94eee28993b990a221da98dd31b01994ede054821f276b177c12e53b38bd209729d8c55f0b094ebe066931b0bf54eb641387f6a74320849d053ab8d5a12ba9d4c6e3274f220442553a5a53e03321a4c32d06914e8e276851ea6db1fe43d047b98f721e8a9abc76510914d460e3930ea6871d843d05325831e217298fc0cb0bf24c6e3bf8878a63317741fe530d8d5a21d2984c09d01994c0e3979301899a144297cc11325914bbe2e386a4a5a7177c12d47df8fbe2152965c6e10a861b8a08ac32f02292f1e0ea8bc685270cc414952c989f24b4a95cc33126a14ab61999342a52f075c98f5285892a4b22791c01d26352d0e1389302915b008496548ab8a864bba454c54325f1229e13393088d6f0b3435b48a580e64ab244ecf2326d90956195825491370ccc9ab48979e4a2d0a44ac27326311ece28087b2911f0c94992435f869a0d7a3e0c5930f81221e3a7860890eb13ec9864853804a4c02423c2a325710a060eb828086830c941a042538656094a10cc1d5043108760ea821c8437075410d43b586a20ed241bc1bf252d144e27c8512856f0ca415b41eb83a607aa0f4c1d303d10ec61a883b084a30cac128428583ae0a123f8c32525090cf6192833c88430d4c2104367869e0d9a20ec3530839107e1a9841e896313ec25843ef89fe0fba3cfc7f10f3d1fbe3f887ee8fbf1fc43ef47d38fe21f4a3bfc7f10efd063e429818e8f2f214c3cb481790a6205a3f1c853106d1df6429877c8f1f214c3c7400d8fc600323f0c7e30fc11dde3f187768f971f8c3e54761908e1d82421c84710851dd642387749053211c414487390ea21ca40ac8751029201643a8804905f223c4174803911e200a440c89d113520d644e88348fb722743ed485b914a216a3b2c8a50ec920ce4528832905b22944164811914a20423ecc8a50fb11f3645287cc90df21bc440484190de210241fc887107d2076443881c9017221c40547bf910e1efa3b8c8870ee1206e44b881a8f7b225c3de4857912a215a3aac8950ea9208644a88208e1322a438448a3915a1c2242fc8a70e112176455870890b7228c384452d90b614b242cc8590a59215e42b852c8f47217c29647a190ba14b20c7c7a1031d1e7e3d1818e8f371e7c0c747658f36063a006c76500191d863b0800c8ebb1d74006475b8eb600323aac75500190b8e19382e285cb0c9c17244af89f612ba23ac4fd08e911de27e847687e713fc1f943f189fe0fc21d7c351075d0ece1a883b2875b0d441d6442386a6108a288c4f90a21143627c850c8a1f13e4287538783864e1a9bdc32f26f50d260e78348a6ab0cbc9aa532383824c8a0c1c73d03054cd62c99334a657072c99553158c624c5296dc34d25b54c1e2819306a57f0ccc95f46c3865e1b0a12dc33304b50986199826087ff141c1ff44bb8a0612ea1e1c35907850fe628383f887ef141c1fb43fd8a0e0ff215dc33105750afe19882be85830cc416042f3865e0bca176c32f05d90bae19782ea88670d6c219437586ae)) (q (ReplayFast.packedGroup 6 0x31ec6c68c6f190a024c11e8d6f0c0a35fc0639344990b0cbc19980fb066207dc29781f5001e08aca948d8d29ea387463781a9032e171c6b780cf19bd31ee07d94f52a5235ac63d8e7b19520e147574b4381462d0a63dcdd501f60ccc198832f03ee14bc0fa800f04565444a7a95291ad606a40cb80cf1c3a171c11d8ea9191e322463d8c85078e324a754c32f032e067c66f8da11b2e367466183d105ba05fc6de951302da273a66fc333065a083c9a29347018e337a70ec1a9032e033c392871306621c84196860504820a9434e88971b36332c63f80c12689375607d951129ea54a46b587250e26024c11e82390c0a37546478c8918f632141e48c9385ba325c64983e71149375670e8d97268a031c6ea4e1d865e38746d08e591c2a083c2f782dd1695387638d832f0e260f4c379952d2a62031c75a8e1d1d5217bca9755318e261c6c379832f1b5a37046ce8dbd0bda54be16e86db17e154b619793451b5a37046ce85ed2a594d16199832d041e4d12a96c2dd141d399e07d94f51cce03eaa95c26d04ea29caa94c0fb06620ccc9a64e679ad654a407d8d6b06fe0e447335529991e0de464b551b80d201ac6bc951b1c71549e2c987b9266954969618132aa4721bc320552188a61a8aa88c32f06620ccc0fa81f700225442a8fc077045554760348084aa370cbc19995198b4a01ec115551790622172a8ac593076150f6a1e87d0aa2703040618dacaa2314c414b4f2381be352c9c88f22aa1f126c61c550d81c218542104d4b8a7e352aa85c48f1895542624a849b145d28c651889c7091e28f2a82c4ff0146063aa81c9b7058e26ea6a5c6171a9535ae198833303fb15a402181fc9ad317b42d84d5788f2354e01c83749a9f01cc2c983b29a9719ec320463d90de18f26a4c3d502f5340e1978331197703c4318829698bb219c2da4247982e0b345e240fb9aa603ec11c8d57045e35246a5823d065e1c943898333065a0cdc123829f1a9e0b745c78b4704ce18245f242479aae352c19b8d690e361c943898333065a35ac37786d7173e2d741338609183103ee65d95031a0600846a58d532a0a355c18f8299054a08ec116831d1a9e35ac6b48d490a8603ec30b80df02be0a0c3e480d9266621ec07f82d30c81057e16382c52a0d03ee2a180df1976008462e832f06460cc4199832d01f6057c0b29331168e2ce45948b5d05c20ac41598249048e1b3c99253318c2e037ca8482830f920364999887b266203faa84c2c90596541e07f93910c8103ee0108331065a53ec5668aeb0ee60b243c280faaa0b354c6a58d03197606a40cb819f06660cb417a8167066e05e45668adf04ca03544e855039a960a8c6ab829d1a9e354c154832f06620cb419b95032a0a08c46a482dd176a0b2454655059aae354c6b5871b0e260cc41968d690dde1b5c5e482c9153d540e1518d57053a353c1548d6b0e360cbc389832d168e0b746a482311ad2540637786d716b953fe29e92f0a9fb512c04454fb80d20222a7cc61f01ca1082a7bc6170c8153d61988333006e07d2a79c3270d5e216aa42c195033a5212179c73b037e09d4179462b8c5e18aaa78c6af0dc551c600c938b28e153be3a693c0a9db065495a54eb8a224dcc34654478146511aa74c70d0e3a18121f7c1c1013a0fbc28a54e7812207140bf54e582b21b1425f53a78e5e4e9aa71c7490d3d538605280a700315376274874929b94fae3a193eaa7af4f5c1a054df82761abc17147b389d6537a0e7c1cf0f65537e3a185c9061a1bca160c673058153760e4851ca9b71cf4a6d545983821024a2c54db8382103c28a54d9899a05caa6bd14306fe44daa6ac5f510e61c229f9c2fb27e5534ea6387d38fa62152a68d29900320a2415e532b81264caaa67c439090d53360e594cb86220d0aa4fc40d293d2c1e2068401160d53262068c50a79f06dc09e84c9279e1442077c2cd01dd531e16681110cb60adaa62cc43157e12445574c438926127462154c38932125c52b54b7893252daa60c48b14c94b968ee92e5237952fe0908486a81f06f4a0754bd898e2962a5dc6ad27dd52e60de8134a96f125ca5ac48b156552be32c868681df0444a5740eb81de03ac0d654b3884a11faa58c00f00bd52be39a81bd0936503aa56c1cb29571d3c9875327862a4c9aa54cf5b06fe451261ac315068928a65148405082230d2514ca41080628a2a53c74f258151460289450a94b2b142638ab8a947100c61854a198aa527e2008c34a93b527462a8a41081230d2a4ed49d0826102c618549d947a101c514549b8bd202d41fe549985ca1f6e3ed87e6a7ab070c9ea5497a92e28f42028c30a92f103c2008a28a92b02740d98409285e524e94f80caa69705349a5531f8e72070498f5491816207b412f548f884a120a9abc4f9091e044c9ab8514a91b00ac0f5547d8bd251f2a45c0510269522635686e2a8eb51d40b843ef87de521e40a884ea90b02540bc5483824212129d3c511274e1b829f7c72f27dd52069c5825e877f0efc2128715097d51fe1ad8359097951f605a825e877f109425e8483077e4a6aa27c5cd0ef21df44088877289d51ee1db9478a82b505440954798e161c3c2609477833a4ad23ccc79902e551d63cb87dca7e704ec35793f302e551ce139804f274951c6110825ca8df0c9c3ec876505c6042ca36c27f0579) (ReplayFast.packedGroup 6 0x14042828d8f07aa0f4caaf4d8f89260c4a4e9d55d1cae3bf418989d31b1e3b7c2498efd2aba395c4e98d8f1dbe1c7c388869b2a16382474b87190a0214141e283c72abf3bbc7598efb0dda142c36a8c449c13529473f83131c123bbc21e8ecb08d6557c1f38eb2aabf141428395431845382618984ab1d96111469e812d1c11363ea528e7f19ea14140cc81a10a06141c224843708a23bbc7658d3d02f605a46c78e9709562c0c1b18b0a9b1f10dc76584491b1e3bbaa7ac5030a0e0f9c2558b029b1f29341e38d8f1df61644a7a49d3aaba395c4e987110e3e3b7c34d8cad19ea0c4c0d585010a0a066475980d1018628c24e9ccad2abe3bbc67a81ab0a0206640d0850708a234f40bd81691d66034406189d30802275a3aec8270eb9557e189844908ae3b7c0958d3c8eb71d6c405934498bb164462e887eaabb377476f955b8e221404282871f2a9955660de95578e6a1444a87d3730d154e669cc92e8aa170c4c38885010a0a1c7c2818edf0d36543ca858c3caa1f14042828503092a543aaaac113037a123c397939f0a21554e28085050c82554633b84a6aa9f163c412882710161fdc1d9800106bd53560158754a97b163c25583aca94b141428395388ebf1d7c3fb4ddda94a3772733c0df01fd37761bd8e7e975709ac5d54aaf85461bca526c5030a0e11c603d85a507850c4e1898a4d1dbe11342248435089634f472b8ecb1dfa0384237c0251cce4b6a1f5c47108de0fb41f59324949b12241898aaf0a0a141ca5e835508ae115421e83d307a20f1469e8efd149a3b2c67a8efb1d2e37741a9841b08d60084035858f0a8639fc9c6836f06e2359c2a4802703a64d0aa5ecaaf091652f26eec5050a06106430b8ecb262a3772a5ed4bd0e3e1224388869b155e14042488abea97b395c1898aaf087e3b2c2358e7f294b1414283839506e200e465640a18a02141ca52409f813e02843aa54a5954a12345544a4d8a02140c55b8aaf0e221c7c76f869b14993196a0f86de952f1414281953a94ab1414281850706de0dc4297800f078529362468ab88cf303fc190d3910c850c4e77787190e221c7c2818e0906261a74a5286f106420c54a6a86791572132452b46799dde3824388871f06261a74a5287190dda1bc4190831529aa0c2477e8c650a061cd433c8a4d152e0b445334a4d8b5213dc28384c9149a292435985c3297a2952a6ac501157e2a641688a68a97b173420394d4a94b3bbc2808503150606640d08109012a05ea189ceef0a02140c1898655150752f45418ab7099a2aea541c4c909962b02189ce091dde06640d08313021205f2189c1a70e3e140c190829b06260af4a528a83152e0b1c3298ab8a94b140428194a515322a141638653157d52962638a9f15160b1c32994a4aa9b1a742534e679cce1feaa21c0a328851dae3b8876aaa971ce4209932327734ee42fd55498a0214142818507187230ec2038c1caa8f1c8c388860aa78b171c30247eba78a1faa557c7230e22182c2838505154214045578ab1080e3acaaa2c5010a0a55142488497093a2abaaa2cedf19460e7475355438cee1404282849b1885550601b805eaa7f09140f4553d81d210caa9dc35b262954e601c8370aa6f1414283837d19b60e5c1b8803918cd1b9639786e4aa6b11dc1c5868aaa671b140ac82f0951b0bf417d8a8ca8431cc43569420aa63163c70ec5451c39187630e86af05094d561849354a97b2944a5e8a52aa5f1d1c35153e583224f92a84c749278128c6a848a30aa5b00c40f455298a56108aa89c1010f0b1e143b954f5915221a4437861511551f266bf88290f9135a697a8d68a91b1ae425d534780d602129a2c06b0b1e0ec298ecca902ce220c99992d6a5bb153ca4652a98b1e3ad6a91852c9d5f20ac733c78901fd38be33a94be9c4701ac2c792a907613846112815505d537e60f4827b0f7e1ea26f3c49d1635364e17d86429b2309146db41df855e37aa0eec1d303ba077c9a14d83a86a1d943f2433f836a0cfa6bfc0e50c3e108a68cd50510b9344e00582849a131fbc4494cfd90de21a23d1c2850f961e8a036c1010f0a1fdc974402f83a601b4017800c99ef16442da4ce58956108a667c0df004a03fc98e8282997b1d543c04cb59afe21ac2da415f997a0a747338d03053233dc0af8deb1a2637e467e8de682bf33dc14c8cbd053e0a747338d0302be335470a822f1af23aa46d0415f82be32d468c822f1a123aa4686415f8e2616a438d86ef19ca057c67e8cce82bf03ec196822f02be35dc6b786d703fe0cdc5ae415f81c2185401280fb06660cb467e8d9d03fe09146c1815f1651360e1988333164933f66548d7f110533966728e23045e36cc7548d8299ef0a6414f8cfd1c5e38441178d931d52371265eccbd19ee382c14c8e2b045e36446e08ea9866e03ec0ff8333065a09145944cbd847a332c14c8231197a03ec199832d199e330c0ff8245066e2ca273dc7f725b5399e73385470a86335411e8e589ccf399c2a2829f19fa08f477f4e67853e397a70ed2e91bab4b842d84d8d8352065c06a4d7f8ff24b6a6b5c02b0252015a66fc5910b6a0bec99a4ca98c2a4b72649c67d0c81323e3078640991316444544c8580d612ac1d94c7b88721a8a637c86b0eea547207dce67065e0ccc07d833103ee14bc0fa800f045653d4a9487250e26))) (q (q (ReplayFast.packedGroup 6 0x26b41c982a0935b11044d68d69089a3b0a6b4c6150552113477542a188820a8472349ad888214f452689ad1a7b35ec69e8e4703aa16441a98d691c8126b652689ad069a14f40ea8591089a4cdc3f988570a9e15346b149ad889a3622050cc5b062614f45268e810142362c6bd834d1b2a362421d8d85266e1fdc43789ad0c2a14a24d6ca4d135936561c98d7a935b0aa46ca45298daa18ea050cc5b06260284294860f1dde38241548e2d1dd514a60508e8118b60c4c29e87190e221c7c15486ed0d3626b42948ee4935b16440ea853d1a7a394473186d5135a4bca050c1d518b60c4c29e8a4d087638246ea8efd1c8e0d4c6cc88630142369277ec31318b610ec7048dd50a7a3b941548ed30c3e0a746f24dd59baa0c4a772c34d0b22075477e4e098b22075429e8ee5069a3a347048ec70c2a3bf69b693369dcb16440ea853d1c8e34f47728e509d03316ca648e809dcb0d4c36a8eb58c2a4bca740ca4d06263a0433d8d891c963b64746c34d19124b8499b4e819d020aa47754e8186260aa4716c3931cc5316e18987110e3e116c22b84510d36316c7758efd1dee0c4c39187110a02180c75e85ed0a16315262dc45b08a201fc1898efd0e3e116c38884510d361c6422b86ed06261c8c30281ab0a02066428380d5293a3ab46d886d50bde316a710c2451bf1367e1898d9f000936ae30a86409b3f350c52a8e81070e0df477284511cb936662c888570543187c30a8dd10542398a4d3cc510ebb132462b40a19cba35ec2c892f0800f392c1cc8e40800b02846c7844106261d7400280070046269c1e88e3d1c8e34f422c844d1cc6392c29f86150cf608c46bd85931d69269e189801b004611046cc89a7193a529473783831d45269e22b853d0046001c0028e3d1b4a34f42c792f110c6215c30a84591cc51d760508d8f0626269c3ae844d1dca0e4c6ccc4571cb9364e2f98eb89afb0a8c716475d8142363c1e883131d1a14fc22095471afa38f47238d3d06a218541518e19046235ec0ea952705ba1d726bec441062614fc6cc83130a7e1c8c38c81ab0e2206640d082a304620d1c12e82f11afa4ba46c987fb0eee02140628e209b270c4c29f844125d21fec3fb877710de02146c980c50c2a3a8a6bec06b00d235f26c9c0850112364c32182fd17ca09b45c74d999b5636d403592e90fe61fec3fb80d90eee21bc04482a31b3e185414e8d990c86039417d82849d1b02846c789a72aba3a32718c2a31c615576aad83d10552398aaadd55106253a361548f02934f363c0508313134e115c22c8e9f1b92398c2f795309bab153c2a682a91df5269e18980a11b1e115c22689a70b1e38f41c98e92934f02846c78457062614f422089a71d1a36ac71e83530bde375499b49a78e3e18d438880a11b1e113434d84570e4616a4302831308820d444d395310bda17bc6d849a78a7a391c69e8e4b1b4a185433d92f10bde218c4d38856aaa30e5c1be838f2a8b39aca528c9aaa17070c39e8341260a4e1a050c0a11b1d4d8669093611a4652941cb8c68a6c30df46904e658a0a141c2a7854d1a0e4e346914d8f9b1e0c4a6eec39f070e31a4a528d229b1f34ac1c18d23294a0e7463440a19b1e37740508e652a16114422283130e221c7c34d9545088a4d84255839f070e3274a528e6eaa8b140428185071d8612ac6258c2b08023a9aa85cddd1b1e0284732844506261144a85867b06265514a5295499cea54f61c18ea6aa17140428285031dd63b4c2558497092230e277ecefd1dd61a047094e65862639942288e929ccb0e7c1c38c95294a39921b2c41b06ca1d52050cd8f2ab60282a64c5010a0a55426e5c29d1b9534f628285070a9e1534647cd59271a38da3aec29d1ba10eae1a88d3d01ca1d72050cddd1b1e0c4c388871f0d360eac71e8e631c9619ec6478d590142392c9b0c5010a0a140c61e8c4b091e2ae2050c54f03a619ec29f83510956391c77780a10c1e3ad2647ce4b0a0a141c9c683871c6d0eae6c783130756323c77ec67d0cf638026b1c5050a0e358c9c68e7487570eac18945298a8214a42a7854d1df6008c9cc4efb8a0a141c6b6938d1d09323e64783ab87263baa050c5010a0a141c1d58c311846123c0504eef8a0a140ca9e4c8f8046150497487f710de323c22e4e97898e1912647c5410a0a140c0748c8f0865377674b8ddc9dbf00e402f4ecb8a023ace28284a69d2f0c4c2288ed9073e0e1c73fcca7294a39e272bc29d1bb5382628285070a9e15346b2938d1cf1377603f83da9b1f01fc189819903420aa469c8d2702f6363c4108653034e1c7c152829f1a36344468a82bd02da34f469784391a6a1a049b04d8f8ca601ac281876d054a346c68a816d0112008c6908443089e34bc69a84ab0d022c5a69ec4ab1afd274e9788d0e8627274c1898edf19eb14042828653094d32b60b5810086270c4c6ee8e568627274c18987230e221154221844f08b63bbc7658edf1a7a04ac65694a51cfe11ac67a83c907aa3a5c3018eb30956552267ac9d308863b2c2278edf0626116c69e812b195a529473f846b08aa3bbc28085050332068467a817b02d2126458643218c2a0c8496b49d39dfa1c8c38c87110a02140caae8e5713a6363c76f83d31dde10dc7658eb307920f5474b8efb0dda180c25586d5299231326c7c9d32aba395c77e87190e22) (ReplayFast.packedGroup 6 0x54a60e19528a86707440d64813a866204aab0c82d10015066a0c8514aabb06ecaae539fa73e1452aafc36308ed557624d9528819f068c067522387160e5c9115537a70e4c143f855298e7a50fc3f8552783964c3aa87c4972a1e1452045c65b0d15021e0458001010d541601c934ea6e74dcc28a4873815209622fac84f10e617d2a6ecb5917060b4c53554d980d60eaa65eccbd0201532606f8c50935b0d4c4d643ab83ae0eaa9abc1bd26ad513e201944ea87309b4a1c42938a720a4a649c53f192514a62a185289ad708146b5531d8a864c72a5dc4c729750fbe20483eea63f102c98f54bf836e5362a28c1b928a14fd639d93f4a7f706fc9fd4e29836e38a26d3c1c11b4d35a62648d68a96b008c97452ed8a7a4bb2a57c32b2a09509e1859426a7ff07049ff48a78656229a35bc7350d6d38b633a8e2ca5bb082496e54a185f6537a3d9c6bb0f654d2e186934aa86b06d4a1a542f836e50ba99bc34d266d1f060ea87c08fe31cf43f8400581ea0012a4ec4a529b94c6605593189acf343c6b354938322067406a548380d2164410d53a98cea520a9b6c69726f14d862ad855d0e4d4c5e26693a8856b196c15a4077843e54ca03ac07700ea097298ac513290e0fc20e4c1c90a354bc6978840f080a309a978ca330802288a788c71d0e2e18cc9bb4efd8a6615fa77dcefb07220e1490e4efb9f460de47ca4a27944e3bec2028411185d3bee5138a25080628ea777c59d0785289e207840d0802289a772c03d03593ad62028bf887e7028c2eb83f29d1b3a3475a80c3018e3fa275acf11018a3d52746d1531f6603048084e81838a029c0d64e659d6a3994746838b1d01399675a8e651f260e0c7cb4eb59dca3a3475a8e809dcb39947c84eb59d1a0e7490c4e819d0248a2746c3911d193a6e2a781e89d1b0e5c1bf92429d030e741c292209ccb39947db837d1f3d39961c783791f4d38c60dd81329c5b52fc0908439090938a6264851091e723cc29d4e09836a06fc0dd89b09aab12346aa4ddd907e20926eac5e10a75372e26c83b71b7f51ec28f8191032a130438b92b49b4f09b404d841329264c8a6cfc70f0e2e1bb26ccc73f0d3536560e680d49b2702ac6c4c1cb0bf936160e293169afb194c3504d69827a35826b1c1b702e135860db81729abf027404f876d0109356e0d5819901a9355639a94ae98a3185c14149d393a60e1c628953d13a533960708ce49aa320842104d4d8c4a10ca67dc27301993146628844f19f534f641688889a3712aca948c849a1f274c1c18d5e99f7274c1c18e4098a30df44e94c0f857a0d1c44b49d393a614fc77d85411a9a31424e9ccfb155e15b40508c0f0252274a607cd3d06aa354477d8d1b0ada02846078cfb155e007407f93331106343a6a8cd3d1a9b33ec557856d014203d42828507089e11546b1812b1aa24e3473c8501033206842818d4c9aa333ec557856d014234f42278d63025603d40cc84550a0206842818d651a9b0a9432a817d150534f667d8aaf072e3142647c5050a0e369c9c68d4c98a314142838c8e981f038406f8d3d181e18c46284d3d8a0a140c06d80e10866303a67dd4a519f5346e28285030c2a185c607931518a1343e64989d299f755046ad4cc596fa10045b24c518a0a141c6284c5b82d61b641904bab8ada2eac0504c519ba64e346a84bab975615342a78d6313a604b438f856d0e221a8c3408501157e1414a5a4c0f8a0a141c6b0938d1cdd2eae38885010a0a1c7c2b68cf52a992abe282850719224e3463649d38a0a141c6f8938d1aa91d760ea82450f8102866c78005800a02841eb831301420014aa887230e22180c1e983130a021c7c2838e5d1bde39042f682a90d3a398c33e94a0800b02840028cb90626115ca9b8cd881431c6438880a113a62abc4e980a10eba0aa45d58f031dee1b6c7184bab97561b5436c8d7c97573bcc36b82a31c511d764e980a1000a0c4c39187190e2206640d0860518b62eac3ae8cf11de608e411785ef068e38a46c582f118322fc419b82dd1b952eae39181ab0e2206642818c510bde33ec11c822f068e09745d58c0e8ebb316c3ae85ef1b251d7628081090eb9316e2808503198a370c6df809518b636c23aec75d1641340674d84ab1d9d316e2f689a7934e2c824e9cd390142350c0028cb906261c8c38c81ab0e22066411c822f0126346c3798d0f04ba18141a386db0bde30645d982691485028600280a1047a338a050c005014208f465c49ad81ca187c3d140a18462274c4d680a118b5330662b8401186d028615181a10e320bc418987110e3e0aa414e869d0de20f546608cd31a0233240508ccc98b70f5467849d3871e0c4a4d6c2a303421c6417883130e221c7c6bd8e511c320aa414e8e630d3a1bc46e88def01431b6416e867d17e50016189800501420f1c9b083c7062626b4aa88e40935b0f1c1e583132aa201fc0cc81a11ca20a8c70c817f02da26b40628da4935b01fc18981ab0332171c6d280d50be62762150c16d011102860028313014226b405082a11a6a00145268d0b1b3e0c4c69c85911cca14f462d8d470872113c6978d2106a64cdc3fa886713a5316e2c881d51d1a1b5469084371a5e0d4c75a49ad878a4d82150c0a11bba0c4a050c3131b3e14f40028a4d18b6028422082a11a7a0c4c6cf800518b602841c989ac8543)) (q (ReplayFast.packedGroup 6 0x5996328869c90f321e49ed5663a44e06ec0da8a5295e3598c17c82fd15e1598e5f782f71639598604983dca9471ab409e84cb095d527e0498d9481d303a431947dfa85e1f7c0a54c55a93e528c62a4df98ab237e2b2fc4892c9d586eb0d88fa95eb597c17c82fd15e9597e59182f717e559764e78a1ea8a31274a28565b9ff603047b75659827a4d5ab2bd46f109159560848180abbf0424aef53018e56126c980565389fa1964992565189ca0f7a4e7c9cf13a20bec5065293a526052ab27c68d296d273e17c82fd139d59360dd81b113a1592e8e9867b23ad59268e792730cfa49bab23c30505e159160e185148ef70c642e484ef0ef5590e1888344ac130a1cb0482eeac83196c163956c86cf00c41b35503ac82540c16982cd1409590650e89c7058a282aa87c1c10e6a103ca87563f86d60112b1ec5ff2bb558ee24b8a3aaa5758eca9589bb04d626d2b1dca9b138a09a453c4a2b880228aab1cc4db0866118ab1bceb514312e9e2478ba6ac6b126c24a8ba4ac4b064c15f4fb39f6658948e756339ee6473cb18c38523791ade2f986b6ac5f0c740828178ac5b0d541f1561fabf20b1c475561b93060b144b2561586b20d541ee5613a39e46c41bc91bca98b10342018aa49bf300c46fc5419860a0a1c70853d9839a4f621d2d4190749305639b833c97c72bec5f182fb1829311eb0d8c472c2653142468ab0988f586cb0a8c472c3d586eb0d9613298a123454a826b14e9584e24d84952c25586eb0a961f091e586ab15d2090bde481ab14d6290be617bc7dc56299f6e17c47e555a381560fe2ab6c7372ad955a654382c71535091ead18246885310a42414fa3ac5255a41ce83831f4555a67e1838524914a06ab485f30be24a02913c1c3036e06f4525459f8b3e08aa77dcefb1f66489c1bf923eac533ecc937838b247d2b8e5718afaac4f3ecc913839724dd58960949088ac474ea4a5b56218ac60dba067c193019d587eb0f8ac297cb306457e82fb17c9587e54e826b14f5531655e8a9904d629daa5bd4b729891a36ae4868cac3b2a640d88afaac372e9c1358c06ac27584c5d256198126034ab0bc24105de08aa571cb1904d62b8a926c7170e3a14e4319842f003148ce2b98fc7249a0dfc919561598aa304c1358baeac2731041358c02ac2327a420089e4a87b00f41b944778cb20d8ca1e8476ac1f2dfc2458b70ac1b10044bc560b86fa490206bc19101ad4d5614393552c13066c15e560786b60d5422e5605889610d4788560389b612eaaf7c1932bdd4ef616993bca5274a4ca785601899204f496455ff86b653944cf55fd83260af2ad8c4cd2b6252faa92d5250d1557ee3258632abf323bc1668958abeb10041b195f50a2957de2ad8582abeb521ca04541581461004a0a55358382102428a53bd8226196424e81bb0e6e0bf444793bd0fd220bc4469534abe7064c28f55f1857a0aec08e81f8abdf068c06a55ed884e120aaf5c191068d57a60858486abcf170c37655e5a73a1442af1c42b076e12ea183c14d060e578614382eeabbf13c40c0478f8f1e22442b9868aabbb528417d813b28e9576e2ad857eabb3194c34f4dd58bca3752acdc4950372566aaebc28f05dd57569ce8130aba705349aa55d181ea0aaaae6c4a12b99573e38b871d084e193431955cd884e572e241847f023e0dcaae4c35b06ae11faae3c35b0c6214eaae2c07f07b9570e14582bc81170b1c04555b78e1e1c74324869c8df306f424d95b7026a2132346d29b09091a2634686f90d1135866b0850eab8349bc913837d247d56fe0519415822e5052aaec2d32ab950561b18663282956f60888499281f1cbca07559da3a656748dd55bb886e121aacdc0512b3556e6a928686ab6f126c39a8514a8bf0a1c96f46e583621cac266849b28be1b9209ac1110f1a223409a820f011556d602780eea6fb4df42894b3d8222044c59e55b3837a06e44f455b1a57a14426b0d2bd1ac156be80a867d203156b67879015072e401aad5c03907f156a626c8518ab4f064425f5415a82a0fc2ad2c71d0e1e1a72ad1c2d3058a2f6aacdc1132b364bee97d8134aa6f133417e9536ab43139428c559f8222503aacec37d235d566e24e81132b354f1e08882b48fe31cf49e387f0a6831cd49a0559b86c6566632c8476a68306f49a055978e721452acac111026550f60c583f0a683531c24d943ca51b4d04946559388062fe2ac8c65b059a1a2aac7c7390bea1452ac6c6db0dae479a1b3c55906cd562e24d87352b1304d496186868a4f01a4293821aa18f0914863412182420afaac3c40f0e6a561a93dcfcb246e0dfc92952459f7249ec1c59244ab0f070424b8515253e0322a96c5592a5956161c49242ab0706d4ac0c2fd111d55fe41a87e6a3fb3e341c591fca91304f43cc9488988f123c623557d894e10d4243557b8e6e4ef2667c2af0c2e333a948d29123aa17bc8e9557985aa2a6a85cc03f03f53cae85c8f7704063caa85cc20f040242e2abbca6b16b20b145a0557595620d8c55353bd83764ef2621d4b718862af2ab9c035090d55c62148018aadf010c0fc4bfb97f6100460852c58cb64b14a28556d867a3424345528d9f864a347ca4f9b9f563f341be8f9aaad7010423e8374a45717bc9155569a4de17bc93855678e56559632d81112649558e39a81bd09361452970d2e106bd) (q (ReplayFast.packedGroup 6 0x3a0c21b84491dea33fa404c13f1a8a207c67f88091dd23a0eba58f0109fe13ec1e484371d3a3b442c783ad1b8f4ac4ba64809903e33fc09f8d452e963c0427f84fb09f20e047418dc707923a742c783ad1012206c20a80b72875207e09f8d452ea2207cba14ef59dea3b440b4974d2ea737742685743827e3514ba58f0109fe13e4ba1575189f613e441388412e9a3b4421e8ef52e9f05a4268574d89f613f4070841eae9713fc27d84f907aa33fc1e883c71dea3a740b4806b09a25d061d7973d8ffa20ea09fd7411cc21144774813f07025cf4658574987fa3072ba3c19309015d163a68518ae87371cba184149b8f17c46e35743818a371aba0c13f2e7f32c41bc973d9dbe3a0a09fc391073639842288ee880e34acc038821d027e1d52b9dc61f05055ce63a28344ae6f163c1d95735899a0bf49ff57338e72144a3dcc1d50f711fc60e187f0ae630cc43358726ae5f16ec29d52c5893a4b12adac4132b695cb624e9590ae4f010cb93572b8afa14eab94c16906415c9e2b48372ae4b19c424257238a5e1612a3ac13b28ea052ab90c66d0e4e18b4243543da69e157ca1e8043257d207640e87f48c47188c3108726abc71af4af1571f820a4e2ab8ec7470d49380617e95929bfb38046fe81acacd31cec0e1840d2cd15c6e33386650a755c661a0818b2e2f1fa43c6948aae2b1d2c9a853d7837e4f5ab89c659092a1a2ab88c1a307f95c3e9a392cf26894f5e9eb80ccae1b09d4b3755998e9a182a9dfc113092a5662985d3bf2615522e0dc948aae171ce40e084130a29514e169818286370c6ca2957098b66512c04357078cd21212b31d6631eaa459c1cb9132ae0b5bf459889eb04d22d62b31d663073e0e4c7a557038b320f0ab80d3610afd5bfe88a91190daa446ab7ed6fd04ea09ac4ee56fd965209b44f156fba8d2097c2f49620adf300649c5803704bd5bde5ad89ed04ea2e0ab7ac5cf10b55bce298943c9a9b119c6a6845e80bb0174019803907f90bce20582f2ade30dd401e92b4addf172437a562f832a0674047962f29c15bb638b870b0c095bae32a96e989de1bd2b73d289223d599638587152cc95b9632896e3863e1bd2a1fc7370386060c24b943eadc31c5cb6fc70b0c114e0607a9380adbb15f435a49d393a60c4ab6dc7490c19040e3a3860a81fb040c00180fcadb3157c2c156d7958e2b5c1358accadab0be456556d382d205b481753d3a7a63fb2b68c2cf05862a125efcaf717be0bec5ff56cf959a2d7417d8b4697c70be45904af195e22f8ab66c7390e5e3062b65cc4918ae132c58c56899702132c56a53bba7765a22b3bc5770bed5676ace9677236a0de48e050c583fe08348624d6b803a35aa654c54319514c76010931cad5b0894b56564d83725932af6c66d2bd930d63a28c34ab8719bcae153c7859a4f1aa04c5d72811048633a8120aadf15a4ab743eb89fe0faa6afc0651abd0d961a783648f47075c3d143bfa8fe0efa9d7c411275d508e0889422ad93172438b870f063e19543775573807255cab63c5ff2bed5b161c1910aad871cd428855d5837a5752b60d6670cfe1a048ba56bf8022017ab5ec01300bd5aee1bc913ea487490c90c83872451490e1c9837b24855ae61bd8393071a490ab5bc379071e47eab5ad16d07064502b59c19b097d5ac6267883f0fe95abe5938ac705ee2ca2b56c1552c8d5aae18a9452ad530c7c9b7569d85a22afa5ecd69d05860b445ec56a7837a23ba453c0a3114d15962b281f6ad4b087cb234bbf82262efab45cbc305922a629ddd68b04c609c45d647b98b261ee43e045f98e724eec2fc56a3966e0bdc5645689ad122d5a9bdc28726f517d639c85f50a255a867a391170412427299fd2f7267e520ab4fd1cf1ee60e748ee569d98260b2c5e1569b96ae2cfc1638b7ead33445c88483971e8d33166628403081a2d8ab4bc39706fe4952b4ac5790aee2b0aa8ac0732a29297610282af14b95a4e018934283f315940fc569190de5a3e30a8642acdb59b4898968f1e9559b6b36968f06f23d32b36d66d1ea15a3e1c2839122595a36b46839b071a3d2ab46cf51072a44c26b0c1b71ac15a2e608826717315a265be826b165d24d649a96891302099c4a3568984e2098c4a84935926a246c1358924ad0f38bc2535685ad0a3d448ab839722615a16b42838f073a3d2ab42cf59072244daa6bd4d71eb23d341be8f4aa9af535c1c583972259192e38b870f0dde192c9bb560fac1e124424b8b6cad0746bc7b7839723a55a06b408497093229b2b40ca69093a2dfab3fd67f1f163df41c78f82acff59fc1ce839723e159fe8fa8391240d59c6b389166acfb0b1c53f567ba2a63d541ce9166acf3454c7aa8391226551362c88069289a0212b36c37f227952a6a549138acc73d641ca9136a287598cb36913706f2450ab31d131227a0df48ab561dacc658723f5c73b0fd64f72a43d487288d2ef61668bbcab7756ec2535677ab3a0e3c1c191acac3b489cb0e561b8e3a158cae59620abf357e4b0d5593827a13246b14bfb97f61034ac9567586ae3992afdc7170e3a57eab39cf4707224422b38c38f226559be39d8340ac3f1214a5b55f9ac3e0b4cafc566d87060e3c896566b97ae0b1455e5669a87e060ab33d11322ce19f48b550eba1d63d0c1c890eca8231ce4a0853d583861cf428a930527a9) (ReplayFast.packedGroup 6 0xeb4618407980f2128c35e92b507ee067423c84db09791af603c84a30e2e1094b0146b98dc616a41ee44a389fa13e41fa807909fe307c27d8c3908564ad41fb80ab016628bc1ba84110abe310426d9479278910ae27e84f909fe307c27d8c3913261c5c6ea842b2c050fd625284e5093e0fd403c8dbf00f21bec0e7849f091203ac38284ff030e13f46118beb17ea2a84169956d197e0be40288c25281a288223dc6bd0d8214ea09fc5dd256901e627f84fd09f2128c1db8ca5183e01e42528c2280f301e4075813f1dda128c1db84fd194a13fc27c8c1f039e2fd42448b0b1d922a8421b82d31caa0e4465f413f89fe13f465284a3076e03ac03c8cb708f6308c27c8c1f039e2fd4244813f0e0a13dc0c386b9184a2a841698cbf2ada0e4436b8e4f078e3bc223dc4fd09f213fc60f950915422884028847a996f13f427c84ff09460edc6528c1f00f203ac09f84a509fa13fc27c8c1f039e2fd4244870509ee061c61186b91542309416986d92ad9329624f8ca509460edc27f84f9094230c2652c4a3093e03ac27c83b709fe122455283ad875a2d8a35cd3eb0e861ae40cb95e72e01317e3828187031a1bf4a9244a380f20fd424f84a2961703ac09f8ddd1cc23be441383c7079e1fdc72a8cf3103b151ca5a44a389f613e4251848901d6158e55b84f909f6312c5ba83ad80aa0eb228bc0ab07f9128e03c84a107e911ee0308ca487eb03ac27d84fd09f230e40e78c0107ea30eca778a2d155a11ec2528c3c88f712241698051197d0fd627e84fb09f230e40e78c0109fe307424480eb0e0a061c1fa8c3d08222ab451682d3281a55b465f8c3f008e0bf46c28b0a87eb13ec27c84fd187254242088a2c80f313fc27d84fd09f201e41e683cb07ea307461c851708f630ec20893d9145911ee27d84fd09fe4b0460e43f589fe13f427c84d9076e307a1d6c2d5197d01e61e280790796396c26d84fb09f20eb41fa80eb1caa128c2c343ad80f203ac1e28e5509b60eb41ac847b094616142af8e35070a322ca58806126320f0a23dc0eb1caa13fc27d84f9184e20f42ee847b0abe15f42b1447b8a76317c27d84f709f22dd42c28699156e18ac6f692df05922f4a1facda3189101e624f839109b60eb41fa80790786067423d847907fa17740758379196d11ee27d84f909b62adc1d683f500f20f2c1e18359091203ac22684a1103a312c23d8cbf294e0b4c6054cbf8e0a061c0c686fd258d32deafb8e7c87eb10d422683f498c31774aed43f5827e151c1e683f51cc2209c3fb92db25d2008c65b43f5875a136c40e813f0a8e34b4012823506b20f2c27284f1094211ec1fa85dd2dbd08d627f84fb09f208d240ec0eb027e3b2469d8e61104e39ea23ec391195511ee2bf95db107a157c2b143f588f6318427b847d016e0fd223dc47b06f239b21fac5dd0ac60fd4393447d8bd613fc27c92e9103a10521fac74f08fa0fd4a19483d8aba19b429d4563ae2255f21d6c3bd09fe13ec27c83b9046b127c61340eb81d6158c1c7839d1dbe322a075c0eb08920eb2075c3ad01d604fc11a84371d8a1854730882110f6324c7024235827e14fc11a85ed0daa33fc420884310d2220c97e40eb8ac60eb409f8235071e17b429f8c5f1c9e377436a8e451da238ec1ce80eb1915158e2b183ad027e08d41c783831c6a39dc6ee8e828ac70eb41c78383089238d21d6c13f046a0e3c1d68cbf107a158c6ee83991d8132fe1cc8e48907b0eb411a813f07323b041e28e911cc24ac440f456387323b5a1d6c399071e39241d68ced0ac60f4c76b4563827e08d41c78e490bda14fc36a8ed107923a421d6c13f046a0e3c72485ed09fe13e421e8ed719fe20f440d8cbf082908d611a83ad071e396a1d6c235027e0eb466883cf071e0e0c1ce8e35191600e47748e4508f2355ca9c856319af4ad4055805a99a308d466883db075a04fc1c78cd71c76202440688271cc210d47224cd1871e04fc11a83ad19ae0e0c71a8cd119bb0e746454cd18796393c62f84fb09f203ac7228e61104a20fc268816d02d2385c1518d1e81d700e427d84f709fa13e423c8d572a7214c41db83f5187210cc6a280ea875b08d41cc83ac997f03146dc43ad871e392211ac13f09f613e41cc83ad07aa0f441e3823519da3b5c7488809101a209c42084d11cc205a476084451a6508d609f84fb09f2114421b8235104a39846738ec51d1634b44048169101a2104268423589f613e4405883f19f233bc66e8cb709a20ed40b58cbf046a334267cc83f101613ec27c88091d2a5d3c69243ad873204fc27d84f91dc60eb467c8e0d10123a641e28ef108a210dc6a08ecd02d25d4c7304e0d87323b8c706813e875b0e64771813f075a383640688271cc210dc76643ad87a63bc41e48e9907323b8c09f84ff09f60eb42958451086e35047668e0d19c920a63a485188b2720a444143b589fe13ec039859307693ba630a8e61104221ec6498dec9c1b208443d8c931c193b462c7881f254e16ba74ec81f2e7a33fa741c4371cd9202627f84fb1011398627d84fd0c2a10726eec4fb09fa185467f8ddd083933fe27d84f919fd368e2f88da29a8b073402d4cb189f613f430a8cb106bd33fe36a84ce99634eb420e481f89fe13ec2c783ac901301ac1d7413f827e39841c8973e827f04fc6a2880919620e6c77484fb09f2))))) (q (q (q (ReplayFast.packedGroup 6 0x262427e8c1f09f6309c03c85630856110c22a866d2965158e24484f9087e13fc27e8c1f00f218d43828187031a1bf455285631862113c7168cab194a2f2a2b1c4f9087e13fc27e84a1183d10ae21f8c61085654142b146e9854a0a7c17744a38f321b8221fc43f0946136ca3d4685963210444eb44a3887e1c3403c84a30cee1a14374874d0ea222246768a370b0e10aa444c49f19d91ba627c84fb087e128c34284fd187201e455b82d3059a302c5e9874f25be312414d841114661b7e0e583428d0b28b4251843f09f613e436f8685189a1d143a08c0b0d2a3122342c4a30d0a224c3f788890f9a28b421f870b09f6061c0c684f90dd2302c5108c148dd310fc27d84f90e9e3124208888a8dbf128c3428a2d087e01e431a870109f6063437e84f90dbe312420886e91117364c51946df8e821d3c62686df18151a1603c86350e0a1bf434383990d091b7e385888911161f3444086df14430bd417e82f916262fb4945830704fe0ad45e946e989f613e427e8c39094619dc21f80790bd610442b9875314661ba40558ef9144215fa516c43f09f613f43a68ab91876104451680ab293d2ae621f874d094619dc3868079093e28dc2b1842b06d215fa51bc49f0886115461084828d2b01e431a8705030e1bf42f685f119ad128e21f84a30ea22ae434a44a3887e28dc251870f09f613e44cd8c4b0e8e31242088a33015628845f592b4957313ec3a48c0d15720b3c5bc4695887e1a5451bc4fb09fa13e461c874918791a5651b843f0e261c3c385807909f613dc27c8c4b0d2a4b3470383991bfd28de21f84fb0e921d34627849f082228dc2728c01839a146a556c6e1283e305235ec6bd07f9128e3268078887f01e4326843f09b6128a21fc4a318022ab403c84fb09ee13e44cd843f08aa112c61283690856375429d8cf30e2a1c843348cef2e0133ce24181a3034a4ad42d08726894701e46008cf906d233cc55684f909f6128c326899b17d533e603c864d155a300425184fb09f233cc4cd80791baa0ff40d183b90a7619c4a67972499e72ab427c84fb0946266c600807919e61b041fb86251ba933ce03c864d155a128c27c84fb1336375427c84a3155a13ec600836913364ad40558a330822312429d8cef8b724b02251cc01076e10942514c0198022ab427c84fd132613ec61c8cf32bc60edc6ea947719dd33ce27d84f909fa30e41db84fb09f213f461c80790946137421c84430abe10aa677c47b0a760f042604c01955a13f427c84fb09b630e2556c4e50a32127c28c8489039e4f0403c86350e0a13ec0c3818d0dfa13f46e58a2d18022ab42528051187a0b4cac44ced89f613f460082d31559339e0ac86c505dd33760cb851e99570e441c28e3488fb32ac23e8e5499af0d04684868499a3218c9734cb7acd63042655c38f19b932961669588944317941b483fc885710ac72483991ca910ae1c7838d1db903ae04983da80f301e4075842b2b5201e4075842b14421c3426b948f1843064c28d4a2180f210ac07584ff09fa329426b85190a361d340e68c2108222882652c42b1b9603aa62fc153003119b6338843188f610c429d83bd097510c6218866c885713e427f842b09fa307c03c8cab18be3294336c66d2b9532ae07580790ce2136ca47819b077d329627c84ff0856262427e8c1f01d611ec29d8c5f077a580a62fc42501d510ae62f80eb084a10aa2b1c5631c920de4739456387020e3471a442b81d601e41db8563085632dc2af8d5318c1158e27e84f90ac510ae07583b718be10ac21e84dc885703ac1db8c5f194a0dd401e842a994b0d6c2f2836d256a02bca0b4c5f81d60edc62f4c6198c239241c88ca098c30e6c1c68c8a885710ac95a4c5f81d6136c2514c25890211fc0d1871d07f903ae03c8c25194a13ec27c84fd18724b545e984ff184e03ac6688c4b18be11842318c61078a1b041b58cd709f613e462584ff184e1774aed8ab7093a3b72630c079184a329427d84f901d613f461c92d517a633446258c5f00f230942318461078a318262fc4fb09f203d455b82cd18bd318665284fb09f233446258c2500f213f461c92d517a613fc61380eb0dfa11841e98c6109061c7495a80ab14662adc16692c498c3334427c8ca509f613fc61381a3019e4ad46308caa99a301e461284fb09f213f46528c390cd2120c27f8c27133633441dd929a99a313ec27c84fd194a30e427f8c27184a01e4334848303464ad465fc70f0d3d317e24e8c5e984b3094652c07909fe13ec27e8ca509ca146428d870f0e921d340c981cd195615fc2af97252e9132ae03c80eb1dba0e6c1c08cab287639f265bc07901d63b741c68e54994b01e40ca84e50a35309627f84fb09fa13e461c8c27184a0dac65280af09f213ec27e8c3906b655c2652c4ff09f613e46138ca5256a13f461c8c2506d20d6c1dc84270a75329627d84f909fa30e427f8c2706b63292612c4f909f613fc61384fd18720d6c61283fd194b109c6ea4c2589f213ec27f8c2709fa30e403c81a32e4a121438e866d07ee2fae1dc853a96171d1c96046c187ee0fe438e86bd8346121a2b1c3f72b4617745178411188113761fb83f90e2e51aa251c4bb097a1c5ca3b43f582b2501a1d6c4dd291901e61fa848901d613ec27c84a300f212842b1407987ea128c24480eb09fe13e403c84a1154a) (ReplayFast.packedGroup 6 0x7960a08d87005e3b9c0f282a51c4907962c880fb05ba364410c41418282008c1178cea828300bc77382a902823894199832f2a323a3c69880df045e33ac03581672a2602220a0c02f054a3b9a017c545069a0cbc199802f1b0e5464747858f045e33ac011933700d61fcc3fd87f70ffa1e2443783b3268a0f940a08d311042163c07d81d318c60c8c0f28dd71a063afc30a80e108425a3c256836510ae190407f8659277e1b3c2a9951683cb03640e9861701be215c3aa81e718a1050607d81d318c60c8c14e8dd70c2e215c2ac854f0aae154c7388edb2a0a327c015800d01ca050432086430e561b2c36a941d10b900be43085910a8a318c07d83231a620b8499b802f03ca375a170cd310b2215141ae8c6301f60c8c0af8dd725b600be06f8617004a0d340e987f30ff61fdc06c88570f1200bc4378c51050a154c42980ff0c82190c09d82e10362559a430c54501f630f49748db7048a21849598863187530f63fa8867187716443eb82a31c4907962c8854506ba0d3407d81d3053a340c0af8d311d7e008c034933701c218543f987552566215c0f2948298731414a244c318b0a4e5a615c5310b0930a63a68c258b8e18225e3c0a91b2a1d34a7783d70c111986054949e8cbb1f6426686af0276052c17d94f329e24b2ca5f865d0cc22f1a216c61501c2541a0a9c153085a12f2611d0cd21ee0b748834077860a01da610c2471585307e19481110f3d18e631c85ad0db930760cd82ee867f1cc409e84cb067d0bce04e82f2981b0bdc9ee813b2931302e3a5964297ef1d2c1a24bf5840a08243454bed8e9e0d125f5c409285d2f4e35f95d6862f071c18b83429797126428a4bc584da173c39c970b08264ee25d0c31d29cd2c4e072973a8e0b098c3824b03a3ea47c41c191ee95d30f6cb8183e295970b44abc4ab995860b3c60b4ab78a5e1602552d3a92ade0482516c66b0579288e14482b894434ddc302488b894a1a820f0c1e10ea9078e07d832f06622b2c0ed8ae883bf03ec1978331066636840f18d791442222c66a815f1b9e08e40ef8e149117368407d8a2d03c635e45118e591b422884a4187b10f4e03eca968e3303c635e45118e591b422884a4192b310c6164439294ff1116394a551c0c10109078e5118e590e361c4c199822f03c62a8c1168e15154a0aa472f86ef0dae2cd2552c2f5065e065c0cf8333065a05e4b574aa39b4203ec516c1ff1bd5078e5118da101f61c943898331065a078c131826703b618245e241e3944639641178cd52a36368438d8713065a078c1368269045a3854516886b0eea28dc68e82a92a02397a51bc02102ce0222516ca231cb208bc199832f2a3238e42c7822d1c2a065c0cf832d0fae16cc72f86c9055205e4b6741e3944639641178cd5045a385451681e31b9d28b6197833119760a7c14e8e431cbe4c7468e41e3945a08b470a8333065e546471c8a231cb2163c1a880fb03a61c6c3898331146e0aa472f86ef0c2e1b5c97981e3168928de70a8333065e546471c8a231cb208bc66a951b0b1e0d446d080fb03a6065c0cf8331065a34740bc802101be059c9a3876d0eee1d5443681e10b6209ac5754a2d845a38541178cd5144639646d08197033e0cb42a18e5f055234740bc8deb02ce0cdc5664a2394460bd46d08197033e0ccc1968231047a35e45108cd5145a373c14e8d1d02f2059c56f83371bd528b607d832f06620ccc0efc2dd03be2e22511c23b1c29288607d82451af1222e2af85830b0a22263a386088f331a5c2c24785837606fc4e147518bae56fa382c2c303b64272380d6d31fa205ac7f1466d835614040cc85070e0110fe06a843e88573ab439181ab0e2214040cc8507085619b411e85c70e030354513466d87be024c21fc609144d10ae756843f1ca219b418985631cf20e0476c84511a720d3c1e48a4d078e33c46c58ef3004201a42c8842a8cdb3ab41c1839d1cfd10c60ea80690ea910ae2b18e7908623bdc221844f08b63b1c76c8d39085619b46b2865326f119b623581d300620034415866d084110c62b18e790a8610c43808d650ab21a542158d39088a3b1c0728e568e03150c2b093790b0619dc2f5864119fa16c237ec78501fd1a560e996928cdb187c14f8dda8ac7141428383be88fb171c513443f8a0e3ab4aa8837907220c4c73c9505194d10ae07080df085510c630b86150857376c54b8ec68683185421142358e9e18120c6c4cd036e4e9a0c3c6470a7501e627e84fb09fe10fc1a08079046a307206bd62f269101e606b84d9039e0d0424480d7087e01e431a870509fe061c0c686fd09fa127c22784a518462fd455082d32b12011c655847d077f157c1b7434181ae01e4215834109b2146c0c88443077d0d0603c842b08aa13fc21f84fb01ae14845fb80790c6a1c040c386fd0a36072428c81cd15462c0c3a4874d0e86288c6158c29185a09d416982fd06821a5463243bf897e1c2c28c415782ae317a06bc56309fa13e427f843f183e01e431a8705030e063437e9727077e10ac2448479089612845528c3101ae11f40239589059a04845e540d789fe13ec27c8c2729ca5c9c4c495050abe11ec2bf84bf0976035ca1e8a25174254640288c7118d6091463b43bf89f210fc27f898909fa307c27d8c2700f2113c22a842508620efc338819b291d158e27f84f9087e)) (q (ReplayFast.packedGroup 6 0x126c0ec94d31c510b9e6bc82e7002614cca55819503f64afa173c74f0bbe0ccc29c85370cd64c441a28191032606540cc947f145a4ed4393831505ce1b1a6bccd791c6b3bf4719c01306aa0d5c02d8e649af3237c6c888d708060d5c1ac835b04f223641b19715118e073c920923b247a237425584cd11b6523447142338efe0c5c11947958f2a268c39c89a88f2b1ccc39a89a084f312846f642338efe35e411983491c6a01fc1aa83590f2a09e470b8e2d8b920f6270bce17134909e63bf8d7900fe38d41a482330f2a09e41aa853306ae4d742c18e6498630d541ad865308b909e62f585c7186209e418c864f0de909e66c88243134a263c47e849904f11e566c88e3b28aa0ccc29c853706aa0d6c36486c71c0a10ac3ca85df0e9e171c9cb8c31259a16dc22e42339c5a08cc7194c318a661d3c2e38c308f2b06cc3ca81e7123e25c44b5897304e652523cac1b30f2a1e4c94e884b285e24bc4c489a1013a09cc0654e43986a0c44716899e9c770d541ac83d90b8e38ec4d0840b131138ee2048413131538d66c889091af20d541ac88ff1c6a0f6271cc9031c5e242a71ac07f0b52171c0e78911121e09cc98f4e3386b20d6ca3f84bb033a1c5c12e4e2d86b20d6ca3f84bb1c4b0644385834697cb0bec5f24e178992267a70ad67700a64c6a706c35906b65232703c5d5285d381670284cb099a266a702c90f098e24326ffc4f1120d37b633495c890cb0d5c1ad865b0cb22564717897a84f310240e0809d0a1e213c94e94590192014c6f682790b661ef44324ded86aa0d5c927837f246937ae08484648eff1dfc2e3877f0a66181cb8e85849bb712644774dd786aa0d642e383d89b9f195422e492589ca0f6a3bfc77f124936fe27783d89b7302541aa835909e20f6a3bfcd9112f226042e688d5013a09cc3bf89850e5a36e49d74db785f653c23bfc77f10ef0eb44be477fa6ba2354029898104e636444bc85cd0816027443b897f1b6e4f9c40c877f019a36e60dc88ee9b6f2604299835b09d6160c2bb8fc71b4712ac7de487784e6070439c80cd253a1df442788772e164c8c2fd8489098a15d44c1864f2c0d0eb61ac835b075936462f48d909b4325a435683f512f936461ab8359016a0ffa48dc91b04de098c467491b919609a448d4d8b86ae0d642ee83fe9b0f17741fb4d85829e51fa28fc70f0a3d1bde05a86f69af30d541ac83da9acb417c83384ab20c52886298857d1441355e33582bb271e57c23e9c1bd26021f4c9e34d4586222fb26a0c7bb28f934ee05b80609a732c8c16a8a589a674eb42114d318b8e5c72696c49914dd34962f887de9a3f09d45ab46eb89de1192373c6eb0dce1c9a68ec3cb2569344e1438a2c8b2f165c5be481390265022684c4cd036e4fba0e6c1cd2db533e6152824099e72cd45c2826b16b9165e4f4826d165d16562ca85970e4d33c624d8111059a52e2677d537139533b652d826d136531c6638827304e226ea675c5c10a75335e521826f183133561378c1099570c740c04c7798ee29aa653c70b0c652f9639784cd25252f8e24d953695e72f945f18af305fa2fc25f1c2f717c53296331811325f6500a64fc1950e1e097263bc9c504de2a6a638c9b314c209d453544298cd210a2635cc6b0be648aa635d2290be248da632ca9d04e229b2631c3b925693186b7b8c6104e609c450e4c61948209bc60b4c5fa51258aa10dcb3304da27b2004c2450b223a6c004821a989f4cdc0119466989b03140b3808698934acc6684c3d8cd2120a61dc0230a6b0314a8e434d8a6a0d325cdc895173609941318a1a973727f41378b9a90c342d412290e490a7185c142480fac72119a3e3c2032165182e386871d0c151ed616e8d1304391ec6a8a92ab0f811b2eab787bb27664b7c9c64495892a044c97d93be8aaf02a412f4553815604fa23ac3a90cc6500c23a8361095a0ffc2e5885a876706dc264851286cb15dc39c840d09324c2a1a6c22325590c8e3d887bd04f50b86298857e854307ec9a6803b04b908662da880f2669079e09d82fb02e50796265948883c307844f7827516b907861388273143d05061229482805f00bc10c8dd6805f00bc0ef80fb034a1c6c0d48713032e067c1988721065a050471281e105523b9c6fe869f055e079c1e88ee10dde1b5c0f241e781f6065c0cf81a5035207846fe82af0e421c4c154869f1dce0504712871b06620cb476a86f10db207965ee8bc905a62a2a0f0c1411c4a03ec0e9871b065e1c4c0cb819f06620ccc69880df03ca3b540be816b03ce361ca8c8231045e3a3c77086f319d60d4403586db0042078c5778ae703c21db20f3c0fb065e0ccc0f341e5805e077c1e981e483cf36dc16e824515b9079669881411c4a33ac0b38197033e05e407d81a5065e06a4198832d1bfa0abc5238aeb059e5a8a0f1c06b054105060d281a90e26065c0cf83310e420cb415281e6805f00bc770823b0432375c0f28d31028201fc0178ee10462361c1978197033e0ccc712817902ce0b740f18adc843306940d48713032e067c1988721065a0a7c0f3cdfd0d3e225a0f2c02f1dc208c46c382a31c4a06940d48197033e37f47548db6828300bc770823d19d500be0178ee702820a7c6eb4141805e3b9c0a08d8703ca1ed43e382a51c4a0b7407d81a50352065c0cf82a91a6237f406f82af0501) (q (ReplayFast.packedGroup 6 0x23c2758984819b09e44c088d50152251c1f684c51b4e023c4c280cd09c225f2066c8d5015209e49438981030a07044a385cf098a17e40669323011e552c29e8e2310924c4c12a854f265a16444198985116e0d2c27a92f3120e1ac443a43ed91aa06140e080a9128e09e44c085cf250e58b42d48ddb2821033646a8185038209e44c087390152251c2e7928701361314991954b262a213c94e838b019909e604789850467170c11941c78caa1bd20c2c4130812260405e8978811f071c4838095011e16a4b0a408f89da25fc39781c7120e261c054894706560fb4047865d1b0a25f4263889910ca260c13c897b11421b7444f88510fc6144c286818508da12ba450c65d038e241c1aa835b0c6a37aa44cc72f09f20d541ad885d10b6214444c850d0dba122431a845c8cbb071c6ff408f811e2604276897f017a5832047c1c7120e13c4276897f038e241c6c2897d098e228432e96a7011d19761ab8359080e1972047c4ed12fe071c4838d8512fa131c450898727de0bd4047949329cd228605489470b9e17ac46a92870382104c2fc44ed838e241c1aa835909da198604a83da838f261c054894706560d541ac81c71306219439583ed11fe25fc45082fb125e216c44c866103662354049966107b616a426286e28cc322840e389830e56261c1f680a9128e0cac43288ff12fe24bc451813b0cc124be27d84ff12fa372c4bc48a1925e261c1ad835912d20fd44be813d038e260c39588650152251c19583ed09f6228c330c6610f3e2564450897a92b30d5c1ad88ef9c5e256408888ee930f0d641ad86af1b4123fe1f681c713061cac43280a9128e0cac1ac835b09f206dc2668ddb0a222124428885d29e636821f6c0a9128e0d5c1ac85cb0bae0fdc4bc41c78cc2071c4bf872f07da25f46ed827912f602a44a3832b2c02228608988ee8cc302a44a3835706b2026c05188d50cbb568c4bc43ed84f225ec0e3897f099a1cbc054894706560d541ab835906b60fd426d8969097651fc09d8717033a0ffc4bc80a30ca61174477848925f1071e25284e5186102f61ab83591b0d02a61f680bd038e4cac4c288ff12d21abc483813b015222844c0872d1b2225e42e684ff116e090c1a5866112fe06dc26684072e664df4424884b0fb253cc3c988812942195c0f3865d01be00844ac8d5f28dd24be0d888ee91ff02f40e383ed265602a44c288a11302241c6c8897906b60d641fa897d043e0c14330809312fe09040db84070b5252ea054c0bd038e0fb49958985120e02a417a82fb12d24fe410f82590e2e0bb4143936491430fb405e81c72656261448388a105f64edc4b448a1838e02f41f6932b120e21dc4bf81b7279608544c2835506b20d6c450942f0fbe212c4b4879307ea25f4a5d8d690b525712450c0bd265621dc4bf8d912c1921de2ef8bc68eff381470b891487db02f4993887709de071c483877f12fe08cc6c88979027a13240db85a909fe0d541ab835b0802376c287884910aa22842e189810b9a1ce4ac788ff245e393490f84ad07da0d8c42d879f12f6195caf448ff880213241ab960a914313241ac925a8eff503405e423386aa0d646df41c7a7e202f63bf81c7017a351461a82331b2224bc18b8909122a244439688a111fd24be18b88e4914306e4139809d0b9a4eba08bc317120502f63bf81c7046613147018117017a51546c8835706b60d24450898f12ee259c4d2809d064e04ec7178d45081226644d5873926ad22861888d9111420bec4978d4526ba249c4c5804f04e63d22497c8a102760c9c1a48311036613fc04e89871af235143b2892f13421de4027840b19f5261e17d86af03661024684942f0fbe16a442582150f26090403f81e691430d24a2a81b31b2225ac4b8809d1a8a102448f897328e650ba05ec11728aa08cc0d984c51b220d641ad832902220c441a48beb017a25ac4b884ff013a1024a1788490eca04dc09e896f09861c2cb2140bd82220ca40d984c51b2204ec17d88a113121cbc4c392c92b6202ec05e911e930f126c247898d04f2261a450c2fb0276044419482ad0366004c29984ff013a307c3b2818f11421e443ee81e7029601fc10a82410b5207eca7892d30e5a1cbc4d04beb862206cc4c78977134a13fc04e813b183e21549918bed1355045e1198d91022e027447841179b222faca2a82330366131408b88fd11d623b435782fb02760c441a48d45068a23dc47c870d2cae4c8a08bcd9117d6515408b813b11d92fae27f88f0822f364408b885511e223f41a48beb11ed045e19481b30f3e042c08b85390a6e14cc1ab835b11e6121c38696429c0730d43bf4d7986ae0d6c088811311a72584468ce2f132508ce119834911b908ce11988df0e9e4bba119c23318162382119c739098a0c5c46381b71b22235c203851310a2173427f835706b65154469832704660c5642e865b0cb20b9e4688e2f11b108ce1ac835b0d4e1abc35988e311b61d1418c95eb0985071e3bf82331af21d3c9a888c705ce23846bc81c7118a232c16a835706b638bc46c81130692237424687351b22235c1ac94ab032251fc46d84c9027a46fc8e48e0307da4b220e3c2e711c235e41a488dd11a20c5447194ab035e06540e392bf118e23140ec94d326010c5617388e11af24ca470688c711b60c541a488dd0e6a51140ca88c5257e) (ReplayFast.packedGroup 6 0x117423280f502122454072884d0f1a04cc166968712cd05861ab835b0226044418740e58e6a06f427c895906aa0d5c1ac835b1c52558c4cf95ff28fe12ec4bb84dd026e066c38a86a7064e263c1ec83db090e54d420382371332238c4d581130cb24f2c3668954802f0d541ac801709e2198200bc017135e23f431a8959122a039439a81bd09f225641ab835b02c202a40478955065608d4448822b059a259c717899902260cf442483e12c02025c04d80a311c6263c947952687c30cac4cf850f28fe549c09b88e301361d9219ec73512b238a472142358e6a06f44ac835706b20d6c4288e29133e51fc25d84dd026e066c38a898f295e121c089899884571cd44ac835706b608aa0b0c735037a25641ab835b05a60584115c6871aaa196c187416192b2224444988510fde38a419e95ff05ee25da00bc63512b20d541ac872f0c3a08ac00b8d910152058411a88e5116e2424169868711222144a9a80eb118d08d64ac835906b60bf4a9b84cd07d60b4c35386ad097623d20b0c35906b6244c17e84cd07d61a9c35684bb1339005e00b861d04561cbc31a850912b20d641ad823509761dfc0b0808f244e4e1c426884b10aa223444087ef07c2244c4ce82fd125d0f864ac83e111ca22dc169868687c30bf4ac0892f05a623d20b0c35b06b212ec397863509f2256421182f52c861c343a7816111f623d447288e911f21ab471482fb0656173c424885b0cb2196c4ad88ea82c31d3c17a835b06b212ec1aa872f09f225640de85111092212c44087c905f6059c0b08689133a254c4d486ad1b4e1b7447085a901260f82344c959037a1444426888d0e9e1c344868d550d121a1c32d895b12d715cc4b1495b86ae0d6c717960912d9252e1ab835b127e38bc4a5490d8e1a0b34092890d1282582449f490d8e1a256419592c9012e028c947896b2c12256a3e4c9131202243448888b706561ab4b7a42358c6a1424353870b0f9251fc3bf83eb046a239417e8969ac86023a11ac6350d4e0fac17a870b0e5e13e44ac81bd0a222134424884b111a220436e85a9046a0bf41a2808e92530d5c1ad89291c5e247211ac7170d4e25644898901065622dc343885b0d060b4c2e7856d011e08d448848b786ae0d6c32c865b1c711f2638b86a70e2a1cbc27c835706b20d6c09b819b033a121c1ff87c9099a23944898901121624240de832b0226196436647c986ae1c541ad819b090e064438586a70c6a25641f587af011e4e1c17e884d11ca244c485888d05a635523d7c2f5068d1b961758e2505d91b362eb8d1888470d541ac835b07d61a9c35786ad0d5212ec4b7899d121a23d418086e501ee47cc8ff920d2a9e108a30ec01709e203d42a840178456005c2aac1090aa30254655429b932238bc4af422b92b2039622588b6802f18d4284835b12d2114c00b82f5053608ac3bf9091208603941f586ad0f9218721f5c959031a4e9c0de88e484571cbc4ac835706b20d6ca3f84bb03361c543538487057a0634485890311ca244c0898659059a06f4adc40178e5e14241ab835906b6005c82f905d1a2e418c83384cd1c0a2394a3f84bb037a04dc0cd819d0e2a1a9c38b848707fe242c1f58908802f1cbc31a850909f225641aa835706b20d6c4bd877f212241cc841907d002e0b6c2a888e5121a06f435685111092212c440822b0db915461ab907d06b2420c1aa907306b64244397863509f225640db8511109a2124425888d110208ac36e86ff0d5a26741be8682845734dc366858f0a8a0a7c82181d7135a15442aa885a802f0d54284877f20e61cbc31a8959002e14dc5e388ed120a25bc0de813d05fa38a4054884b04561e4c440902902de1ebc4c34bc78a121dfc00b853705f202a4115902905ba0a7c821497b86b20d6c1fa947f097606443858bc705f225ea5e3c90505fa25ee1a3808e92d322dc4acc95909120d541ad845d0552117a142c61f050925664ac848b12b225ec4b4495989ca25ec4ac8992930f1b744c2c6af0d5a25ba4c1c39924412606192832b0152253a2fdc73b04d617ea4bfc5cd0b9e25f64c48d91129d13a6274890892f713944bd45f5880e17342fa497b891237b44bd8499093a268a4bdc4891bda23dc24b88fa92d314e429b853312d125e627884ef122925a624c88f292b3124c47b4947836a04f40b8492f8d5a1cc437047db8fb65282493c1a10e4d241e2a3861716261f2c442864091ff19ac15d428581ca0b7414292a3266923be03f961491ab5a4443448b7ad7a1d12452d5c106f20e3c92448a386c62292450c74b2641227e08a8899882650a2432c72f2b611d161aa83571df51ac64948363124d197695993348a270a1c15d82b90e2a3072287c35906b61c2c3a284bb133d13d638a870b0d3d13b638a86ee89c338bc4cb446d86fe4022187c9671c5e266213cd4cd011d0616194832b127d0336187814d29cd023e0c2897f06ae03341ac95a312f2100405489470146175c6ed84f9011e2614195835b075a09e41f6897d120e13240db850f109220443b283f106c623bc4bd43ed875a005c1aa84f501222ba213cc08f130a0eb44be80cd026e04f40a3890712d213d418794e6830b0334047940d13090336047898506aa0d6471680cd00fe09e44c088d50152251c26281851b4e25fa066c08f130a03344bf84eb2c5a023c2e48984830b)))) (q (q (ReplayFast.packedGroup 6 0x1f8c3ec8e3101ee03e407289a112fe01bc0c4809f0eda048c4cd83f509b612ec4b8947f0e2a53cc0cd84870cb2264a075c35506b203aa091c4cb261a4d1c0b940e581520bf40ae835906b64f2c10a80d3029601fc4b883f50efe4f344cd40dd9af22564025806f12fe268405e89890bae253c05482fd05a60144abd40bb85a6560a037c72b036235e44c0835706b20d6c037899b09b651fc25d813703361c5435384872ca6264a037c72b036235e44c0835706b613ec356813d031e559442e89610cb22342025c09d013625f2014c35506b2249427280931bae38d200bc74d0c11003606e80e50052005c006804b0152023c4ac84cd0e5e06dc28888490fb2057427c834b00de267445d894d065602ec07a80f9024626144b782fb2942052c09d83eb0c2e085ca1183110eca1b7c04d88da82470c04091895f0fa609fc155412386020a1c15540bb92b2133439781b70a2221343c6835706b602ec099955502220a6a05dc2d5125502e617d937e80df2564266872f036e1444425879306aa0d641ad84db08ca51fc25d80f5026e064438587af02e1012e4ac84cd0e5e06dc288884b0f260d541ac835b2a6e0b4c4ce83f509b625d49c08464801b2564266872f036e144442a87ef10962204424883306961ab409e930d017203dc07c800d011e0c9417e9537286a56c437182d3117e045c6af80bb2e1d003600682f5099a1cbc4ac81b70a22212c44086ad0dc616a409e88ef2b61003619a80a9017203d407c80f7099a1ab44ac872f036e14444248833027a12bc986884d105e13e41a581310286048c0c2804b012e062c037809b013a0264459893f129200343e98475105653e2091c33501522564266872f036e144442487d91a8a0aac13f8287294225cc48f88991281012e0db8959099a1cbc288885509f2307c07c80f7109a22341a58185116a4b24089810f024a048c02584211056561c035800c82870cd405481430dbe233a0a1c0f712b2133439781b70a2221243ec884d111a215427c835706b60cac0a192c9183e042c08981250096108441587cb162652840a293210e1a1c2c243895b12b905161ab835b05cd050e051809706ae0d6436f83f911ad04c619a80a912a60cac08b80a3013626346c988e0822f25640db851110aa13e41ab835b2592307c08984e112c902e64ac84cd0e5e06dc288884b0f260d2c70095930152023c17a82fb017222fc4a989750dbe238444f8d45135102e64ac84cd0e5e06dc288884b0f26564c17d82f51c02023c05486ad109a1e3408b80b9026204441668132826325640db8511069622d449f8957113e2fb44b140b98e5e133409e8959036e144442587931c0202a4ac986ad011e0bd408b816f01062124419930d00d60bec2578881109a20bc3c6834b06ae0d6c1568e2f1a8a050c08993bf0832106c09880c30092030405c92c906561c1c45989512a9617e43b086390a9a163c3d04143869622e44b68995113e252a08bc1170dbe2fb446f411792b21cbc288885109f20d5c1ad86df119e0cac2e7831481bb25640728029099a1cbc0db851110961e4c00b814311ea1ab409e80dd118a045c7009593011e0bd436f4117822e0bf413c411792b21cbc0db81172b61050e1aa835906b60fd426d88ed08ca0bec09d80f502e103764ac84cd0e5e06dc288884b0f261ab406e81171c02564c054808f11d2050c17d88ec828722bc1a58305113e2fb447c411780fe2564266872f036e1444425888106aa0d640b386b881bb13344ac872f279e0bf4054808f11d2590c6d3874f11f100a600b835506b600a406e88e48053005c1aa835b005203744894029837a039439780170a1213e44ac835506ae0d641ad80290f161e34416884d2ac614442628465021222dc70283f528fe12ec26e890503361c5448494f3090e0fa49df890a8053039400b835506ae0d6c0148e2f022e037428489591216044ca5c8047094e1d1208bc0e505a60b54054808f062e045ca6688c6822f240445b831111621cbc27c895906962fb448885cf2e16045442494f3120900a601482cd022e57e2014c1bd0e5e25641aa835b028611942628511109a22340148cf109e2240a0a1c95901ea04240998111120500a60de872f09f225641a5835506b61f3c014804b0286044432d93c72b22531c099868703ae037c29f82090a9e00ac07a801d25ae11943c084c50f4a036442b85111d3607a442485d129e5050e1aa835b1206037608484f108c9012e30c86370d0d00a63e78959037a0d541ab835b005204cc0888903021241c41bf9078805325640de872f09f20d2c1aa835b01ea007423284c50a22212442a802901ba04043c080d9028608ac0a3814503d222d4025875483d3196c9e388530d0d050e1a5835906b60fd426f89051162240c0a194d5298d00a641984c5003a25641ac835b275608ac1fa84df120a22dc48194f30d164f1c60f94c7049e152c06f8029041207a408093330f5508ae4ac835506ae0d6c4af959107160e5c90d40e581ca25e44ac88fd037a26bc39a80e5098a1444426888d0f9e1e3400b835506ae0d6c11a80f501ee4dc418784691c5e259c16693c719e25cb42b8822b0c2e0e2c1cb86432436354443d430f8a12129a11ac959037a1cd42628511109a1e340b0813305aa24f2072c8fd02c226bc0de80170a1225641aa835706b6) (ReplayFast.packedGroup 6 0x27e245809e87db14c4ae642938cde0a4a1f5c1b12601022e39b808a856f02ac95a41318e7204c2125c0791c3d051e32d8111065613ec0a3818f2aca1f4412582b687d31c34af843e183260d1a1edc1130e5e0b5432c958b29721b64af243d9899a4f221d6c4e5094a14621adc1950a3d0d6620793c886af1394252846086ab1c5438683012bd60bba1a5c363102220b41f887032abd035e00680d6867b15849ad433b88f251a219cc4a12e0d0c6eb898d3d277d0c560499362861f00b42ac82011c410b9e333856a856b3bec17382b5071a0dec7cf42e7856a3e441c08f92856b0e241cd839524310a6e380938484f34014902816920c1093e0db81b50366286211ac4cd0dc508ce5cd9704845704a40968f54842f31c463b41e983d23df41c591f483d30dfc1be8f8a8313024caf741318382104ca1c406f84da3d1a009c38b23590036098801300be00341aa83571ed201bc7b541858bae5052098c131001a0d541bf8385235d050e1bf8c80826300341aa8357235a0e448dd40a99ed60df47bb408f86fe0e5c8e0406f86f23dba006c3570026017c00683552cd900360a1806f001a09bc473406f80de0034462406f801a01bc473826311d101be006806f10ee239c13888f880df0cd4037833b067200344ac85390a6e14cc1ab835b11ce23c447b820d04160b0c20083a511d60d8c71788f2801b0034b5e9618801b04c4006808f059e0144465400d92b2004c02d8745001a02a434c9642815300340548c0b011d02a6054801300b60d541ab891b29ad04c6054801300b60d542998357030a160c098893529ad0616006874712d202a49c4801300b600341ab835b058a0b3c48d891d1e9a38bc06e86b10346362a054c01300b60d5c6c880a9066a0b1416793531252232c202836300a23e7a0c1c55901c21a520b8c7fd2a29051638b86f08287023c098cc0b0019045e192813d1b050396329869c81bb19ac15f40cd86561b3205ed6c90c1100a627f86cc801b00342778029011e0c642e481c6805300a408b88e111f600341d6899d12b20c9405e8185019a268c39e8131131a0274a9a80e512a64d2c06e8912826300a406689a3022e23844ac8d9112a60394b85814281cb00a408b88e1019a268c39e800d017a061435d82f511f606e445f834b113e26a432a936e819b003405e87b3030902f601488fb022e23840dc80cd131a36444a98269017a26a49ed841100a21fb43be8836819b00a408b88e1013a03344d1840902610336014811711c223ec00683ad133a004c1ab83590e86139c066899700b601441b180e51f3904c61928335005223ec00683ad133a25641ab835b0e7a54a4afc8e2f028a265cb2c8912822f00a44ac81831346045c0b8895301520cd4098889d2a5104c601481311352060c4d1817112a602a49db8184826300a40c189a302e2254c054813104e224ea0c2c335005200340a2936883075034006417180520034993808f0262098c49d416f8e825172098c959022e0034993808f0e7a591442a87ef113a060a08bc029001a0d5c1ac95a3131a101c11989a881bb04f42648116809715e4165950e805300a4119800c80530d5c1ad80dd1c5e00a4025800d06b23bf43608e3302e21cd41d689590262558c28688f509920fb447241318e6a13e41d6835506ae0d641ad884d10921e34732804702de23d4475813111f223c419485730b9a499c92e84ad10b505be1d6835906b633c44af896b24ce497425584ef24e903ae0de939e81bb00a4006835506b6129c2778dce805300342738dd70a6e14cc014800d0a721d0c27380cd11e626542b980dd0026503402d40dd801a1d0c27380cd1dfa0eb4a06835911b203740288fae819b0d5c1ad849f2e8e1472025c029001a25641ab835b01d6264c717896111ee0b3402580cd0f2a26840a2890f0f1e23dc0d8835706b638bc4b08111001a25641aa813301ea195437540cd819a06c40dd890f0636023a066c3590aa626241668111075a266c27d898102de1f34a6381d92706253c0518765027a051c487897109e603320b7c7e502de25c40c28145121d0616b55808f05ee30520b7c6bb0caa5aa2025c8f706ae0d6c7178961059a04441d6899b11ba06e4025878b28a1012e46e804b09f626043e6876502de0ad40a3827f2ba625c20b8c401081a262a014c469001a1954014800d06aa0d6c27784a708b905be487898111ba04f4025876482c34e74b61414589e60d541ad86551bd5050e05e89a8826314e429b853306ae0d6c32c865b11e638bc475412383824e9204fc5d72be901be1ab8d91263224d2006c00d013e01bc6dc890e81d70d5c1ad86590cb6234a04fc09f09ca03aa04fc01300b601bc04f8efd06aa59d2064c779019103961ab835b1f4a12ac7d040dd8a7214dc1aa853306ae0d6c479899711b226544c880510ae6368c919409f813e4ff49d188c6813f027c9d188e4813f02dc05e801300b6027c2748dd6813f0d5c0288405013e0d8c7cf409f92b21d1424f93a3121501be006806f134a23f40d889af11fa13940758dd71356238c0b08959039e023c16997172e1901be006802911ee268c06e88dd013e253c07289890146175c03740e586ae0d64ad1409f81ba237439581b11af222f44ac834b06ae0d641ad8d910152262417e82d3017613fcabd87e90fda1f94023878d0f2e)) (q (ReplayFast.packedGroup 6 0x1c7c2818061094e550415f930f0b8a2e8454182c9059e2bac5e084cb1791058e4768501019a049c28284a7024a23e424484c50e4606ac0d3871f0a06141c0a185c500c2042415182bf150622841bc88df04be058c162875109962d720b1cb45098e2cfa093c8ed019a114c47c8755019a049c0a1c56111da10ec22987230e3206ac0d3871f053a0af4319934d0a76088c12e412791f2238409288ed019a10ec47c81270db2151c14e837f193a31f4b4782af10f603645894127819a23e4151837f190d049606688f9028623b42298e130a8e10ec6fd86150a02141425386770c82220c3fc881d00c2024c66640cd91f2131447e846503ae1e9c06683791bed03363e18025034e1c7c54b82bd067a03346f28d6d055e04941af8f0304760aaa092c0df0a0a140c3f980d90506183cb5f8432819b069c38f8a97057a0cf447685050a06151c96d87f710de033406d84330a62183c32086770b09033696d87f710de1fec3c48547004a122439181ab0a02141427b85030a0e11bc0808125024e05a40b1816b094e19dc320864504be184c30886d10daa17440f28ba9019a309a0f5d2db0fe6036406f81ea8f87069c38f8a97057a0cf468a8d471a22341c2a382af0f8620744828cb88f87185c28285030fe61fdc06c886f18a2190406d8677185610ca3d3c1d7098a23f423288f912021e9c1bf8c688f4f050c54b87a701be0dfc63e47a78f861e9c3c087f301fe4b6c484c12919651f0e63e8de5025211ba3d3c0d90eaa07ae30b81eb29911d561bf8cb283d7151c96d846f0fee0b34a9141d7834e1c7c26288fd08ca2a5c15e88f9069e140c2838def1a42398c6e881d701be185c48481eb191a00b409480ff0f024ccc3aa888300c622ac72e97031c7a01ac0398cd9046e35ea0f5c0df1bde23e419e8d590ab200c41578c510f861e9c0f581ff1b492426690802119b2241611c82aa9207091456349019202009400f8c689203348400e8c8c91fb23ec47648f991da23e447dc6971d9623b247cc5631c6e37c42628e850a8e23e42328d23152e4b6c6e987f30fee037c30b80d910de11bca6482cd0c8123e62a388ed0ac610ec73788f925d21fdc43782a32d1e1b6470d48f98ac6008c00f8cdb192223de049806091e70abc58948ed91da1c443918c2491db1c4428085050e3e23b46dd95d9296d23b647681ab0e46097c3888199261e140428288f3188e06ac28081990a0e3a9c2fe8a2691eb52dc6fe48f38e221c7caec48f1866e389a477ce75025a348a45bc5010a0e22da476c7110e3e57649bc48b18356069c0cc81a1116123ae4758ca306fe392a475c38906f63232474c4c50e321c44af348e799661b5465748e58ac2160a471c245267d23861bf8c6c91bf1414281850716c20d8c5b548dd87320e1c1cf954491b705a452848b39d4e0e741c188b291b312ac74448b39166328a46bc4c715a5234eb9b800b0681234662284991569233eaa18640919714142818de12a763b3a463c6430a561f5a462c5010a0e36c46e185ed0daa330245fc9db13aa131c4eb48bd8ae615dc56c48bb8a82009497448b98e4606ac28081990a0e0f5406a85c704be22de1198a271b6122d607e878910d922cea528e749163328c69a81291bf922be1cb8312915b30cc2028a3e913f54ec6da489d9d2612ac76148998daa0c82064c1b90191224e5468a4905f2292a1f0c5e30f150d561aa9609057a1c2c1f045c58b925b922dec5bd0e8902f63a085c501792246134826f165d21deaf696208f6b185c2a186d70b22190c43d92b301b21ed2432c1290859215e9d094f890a70384210483d8a8e1b543af835e906f1964417c4912ad920b63b694fa902319a434f40cb8382032a3e8cd4f0ffa4aba3e6c0411dc91f2e0ac86c5060a57823e4c14902f51ece05a96fa8f5f02cc00c4227844e14ea3d1d56f07f65c9a191c32329051e862b0855f008a00623a8cadf15d62bdc3a88af8819302740898051069603223cac4d7093e14740c9948e8b47158434992cd0c46168c29d400d801a33aa3c7c00d14411e2e0069480869b00341a64187801a061a23dc00d08f51e16006883c82af00340ab477f801a5be20a4c00d02911df600696dc8e8b0034b8d4743801a5c7a383c00d28151c0e006972a8e030034b97464b801a192a37cc00d1ba91bae00696048dc7003478846dd801a51c2366c00d29c11b0600694d08bc700342f146b9801a4dda35ac00d25591ac600686b48d4f003494c4695801a4a6a00cc00d003114ee006853a8d1717c4a984689a92601f2330c6d50b6518e645686d50ee61ddc437886d0c86187629588a88c33322467e85288bf7037c30b87a28bf3067c49345d1836e21921fac73507e915c62e785fa8097196c02540ab81563472186c30d286d15ae0de8bca867f0bf419f4365837a0d922a9c8952df90616245818487db19941f643ad8e920eb2214c4a10851153639e96448387070c3c241198232288a2a5c73d2d990c26184937a8a73136caf1453780f234a2299c0791b5d147e03c8e3e8a2301e464c450f80f23ac2286c0791d5513ce03c8d5c89d301e46c044e780f23382270c0791d6d137e03c8e8689bb01e475044ad80f23aea23bc0791cd111d603c8ea488bb00349c544238652559209ac2c90269106e0db937c8833124423b43f5859a1be21f8c1d72845) (q (ReplayFast.packedGroup 6 0x22c2141c1a70e22066438f829d0546303a092c5010a0a04942538007196600142158435193a18542248c8d0a8e113448082098cee4e62092c71f0e22001c34f8cb3194619fc28285012c1e069c0cc930f18f2225c0ff82bd155e09fc14c8125190e11ac19b8c0683af158c0becd2306fe3482072c617055e532495b8c92800f001c18980050856112c22a80e4800f0014215817d0896115400380d082fb0014215844b072e0e4c6514163836212520a1c5b90c1103962b188eb01ca39d2092c5050a0631f4a9d8c9c81cb001c189856319220e5471b40078726001a068c0050856112c22a8e4a819b270c4df848d138d02466598e6306fe3a12002c005024a140428284a7000a049404883130a0214140684005800a02441898d8f01ca04b40a180cd152e058c77588b11bb2037c30b8c9310f6036414182af2a82343a0b1c50101221c7c38881430d3a3aca0a1ccf50122363c00280e5025a22c418994a52a7a23ba072c0911b1e13142828503028603942338d4d01b60a940b140e58a02141407284a682c7024418981431bde22ec3fd8789004a32b46f440e581221c4438f80e48287024438885010a0a1c7c0be80910356069c38885010a0a06640d0871f0d4623d2068d4b71165001606880910e221404282871f02860014646816302fb113caa6416381221c4428085050e3e1a8ca5b8ca2800b058c04883130e221404282871f000a529422786a3296e5522002c71f034e02440b189d303b20afc05080050286131439181ab0e22140428281990342141c6f782a5068e05f470c95471b4a097c0b58ae3066e2bac57c8adf030a2bda0b1c091014200140a18313098a058c6f784651cc62a5c6e886170556324c441933301fa05a411c8cd882c7024438f87110d3a0c4c2808503294a075c1778163041214fc33e8645099613346254163862a0bbc0eb94a50412024405083130a7e19f464980fd0c8a185430b87810db21b5406c816307aa232a18ac2ef03ae5294048871f0e221a7405080050626131428081990342140c03f816902f6082429f867d162e3a5c58d42efa94a37c404883150625075ea52809106260bbc0eb8df1062b0e0c6fb42efa94a0826742809106260e0c75e41d790fa1d64441933310f60364048871f0e221a7405083131756131439187190a02141c33e853f01fa05a40b58163062a0f546b386030dda081c62a88c50af617bc75c41638122028418987230356069c38f8cd305320af466494c9055e343c01b822d04ba07d20a1c091028600940504143812200141ae84c50e221404282871f02861a7425384668287024405083130a824ba43fd878901fa05ac14f8e67054a3732068c09101a20282092c0910e221c7ca90869c81a30244388871f01ea0344092814318f61a720a1c0f501a2049454b8199034e007404883130356140428281a1094e52dc6ec8dfd01be03fc1cb93331c96220c2218eeb0c2e324a092c0910e221404282871f019a22bc723844f0d4652dc76140d181ea02441898417019a274c10480d10956049432980910626140428284a714aa52dc1c58e74824b024438885010a0a1c7c4578e3d089e1a8ca5b889c81a3140c53340cd8122131438885010a0a1c7c34e84a708c1024626281ab0a0206640d085030a0e23b4066844f08a20494177809107aa0f1c0bd80d102c6050c0eb8a8311d2289c7448ce30956236a0a1c163098a068447680cd08a2066404883d502f60f1c17781250ac6324464a8c670286326a0b1c8ed019a114404883c705de349c0b18d2a83af13140d088ed019a11440cc809107aa05ec1e382ef0ac604a46f88df3199a37dc0a1c16929e9024609288ed019a114404881d7028632ba0ebc2ef11da03342278451024a0244307861509ee140428284a70cee075c29488830eea184c3088d27149a0f246858cb925ee34aa309c2ef0c2a23b42808505024a129c33b8c95149a18646394611825237cc52683c91aea333497b8df68c1f384c4848d4689ef024409288ed019a114422788e702861b5470981291a8d050e6a181291c1d024647680cd089e1c4438c84c50dda0bbc0cc8451086e14040d085030a0e2a0c0bd8091079213dc0a186d51a024bc475c44f7819a13140d088ed08a206642808503150605ec1e482ef0a0e2aac5608abb08022362177c8ed019a11440928437089e158c26287190e2214142838e6f1a5e37ec64e812905de13dc3768aab06c62ad227bc8ed019a114421b8d2f1bf6049464e8129033213140d581a107aa05ec67480d11d4605a406189b085df23b40668451086e34bc6fd8125193a04a42278ed30332131428081a10a061b2436a8a831a923b3a092c0cd2a8204943888199261e22e20ebc8ed019a113c3888719098a16a437684510ac614142818507095630b461f83631d0a348c30a8ce50b2622aa092c72303561c440cc8125062a08bc0498261261e182445b4163895603340cc83d503561404281850701aa4bc20a1c0cd079223b422785630a02140c2838e851d7a3a7c25583e725e2309c04884cd29e9049e3fe88211a3504966ad8060819b033408488ed08a604947318def098a1c640d387110a0206640d0871f0a06050c14e82a3057e35646e883470de2386417782af0db22bc45ea84c915dd04960938163024a23b426281a70e22140428281990342) (ReplayFast.packedGroup 6 0x597c84688a7211105beb64816f0b8a161a373c05f01ae00cc01b88a1006a009ca82845108ae116c22285b718020a8c14e80931b120ae4a4996ef116652dc27a84bf0dce45548e89241218607fc30f48b3a2a643043dc927324da473c80881ff0db205b456d436586ca124c2458a5315820bf454c436591660d9417e88d086cb2a545a98b97180a0d9460148b395a2293c5868ae106ca2c3a458c3a1115f1b4428a48ad8dc61822453c44f089210dc847908b0e3e421a450d2bf2bee097a44fc2691659187e30f8b6d0932299230fc48b0c3d2186600806088635474218876c8f7348fc90190c1069e0a9411c82a3047608b414c81d30ab249cc808908924e243c48c780690042150c2c880df0c2e4d0a30fc36316c50d4e4fb826314250b062a4835304820a64160889722f6471c8ef886121ca478430f85430f7122762e38cf907be5464a72847090fb4dac20086d109162a8242ccbfb2776098c13884011745214e5fd87c305fa1f363e68c37081a30ca415c0e102ce1fe60109513010d1f565cc8bf9114e2f0a2d1c5a309fe2d8a3e6c4030802315a3e1cb070f361e9e2018b048f372af46208c2f17ae124c1d1478997f65b44167840d2ae91e062498c448eb316841e142198b2208623aad1d123421b6c8ea473d915a103c515472782ce1d42391c2af252d1c7e2a186d511aa198238cc26504de2e5a388c58f06a2150c30a92f525d51c162a186fd8daa198467e864483070d3c0c1410181c205a401081270f020402190c6d50a8605a401083208c73150c31c451595322a14534870514ed0e8637e83a1100a213c28a848b15421c4455843a187420e9caba848b15421c4653a8a65152a2d0c54046fd8da2506c2b546e795061b462498499174a2f445b68705180514b62a1858f06a212ac30a88590a5a202c41388d28cdb008437e9346830718542a1806b0042163c0c1464187ce5c3a315c32d0e9e075a311c0d5292603cc3664619a2fa037c829415582aa05460a880188c270174308c5dd2bed183e5b684a72a8212242b6835d008e1a4495c8061167e0e8c5b193192bee01721d1c363280a55841d145b7ae4a5c1c2c240798b2a035c01b80350ada0d74023807909de10f41e984db0892120406a81af03960c6c5b185a308064afc5be431b88022d445b48a6316be2b3c39e8493063654dc5b382c501ba2cea2d1cad516ae2cbc5348b6316da2dd419284930226028c1b1813d0746200c3cd4595ac2210142078b628af75c749bc456380362a8a18dc1bb05a60c6c1c292848a9b490cae04529a90e50ba283c40d0a991416ab1930528a5017628b805c8a07140c206840313d2145c5b1450396fa27ac200851716c914063c2868c86ab0a1c1808354845308a40aa942489ef00fc01d8162892b00840b492d688d703643ea446789361cd4ac892c319e1063635782fb031910fe2e393c2800b00143e6442d800a168a215c0050b29105e00286e6868f00142db4315800a5c82189c0052e010bbe002862285070014b984209800a3a020ebc00526c106b6002862a835700149ac41a7800a4b320d0c00525b10666002872682c700140d640a184c6099450a40918e8a1a7a003c0050f9a0dca002c0a12ab6058c04880a1000e001421585072a0a0de41c6844d1ce9058e05081630122001c2838d8f2a0a0de469141638142024400385050a06141c1bc838f071a54e473a831311f637c4742854725b607ac3fb8dd310de54ec73786152aa502460d080a10626141c28280072a720df42a081991b1e00940488047000a10ac225843511763a1473787f30ff61fdc30a80e110421e244378c9308de214c96b81630c8106860cc80910a0a0284002842b0a0234ac47d80251d7a151c21a8ea30c2a082425341998332024675380a106f6024446e8312824b00dc9f640d185fa1fc2050c005085604941e887230e221824002842b024a02841e9866c814304940d380d11d7a3ae475385430142068475141a7824a0014224842a814303440928ebd0c2a001421583d319c6001ca528e6b08d6115c69580e10042028421041a1800a10f42154199800a11342154125800a10ac09283d7033219b472041998b8e049639187110c12390428381250a0259845134125824a001421583cb1c821c8c0d587110a020664283843e82fb14c42c140d18ca6141428094b701a1049600283cd085502860708615105620843c4887b119e03fa048c5631cd5001e00380911902001421587110a02141438f80a1094e112434e8def0ac60dfc6f840a18356069c38885010a0a06640d0871f0d3e23d2048c007000a10ac388871f024a0a0c2248435089a24040eb869d0ac602441058dc902fa082c33b8da50416151c4328db481230a0c003871f0e22075c34e85630cee0284002842b089a112448084350a0a141c5328a6301220d8c6918e6f1c6e151c21641d79d960a0a050c00508560a0c2268449024a04a40eb80a08507001c388871f0d3e0bbc18a828311610c56177871f0e22001c34f8125034e1c440cc871f261e36ec44b820b057a298414c88f085df0bbc00381250e3e1c4434f85010a0a19fcb07820b1b910bbe38f8711000e1a7c09281a70a0a0664281828305de2acc536820b040a0c549878c8f112e11ac44f82bc862b049438f8711000e1a7c14182ef14da082c6dd42ef825e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x362444b874711611b46386871d0c11190609687228c3310dc25384872ae657bc02d4247848e55a461045f797fa0b145e745c581ba0afc2ae857e886310045e643e7847634ec01b80f507a20f540c0950500be00d42e385870672550406e83ad0022003cb63877f006615b4023835d07ce289c2818d8910b20a6c3e143e7806e03d41e883d50302541402f80350b8e161c19c954101ba0eb4008800f2d8e1dfc2e485a90ada011c1ae83e709121a641a2961d074e2014401884f10e210c41a9879a886317dcacb93ba87cf171c2c185312a0a017c01a85870672550406e83d100220f1c01b80f50ca60aac230953b0df60a5a1d1c8590a050c6e36d86d924fd0b064fd8263143101e647b8078830716142c1874702df050c2ac4079863600dc19080791fc2446488d80210a86060c2248437222a05bc44c9110830701e48879505074501e618d95052a8200dc1608449078a060c3739505006e550403c831b05820f140c1844909ca008406284312a0a017c01a85b72a8200cc450800f00c252dca498d8907cd10c68e391bd0c82477a160c2c1045a577c03c831b0642550402f8033114200dca8283df0dea11c4a8c84a929ca10dc2e291d723a23fec3aa81690862099457345c5916e1b9c06288af086305a404387731082134c36a86d923510c8622a88c507bd0b0618d954100be00cc4508027006e541467c8241063a0a6418f82c1078a0c8421b85c50c32470c80190e923020d3c01080c501be10c230cc6e701ea008406286d1237e439c30c834f08611b460b487f901be18e48bf45c5a3ae42cc8e88ffb23aa438c36a8169048a2b9a190c2c1078a01e418d8241062233e401b80f508c217148eb91d11ff6475419091cc8b8b541402f80350b6e550401988a1001e0184a498d95094e0f9e2e28858858301e418d8241060a0c4418e8cf92a0a017c01a85b72a8200cc4508011001e00dc1ef843d09ca136c224815b030621642e2858504820c44a5b82c123b1060e1ef843d030622e218dd50500f2017c01a85b72a8200cc4508011006e03d42b6804706ba0f441e382310476171c2e485510b0e160c1d680dd0ca614c415582970df610cc230869900c2549cb0e831b277621641a9c54b07410c6e8858fe10042443c8868fe102de43341f394fb259e5452189c4a1090e1c3438a871d0e421824189416fa22a05a47f0407980f20f141e49541006e03d4a82855100be22ec01980350aba22842db92b902de46ec8e888cb1ff505be01a80330ada011c0308d951b1205bc44e961d063614541a98b6d167e1b44652489d806a00cc2b68d951b1205bc18d8b6286a7100c2008363080a2db45b794ef13cd01e61a986352a8200dc07a950500f2154402f80331142227403080b7012636541ef85c72d8e140a44ed0b3221e474444e83d5045e08e487186f523421d54122816b15cd22768e883df1ff608c40b4890321c501e61a99541006e54141e8843d07a601e40c1d0b3238a3fec8dd91d50306473203cd50500be00cc272807886a7541402f803306a6139403c88b886a7233ca82805f006a16dcaa08033114200dc07a856d008e0d742a888d1089e110c14f865310c20ae42c285872c1e156c2e3889d110e444c8e7809306a523468e191d72396479c1f38acf00c205a40499002919f541402f80350b6e00dc07a83c9078a154446291c323ce400c465c16915a20d8c56748c5878a0f24aa0805f006622842218653113a161a45dc05f001e0f141e383c90b0a160c3a386091dde1ae4983949300c122e622a91d6916f47841c091c2915f46fc1c091da914f114421b904e8dcf3fe41c08ffc8cd30eb451346618be2198230fc7210e261a7a2d1c6692b9515660c38090877b459436a916a8747444c1c0910a806f00dc0304353877a16541d1840106a50e8e5128a2f0746281a1dec40f11223ad20a1c5d9028500de02f9505006a16dc2ac8033006e228400780931b12527ca4983bd0b4621642e385c50b0a5c8c25394b70ab61574304870b057e225c82882a3053a585a2e2c5c70e8e194c304871d0d72176434f844907be4c1c1e145a3877a024c02f8033293e362406b9505006a16dc2ac80371142168c228845708b605bc2e283812282142c14e82b9115d17167f4916b22ca444c85282a3053a448c15c90fd0db205b41578aee8b4740cc1c09039089e112421b84a7208240ec81b80dd205a1e242f585c70e3e40fa1dec05f0066527c6c480d72a0a00d42db8559006e15b41de85a32066187c81c8449094e171430745a381ae15b4228845702de0c6c5b68a6916c6124c1b1913e877b017c019949f01ae3624b0e80932926541401a85b70ab200dc450856d008e0d743738457088a05bc18d8b812776168c5b68b5714d22b549de9307097a2dfc1de87028b6f0ce42db8585086e157424346e780be00cca4f8d8901ae156401b80352a0a15b403c816f0636183c5b68a6916c6124c1b1907a8b8b0c6c20684010c9e172439f8b651b3e18222acc05f006600dc450800f2a0a0184373901f20ee15640e9834f01ae3624a4f85c50cee194c84788a707a210f41e2908d210e42042a186152551229e0498fd7206a422c0b788a7116e4234118823b204e418412286d902da2b9a45bc6d50a8633cc37e827104ce2e7a453c5eb0b8e1c1484645c58b0a161c2ae85eb0b8e) (ReplayFast.packedGroup 6 0x1cbc0db8b8f013e2f824bcc97b12f125de85791070406469a3e3d1d30f8e443a18ad4b72cbe1c8418a497592ee25d24b1c963153d25c616789711521234e4698a6e92f7098c17e82f7172525e61318add05f22b9a4bbd6cf05fa0bdc5a7497595b65b545664973851e0bb2191c2450645247e48f9518924b1a5424145a78d72169a3bec77d124925c617b892692df14240c288a50e5e503cacf8bbe8de71d04379844b124925b61228df892d7443cb62911692c30a2c35c48cb919606623c7c7470f1d257e3a086f2923b189407945f992c2257c48e414f829e17e2473c3831f5517e60cf85f9029a239a4b4cf87241e0e74901495598de4b9a33ac67512aa0e6c1c291f88ceb3e0c901838923ed176e25386752b7510c62ec85db0861259e0ec81f7035703ec0d5496582ae12f2174c19b00fa1a9a076c2e901da0a5a260c6c50981258e5ae82c9179106165ff8bc9181206145cf48a591d62a62305c60b0d4515365348b57058a2cfa261c54d0986229490e83832461130eb5c838113050c5618a97250a75130626084350985258689e913106f6454a4afc38d070244b2163cad915920b1c566495dad06256e4ad839d072246d24adcf69071e3dda34ec69d089e1a8a4acd4b12cbd255e922895724a60e747d4495787060e147e54865803a21924aacf7f07023e1a4a9c2d5059e2bfa4a8c49b2ab125264a48036929f12841b7494d88ae0f7a4a5d4b711f216124a4d3b10c252506198853b116e06b4af8493fad3a2a6249ed11d072a3d2249dc7470f1e53a4302869d126b17640c3492f968a2d741638b8692570e5c7ad4929a24e3d241cb911c924f224c52c49258e821bba48fcbd326cd2476b5d9132923744248878379221524561cc913692272a6424e8c1292230b5416689de921f22dc15e490d9bea0e4463f490ba98229a2484c0511395169e2d3853a920b29dcb1a8bae92072d243578b8092032a0c93648fd934e13342638b1491f71c7465f489991323de247cc55f2e4923de47b8f69071a3dba47bc395073646ba47ad1b1239e0e447b948e98e2a23a2478c49709322a72477d1cf23ba0e0c8de48eda09a47348eb91af25b64eb4a8648eb94fa2a545398185152523a62d388b691cf10ac36348e187764ad2002c00506e9237e10581ff1e6913de27b81f491bb22dc0cc48cf8666096c12e803b119d07ee01d81fa896f003c25b48db80a227aa46cc4792c4123564d982c513bd234e1628b4491a31224b1148cf835607ea45dc4851175232e61c86710a7523160de89ba89c70f742718470896712cc23848bba96e3e8a45ccf6f23a60e2c8dd48b78ce619bc29d40cd94620332459c65b150116862d08198916357542b548578c2e215a457c0f308b91ade35b93408397072c4578f7f06f23df2457c385072247ba450c02b29b1227696f84a6913346dc1c891d48a2b1ac428a487d85220aaa438c38d1f0d21867b3919d06fe467a42cd1a11ece0e448ce48539e82438c1c890e0909f0484253480588920f7a3c4c789100a485433f920e900b19f4340921090072c0cb5b920706fa47da400d27b24463e641be8fa88fab1f547c588011f051f563ea91fb070a481a3eac7d510030e0c1ce8f7e88c31d1434e41e983d211848f747d5871647da3e1d5af1ff51e6e1a18345032a51023c4d1ab234e19ec8d145d182761742376c6ed20091ca650482c514351c8eb3285148df72fdc5f693748ddb03140608f828dcf06740ca874302f1188e3a0864b0c09183e8fe92128b6f0cdc53045158ca212e639f86ee896f00443bf44a3ac6e1004509447b8e2a1c2c34e4461a3f60e5c7bf41cba3ee3e0c1bf91f081ab072c06a4431830e56921f3c7452a5d0e86073801886a71b5436d912a864304f435684a2806700ccad54313a18e45620c4c73f0d621bb20c1c6b90c1101e60ab84be806f0184a82803707ce0c8421b805f006a0c4c019835300f2550405b80931b12527c1ef84a7117603742be855b17f6140cb6882c3081a10c201bc06106a60c8460080b7031201e4aa080372a0a15b4023835d00be060cb5f94b10b6e00cc2ad855d0f161c1c6c488970afa140c1d183a10f1244fa1d3c47b0975062601a818900b50e8609694c51562122c3cd4353889213c427284ef08aa131419080792a8254142b6804706ba017c0c1800f006600d42ad855d2e4a228438383530b0e289c34f874b016e2fec28183a32da2214c43e435380f2017c007954107ce11240c1855d0e0e156c1d3432187ce01e4aa080372a0a0d7402f800f006600d445085b711ee0c841a984ef09ca13c422481830ab6157438383a1074f15f44438896874315b402385870d3e1d2c39485152c3a0e8409693bb22a50d4e25b83e72a0a00dcaa0807900be23dc19080350b6e00cc4508011001e03d42b6804706ba0f7c23088bb091214bc298855d07861c1ca729519052e0904188831f00c2225c311949f0afa0e9c0d7880106a64c4c307879b2da21f5225bc3e72a0a00dcaa0807900be23dc19080350b6e00cc450800f004e03d42b6804706ba10f421b855107be060c430852f0aba0f0c38384b9096e1b9cb0b82f506220c7c3dc812d0a2b225cb0e85150d3e1d1c1a946e787be003c29783c3096e12e42ae870701ea154401a8033004e54142b680470532340c37a816303ae22cc0d7872900c2)) (q (ReplayFast.packedGroup 6 0x52c40308d950efe4eec24c849718ca2b0a06ac0d50f8257dc47e4187830e23ea06ac98d00b21f0403094b12d7e02dcaf784f51dbe145c47e8587039a5c1c06b805f2a821dfc01385c527760e8c1b283dd0f7243048e7843305ea07fc06a96d689eb017c01c85f8896708b448f443385460a740528240874b09cc4c94365891612644758ab104e2299219cc53d070617b4b5a86fd228d0b6e8b983832289053e38a870b0d350296052951881ab42248088167240502ae36680d4814b339c238409f87ba12cc1f140598f82029403096bf016e02ac76f8c0b047608c402f95410d9a016401a8d950b82172406e8745029e08a41e3869d2926035c19c83f90e161c3c1d19647013d053e3e080ab00c208c40528c0b0b92550402c96bf0d9a36542e0874500be00d406e823b1dbe52c428185832bee14c416d82a9053e1a5c349868d029e02dca49851707460bac04f42db8f82029405580610462302c28185830a6257dc2b6954100b25afc3668d9500be00d406e85c904763b7ca5880472bbe0ce4b0e93bb0a9602dc2d494930a2e0e8c04f82db2a660bac17884332e062ba414e84f5098a12241d283650e4e55dc2fa84628e4f58744c081ff132a3f74393901e86cb438c8e288a311d9027e04f8975234242f48fb90ed08c609141b18b2c813f027c4c091a0813f4eec4bc8365013d140eaa0823100b20184b5f86cd00be08ec32987c10b92302c0308d950b8200d406e8edf2b4a0b9c29d86130a0518ce1358b25058a296a281cedf00c2577c19c80b71006567428b897507461dc2231ca6316760b145a8429baa5225ba055c0a50ca6017c01c823b00c202dc05287c1015608a435095a51116035c28b83d1086e114414d87a7105502ae055829d2a82029402f803501ba00e4118805900c25afc366823b181602dc33b87c10672042423195f70c661d4405b94931b2a0bac28185c912ea447a3a8c5c91b2a1d423b8c36513162bc23a8d4930bf2145c175843b0ea222945fd82c9226243ec8ad890722a11d464b882c3225643e488e8907224118ce7f090cd2236442487b80690a8e008ca7b80850ee221fa231c6a108f6569421d82e70b8200343a28632852f017c01c9142815708ec1559541014a017c01a80dd007208c402c8c0b00c202dcb5f85a90f820ce42318489094a450c2b685832bee1a643488531029e0a5cb0e832f2a660d1ca9d86bb08ca02ac48d8751132a140c415cfe7206a447c41591508ea32fec3a88fe7206a059c88f414f838a06040bc819f082e053a3d3cb070f4e2c624cac2c3059e5b445438a7f150617d24c9c271143126460cb8178814b02944c6d4cd00c122f645e8b1f0af22b5a10dc87304352626b609667222e19ec88d497784da2c924b6c96d04ce09cc500496d948609945d9487390e6099c13989fe90e72ec41328a408437086c5c147c78df20ff230cc5e304bd029603080a52d7e1b34a4f40a5847608c403080a50b92262425395412bbe04843e088732776225c2c38edf016e011ca49861912da1c54178889712ea2bcc3e3897904ce17cc5398b9d08ce2e2a4b6d19f234e468485790df12ee17cc4b649898f8202942c384a700be550401c812112d7225c4b546198c3256724c3d4910db91d4e2bb857316b50c566ca84a6814b1f042c387c100c2261c76f8989112e0f1c1e88c01046217242e0875311de0294af783151319262603095ef2b86550415f86730019261e03087c1130e225c76f85c90b8252c4b5f805f0d9a00d49728d952cbe1d4c18ac71d0629261e2e088b72a824ae20f7c1ef0a7525ce45b870691fb3b7c26148d19dbe23423e0c01700c11afe3e092ab1a9d1a2628488fc8193101406440a5814a1a2208bc1b5022d1ace13989908c5f26244c346138d7e25ca214c1b7260508a63098036815b02b411440ed8c5e03b208dc11b085106ae0ec81aa828f1acc0a343db891a0f6a014c32b0051045e27d81169323104470a407183aa01c211ac72f0469252617d947492835a34b3c493f85aa287248ed2df03de571a313d1df23c2468c8bd87b521c9118e23182ab197654cca9d44db89b60f8a19ec6271239005ea0085c72c320cf43a692c1006e024c19e94ef0e9a4b0400b8d95014a598426c8eee8c031a9c15e443f927e264219ec093087e171c98c833d0c0e1b44300804300be034a300c55f057e048408e8374887f024c21f459f85a62b3221fc5c7067a57bc06986d10c0e0afc4a481252796167c11096610786136c21f45ff8bfe18042b08940927f24fc16782d5182526465ab8b7f05a629a24c7c72b15592636244961e8a2b08e428a433d81260cf24c5c09f12e30b3c4498970931303ec10281ff18e9261e07d8d9b040231fa4bfc49900aa3dca19ec33d2c31252e7ba9115040242da2cfc22327950cf6a0085c712920cf42cf85850abe157421f95ef2af9167e19e94ad112e0cf42e394011292252a19ec97f0b8e500419e93830b3d26169a3944b25d5260e2be87470ab1167e3a382412926182435c8bd32962167a4c0d0bd03fe447a4bfd4ad130225fc44b4981a802171c4a486d12bde25fc2c2855f087e55f44a5c5850abe57bc4a5961292ff171ca0089490da20a6415287470d3e1824375843e929300dc585894892fb2bfc1658aea92f7469c883820f1ecd061679596a0813f2f7c0c2875105f6) (q (ReplayFast.packedGroup 6 0x22644ba85950a9a072c875920b241242f400386d5048a04dc6b08ac69133082c0ff8f3b1e5a1b5c79e4859acda1284b10485391fa21644ba8af1096e25e402a88532cb912ce18284b29117302c26d4853881e3dba26dc5c709b6351444b8121094e15420a0cc4902811bae30486eb07c51bce7f683971e0d09de196827689b7171c26d86068d7b278c4f48cef13dd136e26d83e70bd623d425384690d7a0f8c225844d086a23b411688fd1132214c485859111ee3da447190b08d7b08e426dc6f307ce23d425386d104820f8c1ee84db086a11c42ee93b10d791d56059963e8de70f9c47a96e10bd61bcc47e889910b2222c8d78f6f003e0d7ca9887f5238a219c1e687550b65222e4458f6906f24ec47b5488b802e031c1c889151116112c4f786d72371245606380170722222c8ce91b30db627ba489c9e313960bf44f7490b9e123fdc7ef801f0b3123f68848f470722443a009d1b500263da247bc0231c3916662c88e1c8a5327744f4852913c90ba615d82b9116e068c2cc82e891e3225c2dc86fc91df068c17448eb95b20b34564417b832a1d0c0bd44e389c60f8a474c1b3138523760e081b71361235e2658c4a91a7133446b43e78912237446983e7091216ec4c143e78b760f9a469c8d311ed23762448550851b5ab4176828d05e200640cd819d008915462a8860691a752dc0908d45112d229646989b2913f227c5a947bf80a2234a2a8c5510e3f1d34ad0469d8d3a0b3c49f469d93760b444e34297852e0b5425b45b78b6e07fc1058f2e8b6f3d2c10290a08aa315443a3869c8aa35c8c00b8d450aa210fc44b88a526f222dc3df871f05761d4c14e840f0b6d234e530826914b522966a28551112e52dc3c2d379024115462b6855122263dcc8ef9379216a08044524551ae4652dc2c293790f0a157ca59847f002e35142ab9681017a0ad421e84450aa2252c541849d045625fc1378a3c91a32d6c1348b328b6f454c9018fb30b6d1efe46f87be914b444c6a28017017a473c06389e913da26cc4f189ef2a6e1cbcad989cb063a468c36d86d729d518fe9d4863e9147005436e48939ede0804859488ba2123da410090b0807b0dd41df803d18c521feb7883be896f224c4938a9f05ee2a4214bcaf5096d04ae7b7812b209901764b1805d052d1a76304857d126a23ea115d33b0d3a08aa415c39f1f21199638a86650b4d200e1068fc28f83175421447bfa2263d5410290a48457444c11590388d7f12ac35f47b9a67a596c887477f916e0afa3acc129148917a62f487588ee3589c3b88fc3071e3e523b8c39d072248c23acc0b504c11d4e4d989ed05a6278a150c56105411d464a683dc8e4f242c24c849316d91c7e14c86fd916e0aea34ec12f025a3c6a34dd5f1269919160ce82608c7f42e424246338c8a149431f45f9891e279a2fac4cb1465176ea348481a5aa1eec23f84810ace42e22d0c5cf282116767ba86d51ef1155e47889128a971be41fb450392ea2bcc2818575096f12dc5f382fb1835145ea0c815105d512d61f183dd096a1d62281c97515e615d457a442b863e10aa25fc83f10fd12de57a8afe806b00d403044b3845e184a215c5c92dd50f0e38e88e8806b024c01a43a385922f7213bc331112e366a072c7bf04ed035e07280d6867333b4535429b853659c218ac59d0b410b9ea628aa708022af216dd5391aa6179415b429b85362454898429b871a08a61c9915683330cc4335842a81cb15e43a98c1681af1d4c5ac40ab8e7e1bc2053c33111b9017e902901302ce422a02ec2cf05862a2a02ccd41293500d64c6805d00b21f0402380a700c25afc0728edf015608a4227805f2a821b34ad2803501ba07346ca85570892114465582e7016e524c4028517075212cc1d182db01ae0902055cedf29620184053805d00b21f040cc80aa81af0c7c14d40ab81ca3b7cb5f94b100c2029c02c87c100be550436680350156365406b429ba776122417a84a10535035e0e680dd01ae0f74ace83a905b6194cad242dba77602dc28b83a3218a5b5cabb82970c66118c2948b28852f234c4b140e580c2029c33b805d00b21f0414b8edf0452113c02f95412b4a12dc17384492a1211242288cab086e524c28b88050966090414c831505b6455c8ad90a3206a039487d42db85b61e9cb5a833927a50c5688c91172236443c88891150bda1c7a14bd4b100c2029c02e80590f82017c01c829703331a641b286912bee0662104cd0d03d6365a0cccd8d07c60f7428b8199096a0f0a0f7c22303dd073618f872281ab19ac36040ab8efe56dc30c40a780ba0184b5f80a7112e550436681210629029e053805d00b2018405b87c10b0e5afc76f94932bde363494880ab089e017c36682091b2a56ec22484370e2a1c749af84bf096e145c9dd83a30d124742055c5872b39029e3e085872d7e018402e95ef014e3b7c3668d950bb625aa053c7c10b0e0a5a02ec0d51dbe08a46be805d01aa3b7c11480590f820184b5f80ab014e4a0421988ee814f018402f80a71b2a5afc055805d1dbe256438e81cc89eb1b6c0b6970880bb035476f82291afa263406a8edf045201643e0805d2226459c8b484330bda454a219d4dd15962ae202ec06101aa3b7c11487c12bde5afc3668d9511a22564a5b88970e3a1204887805d0886262462a43658a5e160a0e6c7c12d7e) (ReplayFast.packedGroup 6 0x91407287a8829f36640a785bd09711ece3d9839d11cd1ece92a83851f990e2e7dd927d0716491a1bbc7b306ed294636c835322ed293e8b786d722e128ae51590308fa312ac3e846cd8a8614f48ba41758d9a05d2526cc5f2dcd2926154874529c507362e481cc8413366c1048dc4920f3e144838f7c9483460c7b0837f230928ce75792d09463010c00c46b18d2e161a055c6b101551d4e3a98486935326a47ad4a218d862882517c71328c128ae81e83971e3524f62a18cb48bd324f48914261a8d209842f4962090031b5c4004a2593aa24ba511d1e320aa05a48004a218c2614ea462c16909a9070e0e188c4935f070c4d781b9143128560d180f30f41275626584cd16e925ae4b595b314d123a60d888e893a744948b8916f21fe1ed486b49cf96962c9c13689e0935f070c4628a98935b285c50c84c7143d22ce32c88b293572374aab45d58baa0faa4d4cf3f1e923d743da8f44918b070446249a7a76a07ec12d49a59c12292a4d1d67d1525267e1328b9c83e707cc360415185d638440a848f1814227e225ec2691649031647880c50979246e48d912a8e535b44b4545f78e522712101c99f0bed002610180088193124c0644147859a051a4a7c55f129d22c624c88b08643132c19043db837a0f6a48ec91d024126865ec969a8523152c1fc82910f4109e613c8b1b1646131c58b48ef91de1dfa4cfc2d3177926761a28c9f0685266e88f8fe702da45524ccc2cd0671265e1a283430e1e53b2475c8eb148901f60cd81a300f9265607886311301235e4c9816d02d63f4a0a4c14902fd09e646b84cd0992314a02fc27900bd264e82391a502d23fd2062c0c7018a3c4a4c6cb7f167e0b34534498b825a04bc79048dd837a23724c1c5310cde57c24c0c45d12ff178c12e497da92207b438e8706850b444488390cd221a0a1487b47538e1a1d4a4bbd3910c6525beb24896f2c950b869ba82e10d6925c652d8b3305a62ca24b7c67f0d0249f24b5d5b311b9258e579841112c359744e78a1105ee276a4acc95912d10d6e1fb835b07f125661cc839b1f15253695a83f90bca0dd228bc6130a2e07cc29d40b387f655bc059494b8f4224fe37c92b4921b456c36c915484f3243413c493583c2335c5c244bd9eae030c7f54157874e12f40f98156924f249c8a941f9ae4e0fec0fc49279ea2247e1c4913c923744148b190d9050a453a48ad0d52246452c87e828522b9242e3d083fc91c30884485429b80321e844704229853608a2217c42f019a09b46214229a2a608a489846f38de63f920fec88b03f924164b68b35170a09b44f74371adf602c405a837091c71ad414a890a89b3271413389b4885f241421788e314f510be4829635174d06b626c81ac81d310bc074490d82d605b47eb442f8d6a10bc485c45d04b1235e46b8c5891db09cc47648ff970e2dfc2668ad891fb222cab748f592ee2d02478d155202603047da48ed95ca099456b48e3891a126c53a48d98e6a1a1a46ac27304ca2eb2465ce09182922de5dd8bc905ee2bba457cb8116ba2e1c2828a6e83f351a496a81fc81670fe41fb80b303f12266579897503c209cc4e7488ba7665c9c35a96f304b103a612c819d034622ba073c25b0d6a096438e871708ba039c074477188ba09720bbc77102ee222c1c9839f1f25222e0bb9229072a3eda429c49d0922293a3dfc40f081a27aa09bc2eb033604da3d7c5cf10b91e8605787ae828b1c3c0a247558eaa272a0bbc39b071a0e647cb417582ee05d40b144f795da2f7417d8bb880fb01f434a41ab8e1a06aa076d51101d906ae38a871d119503b60fb84f701da06aa3aac9ef05f627823a9c7150e3a1c8446546eda9361eec2f446eb85a2295a363cf9b2d2e48941c592388d0709a456342c7840a429a161c2c3058d13060ac84c0858725f416882c315d9199e50f84cd13a1192e8838f6701823fd22dcc73526e61cd43414551804a007c78f44db8d621bba26cc6ed018a031c78543ef8e82192c30441ad9fc6447c0618f4882b70fbc10581ff1e5904de70882eb033a1e82054d2e10b65023e09b8551011e10c4acc40a78cfa14fc432400586ea02a4002408f835a023c09b84db112e23c44b080a68153003c0ad408f8aa22572009c013011e02a20d6c5510c0d029e44b83310e9a170c2dc88f1014e22dc0d682870d8e0afc26c95f28aa3171c09b8667094a154234ec69d0ea5199e09b874d030730ac0c144db869204de26d8137020710c4081466580a207049d2856a8bb356348f686d923c916de4dd82c3136d14a64f789e305f227820ccc6670cc904de26d81370e8e23fc14587030332060a09bc13703be18bc199832d002e24342a684e3081e36b43df8c9689c723544f144b3a25644a436a912487df427c1028f48823f047c3aa43e792ea0f7602a84b6826f171c44584db0e8e0f9c00b85510c124b04b8e86970b961ae409b80bd09660f7402e83a9014a0c7414c86e311b2138c2ca84630a9a1cbc1f785291395138eb3685b7041607fc79983791e6102961209519051e0292259c4db0e8e154425982990dd512ce26d87470c124b04b8e80bd0aa2090427184db002e1ae434b8853051e1b8c21d82aa826f136c00b87470c121ae42ec85512e3a4b04445857d07ce02f411c84b32a3e025409b485980a2298209bc07f0d2e0744429805d10b2)))) (q (q (ReplayFast.packedGroup 6 0x2adc37e42858b3e2b620e2c6c30a2e144a0c6c3e9068614bc0c9890e826f0a7401a82a9026208bc11e823900fe04dc18b932f181630d4372899d068a1c34387818d038a0a1415882b305aa0b2c5238a87136e2a1416f8a7085670acc53d89c71586295c55f82df899a369a159c2c9141613dc9ca42b191d6263426682b305622e0c4f68da716650ace52d8a6b1b4e26ca158c2cd12222c946d38b40850b0a145378b45059a2e1a142c28507462b12142c2d505962a2a0e2d1072236446461186d715222fc45a78a1117762fbcada8bf2831b01fc482818d0bb21104226808d0c4e2494a5b418d843606340e282d509b20b2c1398a86838b23ac17d89ce831b086c01a818d0cfe07143b582a102b5071647589cf0ba2165a0c6c21b1f1e082c47589cf0672165c0e2818c826f0a7401a82a9026208bc11e8239012a04dc00981450466085c3dd93b3034a226449a8151050a0ac47c74285842e0a141598f890416138c063920485671b547c682b184160144271428581ea13141e9844114823c9410b964d050a138cabb846304ea1cb427f85cd013a2ce45a38acd06520ac415986af264a0b7c4a4428584160b2448341518bb20f4c4304137812a0a741548131045e08f411c81372dc60f34220891b050a05448834285847a0aa411c822f02620a7404a81372dc60f4c01a88970e4614542af966c826f04dc02e91072236054686691190f6a43da09bc03500fe0a140a88a2105da004409b847b112e4e6c17942858c3e0f4c1e68441050a00d44d4844d122a04bc25b85e88c3f00d44d489d306a60f9c894460d92ea0f744d4443b91ea277a1f4c345133a0a741f442f39e92441c893912b042219f45c18b5b13da4a2439d93fb05e62ccc9d98b66834b0544058877c83331d1c34f4131853a08bc11e82a9006a06943a3893b0f1e04c41e4808f2e3a355c0fb41318e8e00d40cc869f08761144371808f054204c403a8d56834b08e414e822f047a2fb404681a526f2181a0d2c035011e0f4c1e486d10c0e04c422893b1112e1a34ba294b72c6504c61e18600805f01fc15485e70c1a077c0af82a3005e024c1e6822f06660cb411e82331b3a37146cb8d6f1b8236a42a382dd0dae0862017c02f0e263372017c2a30262179c15481a50e420ccc196864b0882113401784830c3e311a325c13100fe18340af822f0c96365c6ce8d6f0f6a0f5c6e0464b85523712098c07f0c1a057c2f382a906660cb411782a3012608cc389871b0de20cbc1998dc51b2e36f46b78d9d0db20b743da8bef14222fc40988b928bfb00d431741a98352065c2fe460d85521834228861e8c1b06940cb84510e2618340178721088a21e22fcc035011d179e39287131849178e07d832f06620cb46cb8d9d055e5a8c59c45d98bb246ac8d286d5235101b60b5802500d9136e975806b29f90f862a3864283e347547fd91a123ae413498e91cc838b0b54244960f09362a944c641058516260a073c3a51475004e082801304660aa4073821f045e051410b8035053a0a8c084810711321e2c1f08f670c9642bcae782010d7a17e44f4410584660aa4073821f045e051414e834d0dfa00d41518897020a22640ad81ad09c5041611982a9020a1e2c2f385832b49004e119829d069a1bf40e28013094a225a009c1c5006a08cca3e8107093e11443c596212bee004a0e2c2330552039c10f8145069a0a8c5248c610212041c44c878b0e821e220a2c2a904660a8c14e8145053a0a8c083878b0ee21b74118822303e21bd426d853b088207120a2c5e3028a1104afd477da7ee226a3b5c97b041a082c7c545bf8ca21df20d5c1ab08fd105e1c0839b1e990dde0b580fc82eb161c9bc808e819f00d47b2918102ea16fc8c580cf231a0ddc20b8ff3006a3d9400d9181132241141558129045a441486e80c12a3a1dac02b499188a20e248ca45bf819e463401a837f1ec9033e01a8f65019e464c1ce839b233246542af85850b061d1c960894e86ef00d41bb8f6483df088414981ee86ef009c016802b231a42b43dd956f0ad24b7c1bb44178126033c8cd9181045e08e488290dd23120aac19b80f5082e42b407381ff048a2ca46a28349062e30d43728905139e2b1c4b586db2bb9105e117823923124604882833726c63d941058991018e464a067c0cf047a3fca0bac20b2209033e01a9105230208ec8c48337055608c403f8de31eca030410589910dbe4f9406782eb02ea2b344ba816d0b7e5b248cb890f082e1d1444b499193c60c5c61a86e50ea90b6e01c84a105b6016a495c6af05f6342243cc483296d13b638684ec8fb7067c4c846f7802e4de4130c061011d002e13086f68003185400580011a664ba2283c4990a0d1de613a84110ef11e5625288288927044c249948a8ef306e4028849d0e6e0b4cb8c93d686970274984834b0ef1058601a80d28267126c0de8161026508762c8821c8e8323ecaed457197022d2456a87db286909ae13588790ae11c5638a8ad517022db421289d48e2b1c5426684c916e610945bd471595a22b6c21288d28ddf1d04b7086ee8a3b005c17a833717da278a242c4d7084a1e5428e87152b4d0da61b484848b7b0e542de48e789262c423d4c19d142916f61bd8fa689731b543198cfd257502ae1e880aa838b1c34653417f925644e20bac1c502fe04140ba40e5aa7e) (ReplayFast.packedGroup 6 0x69619587ae833f087c0d241979eb645cc8bb9161014e40fa0bcc2e7124d057ea618de714a505761a8806b0eb5050610189a3155103ee1a792f281130f74b2689a4805f00bc199832d0352179c119402f9b3609dc0448dc5005e1c4c39086770d3e11446868035089210dc63a8dbd1b66007409488650bea150c2558dc1078e36a2044c65304ed01b632d88d8805f0504036802f011208bc6c6815d01f60764130415d9b1a1b72044cd770112363412086f1053a0932044c07f02be024c378402f80da05046b78333065e54646d48d9d03be03ec0bc802f1986008c035819702ba02243b6877701b221b414e82311b2e366c6e082af0b1e1f5c5898dc5088e36ca0cbc1791b3600d4317829d0bc505e60bc80351b36343463a81291b3a0cbc19684b70b9213bc5174179812a1f6a036c141065e065c0cf832d00da082410e8d9d1b8208f40bc85c90bfa25d210ec21d041201b40a0824d1d52382a126c32f032e067c199832d047a05e46c685c70b922e6c4ba421d80da05040cb83331c5608f46c685c704f908260a0806d041200bc10a8241005e0ccc1968d8d0b8e08ca104c29d005e03ec197833106660cb46ce8d971b82363416e85c71b360abc5c48a03176a2edc12681bf0d662cda036c215028216a4036802f048101b60a082091a1a36746cd806d1b2e340c0af829f1b664c746e2406d842a16a46ce81df0a8a03ec16e82af01be0a0403682410f8a36f495083cd043a36a2104c5a9042a082404985a90e4a1c4c199832d0c1208ca104c2410283077c07d82a3041208e46c6823b045a1b742f582990de212f415286e50a8a050225ecd8d198e12f466546f19ae212f46b946e59a7e382c77f81eb1bbd1b76199832d046512f607d833106660cb40ff82af167212f44ef420985460a640ef82a504111b0e36b805c8d37158434d46bf8f420fe2344cfef01864562189d0f324be0c4c93b86bf24d11a0e04980128cf3085412046718182031c80b464b8c0e27aa321c48d2d85189e2a2806c8c3f163c03587d7289628da306c50b09a9087616e8073043917d60708a328bd31b5c2d984b999fa18ca1fac543097103be07785e904ce27ec1fa89f08bd328241fa8a3a81df2354132827301dd17961328b9d1716012c5cc45d1973e2d741328a1e8b3f17442cf89cd04c6272a2e8cafb159a274457f804b15d5167e13786828a2f150c05a45158dae150c46345138a2614ac49e45138a86190c9c9933684330b7410c4503873a418227bc38320c113b61c8906089b3150c4c285f120c1131e1cd906481df2cc45c69563109a223424d87352682196c5fa80ee896734b45c04485840a406a05ac0df0c2e19e2000c5470001002e05a800a88e31d3496043698ce20da2231c49f0909070e4d78509038511060db88e8807b157c01e43f38abe21fa1f4c1590d8a591a1f3c48d08510f760d881b3036a26ea1c5c7b307150e8e1d191c1070a3dda1d1c383073a3daa1b0c0352c310ca646b89931ffe059c8294323839e112429042f3a0b60e3c83442ed92c2103c57842b78bca4ad40ca83f7056e0fec2af940104660c4413ec3430465009e847827d004e0bb4b6c907e85db00d41c28f2684fb0bb417940278b8e181c01a8f27004e0e8c83a427b8a8a255205dd44b25cd009e01a8f2720820ca47ec80c10036171c84d83e70abe1b440139097078a10f422490852e1e0f94ae583be804f423c01a8f2720820ca47ec80c10b8e426c2f584f520da009c97b822d2055009e01a8f272082171c84d83e706523f6406085eb09ea0f7483684c507be423c3b688210646009c2859095086e424c6bf8846804f0f9c84785c7065213141ef80351e4e410484d8fd9018217ac27a83dd06461ddc43685b30ede1ef413d827d10361da43b9884107520d8400d8017082a13441f283f307364d3c1df8819212a009c24f87ef129e015c05d8a3c8647171c84d85eb20821ddc43685b30ede206c01a8f2706523f6406084a9098e10541f2972708e24084191902a87cf00d4793907f070a423a1eec20b20b10ca601a8f2707ba423c1e98329086e0e6c84a43298b8e5b8497f9097208200d4793908f018e0ca4842909b002e424c25d84ab14721b6c11c906c87bb171c84d8329210a410401a8f270bd641d42a292eb045e218c81592b30ffa0dfca8a907f0eba0f94b93902086530f2419443a38722423a194c32920e90bb617690988653423c1c882f3806a3c9a0b8c3e502e10bb61ce908e85bf3fec0b4904c856708ec118899c83f7068c15e81fa831b1a543a941518d125b2a0a2c4cd0be904de2598a51149d004e098822f047a08e41548035053a04dc0c68095038a0acc1768013028a226416f86cb02a10bb61598239045e0a7409b81c5012a063401a91071e8e0bcc1f342b3847208bc14e8137038a02540c68035055204c411e82b305be0bb417984b712ea0f741678f451e7e0b745f442f3847208f4154829d026e13b4046860085db44ac894854321f2185c8678c5d0c850b7e0a28934856708e4117829d026e071404a818d055204c411e86c9056619ac30082df05da08cc03a95f72b490bb636480350c3e0f4c22685e885bf00d444c860c85671b2411c822f053a04dc0e28095031a00d4098843305620acc44c89750a060f747ac42b382620a7409b82b1047208f452642b1a6ea)) (q (ReplayFast.packedGroup 6 0x4ec43a388fb102200f42ac447791a209bc4cf42df85be474223ad29f2e1500260048c1e884700242114463801253ca229c00928dd107e004879c831f00240c743d780121d921e7c0090f3d0efe0048708876b002442f4397801221721bec00910b50dee2a1802686cf0bbc29d400986f6002423a42378abe168c1df400980120d9c11b83318abe1e62004c00906fa0f5c28f400980120e5c28740098a1e1444004954109e50026198823d066214cc11784e909c2150400485ef19a10df623a837b890a0e5428f837b06620f4c28684ff07aa0f241da84e109be371ca5e437b8a6e128c1be823686cf11dc1b383cf0a3e0dec23a4367846e0d9c21c84dc879f0d9c1dac3b5046d0d9e1e7847506ce0f5e227823686cf0d9c28f43cf86ce0f5c1e7882510160cc41e9850d09fe0f541e484e1297a137a1ebc389006a322a1e7c367046e5d3429b837d88b6147a1b3c37b06fa1fcc3ab882106fe5d341b3437d89f613f41eb841f083a000c29292e886cf0f3c1be8367046e143c9b684531a090f5e1bf83cf06fa208c3ff8367046e13cc9b6850e879f00d4650424b88c61c341254331866214dc1548236866308dc1e784dd0662128c21c8474879f139c198974d104a209c405883f0fee4cdc27084fb09f2202426f83cb2e9e1432198c2370a3e0cc422d84e7078a14dc286816909f613e4268823710762084ba683b588861372198c51f09ce137c11b845b0a6e08dc22a83cf0a19092e3858330846f0ed412584e7046e0f4c28f4237876a092c273823709c212b401a8511003e150c97487f30ffa207c1e684de876b12b411b84e10a8614341da851f19fe21043fb92e9003e12121dac24b09ce143411b84e1095a0f2474e84de849712b411b84e107ae137423e850d0daa092c28f83b50daa13e4462884110d2210c441861d115511f6256823709c20f5c26e847d086a11d223ec47d0a3e128e1ca8485806a144223ec3d7087a13721ebc3d70a3e11f426f8ddd078a143223ec4ff268a20344138e6087af008c658436789fe13f41b343cf80d613fc27d974109f613e4ba7424b89f613e4b58881c846f08dc256824b09ce0f1c26f84fb09f20f44404850d101a209c4208e6109a213740b483b5888a14da125c23709ce147c2568547076a137c011854709f613e497483cb0fee1434420823b099e1b6412543b59012201ca5a42ff866e0bfa11bc4ad046e13ec27c83cf07ae0f5427484df0a3e14341da880d0ffa21043f984cf25b61b6429b82a30495111e4488b5704ca2e62216c03502e910963a6860487274a3421283930b7910962128389070e3e5a212c82b24410c860d9832087ff15b40c243ed8fda214428343b18caa13ac2e496e283ab04ec17140fba2364464866910b21ee150c30b81d50b2203ea0d5c85311ce295a017c02f035500160178004862b00bc18a4007805e001a1a3c02f068d0bbe01782ee83af00bc0eb41a7805e069a0b1c02f02c50ebe13a841327a90e0e1cf958486a30e8c45c4331a91e1094b59432f865e00d419887470c121ae4b8e83511652014c5398b291ede0b240828b8a86a30cc41d686070e8e182435c92c10ada0d445a88b5714c2014424c881306c60fb45a9435184ca014c7a84331802e1d1c30486b92e3a0cc2199c1ff1e650cc64f18035137601547b782c9020a2812197c0170e8e4b041d6830a865b278c2028b508617128c2079636829b05343744257805e095c21642f384fe18d4ae841b7899a06dca1792bd03cd0b9e0dc941285bb1efc4f4841116f90b6e363880103d10a064c58fb284fb082c0ff8f36838b08bc11c8287038907ce2b381f284f33de410090ba84ef05dcb6c82b484c309842428f1a84c3082c0ff8f18836306c4aca424d8616067a10ec01511c10826b9388e51cc9081e11691a0834b0c14a1540d1899a0342099c49b0852213444685cf10a2212426684f90e660b343e9865b02221adcac894f3254a0694099854f0ade1aac2fd4029822600a2101c3b707fd061601a818483431b5c2894185840606841038f3903fe0612103c1a1041a0612101c1a1041606120d0c1a1030a084410290a883433ca47ac8207030900e60be8619046500de0d0905b007200dc835902f006a3c7c823820b20c2031c1018fd507a60822101c1a120b600d478f902f20c2031c01b906b208e082c01c8203078a08268338209089e131a104c0272dd21b544f742038342416c01a8f1f003601fc8179061018e00dc835905f07be136422a802680134acc3d28008834313b401a8f1e8073005c01c90692db2417401a8f1f070a418201cc0391e3e418476f821c8073011cb0c4037a0c200dc82d8035040500de1e89061005e40bc10483d51faa00e483480351e3e00dc069847d07ca0f1c82f82b700d6158c3b687fd07620ebc2c48d650a7618a431681a10b0500e683080390732419201cc209049a00dc13083c700720f540c09067089e10dc16d802712ca411c33e85c904f109862818f1e849b13dc82e403784120f540b08036843b0e0c82e403784120f1c830821d1e3e016c01c803320ba00dc1c19068843b08241e39061073a0e6c1c2906920ca41743ca849f2c7a0fca104c5c720c2416c17983792db24172101c3911e3d077e10f88e283b309d4a1a41a989961ab409e81b50fda1e5c3f1894702e64f8425780e10cd9) (q (ReplayFast.packedGroup 6 0x157c1b2874500ba4554887811d01f6114449340fb806a3d447f39155195640d40b4875880bb194c0258161075a160c2af83650e8a05f4afb8a2705ba152c1dd890b0f8e0f1c3838011020e065407d805d0f9208b4194837a81f7194c0258161075a00d42c1855f0a92090414c82a30292050c16e805d2dfe03ea02ec653009605841d68c0b0696103c112805c8287050c8ad4149806a160c2af8449078a08ac066817880bb01742b088e51a6207da02ecc0b0f2a0d2c215805d006a05240ff850b04fa3d5a0ffc8df1ea905263ca86531816058401a86990d22080408e81ff1e7a1b5436c827904763cb208ecc0b0cee00d41638f5d1ea204741a5840d08561c1402e8f5b0db208ec7a4411d9816037415d8287023a064c14c814902b610ac17642c7981600d410290a31fb6030c215822501ba0aec143811d03260a640a4896102b5089602a85b6840300d4062820109c609f41638f5684033dd48e89115216e08042ca84dd05b901ee1f9804b0b0e4ec4615937907ea00d42c286b90aba3514aef8c292dd2090425d8313044a01ec1ef843d096e3a344b0869d23450c4e383965f112e0c4c7b98e8d216a080435e44bb900a56ec253807b0d290fd62e3858687e7012c0b042a1854215942ef8740862745ac89191130d8645a2123d5030822091a063d2090daa4812025c04b018e0a3418980930b2a0eb461485868627156c0498595075a1612146c61107920fdc14693b0851f0fdc146d2b507e6046c3d041e1abb64fa42bf4143a2aa3d4481a9159221e43ec36a8129003a145a063c0350096031c1ea83c907a6024c11780132dc602540468239055607840a1858727621614b918bed2dc24b4c2ad8973051a30a44ba8cbb223e468490284bb144a167a0a1c2ab03c219dc5fb81432bee096c119915522920fd48ac41438cee0aacb7185eb0afa1d1c0a1853b2b8e0a3c18989750e0a4812025c0c707aa0f4c2738093002608bc11c82ab2dc6012c0f0c56111ca4de43a381432dc25c7429d828b12cd012e0468095012600d41ea83c907a613a427586d703c219dc2c393b10b0a5c8c5f696e10ab625cc1468c2912c22bc402588b683c317a40f085eb09db302c2c344eb84f245620f0c5e90dae07848aa83f5229113a60ad91a089cf024c00984e90b0e0f542c2855b110e0f249d880cd26f2024c04a83d32dc600d4117823918525b8439e828d09ce1762274c093012a0f4c1ea96e3006a0eb411c8c0b055613a43a386a50c124b0435c873d03a20a3c14585d901da139e176815a86a71c7c1d68586819b18441fb40c78d06009c273801d019a0f541e483d306a645dc94191ed018e082c09484eb0f061da402b8d6b005a432c3d1925689d703fc07e80df02d6033c14c921686a708e41a98683019a0aac274c3c901265b642c382910cd10d4e2738683004e03341ea83d30bd6005cb7092ff04720254274917106a6446c89585b3025205ac45a44e9804e031c27491e70bb246ac0b589da89d3009c10581291365139e3418035004e03341ea83d31f923f3c7ae8f7b0be2139cb7092ff047202546a28f8f0db605ac19b8b0089cf3dec7ae8fcf1f92239479e81ff04721bd47c786db170903361ea82390d06009c1e9927923ae00d47dd812924fe456c105920b0dea1b6c5374075819a4bbc2ef8d310e1a1d3c273807509d2473c01a93b1237a0e147b944e7819a00d4977874f1a62005c746869d1ee6473c9d89630819b4bbc3a7874d0e1a34c42ef80172762139c066800f1145033601a868d019a1ee4274c89729221b02273d2ef1a624ec43a6870d0bbe01d4b2742e58276063c3ee82e482f706740bd44e191662a243318ab287b30bf41ec437badd2176459084030822103458489db27b22c72130d04d09de41241308fd306f60f24825437b89de41241bd88a709c10dee277904906f6009c22784e1a0a200d41cd8f1c86f70dec82984ef209213a41308fd30c2a0f5482b858f0a861b5427085830bd616bc2c288690cee18f2270c4e904c23f4c27790490a92158427681d320390dee277904904c20f4c7e9426189d613bc8248261078e098481680c309de412482b85f1078a414c27a9059205a17c4061826109de41241e2905309ea411c00d85430daa5134116902484c340b403f84ef2092412c03585630eee21b4130905707be17c42c7845506f616c2130c5c7205a01ac2b1876d0f4a4acc2739055008e239480e826100561384118902489df00d41c88f1c89db0f4c1e490530a5a412a274c4e909d700d478e44e9a0aa139e1ce904c89c354fc122852689bf00d40bb44dd8b8e4b02101c55f03ae080c94a426184c23c74100901c86cf1a3c18a836684f309e40ff820b1e75136693b86d724f1134618e8240888f042404a84f119550d2e394854c8227044c0dc80510695107ea2d841e869710141a542c1888e0b044f444c78cd228a225ec6770bd6161c2ba827300a600d47ac42efa2ae08447a8428f860a0a3c15540d583da0352003c74705de171c1e486b90886180c1f98c3d0afa001a177c2ef0c4a1774b0d413f827e3c3c1c08f0c827f0e6c1c4900880831ae42ee934f008221da003c19b0326068c09f8006896f11fca5b44af8a5620f2256c6710d11128e7dd86d51f71051645f81451472132451f4485889e1a5c37b447d8a8e4ba201ec55f2db2) (ReplayFast.packedGroup 6 0x31219dc5c30c450ca614480f2862700d4732430d94a62a3c17d8ac08613025437342ef85de103c2088abc85df271420689c2847f1b7c01a823e85db185c36b83e08317062c9d241b1859a06c2129c7450d4507660ec957f27c5074e12a946504a5071e30a85430e224bac2e9886306fa208432f8420818f302c36f81c68187225c0bc4063818e482a018d401006a012c17680171a8a0bbc02580352e464de40618fab1ef63cf41a7838103a600c47e28451086e11240138fbf19563f2401080e102d232f4161806312e5030e1c280c30d3a470a177c04b006a005c17682ef070a030c1cd91c32496111c2288449004e4944094816913610bbe01a804b0e8e171c35282ed075a35147d58f7b07023f143488451086e201422480271f7e0c547e480e10e0605a408287f9081e0d2a176cf17070a402a163c58f097216ba156c6d52e510a8600f92e884f7008c13d411d893e047214bc5ff269909f62ef89a684f31c64478415184760d0a0a2c145082205420a9c29712e904565138113876e054c29c894a816f02dc5bf834904f22d6c08980b7888e2b642158b870a1223fc05b8b4d022a09f45c182a1299a27b2150c6af02760bec9e89317082601fc2d487df062219e213ec115088e2b6405b8b4d08562e1c49c89370bd61d3c2e3827d1c0d04562158b87016e2d342238ad9127224dc5ad82790bd6005c4f685c7022a11dc3e0848900ea181a08ac4470a1210ac47f8b8705422b6205bc4470a1210ac47f8b8715b202dc08a8b5b04f2005c4f684770541045618189371272111c284842b11fe02dc59986df13da04545f68b82816f10ac5c384470a1223fc56c9455043e2d6c13c82fd002e27b49d98b67081202dc9e44227a6aa0c24339866f044d09f600b89ed08124b045b3411396fe0cd400b89ed0e3e122424f8a6d0226515c23b411396e2005c9d18ad913da044c5b38dcb16f209f41d88b868543005c4f682fd06b10a3e18e9484816f02dc63085df061a09e400b89ed08ee515c13c801713da11dc2f58b8716b62b6417e8939126e2dfc47f840f0fe250c444b8b4d05030a1c182819e84f30d8413c427da86a1fb43f182fd036a132ca1093e3067e16a41d4807f2ca109e65c189ed18c21044023424b94d615cc536422991b629aa10ec31d2ca907fe1cd8f58837f103c6084115822a4c8a0dcc1bf03722a6a0f7ca27008d07b64f08b4704ea2d2a0e3c43b1332086a0d5cb3f168a1f7c59b412dad4a087c3224107a96e129c0bc40abaade15941fe40a7890a1ac2023c1ed22a6011c8ad810722ae029c88786810156194c53640ab820e443c17795410309029e055903503da029c8a9410783da454c01a8f51020e5b6448f4107808e456c14f90fb015607b401a8f51206a454c887812d00ea171c368869b21460aec52e40a7825a443a023c1ed020e25040559035020e3d4400e8047214607b48a9910f025a18d4053911f053243ec791929722ae0ab411682a0814f02ac81a81ed22a6443c096867f014e45541e881ef22b1041e10e8047820e02ac81a81ed22a6443c096867f008e007432090fb0532447c05391550356220c31986d722b20f444a041ab815640d402381ed22a6443c096933301fa059c0ff8940815707b48a980351ea202ac1cf915681570aa40d582a300960aa48ad80ab22b2447c36b81ed22a600d47a8910f025e06ac22b81c72caa266c52c41ab806a092a055c0350546447c15481ab221e07b42e391531ea204bc4a0838907a2111489e9155121a0f1c8a8855f229212ac2bf80ab074e2aea0d5c1ed03560f5411441ab83da08a415481ed0d420a7487d915322b6455c33d853f05460f4422296551336454442b84690355092e0f6894083ff0f4c7f341ed83da10dc0f6803503fe455cb36833b044b023cb6c41ed806a07b48ad844f03fe455c34b817483db454431a80351ea2092c89881ff003e455c0f69035089a185431a82a3044a447a125d1510c2a00d47a88451089240d48aa801d01c2443c09485f501fe12ac999914911060f1c4559158844b456c8988547121a1d7c23e421daa82428a103c4792a76571c65d836f07821302100c55f2ad507fe2b680352d0907be1e283d32292187c7f341eda262454401a8f5122b6151c0f693b12cd907b633b8865221d04ae7d982810255077e38695fc83af075c65b840f0bed075e208840d140e286416289c2830f07b40f7405b833a117419e887c806700cc02d417982f200d47b9417d82f60adc0f085e1030d05ee14781e082f3011c7b9969f239e0e148de96d9276201040a4c5c71111050e03a8582823b135c1254107806a3d4207dc1d70b09036e55a848b1581029e1bb86d912ed029684591d124ca3ed493a80a724f10176010801d1e1500e601a80390e8e023c2e386a525821b4430486530096066435c8437100a22b414c80a4807357dc01a803900ba302c1b0823328fa087412d8277046208bc25a834680bb00d42c1855f2cda00e601a85830abe0d943a295f708560eb43298c0b0096058401c8457089210f427883c508fe0334513805d221e3d448519153040a1c9a02ec0350466085c0ef825b0502226410340398ca6012c0b08c0b075a10ac01a95f700ba08cc01c947d03be096c3c5817b144e226411680db020e06b401b805f0ff2401202ec653009605841d680350b06))))) (q (q (q (ReplayFast.packedGroup 6 0x15840a14225806a07ea016c041044a00d4023802d03f707ec105820d1f6d07ee7b7820f23a507c60958216805b00d4023830f0ac200b4053829f00ea4dd4347864904ae07ec4bf402d806a011c1878561005a171c2c1402d809600d4023830f0ac2090c0f88299045a1b2c016820b1e423ee47878fbb1ec6150c0109330805b436c1308f6f23aa46ec8718ffb22f200741a7802d01be03920f8c0470556090411195c703e2082c13d4225808206be0238297044a50041b08b9b17ee011ca008035061e55bc1b08b9b068a1c2c3868343032606440d78c3506920c5c3b58873062a1ba431a829f08860af424380ef09c20a0418696950b710c56add896e844b011c01a830f052e1bec9bc8561269a041429d93ed007e00d4516866b053e012c0698b9b0e0208940cc430f9126082c19942b5889e00e403d4297806a011c11d8239045a0a9426882990622034c5cd889528025b84368869b05760a5c224803901f61d342cf82df2a0609bc2f24297808e500401a81992762225c8dd90e31ede42cc3dc830e844b4de434c819f862a2012072c06928c6520a020c041033e039401a956f04490396a00819f008e039414b8c6b0462222a14bd229033e011c76f80c9041e3e4a072d229033e0d840238edf2ade08cc7c990bf030a0cd42a780c918d600ac11e8231200e43bc06080e4833f011c14b819f2452500463580c9041a46ba0cfc04706c201040cf8035056a0a5c04780410da21a6c9a696e105161ae41a38174852f010418983210b760a5c2fc4321862601041b08047033f13b4119404186c2011c8d78321200e00d47c9820b01820104151829d23e2067c19b89e3062e30d43aa4041808e0c848038f93018246bc1058361008226ca190c03506c2004c8d7823923e2011c19b822f133a3e4c020820b14c10b0e42c89e280bf060416195031342103c02f43018f5224fa148c3f707f2152c14880af0c9a49320efc51903be146a141d15f0cfa4442140cbf7085d051608a814484f73ee47c18fbb1e423c3c98e8fb084ef19642dc402f814e5c8c221802e84a7146428d870d2c49068652d8bc513650336053808f00ea1a6a049cacd04ca2742042c233008d01067c9812920dd001e0d0844f1ede3d1c00380d30342021404983c71ef217c43dc8f0908b609847ba8169010e1dbc40d81790a160e0420a8f6b07ca157c9d8869310520d9c0208a2681270f7c2e380cd04a6161a003c1a11ede0f2422783d3012a024c0bc8f7508860e047b5855f27620e9c00388290c9e0512129ca270d2e20a20d0cf691ede0e341bc817906623daa042c08507a2094a042cf471ede3da43dc80851ef217c414081a0810b3c247b480230f720f2c7b6806b010a1ddc3fd827b0bd609dc23e8f7a84f71ee47b781a10b8e09de225827683433d1c7848f691ef609ec13092db0ff606843bb8f79187608c47a0427b9ed20e34226817883433da413d8f4104c20a0c7bd81a1045a3d9a141cf690503112c1c6817884a73d1c7b78f790be21ee478483c50ea23db41308021130a150c22a8f7a847f0a8c130418b8382103c2b5818b116108a622987e48407222c189415192b2054206dc0db09321e02067c01b019e432493c9261114249aa0f2cf0f02da3ed20e7c0c11f5a3ec40808f208393272c4f484cd13dd071e2518fb483634de49a68747020a1ae414141618c0e5c749bc92d280b3016405541519f06481c1cf8968815707d401d80aa819b5b6406640c7986a532c18883450e1e06540c980c702c2364c2e085c70b0606c429083fd02a2061412f877f019202dcb4081c9087633b4166817882a355bc3dd9469123a4b52063c52f0a62071c37c80c717ee1d2c98881b10606065410140c7838e171c29885210b0e031c0e4818502a206543e382b32add07262c380c9016e5a042b99166818f171c2c385310a420c441a18345032606543868369020e1f1c2b48371030a0afc06341c78a42171c11f81ef144e302c01a823f0b0e07244b7831106860d140c9870d038e0614118829f0d9622ea0e3c58701925a042b9926e82c305842e3858309bd058629083c707aa0f440b085c70b820c5c0068a2703de160c0d88035038e25bc0e4c2b30435071e312845b0c420e9cae5812b296e24020d8c74b04a504f60cf889881c7292c3758a44819303245be80e3016e125c53580c916fa10ac5c2813d08522134446878d02e6038c05b872f126624c43e08b4b06aa0c045a0865b0fa60b340d882f30d0d05ce09e80e3016e10ac5c280c916fa2d64535843317c5038e0718c0b16b1038e1b080c905ba038c09ec44715ad038e19a842b170a03245be8361126624c426682fd01a24f2411980e31c0e2d2a071c335050255da064c3b1019213145c2813d16de038c5b28dcb16ee132c2aa8ad6827b2e1406484c5023a127c5bb81c909962b5a071c0c9098a29ac0e783ad086602dc1b0959b13d5032609e8ad70192038a09ec4e50aa9032621580c881c70d8407183490465038e1b08061045213947ab40c986922d645c282fd0e620c941b089eb036624c40648b77027a1ab419e832103ca05cc3c8883327c6528c1d483fb16ca02740e380e3083d0cf6272836113d601fc19e40c989ca0d844f5811d1b962dbc5b280c906e20d8c8a080c1006a3e92064cdcb16ca04745b7836113d60324535433d806a) (ReplayFast.packedGroup 6 0x9400f81548263044ca0085eb006e030411780250b3243b2057d4010bd6009c060822f004a166487a40138026000ca008013008200d40168113002e2fb4057844f01db011c03a8118815f03b4009804100965002009c12100260d7407684c50226171c00b8bed015e018c37a8b5d13de11941178047055609a44ca8b34815f044c5f6812100260d7407684c52802171c05780170c6a029c02396e12e8a01d44af82c1012a489c0e4845f0c4a1c5435c81a708ee123413b4121826203b2009c0ed002e08bc0098047024204fc105814102ab00d47904141822617ac012859901521b6c876413f8bd6098487180250b31048602385c723aa082c01a8fb88227500411c80c080c7095c031406180c23e8a076d4010183171c01a81130182023cb7081b081830304066801706ba000c6a295df055604842be8747075a074409f80ed007104fe3a385c7020a19ac29d819f0331048606080cd00f5030601a80cd002e171c01e8299054604840d78d45063e0c7402396e10da204640d882bb089210dc01c86e31852167c16f9503125e03040e34121811e05d49a687471aad046609588a481c7038c4a98284822700d42e3971d26f2058403a8175045a0ad2066c035054a2fb415480a700ea171c3688047002e04ac45281af053e0332057c56d280100f601a814102265504057901902263c3c09f900f007a0dfc804956f0f76061c4ca86ca8227044c80c80af815e00f405383952021044e01e8163022600d4787837f2012157c10080dd0b09044e0b18121007a05547fd81131fae3f746678ff10c6a0d7408c828b101d058e7ee80af007a05547fd81131fae333c7f88395027e4044807837f2012157c103413f9ff6044c7eb803d0a8e219433b8172822700f40899011014e40642a380351e1e058c3fb886f06fe40249d88677027d058e01a803d0226404405390190a8e0a847874113806a044c787413fa9ee04fa0aac15502c619dc01e835d055210b43e14173a76211b20b1cfd7006a3c3c0948ffa82ab00d47878ffb02aa082c02341559e1e3fec0948fd7016e0a8c8028bf7008e0d8419b82c2828300f41ae95ac827f0a747f84113872a00f601a814102264044787839f027e00f480a41418226404401a8f0f02820e7c80a4141a00e044c8088035088604fc9d8855f023608dc323853b0772252a089c003200e3f5c2279007203200d478781131ff6112421b81292026403c2fa861501c212ac07f900d26660f1c44188ab202d044e00e80af806a3c3a03ec2e90b361bf2030c3831f3e0e1c7db403382821014a8140118b920016008800506460eb426380610b0e00cc0c2972707461a7425e8432806705cc201841113c9004600283d1064607e41ea83c706b600cc1d681e107f608ec11883ad0b821e8c4778185048e08cc88387b9122500161e381f907a208c411d8209144e265c08981d100fa00441b6836b1296184c002407d878e289c11d899703f2074401a83d1028a0f540628231015e4ad44a6871d0df201f4213848302c612840aa89630d3a4692057c3c703f20f44118823b0412289c4cb8145015e1e8410e800d056e15a488a811903ad08762988293052a046c4b188972349082651386bf00220a4208dc01102360dd20fcc3d107aa08720bdc17b144d07960c2808f05b9043eaa08208821b0434087876083c734945f240ada84e093405680b1074252120c7c13b031d062e1ae802d08921154140417da07604a488a412f9b56164c1a0412789525a2446984c915b503668f48f79041e4462067c20b100500fe2b98577016d006e028818a80070a8c020802d08a2006c1128035088a000c7c191a1240642f4900812f052d000e22280350036115c00182250db2430c93691d11f6a4994097803f053a464200dc4570006089422d920b04ae0f542229019078e00d47dd829d019d000e22b845b04f60f5422283c70036482c93c901924d649840b684ab09a620ec42281270eee000c0f1401b84f60f1c22283d50036480c936901124c649640b684ab09a620ec42187fd11063214291968e803709ec1e3844507aa089422d801b12de1a840fc817d021218cc43d88831042210c06c9013201a403c2558615083a122c26740d98c66220c421887b01b20a740f290c3232223cc93241e582da530c26a417da34247448e991cd1ff6471429f861502da12ac31d84bf09a5006e13d83c7088a0f54112803502fa07947b790b323a247347fd91c50056006c03583ab053a45e20f2c67f03ca011a0bec5c7078e3e0c1c4804723ee05f411b93b084f7089422d827b006a3e0c8d09203241642f4097844524020a5e01f829d230d09ee22d827b24e60a5c93e839f006a3eea14bc45b04f649e48eb92730dea00d47dd812f08b6012c084901902da296213dc22504f643040bc92710a861114931968f10f60364479829d231d09ee22d86f504f60a064b786a1016d09ee1a984b284af0c6c26c41f9806a0542021c04303f20dcc1dd8a30844b111422b845b044a095c24080b70f2a1c9a0f2c3370c6622143b387e105b20bfc09781e484af115c901927302f249b436c8633110a1f84341901102da0bfc02342258cee4de44b741438bde032201fc2af0cfe23cc23582d6805b00b40208047044a00d4228830f053a050c9f6934d0d3600fc487866b2e45050e1128035061e)) (q (ReplayFast.packedGroup 6 0x7b41ca95a5012e00540e6810912ea01e200ac0d5002a261a03ccc0b03ee03241c481c3012e085c01a8395039a0dbc35087bb01ba128459e80b10406114403c40b18d5e0c9c10a822d03c60b9400080bf035d01e61ca8035039a1a84ad2847b04ba02c4101818b086e029403c805c82130e54ad2831d02120c2412e41098212025c0c387bb045e0e543508cab08920c4a06ed49b1989025e0fb8c0b072a07341b781852b4a11ec09681ed0d5e0c9c12f81a301ba025c12d8215019251f41a68217045e08b423086e70e920d6c4ba8389198a06ac08882e4872b07dc12cc8e50071016e12c86b50346016a1c6cd1f035d0e2613e827515990cbe08c826514e507de3a385c700261a94960838918160cbc131826f03ee10041d682088713004c2e3874725820eb418643878026171c20286a525822caa0dfc1bf03650d86195809b079d039e073832119a900161b0800482f70d840bd42ef86c20bba042c361010907961b081e480670d8401942c386c20b0a0a2c361028906861b081a081270d8404941f186c207c202fc36100bd04f61b0813c822b0d8408a41ef86c207ba1bfc361292d07b61b081ec86f70d84484424786c2091a0ebc36103ad0b061b082c0865b0d84196408986c20222185c36106150de61b085d086ef0d84325437586c20f72077c36101dd0dce1b0843a86df0d8449a40e786c2039a0e1c36103850dae1b089ac86d30d84220436786c226aa1b1c361139d09e61b0827886b70d844b5435986c21a1219cc36106710d4e1b08904869f0d842cb434b86c2232a16ec36105b90d1e1b0875486830d8444c433d86c21af2199c36111b90cc61b0866686530d84489432586c214a2191c3610d390c861b083a486370d844b6431586c221ca10dc36104350c3e1b08910861b0d842ca40a186c20282127c361049d0bfe1b0963a85d30d8463042df86c22e6a10bc361042d0b661b0855284670d8411942d786c254aa163c3612b650ade1b08a26855f0d844e242a186c227ca14bc36111850a561b088c085270d84466429186c22322145c36113cd0a161b089dc85030d844ef427d86c2272a13dc36113c509de1b08a0e84af0d84506424d86c22782122c361137108de1b089cc844b0d844f8421d86c22802105c36113e908261b089fa83f30d844f241f786c227da0e8c3611379072e1b08a1283930d844e441c786c228ea0d9c361143506be1b089e8835b0d844d941a786c227e20cfc361136906661b089fe831f0d844e1418186c226fa0b9c361136d05961b089c682c70d844f7416186c228120adc36113a105561b089d882a30d844d8414186c2275a09fc361141504c61b08a08824f0d84521412186c227f208cc361137503c61b08a1881db0d8450e40d386c228fa066c361143d03061b08a34815f0d844e0407d86c2285a033c3b716e901760938b7b11a62dd2020d3750efd00de252858680230c9c0c74001802200dc0008f8d0b8e01047b340018b5200dc00880011ece010402e808f056a19d401c93b080bb1b442bd869a80830324472815a806f00447a49401008100462f58f83006e00447c685f11e9100467b380011ec23e0c118823d1e9223941b08f43035a01f47968011048a0abc0e5888b13e100de7c180630be63d22000c29d0002018c7c180671f1a17b429e8037053e3d9c7c7867d2cfe02bc02e83d307923e247c086d5058d02be00080671f1a0a7c7c78f6700c619f4b3f853d006e054422484371f123e14070812f055a12ac057406780023e0c1b080112cfd00067c1800100ce027e1b0801080cf171c032d6d9039500067c180ed1efa03040768f7d0aa2034c06683cd01da3df42a88f8f006e3e347c192db019a0ea43fd877701a613146418f0b1e9206b42f88535189e021c70e8f4300ce01940b285890b1a04641e7883910ea00047c28631013e571c07886f90abe5c4208ccf8d1f1e00dc7c180ed1efa4b6c3fa886701a615443f980cd1e9217c42d986cf1c3a16342c585891e1606b46278067075220842628c83021603c47c2950d25a211cc2588835076903c631880f12b8e10d447c880e819b3e347c18f7d019a3e02076c0d31f1a00dc7c18f490be20f4c785805d035a0f147c089850a8611547c740d3806e03b47be80d31f0a038408980371e163c140d687f881a718c40768f7d1f1a3e0c7a485f102260f7c782818101a606b44ec82410b4a1c0c14f807a82270a7c02540ed9f1a3e0c7c4855106be1fd44338f490cc20a7c7c740cd8d163d22060c0a710e102be7c083c91e1502a624f871e80ff0f147b64075a2e645d436a916c80c750041b0920700ea004401a8063224d00462e3801080eb00d4b3f4063949a01063b580c8802f00d43ea83c90f45004e01a8075088e0104016835d0026044ca0085c7002e03041178121008e5b843778d450556023c2b0807f03ee04140e285a7079a481403189790ba101fe2ef899504ba1dc413e819d03460ca203ac0cd2801010602080752802012c0604075a80200d40908113002e113c5f680ec808301040908013022650042e380a9241249dc84680c1045e01d4012807f008e1bbc8798d4523aa48b493f851d066e4ba404a83cd16ba2b343f9925f0da606cc9f9865c815302a403ad401014e048400b804702262fb403a8035023102a602081210bd602bc09886d70152) (q (ReplayFast.packedGroup 6 0xb7403e845100b600a4023407d8b8e00342c3818505ba08c40278046801b171c00a81ef006a011c04f8231276609640f280b301560eec0f981050019000e001807d0b8e096203ec0030d42005402380350b8e0bbc154822a80070fd42e3803502ee0d7404f8003008e031c0f8406d813e011a027c029002a161c1014041802a161a014c04f008209b413280c90b8e181c014804f0082099413680c904d200545f68c2b2e4600d49bc86b90152029c14f86fd1852155c0614041809e00a400a806d011602dc1488093066a4cbc5f68317068601f41a780c9156e09f419c8193026601041b94093802a01b40148093014e00d4054c07b02e9024e0368233017a022c0148015006a111c19493b10ce9022e027826301160b7c04980bd0199024e223808b002a01b404982c105be02863a685c70305024e04580150646013c13181190d9203b4036856d0662254432c865b01421e140b0408b80da00a400a8bed0b0d01b6014801500da022c05b831517da03b2045c08b0d9201b4027802901260a44a00827b01924cbc1a2831706860d3c386870b04fa0ce40c983eb026621241b987d92c120af41b1834704fe537a049c08b0e56013c014826701264cbc5f68317038e0554199803505fe0abc1f5876b109a0bec09a827706aa04c2049d40105bd022e036802900fa022c16f833b0199022e5f69739063501f60b18c3504f501b619a94010465013e03e8029009e171c0458623043a5bb400a819900da2fb410582d1006a1dac06c82f905fa1b5c1508237029a47ac1078f7a8117005403e806d0052013c9bc819917da082c1688035011e4ec403d802f089e069c248817880fb013c0148bed006a01b4045818500fa1424137804f00520054047972300f6179414f86fc811701b4029806d04de013c6a2808b088e2b7a045c02901160494000806d04de0054027934d1a8a02f41bc847700fa0bec5c7945f04f20f6c539408ba802013a03ec06d04de00a403e932f009e171c073407d809e00a45f682c0809f01b40148233265e013c46a8208809f00a4119932f002a086c036807d04e629e4027808b01de2e342048467174602ac1ff408b80da08cc0458029006a01f4036827314f2013c000823306aa0c5c5c882fb11d901f6119831700da08cc03e808b986a0c6a03ec237033e06f400a821b093601b416a81210aea1cd411983eb099a21344248367026a1f6437f8659044a069c1aa92df054209fc09d82fb05c501b603e8b2f050a00a400a80b701162fb406484130672558c42487d900da23d461a8355068a0c5c1a1835306c61c3456381930d5e04ec17d946d05c501b6ab1884d111a1f3c24d8735059a04449e3806d05e603aa045c07d165e0a1420780a9158e024c06e82330b8e01f4597801501165bb459480b7050a296c4b880512b7a557459282f9060e2c9a045c09301ba2ca403e8b2f002a02dc142849729b62134446878d0ada022c5928a5b12e2557424982f9017e517c59340a981260374594807d165e00544b880d0812708cc2e3802907dd01f61428029265e02a41194029805201f414283110466024c59780a98e9a0e1a049c02900fa0c4418f80dd05b2246448b810901aa005404980b680fb0c4406a8109015201f4134831f06f104260148311063a042206ac31100520c1406a40a9862201f400a8029016e09b406485c704d2248c4908a610baa0b04238832d002501f600a8029016e0c4418e831f00fa06bc0d6832309360cf203ec029062208cc2e3847103f2028c2eb82d906ee15b418e8109060a035409d831f01ba1abc13d81b5002a02dc39b82f5035a0c8c1a584230fd21fb43f28281111a52bc09697130216195c05f82bf093e55bc2b0863e80530c4400a82df05b2171c18e8305063e00a403e826f08ee2b7c1bc8b8f01520b04073c47101ce2e52054c9451286024e24b87c080fb00a418f8305063a0b7c17a8015046e082c10e82a103320a4c39b82d12b0606d4357813b0fd21fb43f287e70f5a21443cb87d91102052ca50807d01520b0426683eb285a10a4a5f8d63046a263c965867b00424cfc03480df0b2218dc94b81dd042501f610595830fda21443f281b5002a066439b85c7034e196423185cb07ce0824212856d105d00a618f8305063a0054131826506f2024c12b80ed0e561abc09d807d0142196409688490052093c16083310c8500a6132826305be171c23881cb04c60dd4014832e80fb0c741318093060a099412b831f06f20054076872b05be171c1ba832f02860b04238849f023a072c03e80a3028e2a940b0414386ea0054076872b09360fac4268299026a4b7c0b0412d8d5e0cac3ec837d0492052a084cac7159a09a413e40e7880a004a06ecb5d166a09a40b140d5968e2c9c134824c817f227c145401583ee0054605823281632d4c13a828a802b194c00a409780c61dac0a1860e80f30e240644015872a569404b8015016206941ca95a5012e00540588749006a073460581f700f2035412e80bf05461d0c1a0876a817f0e54ad280d504ba4ecc04b801501621d2460581f700f21eec10b8035039a0dbc3508489051e039c0fd80bf0f4e0b3ca9b40d5872a569404b801501621d2460581f700f21eec01a81cd06de08b43b580bf04e209bc17c8276817f526c5fd81fa8163569423d88cf0446118203ccc0b03ee) (ReplayFast.packedGroup 6 0x1a0c01784e500760f24221844f008e0c0402481df006500ee009802f09ca08f40158239045e025404680190ca60a7c341803b112e4b7c0e282b102a601ba01dc059222900be009823d045e0234326829f008a00ec300802f07860ee40f7403b80261b2c2b281f500760ff40f740458d060a7c326807b011a01e4022407b80260f24221830103dd01e635382b8808b08e4117808d0032194c022804680b3441c13090f72212037c3134045912e59ca00cc0130ca60a7c341932f006a26741a18345005206440c981950e1a18040238059008a0064079843904560bba022c01305ba01140c280790b010166009802900b207ba03cc01306da07ba035c0130052267409e405780ae004c0358afd04de0552035c27304e2056a02bc01300f101060098040809b02a40098258807b004c472806a805700ac01a8f5a805700ac01e9139006211448b4403d8722011a015c0351eb600ac8b480318736011a015c013207e00d47ad9119025200740188437089e11248b09177032e45bc07088e501fe17d48558783095600ac1028769229a015c1e484ac80730e740234031802640fc88c803502fe45cc0539177295208042af91391eb604a4472846f03d617140709103040e4582017c1f30a75004e0098035005e00e402685c70bd6500405e93b11a8a4de40ba807b006208b414c92d3057600a444b800722323f848668543007900be01c94010b0a15742b0855f014e021c01a82a5053e023c5f682bb005e52dc06140398e8e00e49e28431007305242ef8717036200e2043c3ad0142500203fc27b00aa0462026c035009901c61e690d280df24a40f4806986e200a2026c04d0e8e30940378069014e1c5c2ef81b10096023a037c04d0e8e182c02687470afa05ba034c1030099017621f840f06450136026808f26f25002026c013280202ccb9193790b0a03ec14693b10c561d34185830d06fe0b44046810704720ad4280403d81764bda002c00507aa00f2011c035000f3dbc011822d000d008e7a08007047e001c02680231ed2027c02e859d00dd01760268f7500463da402e8f6d00d221ac3ba807107923c22038c169004253ea034c069000d0176003805d00d301a4037c2a51ef501a60118f69013e3de40268f750cc23d1a02ec007009a3dd40118f6910c621ac43487fd108621bc6a784ab1ee210dc0bc850b118a3c24152804b05323dec7bb8d4b1ebd001e0268f7500463da404f8f7900021b6c02e8f6d000e3dec2a1806f00d209847a0816b19ee1f444358f711086183421b817880d3001c0378261045e01a2003c0231ed2027c02e804d07be001c1178f40800f008c7b4809f1ef201347ba800100ba3db40038f770a7a1b6c10c829f1ebd01be0118f69013e013402e868307bd017600080231ed2017413083c9009a3dd4784816d00463da404f8f790db611440bc850b09aa21143bb87b9010d01760118f6900ba3ddc00383c900d33dec0118f69013e3de40268f751e121ee431c405d800201347ba80231ed2027c7bc85ed07920174784404d80463da404f8f7900d20f4c0038f091eee14f42f6804d04c20084037800102ce136c03f406f854a01a2026c069009a0a9c000404d80463da403480071eee0f4c784809f009a3de2034c0231ed2115c034826100463da404f8f791ef6150c7848021078a3db47a387b90be22612034c02307a63da2011c0231ef23dbc03485c706ba256c087806b8072161a034c0231ef208c47a393b30051008e034806b00e23c24011806f1eea0d7c3fa8867095e22a2038c68300d101be034868300e23db42c780691e12116499b8f7b0fea219c3eb806e80e301a41e684591ef63c2499b87f710de0a747af82ed00df0a8c000406b85523dea034c35d00de01a4038806a80df0d74037407184c23da478493370ff63d1c3bb8c4d1edd01be1308f6900de3dec96d87f70fea21bc433851504720002037c00712b901a67b480691ef6001c7bb838f1edd01a67a0806900e20982034cf091e8201a42c88f6925b623dc62787f3256601bca414071853a0a8c7af87b5000101ae116800080bb1ee427a404d806a0f147b6806b25da21ac3ba8a3708ae0982024c0350b0e08ac06a91168013173c04d832b0382565c02e85a1178a0294424885500920134989932d04aa1644034800900e20364416400980120f5c96e810d0f55036604d813b0272074a040c4cd2646212c440879310921f6442a84130e5e0c9c6db94a10276079c35787df01021b8430b83f106c20f5c04c80e481970c7c048c6512dd2024425280028123194439f80d901960d9404840d98ca2053a06ad69504950346190838c819b0e6c1c140cb8b8e16fa042c0130109003e007897c818f005417440bf806a3f3a002c5c7000902f62e386d08167171cb7040ab85fa06a2054c451085900361ac840d0019029620984750195024e0d08a688117104420680f080fb0ec4001405f8692000a02ec41302465c2a016c09f06250036207815480070034001805f109e017c2e3800d0b0e08c400188fd005a013c0f793b3113a041414487a10f8d00b601a823d06ba027c22883d1078e10dc227802d0b9232ac0ab805d0149017e2e3800d006a161c11e82310476000c03e81fd0116013c014845107a20acc02f83508117171c0f793b3015501f62e3800d0b0e08c411d8003030a)))) (q (q (ReplayFast.packedGroup 6 0x12c5a94009818e09ec2098a6100f224844918469091e5c2c0048849165220cc10f842b16ba111c56693e30752002a025c27b016e01e406384130e72298401a801b01ea1284095403d8cee00f2019c033061e0062010cd3915b5006600c804d0232111c01080af02a202ac03a943480330164181804b03920064997818e8033016401080af0d5a111c03687390a1251540cf85cf06560c0c0a88019076621241be8bf702ca196c32c817328be060202cc44702a20d240c78369048a111c0a8842b039201b4284801900d500860108019004201b46e5840303a10086036842b03921cb4010819f0b9e12a42238151052a0a5c02c818f06920464044807105fa50d49fa826b0fda1f942d685ab102e4c4c3ec8dcb03a2028ca219447042a01cc1f48763048a1aa4231861b03a90166010842b039201642238151285e2124989806d066601ac12283030d8a056417882150f9605cc036819f0b9e06b401481db04a101aea17884b11021e4c42487d9099a1abc17d94a101724ce413f80f50c6a0c441554059888e054408c807107b10086010804d88560722010c06d0042063c6e581d10b9a0134223815100b20d2408c82fd0fd615dc0d6405980da00840c78dcb03a21734026872d002a0594035818100b2196419386af077e0e5c40a8831083101ae010811d031d016603b8244809b01b420193df03a100862848019088e054402683d900420462026c0750043111c0a8942f10961e4c42487d9099a0ccc1219455048a06dc49587df01725284a4187b70042037c3c3404b8d761dea024c04901ee106a024d32310961e4c0e0808101f202e2021c319012100fe0008240807b15e401f403780920b24035403382ca0b2409f402f8db61b6405f402d8d060f8a002c035007a0012013c22927b5001600b802700660c4c01683d107aa01f41e38451086e00140e780c4804f005c0138003069200bc18980338462222c014402f8006114421b844f06ae0c8a013c95d013e0f4403e83c708a210dc00291d1238a098408091cc802f005cb4280d5008e005c01781ff2cf5005e00b80331282011c052845708b6027c0158019004e3d541de838500a244fc2af93b10312016420680d2804f00cc4a08047014a115c222845b00de027c01584170736157c9d880270312046c47d80db0086047c14d40178066005c04780470a4220a412993b10166105c0bc401789ca005a019c033006e035a019c0a7009a1224023804b0066014406c809f006e4ec42af8201011e005c03d818901860284b8a80c902f9028605491152dfe0dac069966900b1012e050966d006e013478d80a7008e012c78380211eba027c0158543002e10dc7ab82ad1ea503661c290330252442a06bc019008d00ce1c8803320610356227801c814b08ac00c4017808e005c06b8449078a035422a88fb0149035e050966c809f0234023403f807e031a009c013009d00de009803681ab004c0bd40c980260512063c0130191030e00981148183004c06a40bd802607b205dc013037102d600981be8167004c12340a98026075a052c01303c1028600996d8812f004c45e40958026035a006c0130019023e00988e4811b004c16e4087802610ca03dc0130b8901e600980c680eb004c10b407180260b5a037c013056d01b600982ae80d7004c5614069802606ca032c013182d016e0098a8680b3004c093404980262f6a022c013153500ee0098c048073004c60c403180260302011d1750dae018a00ec01d008e00d4011839d1eb9008e01a8047003a008c017c39d07323d52011c035008e007404f802b0d9a114421b8449073a008c78d8f531eae19f40708dab025e220c25593331e9e12541e48f06804f3d7436a8f56803b445c013806d00561b3401a8f5922ea11442248437207a01d48b6915f0252007405a8c5b22020a640314027a2ce00d40188f58804b004c2c3401f872601a4b3140018856000200cc01305dd005e00981ee8003004c1178239047a1a0c00c80010052005400f803505c2016c4ce836f0052222c4ab80170dae0e2a00fc013045e000401493b3002a006411c823d0d06016c170899d06de00d4b9382da8003004c017823d0056006411786830002007c01a8113004a3d7488d9175042203242f68046804b1b3436b8025086e0f24013886910de32a41418632804f33dc95d90d2804b08ac4c486a11589007e00c802f000208f4015822f0d06009401386d720461644818803b003e00d478d4025803200bc000823d005608bc11c8039008a436489d8545004a16641af87f30fea4acc3fe8867012a0f342728047229e5454203840b19be050201dc54500750116009823d047208bc00c802f000200e401586d7008a43442c883cd09ca1f5c023912f10c605c43e64045847a00ac00c802f00021b5c11c822f007224f42c8858f00e100e601580390a56164486890d921ae009441e4039826e00ac01c913b0a8a009401dd2e306bd00e601a802b0a8624f489a8f4b02d616d4435933301fa00ce0949108800308e40008063022600d40098064800308e401a8039000100be00c82390d060aaa00cc03500260254329829f045e08e411e8683003200a403580e905c21b2c04b4019802608bc3268653053e1a0c00c82e1130225fc0ce81a301e610e422196628033004c11c822f011a00643268653053e) (ReplayFast.packedGroup 5 0x1040019629018d004618b800b806a00ec21580b7002200dc01a8025007a00540058016802b0c74056832500c5002e05b842b0022058c006849d001200f4012803705a6002c0dd80c7065209f44478063106e59043f2830501620a043ec80bd093e4ea40a582151115004605b800d00121de4063400b801a002421580c7088e005400d81af00161de405b400b802a10ac006844700362e040048ad5286a1fb43cb82fd125a06bc0dd80c700162cfc088801100320fa44ea8b75067e07644a381172842020c07b8099013a0572008cb81286a1fb40d780c712062d246068011042a027401b86ed16c5002e00d8b8100122b5417e81af0376031c335802d0ae2240c5a4827f0276303496f8027042a026c04e80370f622d8c00581d900cd00b61828019005d006e00481bb018e00e416982c5016e006c194802d260a4f6a00dc009018e006c9ff82f512ea00640178b452e6a2b22017c2871a26066c175401b818e000c004873b0ca6126400d8051075e05ac0178ada807300240dd80c707da59ba016c0090a0e031a00ac447001210ac0638015005a034401c83230679006610f8036801b00340638019009a29a4209804b00a6010c5378055148a01ac52f9455006d0156006971500a7003402696810182014c18b8a4480a70034063804d0126515452f8a690032104c025806b186a29ba006c04d14d2031c03a80532d0202dc0608093088e0032029c009009a29a400c80c7019629bcb9a8447148901361a4803500ea005a025c1c1037a006201bc029009100c6063803705aa0b2c02d402d84de09d40634005889a0014228802c801b002424b800d0a0a50fc9ea889705a2038c17e82f7115e089c52f400d8012003402e806f081a103c9ef950b099200c2023c05300aa006201cc079093601d2004c009002a00e40258046801300e4004804b811602d2004c035012a00940048fb6807300e4004c00900a601fa01cc0450071012601a80168073012c01c80ed082202540128048809700d4025800905aa001a025c095004a00e400c84111f6d011601a803b802a005a01cc3ad008a01a405d80350012014c215803900ca021c01280950e5612749428fc3093e00ea004c27b018e10440048677012a00941618049806a3eda004c447018e09ec491892114c200245a3804b16ba2b344ba804916ae0eb405b404982761cb420984cd0091012e06580b68013031c13d8411010a01dc5aa8a61016e01e413d80c700122d44205809d00962d5c215949d094a2d74566872d09961394161803505ce513c7e0404b818e00245a8827b013a102c53080790e721992004c0b700120eb45ab40098012)) (q (ReplayFast.packedGroup 3 0xd40228013002e008600480270052000c00a802d0062001a004c045004a00240078063066e005400340178026000401a8045004a1bcc4948a2b2d32059c00b805f2e720c5c01580970046008200bc167008a111c0714013806a08b4009801680671eec0064031806209cc019402f8006002416780748017002c01b402d830e00da014c99d006d009e3cd80368037088c01b4019844200da00ac047000500467d180cd00c23e8c1c083991f4d003e01e8078801b0614001400b862200fc1a2800f04421c34360400380160d240088035001610ac00680c7058e0234027802928aa000c028837b02c606bc035824c8007) (q (ReplayFast.packedGroup 2 0x342ed80108007000401a8045004a001414e84c3003e4b7c0194001800200d402280250026002400e844700060054003802f019e08341a483111e2a057a004c035008a00940098449086e007400780090692017c01380290016129c00c801b0f760632007c001195601140128311001e015c0178a228027) (ReplayFast.packedGroup 0 0x1008a012401a82a50041000601a8045004a00040028003088a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33520 : (runProg 6 (evenMask 217) (s33520,get4 s33520 0) p33520).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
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
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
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
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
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
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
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
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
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
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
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
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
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
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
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
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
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
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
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
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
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
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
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
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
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
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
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
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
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
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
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
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3898 := (m.poolC true [11] [16, 32] 0 1 (by decide))
  have Z3902 := (m.poolC true [13] [16, 32] 0 1 (by decide))
  have Z3914 := (m.poolC true [22] [16, 32] 0 1 (by decide))
  have Z3922 := (m.poolC true [26] [16, 32] 0 1 (by decide))
  have Z3930 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z3950 := (m.poolC true [42] [16, 32] 0 1 (by decide))
  have Z3954 := (m.poolC true [44] [16, 32] 0 1 (by decide))
  have Z3958 := (m.poolC true [47] [16, 32] 0 1 (by decide))
  have Z3966 := (m.poolC true [59] [16, 32] 0 1 (by decide))
  have Z3973 := (m.poolC true [7, 11] [16] 0 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3983 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3991 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4193 := (m.poolC true [19, 22] [16] 0 0 (by decide))
  have Z4195 := (m.poolC true [19, 22] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4209 := (m.poolC true [19, 31] [16] 0 0 (by decide))
  have Z4211 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4237 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4241 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4243 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4245 := (m.poolC true [19, 59] [16] 0 0 (by decide))
  have Z4247 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4325 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4327 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4721 := (m.poolC true [55, 59] [16] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4731 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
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
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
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
  have Z5891 := (m.poolC false [18] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5931 := (m.poolC false [40] [30, 46] 1 0 (by decide))
  have Z5935 := (m.poolC false [43] [30, 46] 1 0 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5967 := (m.poolC false [3, 18] [46] 0 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5971 := (m.poolC false [3, 20] [46] 0 0 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5985 := (m.poolC false [3, 29] [30] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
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
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6153 := (m.poolC false [9, 45] [30] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6267 := (m.poolC false [18, 39] [46] 0 0 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6360 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6376 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6382 := (m.poolC false [23, 43] [30] 1 0 (by decide))
  have Z6383 := (m.poolC false [23, 43] [46] 0 0 (by decide))
  have Z6384 := (m.poolC false [23, 43] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6475 := (m.poolC false [27, 43] [46] 0 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6477 := (m.poolC false [27, 45] [30] 0 0 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6506 := (m.poolC false [29, 39] [30] 1 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6508 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6553 := (m.poolC false [33, 45] [30] 0 0 (by decide))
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
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 43] [30] 1 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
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
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6646 := (m.poolC false [39, 53] [30] 1 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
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
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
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
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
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
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [23, 40, 43] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [24, 29, 34] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  intro h36 h76 h82 h86 h88 h90 h92 h100 h102 h104 h106
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u18 := (R u82 Z864 82)
  have u84 := (R u90 (R u86 (R u82 Z901 82) 86) 90)
  have u66 := (R u90 (R u86 (R u82 Z907 82) 86) 90)
  have u114 := (R u90 (R u86 (R u82 Z908 82) 86) 90)
  have u22 := (R u86 Z1076 86)
  have u26 := (R u90 Z1288 90)
  have u38 := (R u102 Z1924 102)
  have u42 := (R u106 Z2136 106)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have good : Claims4 f s33520 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3652,(R Z6979 u92 92),(R u1 Z4 1)⟩,⟨Z976,Z4812,(R Z7712 u104 104),Z976⟩,⟨(R u36 Z2035 36),Z5738,(R u36 Z2035 36),(R u36 Z2035 36)⟩,⟨Z2896,(R Z6476 u92 92),Z2896,Z2896⟩⟩,⟨⟨Z249,Z3847,(R Z7145 u104 104),Z249⟩,⟨(R Z1256 u26 26),(R Z4985 u76 76),Z7846,(R Z1256 u26 26)⟩,⟨Z2237,(R Z5984 u92 92),Z2237,Z2237⟩,⟨Z3091,Z6596,Z3091,Z3091⟩⟩,⟨⟨(R (R Z484 u26 26) u42 42),Z4132,(R Z7498 u88 88),(R (R Z484 u26 26) u42 42)⟩,⟨(R u90 Z1527 90),Z5147,(R u90 Z1527 90),(R u90 Z1527 90)⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6100,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u63 Z3239 63),Z6711,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨Z722,Z4544,(R Z7577 u92 92),Z722⟩,⟨(R u36 Z1823 36),(R Z5309 u84 84),(R u36 Z1823 36),(R u36 Z1823 36)⟩,⟨(R (R Z2695 u84 84) u114 114),(R Z6323 u104 104),(R (R Z2695 u84 84) u114 114),(R (R Z2695 u84 84) u114 114)⟩,⟨Z3412,Z6831,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3697,Z7067,(R u1 Z40 1)⟩,⟨(R u86 Z1052 86),Z4877,Z7738,(R u86 Z1052 86)⟩,⟨(R Z2107 u42 42),Z5825,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u113 Z2940 113),(R Z6508 u104 104),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u15 Z318 15),Z3879,(R Z7310 u88 88),(R u15 Z318 15)⟩,⟨(R u90 Z1324 90),(R Z5030 u76 76),(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨(R u106 Z2271 106),Z6011,(R u106 Z2271 106),(R u106 Z2271 106)⟩,⟨(R Z3121 u92 92),(R Z6631 u104 104),(R Z3121 u92 92),(R Z3121 u92 92)⟩⟩,⟨⟨(R u79 Z557 79),(R Z4209 u84 84),(R Z7516 u88 88),(R u79 Z557 79)⟩,⟨(R u90 Z1545 90),Z5191,(R u90 Z1545 90),(R u90 Z1545 90)⟩,⟨(R Z2505 u104 104),Z6132,(R Z2505 u104 104),(R Z2505 u104 104)⟩,⟨(R u127 Z3259 127),(R Z6741 u104 104),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u79 Z750 79),Z4712,(R (R Z7636 u92 92) u104 104),(R u79 Z750 79)⟩,⟨(R u36 Z1841 36),Z5484,(R u36 Z1841 36),(R u36 Z1841 36)⟩,⟨(R u113 Z2743 113),(R Z6362 u88 88),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3465,Z6850,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3746,(R Z7094 u88 88),(R u65 Z129 65)⟩,⟨(R (R u86 Z1126 86) u88 88),Z4901,(R Z7778 u104 104),(R (R u86 Z1126 86) u88 88)⟩,⟨(R u106 Z2169 106),Z5857,(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨(R (R Z2989 u26 26) u42 42),(R Z6544 u104 104),(R (R Z2989 u26 26) u42 42),(R (R Z2989 u26 26) u42 42)⟩⟩,⟨⟨Z365,(R Z3973 u76 76),(R Z7378 u104 104),Z365⟩,⟨Z1393,(R Z5053 u76 76),Z1393,Z1393⟩,⟨Z2345,Z6044,Z2345,Z2345⟩,⟨(R u127 Z3164 127),Z6655,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u15 Z631 15),Z4324,(R Z7535 u88 88),(R u15 Z631 15)⟩,⟨Z1631,(R Z5244 u84 84),Z1631,Z1631⟩,⟨(R u49 Z2544 49),Z6163,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨(R u127 Z3292 127),(R Z6781 u92 92),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u15 Z767 15),(R Z4746 u76 76),(R Z7657 u92 92),(R u15 Z767 15)⟩,⟨Z1911,Z5603,Z1911,Z1911⟩,⟨(R u102 (R u86 Z2789 86) 102),(R Z6394 u88 88),(R u102 (R u86 Z2789 86) 102),(R u102 (R u86 Z2789 86) 102)⟩,⟨Z3553,Z6874,Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R (R (R (R Z193 u66 66) u76 76) u84 84) u100 100),Z3794,(R Z7121 u104 104),(R (R (R (R Z193 u66 66) u76 76) u84 84) u100 100)⟩,⟨Z1181,(R (R Z4926 u76 76) u84 84),(R Z7802 u104 104),Z1181⟩,⟨(R u106 Z2185 106),Z5931,(R u106 Z2185 106),(R u106 Z2185 106)⟩,⟨(R u63 Z3036 63),Z6567,(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u1 Z415 1),Z4044,(R Z7424 u92 92),(R u1 Z415 1)⟩,⟨Z1465,Z5096,Z1465,Z1465⟩,⟨(R u102 Z2382 102),(R Z6075 u104 104),(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨Z3200,Z6682,Z3200,Z3200⟩⟩,⟨⟨Z677,Z4456,(R Z7555 u88 88),Z677⟩,⟨Z1765,(R Z5287 u84 84),Z1765,Z1765⟩,⟨(R u113 Z2624 113),Z6272,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3325,Z6807,Z3325,Z3325⟩⟩,⟨⟨Z934,(R Z4772 u84 84),(R Z7681 u92 92),Z934⟩,⟨(R u102 Z1975 102),Z5657,(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨(R u127 Z2846 127),Z6444,(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3604,(R (R Z6947 u88 88) u92 92),Z3604,Z3604⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3663,(R Z7002 u104 104),(R u1 Z8 1)⟩,⟨Z980,Z4835,(R Z7716 u104 104),Z980⟩,⟨Z2039,Z5742,Z2039,Z2039⟩,⟨(R (R Z2909 u88 88) u104 104),(R Z6484 u92 92),(R (R Z2909 u88 88) u104 104),(R (R Z2909 u88 88) u104 104)⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),Z3858,(R Z7153 u104 104),(R (R Z272 u22 22) u38 38)⟩,⟨(R u90 Z1264 90),(R Z4989 u76 76),(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨Z2242,Z5990,Z2242,Z2242⟩,⟨Z3095,(R Z6604 u104 104),Z3095,Z3095⟩⟩,⟨⟨(R u106 (R u90 Z504 90) 106),Z4160,(R (R Z7502 u88 88) u92 92),(R u106 (R u90 Z504 90) 106)⟩,⟨(R u90 Z1533 90),Z5171,(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨Z2454,Z6110,Z2454,Z2454⟩,⟨(R u63 Z3247 63),(R Z6719 u92 92),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u15 Z732 15),Z4636,Z7587,(R u15 Z732 15)⟩,⟨(R u36 Z1827 36),Z5431,(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨Z2700,Z6332,Z2700,Z2700⟩,⟨Z3420,Z6835,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3704,Z7078,(R u1 Z89 1)⟩,⟨Z1063,Z4881,(R Z7751 u104 104),Z1063⟩,⟨(R u106 Z2113 106),Z5829,(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨(R u113 Z2952 113),Z6520,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u79 Z334 79),Z3884,(R Z7317 u88 88),(R u79 Z334 79)⟩,⟨(R u90 (R u82 Z1334 82) 90),(R Z5034 u76 76),(R u90 (R u82 Z1334 82) 90),(R u90 (R u82 Z1334 82) 90)⟩,⟨Z2295,Z6018,Z2295,Z2295⟩,⟨(R u63 Z3125 63),(R Z6638 u104 104),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨Z579,(R Z4232 u84 84),(R Z7520 u88 88),Z579⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5211 u84 84),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2515 49),(R Z6143 u104 104),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3264,(R Z6765 u88 88),Z3264,Z3264⟩⟩,⟨⟨(R u79 Z754 79),Z4724,(R Z7641 u92 92),(R u79 Z754 79)⟩,⟨Z1871,Z5499,Z1871,Z1871⟩,⟨Z2753,(R Z6370 u88 88),Z2753,Z2753⟩,⟨Z3501,Z6854,Z3501,Z3501⟩⟩⟩,⟨⟨⟨Z146,Z3758,(R Z7108 u92 92),Z146⟩,⟨Z1133,(R Z4909 u76 76),Z7788,Z1133⟩,⟨(R u106 Z2173 106),Z5863,(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨(R u90 Z2995 90),Z6551,(R u90 Z2995 90),(R u90 Z2995 90)⟩⟩,⟨⟨Z375,(R Z3983 u84 84),(R Z7382 u104 104),Z375⟩,⟨Z1402,(R Z5060 u84 84),Z1402,Z1402⟩,⟨Z2352,Z6052,Z2352,Z2352⟩,⟨Z3177,Z6663,Z3177,Z3177⟩⟩,⟨⟨(R u79 Z645 79),Z4340,(R (R Z7539 u88 88) u104 104),(R u79 Z645 79)⟩,⟨(R (R Z1657 u88 88) u92 92),(R Z5254 u84 84),(R (R Z1657 u88 88) u92 92),(R (R Z1657 u88 88) u92 92)⟩,⟨Z2594,Z6234,Z2594,Z2594⟩,⟨(R u127 Z3296 127),(R Z6795 u88 88),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R u79 Z788 79),(R Z4750 u76 76),(R Z7663 u92 92),(R u79 Z788 79)⟩,⟨(R u102 Z1957 102),Z5607,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u102 (R u86 Z2799 86) 102),(R Z6400 u88 88),(R u102 (R u86 Z2799 86) 102),(R u102 (R u86 Z2799 86) 102)⟩,⟨Z3560,Z6880,Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3814,Z7125,(R u1 Z200 1)⟩,⟨Z1190,(R (R Z4933 u76 76) u84 84),(R Z7821 u104 104),Z1190⟩,⟨Z2189,Z5960,Z2189,Z2189⟩,⟨(R u127 Z3050 127),(R Z6575 u104 104),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4064 u76 76),(R Z7433 u92 92),(R u65 Z441 65)⟩,⟨Z1492,Z5115,Z1492,Z1492⟩,⟨(R u106 Z2387 106),Z6080,(R u106 Z2387 106),(R u106 Z2387 106)⟩,⟨Z3214,Z6687,Z3214,Z3214⟩⟩,⟨⟨Z689,Z4472,(R Z7559 u88 88),Z689⟩,⟨Z1808,(R Z5291 u84 84),Z1808,Z1808⟩,⟨(R u113 Z2636 113),Z6286,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3352,(R Z6819 u92 92),Z3352,Z3352⟩⟩,⟨⟨Z940,(R Z4780 u84 84),(R Z7685 u92 92),Z940⟩,⟨Z1983,Z5662,Z1983,Z1983⟩,⟨(R u127 Z2852 127),(R Z6452 u92 92),(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3616,(R Z6954 u88 88),Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3680,(R Z7017 u104 104),(R u65 Z25 65)⟩,⟨Z990,Z4848,Z7726,Z990⟩,⟨(R u36 Z2049 36),Z5747,(R u36 Z2049 36),(R u36 Z2049 36)⟩,⟨(R u49 Z2914 49),(R Z6490 u92 92),(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨(R u102 Z288 102),Z3863,Z7159,(R u102 Z288 102)⟩,⟨(R u90 Z1271 90),(R Z5001 u76 76),(R u90 Z1271 90),(R u90 Z1271 90)⟩,⟨(R u36 Z2250 36),Z5996,(R u36 Z2250 36),(R u36 Z2250 36)⟩,⟨Z3105,Z6611,Z3105,Z3105⟩⟩,⟨⟨(R u15 Z518 15),Z4180,(R (R Z7506 u88 88) u92 92),(R u15 Z518 15)⟩,⟨(R u90 (R u86 Z1537 86) 90),Z5181,(R u90 (R u86 Z1537 86) 90),(R u90 (R u86 Z1537 86) 90)⟩,⟨Z2477,Z6120,Z2477,Z2477⟩,⟨(R u127 Z3251 127),Z6726,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u79 Z742 79),Z4676,(R Z7614 u104 104),(R u79 Z742 79)⟩,⟨(R u36 Z1831 36),Z5451,(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨(R u49 Z2707 49),Z6342,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3451,Z6839,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3722,(R Z7085 u88 88),(R u1 Z104 1)⟩,⟨(R u86 (R u82 Z1109 82) 86),Z4892,Z7760,(R u86 (R u82 Z1109 82) 86)⟩,⟨Z2121,Z5833,Z2121,Z2121⟩,⟨(R u113 Z2958 113),Z6532,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u79 Z343 79),Z3902,(R Z7333 u92 92),(R u79 Z343 79)⟩,⟨Z1344,(R Z5044 u76 76),Z1344,Z1344⟩,⟨Z2319,Z6027,Z2319,Z2319⟩,⟨(R u63 Z3136 63),(R Z6643 u104 104),(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨Z587,(R Z4241 u84 84),(R (R Z7524 u88 88) u104 104),Z587⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5219 u84 84),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2531 113),Z6150,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u63 Z3268 63),Z6770,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u15 Z759 15),(R Z4733 u76 76),(R Z7647 u92 92),(R u15 Z759 15)⟩,⟨(R Z1894 u38 38),Z5506,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R (R Z2776 u22 22) u38 38),(R (R Z6376 u88 88) u104 104),(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩,⟨Z3519,(R Z6863 u104 104),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u36 Z159 36),Z3762,(R Z7113 u92 92),(R u36 Z159 36)⟩,⟨Z1151,(R Z4916 u76 76),Z7793,Z1151⟩,⟨(R u106 Z2177 106),Z5867,(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R u90 Z3004 90),Z6556,(R u90 Z3004 90),(R u90 Z3004 90)⟩⟩,⟨⟨(R Z401 u104 104),Z4000,(R Z7401 u88 88),(R Z401 u104 104)⟩,⟨Z1412,(R Z5067 u84 84),Z1412,Z1412⟩,⟨(R (R Z2370 u38 38) u42 42),Z6059,(R (R Z2370 u38 38) u42 42),(R (R Z2370 u38 38) u42 42)⟩,⟨Z3189,Z6671,Z3189,Z3189⟩⟩,⟨⟨(R u79 Z656 79),Z4360,(R (R Z7546 u88 88) u104 104),(R u79 Z656 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5260 u84 84),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2606 49),Z6244,(R u49 Z2606 49),(R u49 Z2606 49)⟩,⟨(R u127 Z3300 127),(R (R Z6799 u88 88) u104 104),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨(R Z810 u76 76),Z4757,(R (R Z7669 u92 92) u104 104),(R Z810 u76 76)⟩,⟨(R u102 Z1967 102),Z5639,(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨(R u63 Z2821 63),Z6412,(R u63 Z2821 63),(R u63 Z2821 63)⟩,⟨Z3578,(R Z6887 u88 88),Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3828,Z7131,(R u1 Z211 1)⟩,⟨Z1200,(R Z4953 u76 76),(R Z7825 u104 104),Z1200⟩,⟨Z2204,Z5971,Z2204,Z2204⟩,⟨(R u127 Z3061 127),Z6582,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4092 u76 76),(R Z7469 u104 104),(R u65 Z452 65)⟩,⟨Z1497,Z5134,Z1497,Z1497⟩,⟨(R u106 (R u102 Z2392 102) 106),Z6088,(R u106 (R u102 Z2392 102) 106),(R u106 (R u102 Z2392 102) 106)⟩,⟨Z3226,Z6695,Z3226,Z3226⟩⟩,⟨⟨Z694,Z4500,(R Z7563 u88 88),Z694⟩,⟨(R Z1813 u100 100),(R Z5301 u84 84),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u36 Z2661 36),Z6298,(R u36 Z2661 36),(R u36 Z2661 36)⟩,⟨Z3375,(R Z6823 u92 92),Z3375,Z3375⟩⟩,⟨⟨Z962,Z4800,(R Z7690 u104 104),Z962⟩,⟨Z2002,Z5706,Z2002,Z2002⟩,⟨Z2875,(R Z6460 u92 92),Z2875,Z2875⟩,⟨Z3620,(R Z6964 u104 104),Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u81 81),Z3688,(R Z7021 u104 104),(R (R (R u65 Z34 65) u66 66) u81 81)⟩,⟨(R Z1045 u22 22),Z4855,(R Z7734 u104 104),(R Z1045 u22 22)⟩,⟨Z2095,Z5751,Z2095,Z2095⟩,⟨(R u49 Z2926 49),Z6496,(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R u15 Z305 15),Z3873,Z7171,(R u15 Z305 15)⟩,⟨(R u90 (R u82 Z1319 82) 90),(R Z5008 u76 76),(R u90 (R u82 Z1319 82) 90),(R u90 (R u82 Z1319 82) 90)⟩,⟨(R u36 Z2260 36),(R Z6003 u104 104),(R u36 Z2260 36),(R u36 Z2260 36)⟩,⟨Z3114,Z6623,Z3114,Z3114⟩⟩,⟨⟨(R u79 Z550 79),(R Z4195 u84 84),(R (R Z7510 u88 88) u92 92),(R u79 Z550 79)⟩,⟨(R u86 Z1541 86),Z5187,(R u86 Z1541 86),(R u86 Z1541 86)⟩,⟨(R Z2501 u104 104),Z6126,(R Z2501 u104 104),(R Z2501 u104 104)⟩,⟨(R u127 Z3255 127),Z6732,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u79 Z746 79),Z4692,Z7631,(R u79 Z746 79)⟩,⟨(R u36 Z1835 36),Z5460,(R u36 Z1835 36),(R u36 Z1835 36)⟩,⟨(R u113 Z2732 113),(R Z6352 u88 88),(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3458,Z6846,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3741,(R Z7090 u88 88),(R u65 Z118 65)⟩,⟨(R u86 (R u82 Z1119 82) 86),Z4897,Z7767,(R u86 (R u82 Z1119 82) 86)⟩,⟨(R u106 Z2165 106),Z5853,(R u106 Z2165 106),(R u106 Z2165 106)⟩,⟨Z2976,Z6538,Z2976,Z2976⟩⟩,⟨⟨Z354,Z3950,(R Z7340 u92 92),Z354⟩,⟨(R Z1388 u92 92),(R Z5049 u76 76),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨Z2339,Z6032,Z2339,Z2339⟩,⟨(R u127 Z3153 127),(R Z6648 u104 104),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u15 Z619 15),(R Z4247 u84 84),(R Z7529 u88 88),(R u15 Z619 15)⟩,⟨Z1623,(R Z5236 u84 84),Z1623,Z1623⟩,⟨(R u113 Z2537 113),Z6156,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u63 Z3272 63),Z6776,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u15 Z763 15),(R Z4739 u76 76),(R Z7651 u92 92),(R u15 Z763 15)⟩,⟨(R u102 Z1900 102),Z5596,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u102 Z2782 102),(R Z6383 u88 88),(R u102 Z2782 102),(R u102 Z2782 102)⟩,⟨Z3525,(R Z6867 u104 104),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R (R (R Z188 u66 66) u76 76) u84 84),Z3769,(R Z7117 u92 92),(R (R (R Z188 u66 66) u76 76) u84 84)⟩,⟨(R Z1176 u88 88),(R Z4920 u76 76),(R Z7798 u104 104),(R Z1176 u88 88)⟩,⟨(R u106 Z2181 106),Z5871,(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨(R u63 Z3024 63),Z6562,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R (R Z405 u88 88) u104 104),Z4028,(R Z7410 u88 88),(R (R Z405 u88 88) u104 104)⟩,⟨(R Z1420 u26 26),(R Z5071 u84 84),(R Z1420 u26 26),(R Z1420 u26 26)⟩,⟨(R u102 Z2376 102),Z6064,(R u102 Z2376 102),(R u102 Z2376 102)⟩,⟨Z3196,Z6676,Z3196,Z3196⟩⟩,⟨⟨(R u79 Z660 79),Z4428,(R (R Z7550 u88 88) u104 104),(R u79 Z660 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5265 u84 84),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2610 49),Z6256,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3320,(R Z6803 u88 88),Z3320,Z3320⟩⟩,⟨⟨Z917,Z4765,(R Z7673 u92 92),Z917⟩,⟨(R (R u102 Z1971 102) u104 104),Z5648,(R (R u102 Z1971 102) u104 104),(R (R u102 Z1971 102) u104 104)⟩,⟨(R u127 Z2834 127),Z6432,(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3589,Z6900,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3832,Z7139,(R u65 Z238 65)⟩,⟨(R Z1204 u22 22),(R Z4963 u76 76),(R Z7829 u104 104),(R Z1204 u22 22)⟩,⟨Z2217,(R Z5976 u88 88),Z2217,Z2217⟩,⟨Z3075,Z6588,Z3075,Z3075⟩⟩,⟨⟨Z470,(R Z4112 u76 76),(R Z7490 u88 88),Z470⟩,⟨Z1504,Z5142,Z1504,Z1504⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6095,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3233 63),Z6703,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z718,Z4524,(R (R Z7571 u92 92) u104 104),Z718⟩,⟨(R u36 Z1819 36),(R Z5305 u84 84),(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨(R u36 Z2667 36),Z6310,(R u36 Z2667 36),(R u36 Z2667 36)⟩,⟨Z3392,(R Z6827 u92 92),Z3392,Z3392⟩⟩,⟨⟨(R (R Z966 u81 81) u84 84),Z4807,Z7700,(R (R Z966 u81 81) u84 84)⟩,⟨(R Z2025 u104 104),Z5728,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨Z2883,(R Z6470 u92 92),Z2883,Z2883⟩,⟨Z3639,(R Z6973 u92 92),Z3639,Z3639⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3654,(R Z6981 u92 92),(R u1 Z5 1)⟩,⟨Z977,Z4826,(R Z7713 u104 104),Z977⟩,⟨(R u36 Z2036 36),Z5739,(R u36 Z2036 36),(R u36 Z2036 36)⟩,⟨(R Z2906 u104 104),(R Z6477 u92 92),(R Z2906 u104 104),(R Z2906 u104 104)⟩⟩,⟨⟨Z258,Z3848,Z7148,Z258⟩,⟨(R Z1259 u26 26),(R Z4986 u76 76),Z7851,(R Z1259 u26 26)⟩,⟨Z2238,Z5985,Z2238,Z2238⟩,⟨Z3092,Z6599,Z3092,Z3092⟩⟩,⟨⟨(R (R Z485 u26 26) u42 42),Z4140,(R Z7499 u88 88),(R (R Z485 u26 26) u42 42)⟩,⟨(R u86 Z1528 86),Z5167,(R u86 Z1528 86),(R u86 Z1528 86)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6106,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3241 63),Z6712,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z723,Z4548,Z7578,Z723⟩,⟨(R u36 Z1824 36),(R Z5310 u84 84),(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨(R (R (R Z2696 u84 84) u100 100) u114 114),Z6326,(R (R (R Z2696 u84 84) u100 100) u114 114),(R (R (R Z2696 u84 84) u100 100) u114 114)⟩,⟨Z3413,(R Z6832 u104 104),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3699,(R Z7068 u88 88),(R u1 Z42 1)⟩,⟨(R u86 Z1053 86),Z4878,Z7739,(R u86 Z1053 86)⟩,⟨(R Z2108 u42 42),Z5826,(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R u113 Z2943 113),Z6510,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u15 Z320 15),Z3880,(R (R Z7313 u88 88) u104 104),(R u15 Z320 15)⟩,⟨(R u90 (R u82 Z1331 82) 90),(R Z5031 u76 76),(R u90 (R u82 Z1331 82) 90),(R u90 (R u82 Z1331 82) 90)⟩,⟨Z2274,Z6012,Z2274,Z2274⟩,⟨(R Z3122 u92 92),(R Z6632 u104 104),(R Z3122 u92 92),(R Z3122 u92 92)⟩⟩,⟨⟨Z567,(R Z4211 u84 84),(R Z7517 u88 88),Z567⟩,⟨Z1553,Z5192,Z1553,Z1553⟩,⟨(R u49 Z2510 49),Z6136,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3260 127),Z6744,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u79 Z751 79),Z4716,(R Z7638 u92 92),(R u79 Z751 79)⟩,⟨(R u36 Z1842 36),Z5485,(R u36 Z1842 36),(R u36 Z1842 36)⟩,⟨(R u113 Z2744 113),(R Z6363 u88 88),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3467,Z6851,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3747,Z7103,(R u65 Z130 65)⟩,⟨Z1129,Z4902,(R Z7779 u104 104),Z1129⟩,⟨(R u106 Z2170 106),Z5858,(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨(R (R Z2990 u26 26) u42 42),Z6546,(R (R Z2990 u26 26) u42 42),(R (R Z2990 u26 26) u42 42)⟩⟩,⟨⟨Z366,(R Z3975 u76 76),(R Z7379 u104 104),Z366⟩,⟨Z1399,(R Z5054 u76 76),Z1399,Z1399⟩,⟨Z2347,(R Z6046 u88 88),Z2347,Z2347⟩,⟨(R u127 Z3165 127),Z6656,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u15 Z632 15),Z4325,(R Z7536 u88 88),(R u15 Z632 15)⟩,⟨(R (R Z1653 u88 88) u92 92),(R Z5245 u84 84),(R (R Z1653 u88 88) u92 92),(R (R Z1653 u88 88) u92 92)⟩,⟨(R u49 Z2546 49),Z6164,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u127 Z3293 127),Z6782,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u15 Z768 15),(R Z4747 u76 76),(R Z7659 u92 92),(R u15 Z768 15)⟩,⟨Z1923,Z5604,Z1923,Z1923⟩,⟨(R u102 Z2793 102),(R Z6396 u88 88),(R u102 Z2793 102),(R u102 Z2793 102)⟩,⟨Z3555,Z6875,Z3555,Z3555⟩⟩⟩,⟨⟨⟨Z194,Z3810,Z7122,Z194⟩,⟨Z1187,(R (R Z4929 u76 76) u84 84),(R Z7818 u104 104),Z1187⟩,⟨(R u106 Z2186 106),Z5935,(R u106 Z2186 106),(R u106 Z2186 106)⟩,⟨(R u63 Z3037 63),Z6568,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u1 Z421 1),Z4048,(R (R Z7427 u92 92) u104 104),(R u1 Z421 1)⟩,⟨Z1470,Z5098,Z1470,Z1470⟩,⟨(R u102 Z2383 102),(R Z6076 u104 104),(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨Z3201,Z6683,Z3201,Z3201⟩⟩,⟨⟨Z678,Z4460,(R Z7556 u88 88),Z678⟩,⟨(R u36 Z1770 36),(R Z5288 u84 84),(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R u113 Z2632 113),Z6276,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3326,(R Z6811 u104 104),Z3326,Z3326⟩⟩,⟨⟨Z935,(R Z4773 u84 84),(R Z7682 u92 92),Z935⟩,⟨(R (R u102 Z1976 102) u104 104),Z5659,(R (R u102 Z1976 102) u104 104),(R (R u102 Z1976 102) u104 104)⟩,⟨(R u127 Z2847 127),Z6446,(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3613,(R Z6948 u88 88),Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3665,Z7008,(R u1 Z12 1)⟩,⟨Z987,Z4836,(R Z7717 u104 104),Z987⟩,⟨Z2040,Z5743,Z2040,Z2040⟩,⟨(R (R Z2910 u88 88) u104 104),(R Z6486 u92 92),(R (R Z2910 u88 88) u104 104),(R (R Z2910 u88 88) u104 104)⟩⟩,⟨⟨(R (R Z273 u22 22) u38 38),Z3859,(R Z7154 u104 104),(R (R Z273 u22 22) u38 38)⟩,⟨(R u90 Z1265 90),(R Z4990 u76 76),(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨(R u36 Z2247 36),Z5991,(R u36 Z2247 36),(R u36 Z2247 36)⟩,⟨Z3096,Z6607,Z3096,Z3096⟩⟩,⟨⟨Z512,Z4168,(R (R Z7503 u88 88) u92 92),Z512⟩,⟨(R u86 Z1534 86),Z5178,(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨Z2465,Z6112,Z2465,Z2465⟩,⟨(R u127 Z3248 127),Z6720,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u15 Z735 15),Z4640,Z7596,(R u15 Z735 15)⟩,⟨(R u36 Z1828 36),Z5432,(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨(R u49 Z2701 49),Z6336,(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3432,Z6836,Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3706,Z7081,(R u1 Z91 1)⟩,⟨(R Z1075 u81 81),Z4882,(R Z7752 u104 104),(R Z1075 u81 81)⟩,⟨(R u106 Z2115 106),Z5830,(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨(R u113 Z2953 113),Z6526,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u79 Z335 79),Z3885,(R Z7318 u88 88),(R u79 Z335 79)⟩,⟨(R (R u90 Z1337 90) u92 92),(R Z5035 u76 76),(R (R u90 Z1337 90) u92 92),(R (R u90 Z1337 90) u92 92)⟩,⟨Z2300,Z6019,Z2300,Z2300⟩,⟨(R u63 Z3126 63),(R Z6639 u104 104),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨Z580,(R Z4236 u84 84),(R Z7521 u88 88),Z580⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5214 u84 84),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2518 49),(R Z6144 u104 104),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u63 Z3265 63),(R Z6767 u92 92),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u79 Z755 79),Z4728,(R Z7642 u92 92),(R u79 Z755 79)⟩,⟨Z1885,Z5502,Z1885,Z1885⟩,⟨Z2755,(R Z6372 u88 88),Z2755,Z2755⟩,⟨Z3505,Z6855,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u36 Z150 36),Z3759,(R Z7110 u92 92),(R u36 Z150 36)⟩,⟨Z1136,(R Z4910 u76 76),Z7790,Z1136⟩,⟨(R u106 Z2174 106),Z5864,(R u106 Z2174 106),(R u106 Z2174 106)⟩,⟨(R u90 Z2998 90),Z6552,(R u90 Z2998 90),(R u90 Z2998 90)⟩⟩,⟨⟨Z377,(R Z3984 u84 84),Z7397,Z377⟩,⟨Z1403,(R Z5061 u84 84),Z1403,Z1403⟩,⟨Z2358,(R Z6054 u92 92),Z2358,Z2358⟩,⟨Z3182,Z6664,Z3182,Z3182⟩⟩,⟨⟨(R u79 Z646 79),Z4348,(R Z7541 u88 88),(R u79 Z646 79)⟩,⟨Z1659,(R Z5255 u84 84),Z1659,Z1659⟩,⟨(R u49 Z2595 49),(R Z6238 u88 88),(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨(R u127 Z3297 127),(R Z6796 u88 88),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R u79 Z792 79),(R Z4751 u84 84),(R Z7666 u92 92),(R u79 Z792 79)⟩,⟨(R u102 Z1958 102),Z5628,(R u102 Z1958 102),(R u102 Z1958 102)⟩,⟨Z2806,(R Z6404 u92 92),Z2806,Z2806⟩,⟨Z3561,Z6881,Z3561,Z3561⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3816,Z7126,(R u1 Z201 1)⟩,⟨Z1191,(R (R Z4934 u76 76) u84 84),(R Z7822 u104 104),Z1191⟩,⟨Z2191,Z5967,Z2191,Z2191⟩,⟨(R u127 Z3051 127),(R Z6576 u104 104),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4072 u76 76),Z7434,(R u65 Z447 65)⟩,⟨Z1494,Z5116,Z1494,Z1494⟩,⟨(R u102 Z2388 102),Z6082,(R u102 Z2388 102),(R u102 Z2388 102)⟩,⟨Z3217,Z6688,Z3217,Z3217⟩⟩,⟨⟨Z690,Z4484,(R Z7560 u88 88),Z690⟩,⟨Z1809,(R Z5298 u84 84),Z1809,Z1809⟩,⟨Z2645,Z6290,Z2645,Z2645⟩,⟨Z3353,(R Z6820 u92 92),Z3353,Z3353⟩⟩,⟨⟨Z941,(R Z4781 u84 84),(R Z7686 u92 92),Z941⟩,⟨Z1989,Z5681,Z1989,Z1989⟩,⟨Z2859,(R Z6454 u92 92),Z2859,Z2859⟩,⟨Z3617,(R Z6955 u88 88),Z3617,Z3617⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3683,(R Z7018 u104 104),(R u65 Z27 65)⟩,⟨(R Z994 u18 18),Z4851,Z7730,(R Z994 u18 18)⟩,⟨Z2050,Z5748,Z2050,Z2050⟩,⟨(R u49 Z2917 49),(R Z6492 u92 92),(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨(R u102 (R u86 Z289 86) 102),Z3864,Z7162,(R u102 (R u86 Z289 86) 102)⟩,⟨Z1277,(R Z5004 u76 76),Z1277,Z1277⟩,⟨(R u36 Z2251 36),Z5998,(R u36 Z2251 36),(R u36 Z2251 36)⟩,⟨Z3108,Z6612,Z3108,Z3108⟩⟩,⟨⟨(R u15 Z519 15),Z4184,(R (R Z7507 u88 88) u92 92),(R u15 Z519 15)⟩,⟨(R u90 Z1538 90),Z5183,(R u90 Z1538 90),(R u90 Z1538 90)⟩,⟨Z2478,(R Z6122 u92 92),Z2478,Z2478⟩,⟨(R u127 Z3252 127),Z6727,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u79 Z743 79),Z4680,(R Z7617 u104 104),(R u79 Z743 79)⟩,⟨(R u36 Z1832 36),Z5453,(R u36 Z1832 36),(R u36 Z1832 36)⟩,⟨(R u49 Z2719 49),Z6346,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3452,(R Z6841 u104 104),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3733,(R Z7086 u88 88),(R u65 Z115 65)⟩,⟨(R u86 Z1110 86),Z4894,Z7763,(R u86 Z1110 86)⟩,⟨Z2135,Z5834,Z2135,Z2135⟩,⟨Z2961,Z6534,Z2961,Z2961⟩⟩,⟨⟨(R u79 Z344 79),Z3914,(R (R Z7336 u92 92) u104 104),(R u79 Z344 79)⟩,⟨Z1345,(R Z5045 u76 76),Z1345,Z1345⟩,⟨Z2326,Z6028,Z2326,Z2326⟩,⟨(R u63 Z3140 63),(R Z6644 u104 104),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z588,(R Z4243 u84 84),(R Z7526 u88 88),Z588⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5220 u84 84),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2532 113),Z6151,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u63 Z3269 63),(R Z6772 u104 104),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u15 Z760 15),(R (R Z4734 u76 76) u84 84),(R Z7648 u92 92),(R u15 Z760 15)⟩,⟨(R Z1896 u38 38),Z5507,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R (R Z2777 u22 22) u38 38),(R Z6378 u88 88),(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩,⟨Z3521,(R Z6864 u104 104),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u36 Z160 36),Z3763,(R Z7114 u92 92),(R u36 Z160 36)⟩,⟨Z1153,(R Z4917 u76 76),Z7794,Z1153⟩,⟨(R u106 Z2178 106),Z5868,(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨(R u106 (R u90 Z3007 90) 106),Z6558,(R u106 (R u90 Z3007 90) 106),(R u106 (R u90 Z3007 90) 106)⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),Z4004,(R Z7403 u88 88),(R (R Z402 u88 88) u104 104)⟩,⟨Z1413,(R Z5068 u84 84),Z1413,Z1413⟩,⟨(R (R Z2373 u38 38) u42 42),Z6060,(R (R Z2373 u38 38) u42 42),(R (R Z2373 u38 38) u42 42)⟩,⟨Z3190,Z6672,Z3190,Z3190⟩⟩,⟨⟨(R u79 Z657 79),Z4364,(R (R Z7547 u88 88) u104 104),(R u79 Z657 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5262 u84 84),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2607 49),(R Z6246 u92 92),(R u49 Z2607 49),(R u49 Z2607 49)⟩,⟨Z3316,(R Z6800 u88 88),Z3316,Z3316⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z4760,(R (R Z7670 u92 92) u104 104),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u102 Z1968 102),Z5643,(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R u63 Z2823 63),Z6416,(R u63 Z2823 63),(R u63 Z2823 63)⟩,⟨Z3579,(R Z6889 u92 92),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3829,Z7133,(R u1 Z213 1)⟩,⟨Z1201,(R Z4955 u76 76),(R Z7826 u104 104),Z1201⟩,⟨Z2205,Z5972,Z2205,Z2205⟩,⟨(R u127 Z3062 127),Z6583,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z455,(R Z4100 u76 76),(R Z7472 u104 104),Z455⟩,⟨Z1499,Z5135,Z1499,Z1499⟩,⟨(R u106 Z2393 106),Z6091,(R u106 Z2393 106),(R u106 Z2393 106)⟩,⟨Z3227,Z6696,Z3227,Z3227⟩⟩,⟨⟨Z695,Z4504,(R Z7564 u88 88),Z695⟩,⟨(R Z1814 u100 100),(R Z5302 u84 84),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u36 Z2664 36),(R Z6302 u92 92),(R u36 Z2664 36),(R u36 Z2664 36)⟩,⟨Z3376,(R Z6824 u92 92),Z3376,Z3376⟩⟩,⟨⟨Z963,Z4801,Z7693,Z963⟩,⟨Z2003,Z5707,Z2003,Z2003⟩,⟨Z2878,(R Z6464 u92 92),Z2878,Z2878⟩,⟨Z3632,Z6970,Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3690,(R Z7054 u88 88),(R u1 Z36 1)⟩,⟨(R Z1046 u22 22),Z4856,Z7735,(R Z1046 u22 22)⟩,⟨Z2096,Z5752,Z2096,Z2096⟩,⟨(R u49 Z2927 49),Z6500,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u15 Z308 15),Z3874,Z7172,(R u15 Z308 15)⟩,⟨(R u90 Z1321 90),(R Z5009 u76 76),(R u90 Z1321 90),(R u90 Z1321 90)⟩,⟨Z2261,(R Z6004 u104 104),Z2261,Z2261⟩,⟨Z3118,Z6624,Z3118,Z3118⟩⟩,⟨⟨(R u79 Z551 79),(R Z4196 u84 84),(R (R Z7511 u88 88) u92 92),(R u79 Z551 79)⟩,⟨Z1542,Z5188,Z1542,Z1542⟩,⟨(R Z2502 u104 104),Z6128,(R Z2502 u104 104),(R Z2502 u104 104)⟩,⟨(R u127 Z3256 127),(R Z6734 u88 88),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u79 Z747 79),Z4696,Z7632,(R u79 Z747 79)⟩,⟨(R u36 Z1836 36),Z5461,(R u36 Z1836 36),(R u36 Z1836 36)⟩,⟨(R u113 Z2733 113),(R (R Z6354 u88 88) u92 92),(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3460,Z6847,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3742,(R Z7091 u88 88),(R u65 Z126 65)⟩,⟨(R u86 (R u82 Z1120 82) 86),Z4898,(R Z7769 u104 104),(R u86 (R u82 Z1120 82) 86)⟩,⟨(R u106 Z2166 106),Z5854,(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨(R Z2986 u42 42),Z6539,(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨Z356,Z3954,(R Z7341 u92 92),Z356⟩,⟨(R Z1389 u92 92),(R Z5050 u76 76),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨Z2342,Z6038,Z2342,Z2342⟩,⟨(R u127 Z3154 127),(R Z6651 u104 104),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u15 Z621 15),(R Z4248 u84 84),(R Z7530 u88 88),(R u15 Z621 15)⟩,⟨Z1624,(R Z5239 u84 84),Z1624,Z1624⟩,⟨(R (R u113 (R Z2540 u81 81) 113) u114 114),Z6159,(R (R u113 (R Z2540 u81 81) 113) u114 114),(R (R u113 (R Z2540 u81 81) 113) u114 114)⟩,⟨(R u63 Z3273 63),Z6777,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u15 Z764 15),(R Z4740 u76 76),(R (R Z7653 u92 92) u104 104),(R u15 Z764 15)⟩,⟨(R u102 Z1901 102),Z5597,(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R u86 Z2783 86),(R Z6384 u88 88),(R u86 Z2783 86),(R u86 Z2783 86)⟩,⟨Z3536,(R Z6868 u104 104),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R (R (R Z189 u66 66) u76 76) u100 100),Z3771,Z7118,(R (R (R Z189 u66 66) u76 76) u100 100)⟩,⟨(R Z1177 u88 88),(R (R Z4922 u76 76) u84 84),(R Z7799 u104 104),(R Z1177 u88 88)⟩,⟨(R u106 Z2182 106),Z5872,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R u63 Z3025 63),Z6563,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z406,Z4032,(R Z7416 u104 104),Z406⟩,⟨Z1447,(R Z5072 u84 84),Z1447,Z1447⟩,⟨(R u106 (R u102 Z2379 102) 106),Z6068,(R u106 (R u102 Z2379 102) 106),(R u106 (R u102 Z2379 102) 106)⟩,⟨Z3197,Z6678,Z3197,Z3197⟩⟩,⟨⟨Z669,Z4440,(R (R Z7551 u88 88) u104 104),Z669⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5266 u84 84),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2621 113),Z6260,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3321,(R Z6804 u88 88),Z3321,Z3321⟩⟩,⟨⟨Z922,Z4767,(R Z7678 u92 92),Z922⟩,⟨(R (R u102 Z1972 102) u104 104),Z5650,(R (R u102 Z1972 102) u104 104),(R (R u102 Z1972 102) u104 104)⟩,⟨(R u127 Z2837 127),Z6436,(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3591,(R Z6918 u88 88),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3842,Z7140,(R u65 Z239 65)⟩,⟨(R Z1205 u22 22),(R Z4964 u76 76),(R Z7830 u104 104),(R Z1205 u22 22)⟩,⟨Z2223,Z5978,Z2223,Z2223⟩,⟨Z3085,Z6590,Z3085,Z3085⟩⟩,⟨⟨(R Z480 u26 26),(R Z4116 u76 76),(R (R Z7494 u88 88) u104 104),(R Z480 u26 26)⟩,⟨Z1510,Z5144,Z1510,Z1510⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6096,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3234 63),Z6704,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z719,Z4532,(R Z7573 u92 92),Z719⟩,⟨(R u36 Z1820 36),(R Z5306 u84 84),(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨Z2669,Z6312,Z2669,Z2669⟩,⟨Z3395,(R Z6828 u92 92),Z3395,Z3395⟩⟩,⟨⟨(R (R Z967 u81 81) u84 84),Z4809,Z7702,(R (R Z967 u81 81) u84 84)⟩,⟨(R Z2027 u104 104),Z5729,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨Z2884,(R Z6472 u92 92),Z2884,Z2884⟩,⟨Z3641,(R (R Z6975 u92 92) u104 104),Z3641,Z3641⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3656,(R Z6985 u104 104),(R u1 Z6 1)⟩,⟨Z978,Z4827,(R Z7714 u104 104),Z978⟩,⟨(R u36 Z2037 36),Z5740,(R u36 Z2037 36),(R u36 Z2037 36)⟩,⟨(R Z2907 u88 88),(R Z6479 u92 92),(R Z2907 u88 88),(R Z2907 u88 88)⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),Z3849,Z7151,(R (R Z270 u22 22) u38 38)⟩,⟨(R Z1260 u26 26),(R Z4987 u76 76),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2240,Z5986,Z2240,Z2240⟩,⟨Z3093,Z6600,Z3093,Z3093⟩⟩,⟨⟨(R u90 Z491 90),Z4144,(R Z7500 u88 88),(R u90 Z491 90)⟩,⟨(R u90 (R u86 Z1531 86) 90),Z5168,(R u90 (R u86 Z1531 86) 90),(R u90 (R u86 Z1531 86) 90)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6107,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 Z3242 63),Z6713,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u15 Z726 15),Z4552,Z7579,(R u15 Z726 15)⟩,⟨(R u36 Z1825 36),(R Z5311 u84 84),(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨(R (R (R Z2697 u84 84) u100 100) u114 114),Z6328,(R (R (R Z2697 u84 84) u100 100) u114 114),(R (R (R Z2697 u84 84) u100 100) u114 114)⟩,⟨Z3417,Z6833,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3701,(R Z7070 u92 92),(R u1 Z44 1)⟩,⟨(R u86 Z1057 86),Z4879,Z7740,(R u86 Z1057 86)⟩,⟨(R u106 Z2110 106),Z5827,(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨(R u113 Z2946 113),Z6514,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u79 Z328 79),Z3881,(R Z7315 u88 88),(R u79 Z328 79)⟩,⟨(R u90 (R u82 Z1332 82) 90),(R Z5032 u76 76),(R u90 (R u82 Z1332 82) 90),(R u90 (R u82 Z1332 82) 90)⟩,⟨(R u106 Z2280 106),Z6015,(R u106 Z2280 106),(R u106 Z2280 106)⟩,⟨(R Z3123 u92 92),(R Z6635 u104 104),(R Z3123 u92 92),(R Z3123 u92 92)⟩⟩,⟨⟨Z568,(R Z4212 u84 84),(R Z7518 u88 88),Z568⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5209 u84 84),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2511 49),Z6139,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3261 127),Z6745,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u79 Z752 79),Z4720,(R Z7639 u92 92),(R u79 Z752 79)⟩,⟨(R u36 Z1843 36),Z5495,(R u36 Z1843 36),(R u36 Z1843 36)⟩,⟨(R u113 Z2745 113),(R Z6364 u88 88),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3498,Z6852,Z3498,Z3498⟩⟩⟩,⟨⟨⟨Z139,Z3749,Z7106,Z139⟩,⟨Z1130,(R (R Z4904 u76 76) u84 84),(R Z7780 u104 104),Z1130⟩,⟨(R u106 Z2171 106),Z5859,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R (R Z2991 u26 26) u42 42),Z6547,(R (R Z2991 u26 26) u42 42),(R (R Z2991 u26 26) u42 42)⟩⟩,⟨⟨Z369,(R Z3976 u76 76),(R Z7380 u104 104),Z369⟩,⟨Z1400,(R Z5056 u76 76),Z1400,Z1400⟩,⟨Z2348,(R Z6048 u88 88),Z2348,Z2348⟩,⟨(R u127 Z3166 127),Z6659,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u15 Z633 15),Z4327,(R Z7537 u88 88),(R u15 Z633 15)⟩,⟨(R (R Z1654 u88 88) u92 92),(R Z5246 u84 84),(R (R Z1654 u88 88) u92 92),(R (R Z1654 u88 88) u92 92)⟩,⟨(R u49 Z2547 49),Z6167,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨(R u127 Z3294 127),(R Z6793 u88 88),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u79 Z786 79),(R Z4748 u76 76),(R (R Z7660 u92 92) u104 104),(R u79 Z786 79)⟩,⟨(R u102 Z1955 102),Z5605,(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R u86 Z2794 86),(R Z6398 u88 88),(R u86 Z2794 86),(R u86 Z2794 86)⟩,⟨Z3557,Z6877,Z3557,Z3557⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3811,Z7123,(R u1 Z195 1)⟩,⟨Z1188,(R (R Z4931 u76 76) u84 84),(R Z7819 u104 104),Z1188⟩,⟨(R u106 Z2187 106),Z5942,(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨(R u127 Z3045 127),Z6572,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u1 Z426 1),(R Z4052 u76 76),(R Z7429 u92 92),(R u1 Z426 1)⟩,⟨Z1471,Z5099,Z1471,Z1471⟩,⟨(R u106 (R u102 Z2385 102) 106),Z6078,(R u106 (R u102 Z2385 102) 106),(R u106 (R u102 Z2385 102) 106)⟩,⟨Z3203,Z6684,Z3203,Z3203⟩⟩,⟨⟨Z682,Z4464,(R Z7557 u88 88),Z682⟩,⟨Z1783,(R Z5289 u84 84),Z1783,Z1783⟩,⟨(R u113 Z2633 113),Z6280,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3327,Z6817,Z3327,Z3327⟩⟩,⟨⟨Z936,(R Z4776 u84 84),(R Z7683 u92 92),Z936⟩,⟨Z1977,Z5660,Z1977,Z1977⟩,⟨(R u127 Z2849 127),Z6448,(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3614,(R Z6949 u88 88),Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3666,(R Z7009 u104 104),(R u1 Z18 1)⟩,⟨Z988,Z4838,Z7719,Z988⟩,⟨(R u36 Z2047 36),Z5745,(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨(R (R Z2911 u88 88) u104 104),(R Z6487 u92 92),(R (R Z2911 u88 88) u104 104),(R (R Z2911 u88 88) u104 104)⟩⟩,⟨⟨(R u102 (R u86 Z283 86) 102),Z3860,(R Z7156 u104 104),(R u102 (R u86 Z283 86) 102)⟩,⟨(R u90 Z1267 90),(R Z4991 u76 76),(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨Z2248,Z5992,Z2248,Z2248⟩,⟨Z3097,Z6608,Z3097,Z3097⟩⟩,⟨⟨(R u15 Z513 15),Z4172,(R (R Z7504 u88 88) u92 92),(R u15 Z513 15)⟩,⟨(R u86 Z1535 86),Z5179,(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨Z2475,(R Z6114 u88 88),Z2475,Z2475⟩,⟨(R u127 Z3249 127),Z6722,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u15 Z737 15),Z4644,Z7604,(R u15 Z737 15)⟩,⟨(R u36 Z1829 36),Z5440,(R u36 Z1829 36),(R u36 Z1829 36)⟩,⟨(R u49 Z2705 49),Z6338,(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3434,Z6837,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3716,(R (R Z7083 u88 88) u92 92),(R u1 Z92 1)⟩,⟨(R u86 (R u82 Z1107 82) 86),Z4889,(R Z7753 u104 104),(R u86 (R u82 Z1107 82) 86)⟩,⟨(R u106 Z2116 106),Z5831,(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨(R u113 Z2955 113),Z6528,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u79 Z340 79),Z3886,Z7331,(R u79 Z340 79)⟩,⟨Z1341,(R Z5042 u76 76),Z1341,Z1341⟩,⟨Z2312,Z6020,Z2312,Z2312⟩,⟨(R u63 Z3127 63),(R Z6640 u104 104),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z581,(R Z4237 u84 84),(R Z7522 u88 88),Z581⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5216 u84 84),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u49 Z2524 49),Z6147,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u63 Z3266 63),Z6768,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u79 Z757 79),Z4731,(R Z7643 u92 92),(R u79 Z757 79)⟩,⟨(R Z1892 u38 38),Z5503,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨Z2764,(R (R Z6374 u88 88) u104 104),Z2764,Z2764⟩,⟨Z3510,(R Z6856 u104 104),Z3510,Z3510⟩⟩⟩,⟨⟨⟨Z152,Z3760,(R (R Z7111 u92 92) u104 104),Z152⟩,⟨Z1141,(R Z4913 u76 76),Z7791,Z1141⟩,⟨(R u106 Z2175 106),Z5865,(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨(R u106 (R u90 Z3001 90) 106),Z6553,(R u106 (R u90 Z3001 90) 106),(R u106 (R u90 Z3001 90) 106)⟩⟩,⟨⟨Z378,Z3991,(R (R Z7399 u88 88) u92 92),Z378⟩,⟨Z1404,(R Z5062 u84 84),Z1404,Z1404⟩,⟨Z2364,(R Z6056 u92 92),Z2364,Z2364⟩,⟨Z3186,Z6667,Z3186,Z3186⟩⟩,⟨⟨(R u79 Z647 79),Z4352,(R Z7544 u88 88),(R u79 Z647 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5256 u84 84),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2597 49),(R Z6240 u88 88),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨(R u127 Z3298 127),(R Z6797 u88 88),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u79 Z793 79),Z4753,(R (R Z7667 u92 92) u104 104),(R u79 Z793 79)⟩,⟨(R u102 Z1959 102),Z5629,(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R u63 Z2814 63),Z6408,(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3572,Z6882,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3817,Z7127,(R u1 Z206 1)⟩,⟨Z1192,(R (R Z4935 u76 76) u84 84),(R Z7823 u104 104),Z1192⟩,⟨Z2192,Z5968,Z2192,Z2192⟩,⟨(R u127 Z3056 127),Z6579,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4076 u76 76),(R Z7437 u104 104),(R u65 Z449 65)⟩,⟨Z1495,Z5125,Z1495,Z1495⟩,⟨(R u102 Z2389 102),Z6083,(R u102 Z2389 102),(R u102 Z2389 102)⟩,⟨Z3224,Z6691,Z3224,Z3224⟩⟩,⟨⟨Z691,Z4492,(R Z7561 u88 88),Z691⟩,⟨Z1810,(R Z5299 u84 84),Z1810,Z1810⟩,⟨Z2647,Z6292,Z2647,Z2647⟩,⟨Z3372,(R Z6821 u92 92),Z3372,Z3372⟩⟩,⟨⟨Z960,(R Z4782 u84 84),(R Z7687 u92 92),Z960⟩,⟨Z1990,Z5698,Z1990,Z1990⟩,⟨Z2871,(R Z6455 u92 92),Z2871,Z2871⟩,⟨Z3618,(R Z6956 u88 88),Z3618,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3684,(R Z7019 u104 104),(R u65 Z28 65)⟩,⟨Z1023,Z4853,Z7731,Z1023⟩,⟨(R Z2054 u38 38),Z5749,(R Z2054 u38 38),(R Z2054 u38 38)⟩,⟨(R u49 Z2920 49),Z6494,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u102 (R u86 Z293 86) 102),Z3866,Z7166,(R u102 (R u86 Z293 86) 102)⟩,⟨Z1280,(R Z5006 u76 76),Z1280,Z1280⟩,⟨Z2252,Z6000,Z2252,Z2252⟩,⟨Z3109,Z6615,Z3109,Z3109⟩⟩,⟨⟨(R u15 Z524 15),Z4188,(R (R Z7508 u88 88) u92 92),(R u15 Z524 15)⟩,⟨(R u90 Z1539 90),Z5184,(R u90 Z1539 90),(R u90 Z1539 90)⟩,⟨Z2479,(R Z6124 u92 92),Z2479,Z2479⟩,⟨(R u127 Z3253 127),Z6728,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z744 79),Z4684,Z7626,(R u79 Z744 79)⟩,⟨(R u36 Z1833 36),Z5456,(R u36 Z1833 36),(R u36 Z1833 36)⟩,⟨(R u113 Z2727 113),Z6348,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3455,Z6843,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3735,(R (R Z7088 u88 88) u104 104),(R u65 Z116 65)⟩,⟨(R u86 Z1111 86),Z4895,Z7764,(R u86 Z1111 86)⟩,⟨(R u106 Z2163 106),Z5835,(R u106 Z2163 106),(R u106 Z2163 106)⟩,⟨Z2965,Z6535,Z2965,Z2965⟩⟩,⟨⟨(R u79 Z346 79),Z3922,(R Z7338 u92 92),(R u79 Z346 79)⟩,⟨Z1364,(R Z5046 u76 76),Z1364,Z1364⟩,⟨Z2329,Z6030,Z2329,Z2329⟩,⟨(R u127 Z3151 127),(R Z6646 u104 104),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z590,(R Z4244 u84 84),(R Z7527 u88 88),Z590⟩,⟨Z1606,(R Z5221 u84 84),Z1606,Z1606⟩,⟨(R u113 Z2534 113),Z6152,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u63 Z3270 63),Z6774,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u15 Z761 15),(R Z4736 u76 76),(R Z7649 u92 92),(R u15 Z761 15)⟩,⟨Z1897,Z5587,Z1897,Z1897⟩,⟨(R (R Z2778 u22 22) u38 38),(R Z6380 u88 88),(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩,⟨Z3522,(R Z6865 u104 104),Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u36 Z161 36),Z3764,(R Z7115 u92 92),(R u36 Z161 36)⟩,⟨Z1154,(R Z4918 u76 76),Z7795,Z1154⟩,⟨(R u106 Z2179 106),Z5869,(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨(R u106 (R u90 Z3010 90) 106),Z6559,(R u106 (R u90 Z3010 90) 106),(R u106 (R u90 Z3010 90) 106)⟩⟩,⟨⟨(R (R Z403 u88 88) u104 104),Z4008,(R Z7406 u88 88),(R (R Z403 u88 88) u104 104)⟩,⟨Z1414,(R Z5069 u84 84),Z1414,Z1414⟩,⟨(R (R Z2374 u38 38) u42 42),Z6062,(R (R Z2374 u38 38) u42 42),(R (R Z2374 u38 38) u42 42)⟩,⟨Z3194,Z6674,Z3194,Z3194⟩⟩,⟨⟨(R u79 Z658 79),Z4368,(R (R Z7548 u88 88) u104 104),(R u79 Z658 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5263 u84 84),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2608 49),(R Z6248 u92 92),(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3317,(R Z6801 u88 88),Z3317,Z3317⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z4763,(R (R Z7671 u92 92) u104 104),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u102 Z1969 102),Z5646,(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R u63 Z2824 63),(R Z6422 u104 104),(R u63 Z2824 63),(R u63 Z2824 63)⟩,⟨Z3581,Z6890,Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3830,Z7136,(R u65 Z221 65)⟩,⟨Z1202,(R Z4960 u76 76),(R Z7827 u104 104),Z1202⟩,⟨Z2212,(R Z5974 u88 88),Z2212,Z2212⟩,⟨(R u127 Z3063 127),Z6584,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z459,(R Z4104 u76 76),(R Z7473 u104 104),Z459⟩,⟨Z1500,Z5136,Z1500,Z1500⟩,⟨(R u102 Z2394 102),Z6092,(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨Z3228,Z6699,Z3228,Z3228⟩⟩,⟨⟨Z704,Z4508,(R Z7565 u88 88),Z704⟩,⟨(R Z1815 u100 100),(R Z5303 u84 84),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2665,(R Z6304 u92 92),Z2665,Z2665⟩,⟨Z3378,(R Z6825 u92 92),Z3378,Z3378⟩⟩,⟨⟨(R (R Z964 u81 81) u84 84),Z4802,Z7694,(R (R Z964 u81 81) u84 84)⟩,⟨Z2016,Z5726,Z2016,Z2016⟩,⟨Z2880,(R (R Z6466 u92 92) u104 104),Z2880,Z2880⟩,⟨Z3635,(R Z6971 u92 92),Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3691,(R Z7056 u92 92),(R u1 Z37 1)⟩,⟨(R Z1048 u22 22),Z4857,Z7736,(R Z1048 u22 22)⟩,⟨(R Z2104 u42 42),Z5823,(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R u49 Z2930 49),(R Z6506 u104 104),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u15 Z309 15),Z3875,(R (R Z7308 u88 88) u92 92),(R u15 Z309 15)⟩,⟨(R u90 (R u82 Z1322 82) 90),(R Z5010 u76 76),(R u90 (R u82 Z1322 82) 90),(R u90 (R u82 Z1322 82) 90)⟩,⟨(R u36 Z2262 36),Z6008,(R u36 Z2262 36),(R u36 Z2262 36)⟩,⟨(R Z3119 u92 92),Z6627,(R Z3119 u92 92),(R Z3119 u92 92)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4204 u84 84),(R Z7512 u88 88),(R u79 Z555 79)⟩,⟨(R u90 (R u86 Z1543 86) 90),Z5189,(R u90 (R u86 Z1543 86) 90),(R u90 (R u86 Z1543 86) 90)⟩,⟨Z2503,Z6130,Z2503,Z2503⟩,⟨(R u127 Z3257 127),(R Z6736 u92 92),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z748 79),Z4704,(R Z7633 u92 92),(R u79 Z748 79)⟩,⟨(R u36 Z1837 36),Z5462,(R u36 Z1837 36),(R u36 Z1837 36)⟩,⟨(R u113 Z2738 113),(R Z6358 u88 88),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3462,Z6848,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3743,(R Z7092 u88 88),(R u65 Z127 65)⟩,⟨(R u86 (R u82 Z1121 82) 86),Z4899,(R Z7776 u104 104),(R u86 (R u82 Z1121 82) 86)⟩,⟨(R u106 Z2167 106),Z5855,(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨(R Z2987 u26 26),Z6540,(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨Z357,Z3958,(R Z7346 u104 104),Z357⟩,⟨(R Z1390 u92 92),(R Z5051 u76 76),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2343,Z6042,Z2343,Z2343⟩,⟨(R u127 Z3162 127),(R Z6652 u104 104),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u15 Z622 15),(R Z4252 u84 84),(R (R Z7532 u88 88) u104 104),(R u15 Z622 15)⟩,⟨Z1629,(R Z5241 u84 84),Z1629,Z1629⟩,⟨(R u49 Z2542 49),Z6160,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u63 Z3274 63),Z6778,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u15 Z765 15),(R Z4743 u76 76),(R Z7655 u92 92),(R u15 Z765 15)⟩,⟨(R u102 Z1905 102),Z5600,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u102 Z2787 102),(R Z6386 u88 88),(R u102 Z2787 102),(R u102 Z2787 102)⟩,⟨Z3546,Z6871,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R (R (R Z190 u66 66) u84 84) u100 100),Z3773,Z7119,(R (R (R Z190 u66 66) u84 84) u100 100)⟩,⟨(R Z1179 u88 88),(R (R Z4924 u76 76) u84 84),(R Z7800 u104 104),(R Z1179 u88 88)⟩,⟨(R u106 Z2183 106),Z5891,(R u106 Z2183 106),(R u106 Z2183 106)⟩,⟨(R u63 Z3031 63),Z6564,(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u1 Z411 1),Z4036,Z7422,(R u1 Z411 1)⟩,⟨Z1452,Z5090,Z1452,Z1452⟩,⟨(R u106 Z2380 106),Z6071,(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨Z3198,Z6679,Z3198,Z3198⟩⟩,⟨⟨Z671,Z4448,(R Z7552 u88 88),Z671⟩,⟨Z1712,(R Z5267 u84 84),Z1712,Z1712⟩,⟨(R u113 Z2622 113),(R Z6267 u104 104),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3323,(R Z6805 u88 88),Z3323,Z3323⟩⟩,⟨⟨Z925,(R Z4769 u84 84),(R Z7679 u92 92),Z925⟩,⟨(R (R u102 Z1973 102) u104 104),Z5652,(R (R u102 Z1973 102) u104 104),(R (R u102 Z1973 102) u104 104)⟩,⟨(R u127 Z2840 127),Z6440,(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3595,(R Z6925 u104 104),Z3595,Z3595⟩⟩⟩,⟨⟨⟨Z244,Z3843,Z7141,Z244⟩,⟨(R Z1208 u22 22),(R Z4980 u76 76),(R Z7831 u104 104),(R Z1208 u22 22)⟩,⟨Z2224,Z5980,Z2224,Z2224⟩,⟨Z3086,Z6591,Z3086,Z3086⟩⟩,⟨⟨(R (R Z482 u26 26) u42 42),(R Z4120 u76 76),(R Z7496 u88 88),(R (R Z482 u26 26) u42 42)⟩,⟨Z1516,Z5145,Z1516,Z1516⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6098,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3235 63),Z6708,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z720,Z4536,(R Z7574 u92 92),Z720⟩,⟨(R u36 Z1821 36),(R Z5307 u84 84),(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨Z2678,Z6320,Z2678,Z2678⟩,⟨Z3397,Z6829,Z3397,Z3397⟩⟩,⟨⟨(R Z969 u81 81),Z4810,Z7703,(R Z969 u81 81)⟩,⟨(R Z2028 u104 104),Z5730,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨Z2885,(R Z6474 u92 92),Z2885,Z2885⟩,⟨Z3642,(R Z6977 u92 92),Z3642,Z3642⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3661,(R Z6994 u104 104),(R u1 Z7 1)⟩,⟨Z979,Z4834,(R Z7715 u104 104),Z979⟩,⟨Z2038,Z5741,Z2038,Z2038⟩,⟨(R (R Z2908 u88 88) u104 104),(R Z6483 u92 92),(R (R Z2908 u88 88) u104 104),(R (R Z2908 u88 88) u104 104)⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),Z3854,(R Z7152 u104 104),(R (R Z271 u22 22) u38 38)⟩,⟨(R u90 Z1262 90),(R Z4988 u76 76),(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨Z2241,Z5988,Z2241,Z2241⟩,⟨Z3094,(R Z6603 u104 104),Z3094,Z3094⟩⟩,⟨⟨(R u106 (R u90 Z495 90) 106),Z4148,(R (R Z7501 u88 88) u92 92),(R u106 (R u90 Z495 90) 106)⟩,⟨(R u90 Z1532 90),Z5169,(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6108,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 Z3245 63),(R Z6717 u88 88),(R u63 Z3245 63),(R u63 Z3245 63)⟩⟩,⟨⟨(R u15 Z730 15),Z4628,(R Z7581 u104 104),(R u15 Z730 15)⟩,⟨(R u36 Z1826 36),(R Z5312 u84 84),(R u36 Z1826 36),(R u36 Z1826 36)⟩,⟨(R (R (R Z2699 u84 84) u100 100) u114 114),Z6330,(R (R (R Z2699 u84 84) u100 100) u114 114),(R (R (R Z2699 u84 84) u100 100) u114 114)⟩,⟨Z3418,Z6834,Z3418,Z3418⟩⟩⟩,⟨⟨⟨Z88,Z3703,(R Z7075 u104 104),Z88⟩,⟨(R u86 Z1058 86),Z4880,(R Z7749 u104 104),(R u86 Z1058 86)⟩,⟨(R u106 Z2112 106),Z5828,(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨(R u113 Z2947 113),Z6516,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u79 Z331 79),Z3882,(R Z7316 u88 88),(R u79 Z331 79)⟩,⟨(R u90 Z1333 90),(R Z5033 u76 76),(R u90 Z1333 90),(R u90 Z1333 90)⟩,⟨(R (R Z2293 u76 76) u100 100),Z6016,(R (R Z2293 u76 76) u100 100),(R (R Z2293 u76 76) u100 100)⟩,⟨Z3124,(R Z6636 u104 104),Z3124,Z3124⟩⟩,⟨⟨Z577,(R Z4224 u84 84),(R Z7519 u88 88),Z577⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5210 u84 84),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2514 49),Z6140,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3263 127),Z6747,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u79 Z753 79),Z4721,(R Z7640 u92 92),(R u79 Z753 79)⟩,⟨(R u36 Z1844 36),Z5497,(R u36 Z1844 36),(R u36 Z1844 36)⟩,⟨Z2750,(R Z6368 u88 88),Z2750,Z2750⟩,⟨Z3500,Z6853,Z3500,Z3500⟩⟩⟩,⟨⟨⟨Z141,Z3756,(R Z7107 u92 92),Z141⟩,⟨Z1132,(R Z4908 u76 76),(R Z7781 u104 104),Z1132⟩,⟨(R u106 Z2172 106),Z5860,(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨(R u106 Z2994 106),Z6548,(R u106 Z2994 106),(R u106 Z2994 106)⟩⟩,⟨⟨Z372,Z3980,(R Z7381 u104 104),Z372⟩,⟨Z1401,(R Z5058 u84 84),Z1401,Z1401⟩,⟨Z2351,Z6050,Z2351,Z2351⟩,⟨Z3175,Z6660,Z3175,Z3175⟩⟩,⟨⟨(R u15 Z634 15),Z4328,(R Z7538 u88 88),(R u15 Z634 15)⟩,⟨(R Z1656 u88 88),(R Z5247 u84 84),(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u49 Z2549 49),Z6168,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨(R u127 Z3295 127),(R (R Z6794 u88 88) u92 92),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u79 Z787 79),(R Z4749 u76 76),(R Z7662 u92 92),(R u79 Z787 79)⟩,⟨(R u102 Z1956 102),Z5606,(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R u102 (R u86 Z2795 86) 102),(R Z6399 u88 88),(R u102 (R u86 Z2795 86) 102),(R u102 (R u86 Z2795 86) 102)⟩,⟨Z3559,Z6878,Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3813,Z7124,(R u1 Z199 1)⟩,⟨Z1189,(R (R Z4932 u76 76) u84 84),(R Z7820 u104 104),Z1189⟩,⟨(R u106 Z2188 106),Z5956,(R u106 Z2188 106),(R u106 Z2188 106)⟩,⟨(R u127 Z3049 127),(R Z6574 u104 104),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4056 u76 76) u84 84),(R Z7430 u92 92),(R u65 Z440 65)⟩,⟨Z1478,Z5101,Z1478,Z1478⟩,⟨(R u106 Z2386 106),Z6079,(R u106 Z2386 106),(R u106 Z2386 106)⟩,⟨Z3211,Z6686,Z3211,Z3211⟩⟩,⟨⟨Z688,Z4468,(R Z7558 u88 88),Z688⟩,⟨Z1791,(R Z5290 u84 84),Z1791,Z1791⟩,⟨(R u113 Z2635 113),Z6284,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3328,(R Z6818 u92 92),Z3328,Z3328⟩⟩,⟨⟨Z937,(R Z4778 u84 84),(R Z7684 u92 92),Z937⟩,⟨Z1978,Z5661,Z1978,Z1978⟩,⟨(R u127 Z2850 127),(R Z6450 u92 92),(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3615,(R (R Z6952 u88 88) u104 104),Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3668,(R Z7016 u104 104),(R u65 Z24 65)⟩,⟨Z989,Z4846,Z7724,Z989⟩,⟨(R u36 Z2048 36),Z5746,(R u36 Z2048 36),(R u36 Z2048 36)⟩,⟨Z2912,(R Z6488 u92 92),Z2912,Z2912⟩⟩,⟨⟨(R u86 Z287 86),Z3861,(R Z7157 u104 104),(R u86 Z287 86)⟩,⟨(R u90 Z1268 90),(R Z4998 u76 76),(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨Z2249,Z5994,Z2249,Z2249⟩,⟨Z3099,Z6610,Z3099,Z3099⟩⟩,⟨⟨(R u15 Z517 15),Z4176,(R (R (R Z7505 u88 88) u92 92) u104 104),(R u15 Z517 15)⟩,⟨Z1536,Z5180,Z1536,Z1536⟩,⟨Z2476,(R Z6116 u88 88),Z2476,Z2476⟩,⟨(R u127 Z3250 127),(R Z6724 u104 104),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u15 Z741 15),Z4648,(R Z7613 u104 104),(R u15 Z741 15)⟩,⟨(R u36 Z1830 36),Z5443,(R u36 Z1830 36),(R u36 Z1830 36)⟩,⟨(R u49 Z2706 49),Z6340,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3437,Z6838,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3719,(R Z7084 u88 88),(R u1 Z100 1)⟩,⟨(R u86 (R u82 Z1108 82) 86),Z4890,Z7755,(R u86 (R u82 Z1108 82) 86)⟩,⟨(R u106 Z2119 106),Z5832,(R u106 Z2119 106),(R u106 Z2119 106)⟩,⟨(R u113 Z2956 113),Z6530,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u79 Z341 79),(R Z3898 u76 76),(R Z7332 u92 92),(R u79 Z341 79)⟩,⟨Z1343,(R Z5043 u76 76),Z1343,Z1343⟩,⟨Z2318,Z6024,Z2318,Z2318⟩,⟨(R u63 Z3128 63),(R Z6642 u104 104),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z585,(R Z4240 u84 84),(R Z7523 u88 88),Z585⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5218 u84 84),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2530 113),Z6148,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u63 Z3267 63),Z6769,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨Z758,Z4732,(R (R Z7645 u92 92) u104 104),Z758⟩,⟨(R Z1893 u38 38),Z5504,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R Z2774 u38 38),(R (R Z6375 u88 88) u104 104),(R Z2774 u38 38),(R Z2774 u38 38)⟩,⟨Z3517,Z6860,Z3517,Z3517⟩⟩⟩,⟨⟨⟨Z158,Z3761,(R Z7112 u92 92),Z158⟩,⟨Z1148,(R Z4915 u76 76),Z7792,Z1148⟩,⟨(R u106 Z2176 106),Z5866,(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R u106 Z3003 106),Z6555,(R u106 Z3003 106),(R u106 Z3003 106)⟩⟩,⟨⟨(R Z400 u88 88),Z3992,(R Z7400 u88 88),(R Z400 u88 88)⟩,⟨Z1411,(R Z5065 u84 84),Z1411,Z1411⟩,⟨(R (R Z2369 u38 38) u42 42),Z6058,(R (R Z2369 u38 38) u42 42),(R (R Z2369 u38 38) u42 42)⟩,⟨Z3188,Z6668,Z3188,Z3188⟩⟩,⟨⟨(R u79 Z648 79),Z4356,(R Z7545 u88 88),(R u79 Z648 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5257 u84 84),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2598 49),Z6242,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨(R u127 Z3299 127),(R Z6798 u88 88),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R u79 Z794 79),Z4756,(R (R Z7668 u92 92) u104 104),(R u79 Z794 79)⟩,⟨(R u102 Z1960 102),Z5630,(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R u63 Z2815 63),Z6410,(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3575,Z6883,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3823,(R Z7130 u104 104),(R u1 Z207 1)⟩,⟨Z1199,(R (R Z4936 u76 76) u84 84),(R Z7824 u104 104),Z1199⟩,⟨Z2203,Z5970,Z2203,Z2203⟩,⟨(R u127 Z3057 127),Z6580,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4080 u76 76),(R Z7446 u104 104),(R u65 Z450 65)⟩,⟨Z1496,Z5126,Z1496,Z1496⟩,⟨(R u106 (R u102 Z2391 102) 106),Z6087,(R u106 (R u102 Z2391 102) 106),(R u106 (R u102 Z2391 102) 106)⟩,⟨Z3225,Z6692,Z3225,Z3225⟩⟩,⟨⟨Z693,Z4496,(R Z7562 u88 88),Z693⟩,⟨(R Z1812 u100 100),(R Z5300 u84 84),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨Z2658,(R Z6294 u88 88),Z2658,Z2658⟩,⟨Z3373,(R (R Z6822 u92 92) u104 104),Z3373,Z3373⟩⟩,⟨⟨Z961,(R Z4783 u84 84),Z7688,Z961⟩,⟨Z2001,Z5704,Z2001,Z2001⟩,⟨Z2872,(R Z6456 u92 92),Z2872,Z2872⟩,⟨Z3619,(R Z6957 u88 88),Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3686,(R Z7020 u104 104),(R u65 Z30 65)⟩,⟨Z1037,Z4854,Z7732,Z1037⟩,⟨Z2083,Z5750,Z2083,Z2083⟩,⟨(R u49 Z2921 49),Z6495,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z300,Z3868,Z7169,Z300⟩,⟨(R Z1287 u81 81),(R Z5007 u76 76),(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨(R u36 Z2259 36),(R Z6002 u104 104),(R u36 Z2259 36),(R u36 Z2259 36)⟩,⟨Z3111,Z6620,Z3111,Z3111⟩⟩,⟨⟨(R u15 Z531 15),(R Z4193 u84 84),(R (R Z7509 u88 88) u92 92),(R u15 Z531 15)⟩,⟨(R u86 Z1540 86),Z5185,(R u86 Z1540 86),(R u86 Z1540 86)⟩,⟨Z2492,Z6125,Z2492,Z2492⟩,⟨(R u127 Z3254 127),Z6730,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 Z745 79),Z4688,Z7629,(R u79 Z745 79)⟩,⟨(R u36 Z1834 36),Z5458,(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨(R u113 Z2731 113),(R Z6350 u88 88),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3456,Z6845,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3739,(R Z7089 u88 88),(R u65 Z117 65)⟩,⟨(R u86 Z1112 86),Z4896,Z7766,(R u86 Z1112 86)⟩,⟨(R u106 Z2164 106),Z5836,(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨Z2966,Z6536,Z2966,Z2966⟩⟩,⟨⟨Z353,Z3930,(R Z7339 u92 92),Z353⟩,⟨Z1366,(R Z5047 u76 76),Z1366,Z1366⟩,⟨Z2338,Z6031,Z2338,Z2338⟩,⟨(R u127 Z3152 127),(R Z6647 u104 104),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z618,(R Z4245 u84 84),(R Z7528 u88 88),Z618⟩,⟨Z1617,(R Z5235 u84 84),Z1617,Z1617⟩,⟨(R u113 Z2535 113),Z6153,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u63 Z3271 63),Z6775,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u15 Z762 15),(R Z4738 u76 76),(R Z7650 u92 92),(R u15 Z762 15)⟩,⟨(R u102 Z1899 102),Z5595,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R (R Z2779 u22 22) u38 38),(R Z6382 u88 88),(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩,⟨Z3524,(R Z6866 u104 104),Z3524,Z3524⟩⟩⟩,⟨⟨⟨Z162,Z3765,(R Z7116 u92 92),Z162⟩,⟨Z1168,(R Z4919 u76 76),Z7796,Z1168⟩,⟨(R u106 Z2180 106),Z5870,(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨Z3018,Z6560,Z3018,Z3018⟩⟩,⟨⟨(R (R Z404 u88 88) u104 104),Z4020,(R Z7407 u88 88),(R (R Z404 u88 88) u104 104)⟩,⟨(R Z1418 u26 26),(R Z5070 u84 84),(R Z1418 u26 26),(R Z1418 u26 26)⟩,⟨(R u106 Z2375 106),Z6063,(R u106 Z2375 106),(R u106 Z2375 106)⟩,⟨Z3195,Z6675,Z3195,Z3195⟩⟩,⟨⟨(R u79 Z659 79),Z4424,(R (R Z7549 u88 88) u104 104),(R u79 Z659 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5264 u84 84),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2609 49),Z6250,(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3318,(R Z6802 u88 88),Z3318,Z3318⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z4764,(R (R Z7672 u92 92) u104 104),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u102 Z1970 102),Z5647,(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨(R u63 Z2826 63),Z6430,(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3587,(R Z6894 u104 104),Z3587,Z3587⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3831,(R Z7138 u104 104),(R u65 Z226 65)⟩,⟨(R Z1203 u22 22),(R Z4962 u76 76),(R Z7828 u104 104),(R Z1203 u22 22)⟩,⟨Z2214,(R Z5975 u88 88),Z2214,Z2214⟩,⟨Z3071,Z6587,Z3071,Z3071⟩⟩,⟨⟨Z460,(R Z4108 u76 76),(R (R Z7489 u88 88) u92 92),Z460⟩,⟨Z1503,Z5140,Z1503,Z1503⟩,⟨Z2401,Z6094,Z2401,Z2401⟩,⟨Z3229,Z6700,Z3229,Z3229⟩⟩,⟨⟨Z710,Z4512,(R Z7566 u88 88),Z710⟩,⟨Z1817,(R Z5304 u84 84),Z1817,Z1817⟩,⟨(R u36 Z2666 36),Z6306,(R u36 Z2666 36),(R u36 Z2666 36)⟩,⟨Z3380,(R Z6826 u92 92),Z3380,Z3380⟩⟩,⟨⟨(R (R Z965 u81 81) u84 84),Z4805,(R Z7698 u104 104),(R (R Z965 u81 81) u84 84)⟩,⟨(R Z2024 u104 104),Z5727,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨Z2882,(R (R Z6468 u92 92) u104 104),Z2882,Z2882⟩,⟨Z3637,(R Z6972 u92 92),Z3637,Z3637⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3692,(R Z7061 u104 104),(R u1 Z39 1)⟩,⟨(R u86 Z1051 86),Z4858,Z7737,(R u86 Z1051 86)⟩,⟨(R Z2105 u42 42),Z5824,(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R u49 Z2932 49),(R Z6507 u104 104),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u15 Z315 15),Z3878,(R Z7309 u88 88),(R u15 Z315 15)⟩,⟨(R u90 (R u82 Z1323 82) 90),(R Z5011 u76 76),(R u90 (R u82 Z1323 82) 90),(R u90 (R u82 Z1323 82) 90)⟩,⟨(R u106 Z2269 106),Z6010,(R u106 Z2269 106),(R u106 Z2269 106)⟩,⟨(R Z3120 u92 92),Z6628,(R Z3120 u92 92),(R Z3120 u92 92)⟩⟩,⟨⟨(R u79 Z556 79),(R Z4208 u84 84),(R (R Z7515 u88 88) u104 104),(R u79 Z556 79)⟩,⟨(R u90 (R u86 Z1544 86) 90),Z5190,(R u90 (R u86 Z1544 86) 90),(R u90 (R u86 Z1544 86) 90)⟩,⟨(R Z2504 u104 104),Z6131,(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨(R u127 Z3258 127),Z6737,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u79 Z749 79),Z4708,(R Z7634 u92 92),(R u79 Z749 79)⟩,⟨(R u36 Z1838 36),Z5463,(R u36 Z1838 36),(R u36 Z1838 36)⟩,⟨(R u113 Z2739 113),(R Z6360 u88 88),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3463,(R Z6849 u104 104),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3745,(R Z7093 u88 88),(R u65 Z128 65)⟩,⟨(R u86 Z1122 86),Z4900,(R Z7777 u104 104),(R u86 Z1122 86)⟩,⟨(R u106 Z2168 106),Z5856,(R u106 Z2168 106),(R u106 Z2168 106)⟩,⟨(R (R Z2988 u26 26) u42 42),(R Z6543 u104 104),(R (R Z2988 u26 26) u42 42),(R (R Z2988 u26 26) u42 42)⟩⟩,⟨⟨Z359,Z3966,(R Z7355 u104 104),Z359⟩,⟨(R Z1392 u92 92),(R Z5052 u76 76),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨Z2344,Z6043,Z2344,Z2344⟩,⟨(R u127 Z3163 127),Z6654,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u15 Z630 15),Z4320,(R Z7534 u88 88),(R u15 Z630 15)⟩,⟨Z1630,(R Z5243 u84 84),Z1630,Z1630⟩,⟨(R u49 Z2543 49),Z6162,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u127 Z3291 127),(R Z6779 u88 88),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u15 Z766 15),(R Z4745 u76 76),(R Z7656 u92 92),(R u15 Z766 15)⟩,⟨(R u102 Z1906 102),Z5602,(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u86 Z2788 86),(R Z6388 u88 88),(R u86 Z2788 86),(R u86 Z2788 86)⟩,⟨Z3547,Z6873,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R (R (R (R Z191 u66 66) u76 76) u84 84) u100 100),Z3774,Z7120,(R (R (R (R Z191 u66 66) u76 76) u84 84) u100 100)⟩,⟨(R Z1180 u88 88),(R (R Z4925 u76 76) u84 84),(R Z7801 u104 104),(R Z1180 u88 88)⟩,⟨(R u106 Z2184 106),Z5915,(R u106 Z2184 106),(R u106 Z2184 106)⟩,⟨(R u63 Z3035 63),Z6566,(R u63 Z3035 63),(R u63 Z3035 63)⟩⟩,⟨⟨(R u1 Z414 1),Z4040,(R Z7423 u92 92),(R u1 Z414 1)⟩,⟨Z1464,Z5091,Z1464,Z1464⟩,⟨(R u106 Z2381 106),(R Z6074 u104 104),(R u106 Z2381 106),(R u106 Z2381 106)⟩,⟨Z3199,Z6680,Z3199,Z3199⟩⟩,⟨⟨Z676,Z4452,(R Z7554 u88 88),Z676⟩,⟨(R (R Z1737 u38 38) u42 42),(R Z5286 u84 84),(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,⟨(R u113 Z2623 113),(R Z6268 u104 104),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3324,(R Z6806 u92 92),Z3324,Z3324⟩⟩,⟨⟨Z926,(R Z4771 u84 84),(R Z7680 u92 92),Z926⟩,⟨(R (R u102 Z1974 102) u104 104),Z5655,(R (R u102 Z1974 102) u104 104),(R (R u102 Z1974 102) u104 104)⟩,⟨(R u127 Z2841 127),Z6442,(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3596,(R Z6934 u92 92),Z3596,Z3596⟩⟩⟩,⟨⟨⟨Z247,Z3845,Z7144,Z247⟩,⟨Z1235,(R Z4983 u76 76),(R Z7832 u104 104),Z1235⟩,⟨Z2236,(R Z5982 u92 92),Z2236,Z2236⟩,⟨Z3087,Z6592,Z3087,Z3087⟩⟩,⟨⟨(R (R Z483 u26 26) u42 42),(R Z4124 u84 84),(R Z7497 u88 88),(R (R Z483 u26 26) u42 42)⟩,⟨(R (R Z1526 u22 22) u26 26),Z5146,(R (R Z1526 u22 22) u26 26),(R (R Z1526 u22 22) u26 26)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6099,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3237 63),Z6710,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z721,Z4540,(R Z7576 u92 92),Z721⟩,⟨(R u36 Z1822 36),(R Z5308 u84 84),(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R (R Z2694 u100 100) u114 114),(R Z6322 u104 104),(R (R Z2694 u100 100) u114 114),(R (R Z2694 u100 100) u114 114)⟩,⟨Z3399,Z6830,Z3399,Z3399⟩⟩,⟨⟨Z975,Z4811,Z7708,Z975⟩,⟨Z2029,Z5731,Z2029,Z2029⟩,⟨Z2886,(R Z6475 u92 92),Z2886,Z2886⟩,⟨Z3644,(R Z6978 u92 92),Z3644,Z3644⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33520 ok33520)
