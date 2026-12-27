import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H4_R1_H1_R1_H2_R1_H2_R1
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
private def s20644 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 783709903683698712) (lf 57349) (lf 57349)) (node (lf 128655344124075) (lf 100063074959414) (lf 128655344124075) (lf 128655344124075)) (node (lf 1925351) (lf 945832894541742092) (lf 1925351) (lf 1925351)) (lf 3522845)) (node (node (lf 24740152582155) (lf 783712104586002460) (lf 24740152582155) (lf 24740152582155)) (node (lf 103916399648939) (lf 119854284357704) (lf 103916399648939) (lf 103916399648939)) (node (lf 16040911023) (lf 1062942977796014122) (lf 16040911023) (lf 16040911023)) (lf 3408215)) (node (node (lf 83572884127876) (lf 102259816349740) (lf 83572884127876) (lf 83572884127876)) (node (lf 1663171) (lf 882798991828877354) (lf 1663171) (lf 1663171)) (node (lf 113643749955258445950943288) (lf 882808887232200764) (lf 113643749955258445950943288) (lf 113643749955258445950943288)) (lf 95662008287276)) (node (node (lf 85837127663781805736280076) (lf 1135002771931119662) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 64327135158293) (lf 97863514603528) (lf 64327135158293) (lf 64327135158293)) (lf 115457138689183988937637950) (lf 102258474123280))) (node (node (node (lf 872488965) (lf 819738700300075032) (lf 872488965) (lf 872488965)) (node (lf 1071961176664260750) (lf 102262098165818) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 16443547845) (lf 909808493555810324) (lf 16443547845) (lf 16443547845)) (lf 3408175)) (node (node (lf 5301723143) (lf 7084387479601361141788) (lf 5301723143) (lf 5301723143)) (node (lf 68723839311931) (lf 1135043453861691470) (lf 68723839311931) (lf 68723839311931)) (node (lf 8255332403) (lf 97862709346354) (lf 8255332403) (lf 8255332403)) (lf 3228003)) (node (node (lf 12282159239) (lf 7516782636) (lf 12282159239) (lf 12282159239)) (node (lf 126458200121538) (lf 107759119622212) (lf 126458200121538) (lf 126458200121538)) (node (lf 8389615707) (lf 9003074060844199149628) (lf 8389615707) (lf 8389615707)) (lf 13086867528)) (node (node (lf 270363) (lf 1116992771199516724) (lf 270363) (lf 270363)) (node (lf 1108004270019068054) (lf 118759872757768) (lf 1108004270019068054) (lf 1108004270019068054)) (lf 8658034753) (lf 105560632983568))) (node (node (node (lf 2617368583) (lf 981868287690866712) (lf 2617368583) (lf 2617368583)) (node (lf 64325255864371) (lf 105558754000960) (lf 64325255864371) (lf 64325255864371)) (node (lf 13282196222757368004680) (lf 891794097059708948) (lf 13282196222757368004680) (lf 13282196222757368004680)) (lf 3375425)) (node (node (lf 3422724115) (lf 1116978477548601372) (lf 3422724115) (lf 3422724115)) (node (lf 68723570745373) (lf 6376095752) (lf 68723570745373) (lf 68723570745373)) (node (lf 66528305913909) (lf 103360267518008) (lf 66528305913909) (lf 66528305913909)) (lf 3506545)) (node (node (lf 972865490711134356) (lf 1117012562409111596) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 14698504331) (lf 6980100188) (lf 14698504331) (lf 14698504331)) (node (lf 70926889558125) (lf 1098986069003403332) (lf 70926889558125) (lf 70926889558125)) (lf 963853888912556048)) (node (node (lf 1269903) (lf 5235081268) (lf 1269903) (lf 1269903)) (node (lf 138003407855771) (lf 134148203970568) (lf 138003407855771) (lf 138003407855771)) (lf 3293443) (lf 1117010363385823248))) (node (node (node (lf 5033271307) (lf 783712100156801052) (lf 5033271307) (lf 5033271307)) (node (lf 135252682399922) (lf 1135012667536048192) (lf 135252682399922) (lf 135252682399922)) (node (lf 68727060930667) (lf 134148203675686) (lf 68727060930667) (lf 68727060930667)) (lf 3293511)) (node (node (lf 29139004465171) (lf 105557411659820) (lf 29139004465171) (lf 29139004465171)) (node (lf 1564847) (lf 1098955282677751820) (lf 1564847) (lf 1564847)) (node (lf 8121147447) (lf 1098989367538040888) (lf 8121147447) (lf 8121147447)) (lf 3441021)) (node (node (lf 14698111123) (lf 837765193034842158) (lf 14698111123) (lf 14698111123)) (node (lf 63227757748243) (lf 882786895388639240) (lf 63227757748243) (lf 63227757748243)) (lf 141304224653501) (lf 105557411594256)) (node (node (lf 319523) (lf 136347495825460) (lf 319523) (lf 319523)) (node (lf 778331) (lf 909804095509299212) (lf 778331) (lf 778331)) (lf 3457297) (lf 83566373732376)))) (node (node (node (node (lf 155659) (lf 819738698689445912) (lf 155659) (lf 155659)) (node (lf 59927477723179) (lf 100063075008566) (lf 59927477723179) (lf 59927477723179)) (node (lf 1925315) (lf 1062926485121990668) (lf 1925315) (lf 1925315)) (lf 3490079)) (node (node (lf 24740957921293) (lf 864776894657495068) (lf 24740957921293) (lf 24740957921293)) (node (lf 102816351084699) (lf 138546787516488) (lf 102816351084699) (lf 102816351084699)) (node (lf 13577380161132323242088) (lf 882798992432857130) (lf 13577380161132323242088) (lf 13577380161132323242088)) (lf 3440987)) (node (node (lf 1677910035) (lf 1135009369000722476) (lf 1677910035) (lf 1677910035)) (node (lf 11953868501719538221060) (lf 882803389875388466) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 13872528070710125199416) (lf 891816087292264508) (lf 13872528070710125199416) (lf 13872528070710125199416)) (lf 13087146028)) (node (node (lf 103914386186389) (lf 1135002771931168814) (lf 103914386186389) (lf 103914386186389)) (node (lf 64327135043605) (lf 108856349229064) (lf 64327135043605) (lf 64327135043605)) (lf 2105535) (lf 5637570576))) (node (node (node (lf 4630618117) (lf 9297978751853001097240) (lf 4630618117) (lf 4630618117)) (node (lf 32439284441139) (lf 963872580610670650) (lf 32439284441139) (lf 32439284441139)) (node (lf 7449944167) (lf 1062930883168108564) (lf 7449944167) (lf 7449944167)) (lf 3522863)) (node (node (lf 95667109314694) (lf 864776895999770652) (lf 95667109314694) (lf 95667109314694)) (node (lf 33539064438813) (lf 138546787516500) (lf 33539064438813) (lf 33539064438813)) (node (lf 16846332147) (lf 7231970451485188653106) (lf 16846332147) (lf 16846332147)) (lf 3178861)) (node (node (lf 1253401) (lf 117653516173356) (lf 1253401) (lf 1253401)) (node (lf 57729259987013) (lf 108858027245638) (lf 57729259987013) (lf 57729259987013)) (node (lf 8255135803) (lf 9002902928456405270596) (lf 8255135803) (lf 8255135803)) (lf 138546787188803)) (node (node (lf 221207) (lf 102259816349748) (lf 221207) (lf 221207)) (node (lf 14564384921) (lf 1098981670956531720) (lf 14564384921) (lf 14564384921)) (lf 17249050817) (lf 5637734416))) (node (node (node (lf 108861718642823) (lf 981868287690915864) (lf 108861718642823) (lf 108861718642823)) (node (lf 33538930286613) (lf 1135012667535720512) (lf 33538930286613) (lf 33538930286613)) (node (lf 7315742763) (lf 9002956945263654748180) (lf 7315742763) (lf 7315742763)) (lf 3506497)) (node (node (lf 10134659219) (lf 9298275991627431346204) (lf 10134659219) (lf 10134659219)) (node (lf 139101174472861) (lf 765688908842614796) (lf 139101174472861) (lf 139101174472861)) (node (lf 112434676543674628493180980) (lf 891820483057057848) (lf 112434676543674628493180980) (lf 112434676543674628493180980)) (lf 3309941)) (node (node (lf 118757994471572) (lf 819750793317351470) (lf 118757994471572) (lf 118757994471572)) (node (lf 1663117) (lf 1099008059235991647) (lf 1663117) (lf 1663117)) (node (lf 68726792364093) (lf 1062958370959196230) (lf 68726792364093) (lf 68726792364093)) (lf 1134990677302771728)) (node (node (lf 2214830105) (lf 138546787188788) (lf 2214830105) (lf 2214830105)) (node (lf 137453652033690) (lf 666609714423037964) (lf 137453652033690) (lf 137453652033690)) (lf 3178761) (lf 1135043453861691408))) (node (node (node (lf 5033517067) (lf 864776894657429532) (lf 5033517067) (lf 5033517067)) (node (lf 31339772813337) (lf 119852807864392) (lf 31339772813337) (lf 31339772813337)) (node (lf 13429788193594314408036) (lf 891820483057057830) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3244363)) (node (node (lf 46732801155093) (lf 117653515960364) (lf 46732801155093) (lf 46732801155093)) (node (lf 96718788228421268288241696) (lf 882786897200971796) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 16712130791) (lf 14496366648) (lf 16712130791) (lf 16712130791)) (lf 3359103)) (node (node (lf 8043618171440365453450) (lf 837765195719196718) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 133605361377491) (lf 1098959680723648520) (lf 133605361377491) (lf 133605361377491)) (lf 1153060609606910140) (lf 117653515894800)) (node (node (lf 56628540137479) (lf 837769593765707830) (lf 56628540137479) (lf 56628540137479)) (node (lf 1777825) (lf 76972793724940) (lf 1777825) (lf 1777825)) (lf 3277077) (lf 83568118562840)))) (node (node (node (node (lf 1204357) (lf 83568118628376) (lf 1204357) (lf 1204357)) (node (lf 1433647) (lf 1116992771199991862) (lf 1433647) (lf 1433647)) (node (lf 7315726437) (lf 1098959680723795988) (lf 7315726437) (lf 7315726437)) (lf 3227943)) (node (node (lf 10537246859) (lf 963856087936040988) (lf 10537246859) (lf 10537246859)) (node (lf 9224227824150620029098) (lf 136347495596110) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1657395039200723048) (lf 93465468436522) (lf 1657395039200723048) (lf 1657395039200723048)) (lf 3195229)) (node (node (lf 5838659603) (lf 963875879145439276) (lf 5838659603) (lf 5838659603)) (node (lf 125357547602052) (lf 134148203733048) (lf 125357547602052) (lf 125357547602052)) (node (lf 140754200477940) (lf 9002956967253887303740) (lf 140754200477940) (lf 140754200477940)) (lf 13086818356)) (node (node (lf 103914654638221) (lf 1116988373153480750) (lf 103914654638221) (lf 103914654638221)) (node (lf 12618104422856248573974) (lf 6174474248) (lf 12618104422856248573974) (lf 12618104422856248573974)) (lf 2023663) (lf 864791188308672528))) (node (node (node (lf 13221601413) (lf 9150422813661565763608) (lf 13221601413) (lf 13221601413)) (node (lf 92487031319405306755432466) (lf 102262098264122) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 16040911047) (lf 846758100785922068) (lf 16040911047) (lf 16040911047)) (lf 3359031)) (node (node (lf 10035172900632860393480) (lf 85767544700956) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 35738221977629) (lf 9298276025712291807322) (lf 35738221977629) (lf 35738221977629)) (node (lf 16577880243) (lf 882803390479368242) (lf 16577880243) (lf 16577880243)) (lf 3309933)) (node (node (lf 10330320810210796666888) (lf 117653516222508) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 1477237857281687620) (lf 111057050501194) (lf 1477237857281687620) (lf 1477237857281687620)) (node (lf 16980598971) (lf 9002956971651933814852) (lf 16980598971) (lf 16980598971)) (lf 83565836697616)) (node (node (lf 778263) (lf 105557948629044) (lf 778263) (lf 778263)) (node (lf 1794139) (lf 1098986069003108360) (lf 1794139) (lf 1794139)) (lf 3162371) (lf 5637783568))) (node (node (node (lf 40133852274697) (lf 1116976278525345816) (lf 40133852274697) (lf 40133852274697)) (node (lf 93091568025198314593337364) (lf 963875879145603136) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 16846266603) (lf 1098959680724336660) (lf 16846266603) (lf 16846266603)) (lf 3195205)) (node (node (lf 12013723795) (lf 95662343831596) (lf 12013723795) (lf 12013723795)) (node (lf 138551351550108) (lf 882782499154460684) (lf 138551351550108) (lf 138551351550108)) (node (lf 1135043461982863588) (lf 107759119401016) (lf 1135043461982863588) (lf 1135043461982863588)) (lf 3449251)) (node (node (lf 6107144219) (lf 95665028235310) (lf 6107144219) (lf 6107144219)) (node (lf 1941645) (lf 882782497342062600) (lf 1941645) (lf 1941645)) (node (lf 114852675792889672121417788) (lf 115455700992082) (lf 114852675792889672121417788) (lf 114852675792889672121417788)) (lf 864776894657298448)) (node (node (lf 4362346521) (lf 136347495546932) (lf 4362346521) (lf 4362346521)) (node (lf 51133398294557) (lf 666609716838957068) (lf 51133398294557) (lf 51133398294557)) (lf 3178765) (lf 6715317487938654404632))) (node (node (node (lf 13624254603) (lf 963856087935975452) (lf 13624254603) (lf 13624254603)) (node (lf 66524279136281) (lf 117653516222536) (lf 66524279136281) (lf 66524279136281)) (node (lf 16980484325) (lf 801734195918815274) (lf 16980484325) (lf 16980484325)) (lf 3440975)) (node (node (lf 83418980840616371656237074) (lf 864791188308672556) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 17248559293) (lf 118757188689940) (lf 17248559293) (lf 17248559293)) (node (lf 16577880247) (lf 129749620588600) (lf 16577880247) (lf 16577880247)) (lf 3506559)) (node (node (lf 18143888187405) (lf 95663149350958) (lf 18143888187405) (lf 18143888187405)) (node (lf 1089988771729391762) (lf 846770192460890120) (lf 1089988771729391762) (lf 1089988771729391762)) (lf 1056887) (lf 95661001654288)) (node (node (lf 32438747504683) (lf 864791191529979958) (lf 32438747504683) (lf 32438747504683)) (node (lf 942181) (lf 846753702739410956) (lf 942181) (lf 942181)) (lf 3408153) (lf 83570400264216)))) (node (node (node (node (lf 1597575) (lf 1116976278525083672) (lf 1597575) (lf 1597575)) (node (lf 11142328850567594819598) (lf 9150449853951027707962) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 7315693637) (lf 7231925398996240449556) (lf 7315693637) (lf 7315693637)) (lf 3162411)) (node (node (lf 1140973575) (lf 7084369465202851627036) (lf 1140973575) (lf 1140973575)) (node (lf 1548349) (lf 1117010363385823310) (lf 1548349) (lf 1548349)) (node (lf 7852679251) (lf 846774590507515954) (lf 7852679251) (lf 7852679251)) (lf 3318163)) (node (node (lf 12282175639) (lf 5235081260) (lf 12282175639) (lf 12282175639)) (node (lf 98530627489893313900199942) (lf 909834883244310596) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 140754200461528) (lf 103361073086524) (lf 140754200461528) (lf 140754200461528)) (lf 105557948629027)) (node (node (lf 846764701413228692) (lf 100060390408244) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 135804250415303) (lf 882808885621522440) (lf 135804250415303) (lf 135804250415303)) (lf 8658067577) (lf 102260219002896))) (node (node (node (lf 1105927) (lf 864774698855563288) (lf 1105927) (lf 1105927)) (node (lf 133053122240658) (lf 1116994970223247418) (lf 133053122240658) (lf 133053122240658)) (node (lf 66528037642341) (lf 972885281584218132) (lf 66528037642341) (lf 66528037642341)) (lf 3440955)) (node (node (lf 1224996691971768328) (lf 85767544750108) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 68723839311901) (lf 81370235961352) (lf 68723839311901) (lf 68723839311901)) (node (lf 2007157) (lf 882808885621522488) (lf 2007157) (lf 2007157)) (lf 3408241)) (node (node (lf 10330428900450345582600) (lf 138546787287084) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 12175328513094792527882) (lf 115455097012306) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16846119099) (lf 1098997069488488516) (lf 16846119099) (lf 16846119099)) (lf 864774695634010128)) (node (node (lf 1319063) (lf 981890277923356724) (lf 1319063) (lf 1319063)) (node (lf 104576584825608357357961242) (lf 1098987168514752520) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3227907) (lf 119852807913488))) (node (node (node (lf 9740205143287027277830) (lf 981868289167409176) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 93696104730989123407855638) (lf 1135012667535818816) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 16846250187) (lf 103358120001574) (lf 16846250187) (lf 16846250187)) (lf 3342661)) (node (node (lf 14161436819) (lf 1116988373152940076) (lf 14161436819) (lf 14161436819)) (node (lf 516143) (lf 118756651819020) (lf 516143) (lf 516143)) (node (lf 138555110105316) (lf 108858631045176) (lf 138555110105316) (lf 138555110105316)) (lf 3219847)) (node (node (lf 10537361555) (lf 819750794927980590) (lf 10537361555) (lf 10537361555)) (node (lf 12322848423038629232654) (lf 76972793364488) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 139105067245757) (lf 129756868477032) (lf 139105067245757) (lf 139105067245757)) (lf 1134992876326060048)) (node (node (lf 1319069) (lf 138546787287092) (lf 1319069) (lf 1319069)) (node (lf 1567303803656110108) (lf 765688909446594572) (lf 1567303803656110108) (lf 1567303803656110108)) (lf 3326221) (lf 702645112269930520))) (node (node (node (lf 13624369291) (lf 783712100559470620) (lf 13624369291) (lf 13624369291)) (node (lf 66524816023577) (lf 138546787287112) (lf 66524816023577) (lf 66524816023577)) (node (lf 7584210991) (lf 909820588183715882) (lf 7584210991) (lf 7584210991)) (lf 3162451)) (node (node (lf 86321931657363) (lf 100063074762796) (lf 86321931657363) (lf 86321931657363)) (node (lf 614467) (lf 107758515421222) (lf 614467) (lf 614467)) (node (lf 9150697582724241866934) (lf 1099008059235991608) (lf 9150697582724241866934) (lf 9150697582724241866934)) (lf 13086867472)) (node (node (lf 51131384569877) (lf 1135002771931070510) (lf 51131384569877) (lf 51131384569877)) (node (lf 64327672045651) (lf 97860293378056) (lf 64327672045651) (lf 64327672045651)) (lf 1007727) (lf 95665028186128)) (node (node (lf 90068884532266470469812234) (lf 963870381587365942) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 1892581) (lf 882782498953134092) (lf 1892581) (lf 1892581)) (lf 3522841) (lf 6715398552731947221016))))) (node (node (node (node (node (lf 155653) (lf 783709905562746904) (lf 155653) (lf 155653)) (node (lf 128654538793098) (lf 1116992771199713334) (lf 128654538793098) (lf 128654538793098)) (node (lf 1990887) (lf 118756651892748) (lf 1990887) (lf 1990887)) (lf 3408159)) (node (node (lf 24740957888523) (lf 9150368772665060474908) (lf 24740957888523) (lf 24740957888523)) (node (lf 103916399648923) (lf 1117012562409111624) (lf 103916399648923) (lf 103916399648923)) (node (lf 131407344877742) (lf 1098971775351849002) (lf 131407344877742) (lf 131407344877742)) (lf 3424599)) (node (node (lf 85771907383428) (lf 102260219002924) (lf 85771907383428) (lf 85771907383428)) (node (lf 1728707) (lf 93464864456746) (lf 1728707) (lf 1728707)) (node (lf 13872528070710259515448) (lf 882808888037507132) (lf 13872528070710259515448) (lf 13872528070710259515448)) (lf 107214597963820)) (node (node (lf 85837127663780156267462668) (lf 963865983540953134) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 64327672045637) (lf 1098976173398310920) (lf 64327672045637) (lf 64327672045637)) (lf 2105595) (lf 105557411659792))) (node (node (node (lf 1409359877) (lf 819738700702728216) (lf 1409359877) (lf 1409359877)) (node (lf 1581231) (lf 1116994970222919738) (lf 1581231) (lf 1581231)) (node (lf 2007269) (lf 118757188370452) (lf 2007269) (lf 2007269)) (lf 3440943)) (node (node (lf 5301985295) (lf 837755297430192156) (lf 5301985295) (lf 5301985295)) (node (lf 33539064504365) (lf 117655261069396) (lf 33539064504365) (lf 33539064504365)) (node (lf 7718199347) (lf 97863514652722) (lf 7718199347) (lf 7718199347)) (lf 3309923)) (node (node (lf 14429642887) (lf 136347495497772) (lf 14429642887) (lf 14429642887)) (node (lf 117661100425350) (lf 1062957271447494724) (lf 117661100425350) (lf 117661100425350)) (node (lf 8389615675) (lf 972886384317087812) (lf 8389615675) (lf 8389615675)) (lf 13087146056)) (node (node (lf 270359) (lf 1135007169977434164) (lf 270359) (lf 270359)) (node (lf 1108004270018969750) (lf 103360267517960) (lf 1108004270018969750) (lf 1108004270018969750)) (lf 8657969217) (lf 1116998268757737488))) (node (node (node (lf 4765048839) (lf 83570400493592) (lf 4765048839) (lf 4765048839)) (node (lf 33538661834773) (lf 981890277923422272) (lf 33538661834773) (lf 33538661834773)) (node (lf 1925227) (lf 972892978165727252) (lf 1925227) (lf 1925227)) (lf 3408193)) (node (node (lf 5570207763) (lf 1134992876326518812) (lf 5570207763) (lf 5570207763)) (node (lf 106115557187741) (lf 129749620613128) (lf 106115557187741) (lf 106115557187741)) (node (lf 68727329169461) (lf 103361072824376) (lf 68727329169461) (lf 68727329169461)) (lf 3539313)) (node (node (lf 972865490711134356) (lf 136347495825452) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 1053962173196812426) (lf 129749620613212) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 68727329366109) (lf 118760544206918) (lf 68727329366109) (lf 68727329366109)) (lf 981868287690473488)) (node (node (lf 1564827) (lf 5637734452) (lf 1564827) (lf 1564827)) (node (lf 138003407790235) (lf 129749620686856) (lf 138003407790235) (lf 138003407790235)) (lf 3318163) (lf 1117012562409111568))) (node (node (node (lf 2885804043) (lf 85765396987932) (lf 2885804043) (lf 2885804043)) (node (lf 1107989974220161174) (lf 9298276011418640646208) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 62129722712109) (lf 882808885621522470) (lf 62129722712109) (lf 62129722712109)) (lf 3375433)) (node (node (lf 46731190509587) (lf 4832264236) (lf 46731190509587) (lf 46731190509587)) (node (lf 1581121) (lf 81370236108820) (lf 1581121) (lf 1581121)) (node (lf 7986896983) (lf 118761349333048) (lf 7986896983) (lf 7986896983)) (lf 3473789)) (node (node (lf 12550627467) (lf 837765193437495342) (lf 12550627467) (lf 12550627467)) (node (lf 102158438020456222141603906) (lf 891794094777597960) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (lf 139104664527037) (lf 4832198672)) (node (node (lf 352291) (lf 138546787516468) (lf 352291) (lf 352291)) (node (lf 778327) (lf 945832893065134092) (lf 778327) (lf 778327)) (lf 3490065) (lf 819738698689380376)))) (node (node (node (node (lf 77978150488493595035746308) (lf 837753097467363352) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 59926403964941) (lf 1116992771199762486) (lf 59926403964941) (lf 59926403964941)) (node (lf 1990851) (lf 1098955282677825548) (lf 1990851) (lf 1990851)) (lf 3522847)) (node (node (lf 9887580933094851559428) (lf 85766739230748) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 138001260109995) (lf 1135043453861691464) (lf 138001260109995) (lf 138001260109995)) (node (lf 13577380161132323242088) (lf 9002893906963499352106) (lf 13577380161132323242088) (lf 13577380161132323242088)) (lf 3490139)) (node (node (lf 3691192343) (lf 105557948629036) (lf 3691192343) (lf 3691192343)) (node (lf 11953940559313576148996) (lf 107758515421240) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 136905775554777) (lf 909830485801779260) (lf 136905775554777) (lf 136905775554777)) (lf 136352529055788)) (node (node (lf 103914386186381) (lf 963865985285799982) (lf 103914386186381) (lf 103914386186381)) (node (lf 1761367) (lf 111055640920072) (lf 1761367) (lf 1761367)) (lf 2056439) (lf 7516618768))) (node (node (node (lf 4630683653) (lf 837753098406936600) (lf 4630683653) (lf 4630683653)) (node (lf 63225878454323) (lf 102262098214970) (lf 63225878454323) (lf 63225878454323)) (node (lf 7047274567) (lf 1098959680723943444) (lf 7047274567) (lf 7047274567)) (lf 3162419)) (node (node (lf 9346855575561) (lf 9150449837458353291292) (lf 9346855575561) (lf 9346855575561)) (node (lf 68723570860077) (lf 1135043453861691476) (lf 68723570860077) (lf 68723570860077)) (node (lf 16443662547) (lf 846774593460338738) (lf 16443662547) (lf 16443662547)) (lf 3195245)) (node (node (lf 13745439023113) (lf 7516831788) (lf 13745439023113) (lf 13745439023113)) (node (lf 40136939708425) (lf 1062958370959122502) (lf 40136939708425) (lf 40136939708425)) (node (lf 16980599027) (lf 972892981386952772) (lf 16980599027) (lf 16980599027)) (lf 136352529055822)) (node (node (lf 221199) (lf 102260219002932) (lf 221199) (lf 221199)) (node (lf 136903762043033) (lf 118760409694216) (lf 136903762043033) (lf 136903762043033)) (lf 2105593) (lf 7516782608))) (node (node (node (lf 13745036271623) (lf 83570400542744) (lf 13745036271623) (lf 13745036271623)) (node (lf 64325524332597) (lf 105558754050112) (lf 64325524332597) (lf 64325524332597)) (node (lf 8255266891) (lf 118757188665364) (lf 8255266891) (lf 8255266891)) (lf 3522881)) (node (node (lf 10403094675) (lf 95661001654316) (lf 10403094675) (lf 10403094675)) (node (lf 105565801365660) (lf 801717705861644300) (lf 105565801365660) (lf 105565801365660)) (node (lf 112434676557187076642734132) (lf 945863679390810168) (lf 112434676557187076642734132) (lf 112434676557187076642734132)) (lf 3252619)) (node (node (lf 1269787) (lf 95662343880750) (lf 1269787) (lf 1269787)) (node (lf 15906463885) (lf 666609712007053320) (lf 15906463885) (lf 15906463885)) (node (lf 114852675792889672658419804) (lf 1098987168515031110) (lf 114852675792889672658419804) (lf 114852675792889672658419804)) (lf 85764859985936)) (node (node (lf 2214830097) (lf 5637783604) (lf 2214830097) (lf 2214830097)) (node (lf 137453651968154) (lf 7231790286609372577804) (lf 137453651968154) (lf 137453651968154)) (lf 3211529) (lf 702645107706527768))) (node (node (node (lf 9597722763) (lf 85766739165212) (lf 9597722763) (lf 9597722763)) (node (lf 66524279136309) (lf 7516831816) (lf 66524279136309) (lf 66524279136309)) (node (lf 13429734148749317144620) (lf 134148203970598) (lf 13429734148749317144620) (lf 13429734148749317144620)) (lf 3260747)) (node (node (lf 46731190509573) (lf 7516618796) (lf 46731190509573) (lf 46731190509573)) (node (lf 11806492703664705601568) (lf 891794096455729172) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 16712130775) (lf 129756868476984) (lf 16712130775) (lf 16712130775)) (lf 3383707)) (node (node (lf 1286173) (lf 9150422825756193669166) (lf 1286173) (lf 1286173)) (node (lf 120410953375891) (lf 3758407688) (lf 120410953375891) (lf 120410953375891)) (lf 1139548161054703804) (lf 7516553232)) (node (node (lf 10847144907794593103878) (lf 864791188845625398) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 17181638816) (lf 1062926485121597452) (lf 17181638816) (lf 17181638816)) (lf 3293461) (lf 83568521216024)))) (node (node (node (node (lf 1597573) (lf 83568521281560) (lf 1597573) (lf 1597573)) (node (lf 25841409253391) (lf 9298276005921082507318) (lf 25841409253391) (lf 25841409253391)) (node (lf 7852597349) (lf 765693304271880212) (lf 7852597349) (lf 7852597349)) (lf 3260711)) (node (node (lf 10537246853) (lf 85769423585308) (lf 10537246853) (lf 10537246853)) (node (lf 9224227824150620029082) (lf 138546787287118) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1657395039200706664) (lf 1062942977796407338) (lf 1657395039200706664) (lf 1657395039200706664)) (lf 3244381)) (node (node (lf 5838921751) (lf 105560632983596) (lf 5838921751) (lf 5838921751)) (node (lf 1630279) (lf 882808887433527356) (lf 1630279) (lf 1630279)) (node (lf 1153058410315284696) (lf 118759873118268) (lf 1153058410315284696) (lf 1153058410315284696)) (lf 107214598160438)) (node (node (lf 103914386137229) (lf 1135002771931398190) (lf 103914386137229) (lf 103914386137229)) (node (lf 119311441748167) (lf 6979780616) (lf 119311441748167) (lf 119311441748167)) (lf 2023615) (lf 100061195714576))) (node (node (node (lf 1220741) (lf 864774696171208728) (lf 1220741) (lf 1220741)) (node (lf 133603213631667) (lf 1116994970223018042) (lf 133603213631667) (lf 133603213631667)) (node (lf 16577781959) (lf 9002857866071852417044) (lf 16577781959) (lf 16577781959)) (lf 3424567)) (node (node (lf 1224988445433233416) (lf 85769423749148) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 68723839311925) (lf 1135043453861691504) (lf 68723839311925) (lf 68723839311925)) (node (lf 16846315731) (lf 9002893911361545863218) (lf 16846315731) (lf 16846315731)) (lf 3211631)) (node (node (lf 10330428900450345598996) (lf 119852807913516) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 1663051) (lf 111057654505546) (lf 1663051) (lf 1663051)) (node (lf 16846315739) (lf 118760409890884) (lf 16846315739) (lf 16846315739)) (lf 83566373568528)) (node (node (lf 778255) (lf 105558351282228) (lf 778255) (lf 778255)) (node (lf 51133398278219) (lf 118760543928328) (lf 51133398278219) (lf 51133398278219)) (lf 3187075) (lf 117653516173328))) (node (node (node (lf 9739988966106397196292) (lf 1134990677303263256) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 1499191) (lf 981890277923520576) (lf 1499191) (lf 1499191)) (node (lf 15906726059) (lf 93462246801446) (lf 15906726059) (lf 15906726059)) (lf 3227973)) (node (node (lf 14161207443) (lf 95662746484780) (lf 14161207443) (lf 14161207443)) (node (lf 532543) (lf 891789698409218060) (lf 532543) (lf 532543)) (node (lf 138555110105330) (lf 1062957271447273528) (lf 138555110105330) (lf 138555110105330)) (lf 3506553)) (node (node (lf 3959644179) (lf 1116988373152989230) (lf 3959644179) (lf 3959644179)) (node (lf 129755929673868) (lf 891789696731021320) (lf 129755929673868) (lf 129755929673868)) (node (lf 114852565098911132447113276) (lf 1098993765584699474) (lf 114852565098911132447113276) (lf 114852565098911132447113276)) (lf 85766739034128)) (node (node (lf 4362346513) (lf 138546787237940) (lf 4362346513) (lf 4362346513)) (node (lf 68725718605853) (lf 666609717644263436) (lf 68725718605853) (lf 68725718605853)) (lf 3244301) (lf 7084252369413516525592))) (node (node (node (lf 11476787339) (lf 85769423519772) (lf 11476787339) (lf 11476787339)) (node (lf 35737953542169) (lf 119852807913544) (lf 35737953542169) (lf 35737953542169)) (node (lf 138554371817700) (lf 9002812842170206535722) (lf 138554371817700) (lf 138554371817700)) (lf 3457359)) (node (node (lf 83418980840614172431630340) (lf 100060390408236) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 1153027620231151776) (lf 81370236551188) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 16577781975) (lf 134148203970616) (lf 16577781975) (lf 16577781975)) (lf 13086588944)) (node (node (lf 51129505521677) (lf 963865983540854830) (lf 51129505521677) (lf 51129505521677)) (node (lf 1089990970752647314) (lf 882798990016725000) (lf 1089990970752647314) (lf 1089990970752647314)) (lf 1056879) (lf 837765192095219728)) (node (node (lf 25841543503883) (lf 9150449851752004452406) (lf 25841543503883) (lf 25841543503883)) (node (lf 942187) (lf 7305793435686459179020) (lf 942187) (lf 942187)) (lf 3424537) (lf 1116976278525018136)))) (node (node (node (node (lf 1204363) (lf 1134990677303001112) (lf 1204363) (lf 1204363)) (node (lf 11745452175) (lf 9298023806540972556346) (lf 11745452175) (lf 11745452175)) (node (lf 7852564549) (lf 801722104512135188) (lf 7852564549) (lf 7852564549)) (lf 3309867)) (node (node (lf 3154255887) (lf 819740899725983772) (lf 3154255887) (lf 3154255887)) (node (lf 35738222026805) (lf 1135024762163740750) (lf 35738222026805) (lf 35738222026805)) (node (lf 7852679219) (lf 882803388063350834) (lf 7852679219) (lf 7852679219)) (lf 3514795)) (node (node (lf 14429659287) (lf 5637734444) (lf 14429659287) (lf 14429659287)) (node (lf 98531217785703672605851654) (lf 945863680263340100) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 2056315) (lf 1098981670956793916) (lf 2056315) (lf 2056315)) (lf 107215269199936)) (node (node (lf 846764701413228684) (lf 100060793061428) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 119311441649815) (lf 891816085010481160) (lf 119311441649815) (lf 119311441649815)) (lf 8658067569) (lf 1116994970222805008))) (node (node (node (lf 1006706695) (lf 9150449835259330035736) (lf 1006706695) (lf 1006706695)) (node (lf 133053390676114) (lf 1135009369001164858) (lf 133053390676114) (lf 133053390676114)) (node (lf 66528037642313) (lf 882786896999645204) (lf 66528037642313) (lf 66528037642313)) (lf 3506491)) (node (node (lf 1204243) (lf 963856087936253980) (lf 1204243) (lf 1204243)) (node (lf 33538661785629) (lf 4228317192) (lf 33538661785629) (lf 33538661785629)) (node (lf 68727597867123) (lf 909830483788398648) (lf 68727597867123) (lf 68727597867123)) (lf 3441009)) (node (node (lf 119307280507029) (lf 117655261069356) (lf 119307280507029) (lf 119307280507029)) (node (lf 12175328519691862294538) (lf 1062964968028889170) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 9298289549712696230074) (lf 107759119597636) (lf 9298289549712696230074) (lf 9298289549712696230074)) (lf 83567715745808)) (node (node (lf 1319055) (lf 105560632983604) (lf 1319055) (lf 1319055)) (node (lf 104576584825608357357895706) (lf 14496366600) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 3252619) (lf 7516880912))) (node (node (node (lf 9740205143287027277828) (lf 1116976278525575192) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 93696104730989123407757334) (lf 9150548936441364922432) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 16846250155) (lf 14495973414) (lf 16846250155) (lf 16846250155)) (lf 3162439)) (node (node (lf 7748434236364146507923) (lf 1135002771930857516) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1581247) (lf 76972190040076) (lf 1581247) (lf 1581247)) (node (lf 2023543) (lf 1098987168514752568) (lf 2023543) (lf 2023543)) (lf 3375485)) (node (node (lf 10537361547) (lf 819750797209681966) (lf 10537361547) (lf 10537361547)) (node (lf 12322920488879339945998) (lf 801722100888010760) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 139105067180221) (lf 1099008065946943596) (lf 139105067180221) (lf 139105067180221)) (lf 95660598984720)) (node (node (lf 12953329817) (lf 117655261069364) (lf 12953329817) (lf 12953329817)) (node (lf 1567320846287716380) (lf 801717703244398604) (lf 1567320846287716380) (lf 1567320846287716380)) (lf 3375377) (lf 9150287705672744402968))) (node (node (node (lf 13624500363) (lf 6862972507520915324956) (lf 13624500363) (lf 13624500363)) (node (lf 1531963) (lf 117655261069384) (lf 1531963) (lf 1531963)) (node (lf 7449731119) (lf 118758664765482) (lf 7449731119) (lf 7449731119)) (lf 3227987)) (node (node (lf 86321931657349) (lf 1116992771199516716) (lf 86321931657349) (lf 86321931657349)) (node (lf 680003) (lf 6376095782) (lf 680003) (lf 680003)) (node (lf 2039929) (lf 7305793462074738245692) (lf 2039929) (lf 2039929)) (lf 117660831105040)) (node (node (lf 51131384569869) (lf 95663149400110) (lf 51131384569869) (lf 51131384569869)) (node (lf 51132995624981) (lf 846774590507466760) (lf 51132995624981) (lf 51132995624981)) (lf 1007711) (lf 1116988373152940048)) (node (node (lf 90068884532267569981440010) (lf 100063074910262) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1925349) (lf 882782499758440460) (lf 1925349) (lf 1925349)) (lf 3391773) (lf 6862972505321892069400))))) (node (node (node (node (node (lf 90119) (lf 9150368770466037219352) (lf 90119) (lf 90119)) (node (lf 128655344099466) (lf 1135007169977630774) (lf 128655344099466) (lf 128655344099466)) (node (lf 1892547) (lf 1098997065730392076) (lf 1892547) (lf 1892547)) (lf 3440927)) (node (node (lf 15944059559941) (lf 819740897712701468) (lf 15944059559941) (lf 15944059559941)) (node (lf 103916399583387) (lf 1135026961187029064) (lf 103916399583387) (lf 103916399583387)) (node (lf 62129856946281) (lf 7231970447087142141994) (lf 62129856946281) (lf 62129856946281)) (lf 3473751)) (node (node (lf 85772108734596) (lf 102262098051116) (lf 85772108734596) (lf 85772108734596)) (node (lf 1613893) (lf 1062942977796333610) (lf 1613893) (lf 1613893)) (node (lf 13872496543863466164280) (lf 8707746011679214305340) (lf 13872496543863466164280) (lf 13872496543863466164280)) (lf 107215269134380)) (node (node (lf 85837127663781805736230924) (lf 95665028497454) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 51132995510293) (lf 103358120001544) (lf 51132995510293) (lf 51132995510293)) (lf 2105591) (lf 4832264208))) (node (node (node (lf 4630585349) (lf 819738702581776408) (lf 4630585349) (lf 4630585349)) (node (lf 1573038) (lf 1135009369000837178) (lf 1573038) (lf 1573038)) (node (lf 1876165) (lf 81370034929684) (lf 1876165) (lf 1876165)) (lf 3457327)) (node (node (lf 11745222795) (lf 837755298235498524) (lf 11745222795) (lf 11745222795)) (node (lf 33539064504349) (lf 119854284357716) (lf 33539064504349) (lf 33539064504349)) (node (lf 111830139851395719213236274) (lf 1062947375842525234) (lf 111830139851395719213236274) (lf 111830139851395719213236274)) (lf 3178857)) (node (node (lf 14429905047) (lf 138546787188780) (lf 14429905047) (lf 14429905047)) (node (lf 126457193447558) (lf 1098986069003329604) (lf 126457193447558) (lf 126457193447558)) (node (lf 8255332443) (lf 891820484533469252) (lf 8255332443) (lf 8255332443)) (lf 136352529055816)) (node (node (lf 270351) (lf 864793387331960884) (lf 270351) (lf 270351)) (node (lf 1108003719927611542) (lf 103361072824328) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 17249050873) (lf 1135012667535654928))) (node (node (node (lf 13355835527) (lf 1116976278525247512) (lf 13355835527) (lf 13355835527)) (node (lf 64325524299827) (lf 105560633049152) (lf 64325524299827) (lf 64325524299827)) (node (lf 7449976939) (lf 945837291782946836) (lf 7449976939) (lf 7449976939)) (lf 3440961)) (node (node (lf 3422773267) (lf 1116978477548830748) (lf 3422773267) (lf 3422773267)) (node (lf 139101174472891) (lf 134148203995144) (lf 139101174472891) (lf 139101174472891)) (node (lf 112434676557187077582258228) (lf 1062952873400696888) (lf 112434676557187077582258228) (lf 112434676557187077582258228)) (lf 3539315)) (node (node (lf 118757524684948) (lf 138546787516460) (lf 118757524684948) (lf 118757524684948)) (node (lf 1663173) (lf 129749620686943) (lf 1663173) (lf 1663173)) (node (lf 68727329366077) (lf 108858631225414) (lf 68727329366077) (lf 68727329366077)) (lf 83570400100368)) (node (node (lf 1237135) (lf 7516782644) (lf 1237135) (lf 1237135)) (node (lf 137453652033738) (lf 134148204068872) (lf 137453652033738) (lf 137453652033738)) (lf 3326211) (lf 136347495825424))) (node (node (node (lf 2885902347) (lf 819740897712635932) (lf 2885902347) (lf 2885902347)) (node (lf 135252682399894) (lf 5637783624) (lf 135252682399894) (lf 135252682399894)) (node (lf 68727060930661) (lf 118759872757798) (lf 68727060930661) (lf 68727060930661)) (lf 3162443)) (node (node (lf 29139004497941) (lf 5234917420) (lf 29139004497941) (lf 29139004497941)) (node (lf 11806208975238779568160) (lf 81368088772628) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 7986667575) (lf 115454895603768) (lf 7986667575) (lf 7986667575)) (lf 3506557)) (node (node (lf 14698111115) (lf 837765193840148526) (lf 14698111115) (lf 14698111115)) (node (lf 102157552558725185994768402) (lf 81370034634760) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (lf 1153060609606975724) (lf 5234851856)) (node (node (lf 417827) (lf 1135043453861691444) (lf 417827) (lf 417827)) (node (lf 778319) (lf 118756651499532) (lf 778319) (lf 778319)) (lf 3522833) (lf 864774695634173976)))) (node (node (node (node (lf 1106053) (lf 864774695634239512) (lf 1106053) (lf 1106053)) (node (lf 59927477723149) (lf 1135007169977679926) (lf 59927477723149) (lf 59927477723149)) (node (lf 1089999768121016514) (lf 81367618863124) (lf 1089999768121016514) (lf 1089999768121016514)) (lf 3162407)) (node (node (lf 9887652990688889487364) (lf 85767141883932) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 138001260044443) (lf 117653516222542) (lf 138001260044443) (lf 138001260044443)) (node (lf 1657386792662171752) (lf 891806191687614506) (lf 1657386792662171752) (lf 1657386792662171752)) (lf 3539291)) (node (node (lf 5838675991) (lf 105558351282220) (lf 5838675991) (lf 5838675991)) (node (lf 97926681115941660810297348) (lf 14496030776) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 141303956283609) (lf 945859282015502396) (lf 141303956283609) (lf 141303956283609)) (lf 4832264227)) (node (node (lf 88521223348365) (lf 9150548926545760272430) (lf 88521223348365) (lf 88521223348365)) (node (lf 12617996332616565440534) (lf 115454224302088) (lf 12617996332616565440534) (lf 12617996332616565440534)) (lf 2056431) (lf 136347495333904))) (node (node (node (lf 10000375941) (lf 837753099212242968) (lf 10000375941) (lf 10000375941)) (node (lf 63225878470707) (lf 1116994970222968890) (lf 63225878470707) (lf 63225878470707)) (node (lf 7047274535) (lf 7231970434992514236436) (lf 7047274535) (lf 7047274535)) (lf 3326259)) (node (node (lf 18143082815497) (lf 9298023790048298139676) (lf 18143082815497) (lf 18143082815497)) (node (lf 68723570860061) (lf 1117010363386036310) (lf 68723570860061) (lf 68723570860061)) (node (lf 16443662515) (lf 9002857882564526833714) (lf 16443662515) (lf 16443662515)) (lf 3244397)) (node (node (lf 31337759301641) (lf 136347495546924) (lf 31337759301641) (lf 31337759301641)) (node (lf 57729259986953) (lf 945866978798223434) (lf 57729259986953) (lf 57729259986953)) (node (lf 16980599019) (lf 945863680062013508) (lf 16980599019) (lf 16980599019)) (lf 1117010368419266646)) (node (node (lf 778267) (lf 1116994970222805044) (lf 778267) (lf 778267)) (node (lf 16711884953) (lf 107758314094600) (lf 16711884953) (lf 16711884953)) (lf 17249018049) (lf 136347495497744))) (node (node (node (lf 40133315338247) (lf 1116976278525296664) (lf 40133315338247) (lf 40133315338247)) (node (lf 64325255864341) (lf 963875879145553984) (lf 64325255864341) (lf 64325255864341)) (node (lf 7181262891) (lf 81370840530964) (lf 7181262891) (lf 7181262891)) (lf 3547567)) (node (node (lf 12013707411) (lf 819750793317302316) (lf 12013707411) (lf 12013707411)) (node (lf 138551351550138) (lf 76970042261516) (lf 138551351550138) (lf 138551351550138)) (node (lf 139104933028083) (lf 118760409694264) (lf 139104933028083) (lf 139104933028083)) (lf 3375481)) (node (node (lf 1946378259) (lf 95662746533934) (lf 1946378259) (lf 1946378259)) (node (lf 1941701) (lf 76969572139016) (lf 1941701) (lf 1941701)) (node (lf 114852675792889672658419772) (lf 118761349414994) (lf 114852675792889672658419772) (lf 114852675792889672658419772)) (lf 783712100156669968)) (node (node (lf 4362346525) (lf 117653516173364) (lf 4362346525) (lf 4362346525)) (node (lf 1126020317460381850) (lf 7305577262904345001996) (lf 1126020317460381850) (lf 1126020317460381850)) (lf 3293449) (lf 6420169582758764707864))) (node (node (node (lf 10403029131) (lf 85767141818396) (lf 10403029131) (lf 10403029131)) (node (lf 35737953558553) (lf 136347495546952) (lf 35737953558553) (lf 35737953558553)) (node (lf 13429788191944845590572) (lf 129749620686886) (lf 13429788191944845590572) (lf 13429788191944845590572)) (lf 3293515)) (node (node (lf 46732801187861) (lf 136347495333932) (lf 46732801187861) (lf 46732801187861)) (node (lf 11806492703664705568800) (lf 909808494965243924) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 16712130743) (lf 134154915053624) (lf 16712130743) (lf 16712130743)) (lf 3408255)) (node (node (lf 15944730714125) (lf 9297996778346138517550) (lf 15944730714125) (lf 15944730714125)) (node (lf 1089990970954113218) (lf 103358119854088) (lf 1089990970954113218) (lf 1089990970954113218)) (lf 1153060609204256956) (lf 136347495268368)) (node (node (lf 10847144912192639614982) (lf 864791189248278582) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 843877) (lf 1098955282677432332) (lf 843877) (lf 843877)) (lf 3326229) (lf 963853888912719896)))) (node (node (node (node (lf 1138823) (lf 963853888912785432) (lf 1138823) (lf 1138823)) (node (lf 61026049777679) (lf 864793387868880954) (lf 61026049777679) (lf 61026049777679)) (node (lf 7047258181) (lf 801722101290909716) (lf 7047258181) (lf 7047258181)) (lf 3309863)) (node (node (lf 85771370446980) (lf 1116978477548339228) (lf 85771370446980) (lf 85771370446980)) (node (lf 9224227824150619963546) (lf 981902372551442510) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1990771) (lf 1098971775352242218) (lf 1990771) (lf 1990771)) (lf 3277149)) (node (node (lf 10268893331) (lf 1116998268757737516) (lf 10268893331) (lf 10268893331)) (node (lf 47834058006599) (lf 103361072848956) (lf 47834058006599) (lf 47834058006599)) (node (lf 136905708437720) (lf 1062968271932588092) (lf 136905708437720) (lf 136905708437720)) (lf 1116999922186387510)) (node (node (lf 6936696433977169445004) (lf 9298276001523035996206) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 135804250415315) (lf 129749620293640) (lf 135804250415315) (lf 135804250415315)) (lf 1958079) (lf 1116992771199516688))) (node (node (node (lf 13221666949) (lf 864774696573861912) (lf 13221666949) (lf 13221666949)) (node (lf 102266796662930) (lf 1135009369000935482) (lf 102266796662930) (lf 102266796662930)) (node (lf 135255904018630) (lf 7305793440084505690132) (lf 135255904018630) (lf 135255904018630)) (lf 3359035)) (node (node (lf 1224996691971784716) (lf 1116978477548503068) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 35738221912093) (lf 76970041901064) (lf 35738221912093) (lf 35738221912093)) (node (lf 16846315699) (lf 891810589734125618) (lf 16846315699) (lf 16846315699)) (lf 3285391)) (node (node (lf 10330428896601853558792) (lf 7516880940) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 12175328519692063694914) (lf 1062960569982378058) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 16846315707) (lf 118760409989188) (lf 16846315707) (lf 16846315707)) (lf 819738698689216528)) (node (node (lf 86441664369572614215221262) (lf 105558753935412) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 67626206978123) (lf 108857825738760) (lf 67626206978123) (lf 67626206978123)) (lf 3195139) (lf 119852807864336))) (node (node (node (lf 9740205138888510980100) (lf 963853890657894424) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 31339772796967) (lf 105560633147456) (lf 31339772796967) (lf 31339772796967)) (node (lf 16040943819) (lf 97860293378086) (lf 16040943819) (lf 16040943819)) (lf 3260741)) (node (node (lf 12013756563) (lf 95663149137964) (lf 12013756563) (lf 12013756563)) (node (lf 516155) (lf 909804096918732812) (lf 516155) (lf 516155)) (node (lf 136355885498596) (lf 1098986069003108408) (lf 136355885498596) (lf 136355885498596)) (lf 3539321)) (node (node (lf 6107127827) (lf 1135002771930906670) (lf 6107127827) (lf 6107127827)) (node (lf 61028197556295) (lf 118756651139080) (lf 61028197556295) (lf 61028197556295)) (node (lf 114852675792886373586534460) (lf 1098993765584797778) (lf 114852675792886373586534460) (lf 114852675792886373586534460)) (lf 85767544340496)) (node (node (lf 10805813401) (lf 119852807913524) (lf 10805813401) (lf 10805813401)) (node (lf 68725718556701) (lf 76969572352012) (lf 68725718556701) (lf 68725718556701)) (lf 3260685) (lf 702645109585575960))) (node (node (node (lf 13624270987) (lf 1116978477548273692) (lf 13624270987) (lf 13624270987)) (node (lf 66524816023605) (lf 7516880968) (lf 66524816023605) (lf 66524816023605)) (node (lf 1957999) (lf 846770192461004842) (lf 1957999) (lf 1957999)) (lf 3490127)) (node (node (lf 83418980840616371454885892) (lf 100061195714604) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 565315) (lf 81370840555540) (lf 565315) (lf 565315)) (node (lf 16577781943) (lf 129749620686904) (lf 16577781943) (lf 16577781943)) (lf 107215269134352)) (node (node (lf 33537050976269) (lf 95665028399150) (lf 33537050976269) (lf 33537050976269)) (node (lf 8929206034056095482002) (lf 891806189405683720) (lf 8929206034056095482002) (lf 8929206034056095482002)) (lf 1056863) (lf 95662343831568)) (node (node (lf 58827026571307) (lf 9298023804341949300790) (lf 58827026571307) (lf 58827026571307)) (node (lf 942115) (lf 7748515293456293724172) (lf 942115) (lf 942115)) (lf 3473689) (lf 1134990677302935576)))) (node (node (node (node (lf 873778601320824964) (lf 7084369463003828371480) (lf 873778601320824964) (lf 873778601320824964)) (node (lf 16040452267) (lf 102259816464442) (lf 16040452267) (lf 16040452267)) (node (lf 16443613413) (lf 846758097833099284) (lf 16443613413) (lf 16443613413)) (lf 3391789)) (node (node (lf 5301739535) (lf 9150404801462079504412) (lf 5301739535) (lf 5301739535)) (node (lf 35738222026797) (lf 136347495825486) (lf 35738222026797) (lf 35738222026797)) (node (lf 7986896979) (lf 909824986230226994) (lf 7986896979) (lf 7986896979)) (lf 3162467)) (node (node (lf 12282159251) (lf 117653516124204) (lf 12282159251) (lf 12282159251)) (node (lf 98531217821732469624815622) (lf 118760409915460) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 8389615731) (lf 1062952873401057340) (lf 8389615731) (lf 8389615731)) (lf 107215269249088)) (node (node (lf 846763051944411276) (lf 100061195714612) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 135804250415255) (lf 909830483788398600) (lf 135804250415255) (lf 135804250415255)) (lf 8658067521) (lf 105557948629008))) (node (node (node (lf 2617319431) (lf 9298023787849274884120) (lf 2617319431) (lf 2617319431)) (node (lf 1089973376620322962) (lf 9298276008120105762874) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 13282196226605860044900) (lf 882786897804951572) (lf 13282196226605860044900) (lf 13282196226605860044900)) (lf 3522875)) (node (node (lf 1543675923) (lf 981870486714220572) (lf 1543675923) (lf 1543675923)) (node (lf 68723570810925) (lf 107758515421192) (lf 68723570810925) (lf 68723570810925)) (node (lf 68727597867093) (lf 945859281344233528) (lf 68727597867093) (lf 68727597867093)) (lf 3457393)) (node (node (lf 119307817394325) (lf 1117010363385823276) (lf 119307817394325) (lf 119307817394325)) (node (lf 99740291233317385788735498) (lf 14496292956) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 2072701) (lf 1098986069003305028) (lf 2072701) (lf 2072701)) (lf 83568118398992)) (node (node (lf 1564833) (lf 1116998268757737524) (lf 1564833) (lf 1564833)) (node (lf 138003407855819) (lf 129756868476936) (lf 138003407855819) (lf 138003407855819)) (lf 3260675) (lf 136347495596048))) (node (node (node (lf 1138699) (lf 1134990677303492632) (lf 1138699) (lf 1138699)) (node (lf 135801968418967) (lf 9150566950839874437184) (lf 135801968418967) (lf 135801968418967)) (node (lf 15772246187) (lf 6174474278) (lf 15772246187) (lf 15772246187)) (lf 3211591)) (node (node (lf 1220629) (lf 100059182432300) (lf 1220629) (lf 1220629)) (node (lf 1564859) (lf 76972794044428) (lf 1564859) (lf 1564859)) (node (lf 8121147507) (lf 118760812396600) (lf 8121147507) (lf 8121147507)) (lf 3391869)) (node (node (lf 12550643867) (lf 9150404811357684154414) (lf 12550643867) (lf 12550643867)) (node (lf 12322920488879339913230) (lf 81367618715656) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 141304224719085) (lf 134148204068956) (lf 141304224719085) (lf 141304224719085)) (lf 3490021392)) (node (node (lf 1319065) (lf 1135024762163740724) (lf 1319065) (lf 1319065)) (node (lf 12839492372788973043740) (lf 846753699786588172) (lf 12839492372788973043740) (lf 12839492372788973043740)) (lf 3408145) (lf 9297861658262689251352))) (node (node (node (lf 1155085) (lf 783712101901647900) (lf 1155085) (lf 1155085)) (node (lf 94905178124558541550665754) (lf 1117010363385823304) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 110620845065368920025317422) (lf 93464662835242) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 3277139)) (node (node (lf 702645114753925252) (lf 864793387331960876) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 1614019) (lf 129749620351014) (lf 1614019) (lf 1614019)) (node (lf 66528306077753) (lf 7748515319844572790844) (lf 66528306077753) (lf 66528306077753)) (lf 136352529055760)) (node (node (lf 85835946946058649289785356) (lf 95665028448302) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 64327135158341) (lf 882803388063301640) (lf 64327135158341) (lf 64327135158341)) (lf 974959) (lf 1135002771930857488)) (node (node (lf 102816082649227) (lf 1116992771199664182) (lf 102816082649227) (lf 102816082649227)) (node (lf 1990885) (lf 891789699013197836) (lf 1990885) (lf 1990885)) (lf 3473693) (lf 783709902878392344))))) (node (node (node (node (node (lf 155655) (lf 9297942723055982067736) (lf 155655) (lf 155655)) (node (lf 33538124898317) (lf 981884780365381686) (lf 33538124898317) (lf 33538124898317)) (node (lf 1990891) (lf 76972794019852) (lf 1990891) (lf 1990891)) (lf 3473695)) (node (node (lf 24740152582149) (lf 837755296490618908) (lf 24740152582149) (lf 24740152582149)) (node (lf 138001394393259) (lf 136347495825480) (lf 138001394393259) (lf 138001394393259)) (node (lf 70926084186217) (lf 7305793452179133595690) (lf 70926084186217) (lf 70926084186217)) (lf 3391835)) (node (node (lf 1237015) (lf 1116994970222805036) (lf 1237015) (lf 1237015)) (node (lf 11953940565910847266882) (lf 97860763189298) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 13872528070710259417144) (lf 9002893916859104002108) (lf 13872528070710259417144) (lf 13872528070710259417144)) (lf 13086818348)) (node (node (lf 86322065875085) (lf 1116988373153251374) (lf 86322065875085) (lf 86322065875085)) (node (lf 64327672045589) (lf 107756703383560) (lf 64327672045589) (lf 64327672045589)) (lf 2105583) (lf 5234917392))) (node (node (node (lf 1409392645) (lf 9150404799263056248856) (lf 1409392645) (lf 1409392645)) (node (lf 1466419) (lf 102260219166778) (lf 1466419) (lf 1466419)) (node (lf 1892455) (lf 81370840236052) (lf 1892455) (lf 1892455)) (lf 3506479)) (node (node (lf 11745222791) (lf 864776895194464284) (lf 11745222791) (lf 11745222791)) (node (lf 68723570860085) (lf 136347495825492) (lf 68723570860085) (lf 68723570860085)) (node (lf 16577896691) (lf 1098976173398360114) (lf 16577896691) (lf 16577896691)) (lf 3211625)) (node (node (lf 7896026202252887867526) (lf 5637783596) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1035945575395639430) (lf 909835982755938374) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 8255332411) (lf 8707755023276515573828) (lf 8255332411) (lf 8255332411)) (lf 138546787188771)) (node (node (lf 778273) (lf 102259413696564) (lf 778273) (lf 778273)) (node (lf 16711885015) (lf 1062952873400696840) (lf 16711885015) (lf 16711885015)) (lf 2105597) (lf 5235081232))) (node (node (node (lf 13355901063) (lf 1134990677303164952) (lf 13355901063) (lf 13355901063)) (node (lf 64324987412501) (lf 1116998268757803072) (lf 64324987412501) (lf 64324987412501)) (node (lf 7315742795) (lf 945837292588253204) (lf 7315742795) (lf 7315742795)) (lf 3473729)) (node (node (lf 5570453523) (lf 1134992876326748188) (lf 5570453523) (lf 5570453523)) (node (lf 139100906021021) (lf 666609717040283660) (lf 139100906021021) (lf 139100906021021)) (node (lf 112434528969722038816768052) (lf 1098981670956531768) (lf 112434528969722038816768052) (lf 112434528969722038816768052)) (lf 3277173)) (node (node (lf 118757994471574) (lf 1135043453861691436) (lf 118757994471574) (lf 118757994471574)) (node (lf 1941707) (lf 134148204068959) (lf 1941707) (lf 1941707)) (node (lf 68727329235005) (lf 1098987168514932806) (lf 68727329235005) (lf 68727329235005)) (lf 1116976278524854288)) (node (node (lf 855771900466610318) (lf 136347495497780) (lf 855771900466610318) (lf 855771900466610318)) (node (lf 120410617757850) (lf 1099008059235991560) (lf 120410617757850) (lf 120410617757850)) (lf 3350935) (lf 138546787516432))) (node (node (node (lf 5033385995) (lf 837755296490553372) (lf 5033385995) (lf 5033385995)) (node (lf 35737953558581) (lf 117653516173384) (lf 35737953558581) (lf 35737953558581)) (node (lf 68727060930605) (lf 103361072824358) (lf 68727060930605) (lf 68727060930605)) (lf 3195211)) (node (node (lf 46731190542357) (lf 5637570604) (lf 46731190542357) (lf 46731190542357)) (node (lf 11806492703664705601592) (lf 81370236256276) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 16712130803) (lf 14496268344) (lf 16712130803) (lf 16712130803)) (lf 3539325)) (node (node (lf 14698373275) (lf 7896044228741662457902) (lf 14698373275) (lf 14698373275)) (node (lf 102158438020455122562727954) (lf 81370839941128) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (lf 1153060609606975676) (lf 5637505040)) (node (node (lf 1867908) (lf 837769591484006454) (lf 1867908) (lf 1867908)) (node (lf 2105561) (lf 76971988418572) (lf 2105561) (lf 2105561)) (lf 3178773) (lf 83567715909656)))) (node (node (node (node (lf 1138821) (lf 83567715975192) (lf 1138821) (lf 1138821)) (node (lf 1351139265865949226) (lf 963870383332311094) (lf 1351139265865949226) (lf 1351139265865949226)) (node (lf 1876069) (lf 846758097832951828) (lf 1876069) (lf 1876069)) (lf 3211559)) (node (node (lf 9887652997285959254020) (lf 85767544537116) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 7010609527555859234970) (lf 7516880974) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1657395039200723052) (lf 9002902914162754109482) (lf 1657395039200723052) (lf 1657395039200723052)) (lf 3178845)) (node (node (lf 3691175955) (lf 105558753935404) (lf 3691175955) (lf 3691175955)) (node (lf 11953940565910645915652) (lf 6376095800) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1153058410315284696) (lf 945859282820808764) (lf 1153058410315284696) (lf 1153058410315284696)) (lf 4832387124)) (node (node (lf 103914654638229) (lf 9298122879135705120814) (lf 103914654638229) (lf 103914654638229)) (node (lf 12618104422856248672278) (lf 14495973384) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 2056383) (lf 138546787024912))) (node (node (node (lf 1155205) (lf 837753101091291160) (lf 1155205) (lf 1155205)) (node (lf 92487031301390908245950482) (lf 1135009369000886330) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 6912794663) (lf 7748479269057321205780) (lf 6912794663) (lf 6912794663)) (lf 3424565)) (node (node (lf 10035172900632860393480) (lf 85767142047772) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 35738221977645) (lf 1135024762163953750) (lf 35738221977645) (lf 35738221977645)) (node (lf 16577880275) (lf 7305793456577180106802) (lf 16577880275) (lf 16577880275)) (lf 3260781)) (node (node (lf 31337759285257) (lf 138546787237932) (lf 31337759285257) (lf 31337759285257)) (node (lf 57729259970569) (lf 118760812568650) (lf 57729259970569) (lf 57729259970569)) (node (lf 16980599003) (lf 945863680867319876) (lf 16980599003) (lf 16980599003)) (lf 702645106632753168)) (node (node (lf 188431) (lf 1135009369000722484) (lf 188431) (lf 188431)) (node (lf 136354006220952) (lf 1062957271447273480) (lf 136354006220952) (lf 136354006220952)) (lf 2105537) (lf 138546787188752))) (node (node (node (lf 13745036271621) (lf 83570400591896) (lf 13745036271621) (lf 13745036271621)) (node (lf 64325524299797) (lf 1116998268757852224) (lf 64325524299797) (lf 64325524299797)) (node (lf 16040960235) (lf 1098959680724238356) (lf 16040960235) (lf 16040960235)) (lf 3178821)) (node (node (lf 14161191059) (lf 837765192095219756) (lf 14161191059) (lf 14161191059)) (node (lf 138551150198940) (lf 846753702135431180) (lf 138551150198940) (lf 138551150198940)) (node (lf 139104933028069) (lf 107758314094648) (lf 139104933028069) (lf 139104933028069)) (lf 3424633)) (node (node (lf 3959660571) (lf 95663149187118) (lf 3959660571) (lf 3959660571)) (node (lf 1613965) (lf 846753699786227720) (lf 1613965) (lf 1613965)) (node (lf 114852675792889672658288700) (lf 1098997070428012626) (lf 114852675792889672658288700) (lf 114852675792889672658288700)) (lf 85765396856848)) (node (node (lf 2214797329) (lf 7516831796) (lf 2214797329) (lf 2214797329)) (node (lf 68725718605909) (lf 972858892767887372) (lf 68725718605909) (lf 68725718605909)) (lf 3326217) (lf 702645108243398680))) (node (node (node (lf 11476770955) (lf 85767544471580) (lf 11476770955) (lf 11476770955)) (node (lf 66524816023607) (lf 138546787237960) (lf 66524816023607) (lf 66524816023607)) (node (lf 16980484331) (lf 1099008059235991590) (lf 16980484331) (lf 16980484331)) (lf 3359055)) (node (node (lf 83418980732527781374738436) (lf 138546787024940) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 12953559201) (lf 945837291984273428) (lf 12953559201) (lf 12953559201)) (node (lf 16577880279) (lf 6980075576) (lf 16577880279) (lf 16577880279)) (lf 3473791)) (node (node (lf 51129237069845) (lf 864786791604420654) (lf 51129237069845) (lf 51129237069845)) (node (lf 981902380672499858) (lf 93462246801416) (lf 981902380672499858) (lf 981902380672499858)) (lf 1056891) (lf 138546786959376)) (node (node (lf 1400875) (lf 864791189650931766) (lf 1400875) (lf 1400875)) (node (lf 876645) (lf 7231970430594467725324) (lf 876645) (lf 876645)) (lf 3375385) (lf 981868287690637336)))) (node (node (node (node (lf 1204359) (lf 83570400329752) (lf 1204359) (lf 1204359)) (node (lf 11142328850567594852366) (lf 864793388674187322) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 7852630117) (lf 6936777493816350752788) (lf 7852630117) (lf 7852630117)) (lf 3326247)) (node (node (lf 1171471) (lf 1134992876326256668) (lf 1171471) (lf 1171471)) (node (lf 9224227823600260169882) (lf 117655261069390) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 7986913395) (lf 9003074050948594499626) (lf 7986913395) (lf 7986913395)) (lf 3342685)) (node (node (lf 10268893319) (lf 1135012667535654956) (lf 10268893319) (lf 10268893319)) (node (lf 98531217821735768226848834) (lf 891820484734795844) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 140754200477912) (lf 1098997068951617596) (lf 140754200477912) (lf 140754200477912)) (lf 107214866595898)) (node (node (lf 720662262378037388) (lf 864791188308672564) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 119311441748119) (lf 134148203675656) (lf 119311441748119) (lf 119311441748119)) (lf 1153058960071049406) (lf 102259413696528))) (node (node (node (lf 1613957) (lf 864774696976515096) (lf 1613957) (lf 1613957)) (node (lf 133053390700723) (lf 963872582355566650) (lf 133053390700723) (lf 133053390700723)) (node (lf 66528037642343) (lf 7748515297854340235284) (lf 66528037642343) (lf 66528037642343)) (lf 3391803)) (node (node (lf 1224996691971784712) (lf 1134992876326420508) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 68723839311917) (lf 76972189384712) (lf 68723839311917) (lf 68723839311917)) (node (lf 16309182643) (lf 1098976173398753330) (lf 16309182643) (lf 16309182643)) (lf 3375473)) (node (node (lf 10330428900450345598984) (lf 136347495596076) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 12175256455500754599946) (lf 1098989367538212938) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 16846250203) (lf 1062968272469459012) (lf 16846250203) (lf 16846250203)) (lf 837753097467133968)) (node (node (lf 1319067) (lf 963875879145439284) (lf 1319067) (lf 1319067)) (node (lf 51133398212635) (lf 1062958370958917640) (lf 51133398212635) (lf 51133398212635)) (lf 3219847) (lf 136347495546896))) (node (node (node (lf 9740205143286557491204) (lf 9298122867041077215256) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 30239992635415) (lf 1116998268757901376) (lf 30239992635415) (lf 30239992635415)) (node (lf 16040943787) (lf 1098976173398310950) (lf 16040943787) (lf 16040943787)) (lf 3293509)) (node (node (lf 14161240211) (lf 963865983540641836) (lf 14161240211) (lf 14161240211)) (node (lf 516151) (lf 945832893937762316) (lf 516151) (lf 516151)) (node (lf 138554908754148) (lf 118760543928376) (lf 138554908754148) (lf 138554908754148)) (lf 3187075)) (node (node (lf 6107389979) (lf 819750794525327406) (lf 6107389979) (lf 6107389979)) (node (lf 43435743043599) (lf 76971988058120) (lf 43435743043599) (lf 43435743043599)) (node (lf 139105067245805) (lf 134154915053660) (lf 139105067245805) (lf 139105067245805)) (lf 85769423388688)) (node (node (lf 12953329821) (lf 7516880948) (lf 12953329821) (lf 12953329821)) (node (lf 1567320846287716436) (lf 765688906225369100) (lf 1567320846287716436) (lf 1567320846287716436)) (lf 3293453) (lf 702645110390882328))) (node (node (node (lf 11476885643) (lf 1134992876326191132) (lf 11476885643) (lf 11476885643)) (node (lf 66524279119897) (lf 136347495596104) (lf 66524279119897) (lf 66524279119897)) (node (lf 7584211023) (lf 882798990016839722) (lf 7584211023) (lf 7584211023)) (lf 3539279)) (node (node (lf 83418980840616371656237060) (lf 963870381587218476) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 581699) (lf 1062930883168428052) (lf 581699) (lf 581699)) (node (lf 16577650871) (lf 134148204068920) (lf 16577650871) (lf 16577650871)) (lf 13086818320)) (node (node (lf 51129237020685) (lf 1116988373153153070) (lf 51129237020685) (lf 51129237020685)) (node (lf 51132995625029) (lf 93465468026888) (lf 51132995625029) (lf 51132995625029)) (lf 1007735) (lf 95663149137936)) (node (node (lf 90068884478223274941366282) (lf 100061195862070) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 106994141370981130044981282) (lf 972885281047347212) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3490073) (lf 783709901536215064)))) (node (node (node (node (lf 1089541) (lf 819738699897421848) (lf 1089541) (lf 1089541)) (node (lf 16040452239) (lf 102260219117626) (lf 16040452239) (lf 16040452239)) (node (lf 1941733) (lf 882786895388934164) (lf 1941733) (lf 1941733)) (lf 3359023)) (node (node (lf 5301723147) (lf 9297978754052024352796) (lf 5301723147) (lf 5301723147)) (node (lf 35738222026781) (lf 138546787516494) (lf 35738222026781) (lf 35738222026781)) (node (lf 8255332435) (lf 118759201636402) (lf 8255332435) (lf 8255332435)) (lf 3195235)) (node (node (lf 14429642899) (lf 119852807815212) (lf 14429642899) (lf 14429642899)) (node (lf 98531217821735768159698950) (lf 107758515617860) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 8389615723) (lf 1098981670956892220) (lf 8389615723) (lf 8389615723)) (lf 963877535526600768)) (node (node (lf 846764701413179532) (lf 100063074762804) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 135804116066455) (lf 945859281344233480) (lf 135804116066455) (lf 135804116066455)) (lf 8658034801) (lf 105558753935376))) (node (node (node (lf 4764803079) (lf 83568521445400) (lf 4764803079) (lf 4764803079)) (node (lf 31339638579221) (lf 105558351347776) (lf 31339638579221) (lf 31339638579221)) (node (lf 13282160193960349040712) (lf 9002893894868871446548) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 3350935)) (node (node (lf 1812111379) (lf 85769423847452) (lf 1812111379) (lf 1812111379)) (node (lf 68723570810909) (lf 111057050353672) (lf 68723570810909) (lf 68723570810909)) (node (lf 68727597867061) (lf 118759872757816) (lf 68727597867061) (lf 68727597867061)) (lf 3482023)) (node (node (lf 87971199107220) (lf 119854284357676) (lf 87971199107220) (lf 87971199107220)) (node (lf 15772377291) (lf 129756868477023) (lf 15772377291) (lf 15772377291)) (node (lf 68727732084845) (lf 1062957271447568452) (lf 68727732084845) (lf 68727732084845)) (lf 83568521052176)) (node (node (lf 1269911) (lf 1135012667535654964) (lf 1269911) (lf 1269911)) (node (lf 120410684874907) (lf 6980075528) (lf 120410684874907) (lf 120410684874907)) (lf 3285391) (lf 138546787287056))) (node (node (node (lf 2885787659) (lf 9298275989428408090648) (lf 2885787659) (lf 2885787659)) (node (lf 104465887019158) (lf 1116998268758130752) (lf 104465887019158) (lf 104465887019158)) (node (lf 1941613) (lf 129749620293670) (lf 1941613) (lf 1941613)) (lf 3227975)) (node (node (lf 46730922074131) (lf 102258474123308) (lf 46730922074131) (lf 46730922074131)) (node (lf 1564855) (lf 1062926485121916940) (lf 1564855) (lf 1564855)) (node (lf 8121147479) (lf 111056849027128) (lf 8121147479) (lf 8121147479)) (lf 3416479)) (node (node (lf 14698127515) (lf 7084387489496965791790) (lf 14698127515) (lf 14698127515)) (node (lf 50033618231379) (lf 846758097832804360) (lf 50033618231379) (lf 50033618231379)) (node (lf 141304224719037) (lf 1099008059235991656) (lf 141304224719037) (lf 141304224719037)) (lf 100059182366736)) (node (node (lf 1581217) (lf 119854284357684) (lf 1581217) (lf 1581217)) (node (lf 1567320846287667228) (lf 882782497342423052) (lf 1567320846287667228) (lf 1567320846287667228)) (lf 3440913) (lf 783709901133545496))) (node (node (node (lf 15944059559947) (lf 783712102706954268) (lf 15944059559947) (lf 15944059559947)) (node (lf 94905178124558541550600218) (lf 1135024762163740744) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 16040943791) (lf 93465468141610) (lf 16040943791) (lf 16040943791)) (lf 3359063)) (node (node (lf 85772108734610) (lf 102259413696556) (lf 85772108734610) (lf 85772108734610)) (node (lf 1630403) (lf 93462716678186) (lf 1630403) (lf 1630403)) (node (lf 13872528070710259515496) (lf 972885284268572732) (lf 13872528070710259515496) (lf 13872528070710259515496)) (lf 95660598984739)) (node (node (lf 85837127663781805736280084) (lf 1116988373153202222) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 46734814781461) (lf 891810587452260360) (lf 46734814781461) (lf 46734814781461)) (lf 909407) (lf 100059182432272)) (node (node (lf 102266259726474) (lf 1135007169977581622) (lf 102266259726474) (lf 102266259726474)) (node (lf 1876163) (lf 945832893736435724) (lf 1876163) (lf 1876163)) (lf 3490077) (lf 783709903281045528))))))
set_option maxRecDepth 524288 in
private def p20644 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1a8e37685808d431bc42c0469f8dd21602252c6c5094911f6359847c87ef1a841fb469d8d3e0fda305c69d07ed182635183f6836b18240da46078c0e06d2302c60b0369171630281b48017171400545c18b82002a2dec5bd001516e62dc800a8b6b16d400545b18b62002a13ec2d504f909fe16a827e87730f841dc438f87c60e3a1c6c3e307190e461f1839086b30f941ac435d87ca0d7219bc2f9066d0cee17c833a866b0be419a436785f60d9a148c2dd0521376616e8dd89bbb0c0c6ee4d9b896e366a6c8c2f51b21183616a860c8b670bdc2d9422185c208821a1c3010685098616f826084cb0b7c132436d86060db214bc2dd052d0a3e16e828e86eb0c0c1ba436f86060dba12fc2df04bd0c9e17f8326864b0bfc192432185fe0c82191c2ff06450dce181837285e70b6c179426385be098a2f9c6d10be537c65ea8c5f0416314a301c603036937be015830c8c671b4431946c9898e0c3432b86c89bdb03040794deb843637a603982028bd717ac36440a5814e029400e430d85ea0c321b8c30306e1379e0e6829f029e05fa6f2c3811a59180632686009bc7055c294835f07710a46298829096cb0b7c08c825e8d9f1b443674b4b9bc62d940bc817b16952d965b2817516ad378e5af8b4f02ee2e8a6a9cc4f1a7a0dfc6a94de18b0a162c2b240f385ea00ac0798dbd06190dc625b80d906e10a4e16e82929bbf06dc0df813e9bbb033c1b9422f83ca08ba4a0c93d06be25026edc303019e0dc26ecc5310525360e18183708b9b1a642e6461f9b06187a6ebc09b04310a5616e82949bab0b7429882949ba705740cd4dd188ba01ec1024dcf8846079a6e6c4150881365e240847f08190c2617a83089a47078c02f81f8979f2f3c69a832d1a45350e1058d96979f0cbc1958d4293432f940978bce90330cbc20a830c901320744048819132e09e44d0481984da09c44de4809903a2064404826f1019372e08d83a09b9300a46e3c419061d365e20c844905ea078c02f802903f2365c18746578d32195a6e2c1b7037e051a6e1c42309a117ae34c85ea9b8300bc0f34dbf883a158c2684dbd8cb217b631f85ec9b771004201853a9b7303b40bf4db785b616bc0ef82f29b630f8c33786730dd61afc2ed8685016a068c1c84daf8b5215a26d6c47905b2026c10b4dab8dba1b7c35c4d9f88f2119c2474d9d8b3a0ba2315c52b0b4a165a0a4c6d70c5505160a281b90291366e06c837484b30b5c12c45198a3219426ccc0250615364e375861e8bf71b7c2fd4ced8236051a64fc4911847360c337452b8a5a14ac20646ad88aa120a353c1ab0169186629785688c1b14a40ab827c8b970b7429c8596833f12dc06c8238833b06740db819e8b770fdc6d7846c8b6f091c1c480c101e916ce21780430639146636c85ca881f00b40c98102807333a45c78425199a0cbc30c803919ba0be4207841f19d60c2c32985bb0d5a111c28c860d08d11466207842319da2e3c30c803919ba107c6758425199a0cbc17c830b0c9e16cc34e86510b6e1a9c62d81e1085a36b425d84408a2b14642c285148c1b364c20f8ceb171e1094666832f0c3200e466e82f9081e0c2c32785b30d3a18342118ced07fa308c62d8437007a07b46d68253093636ac11c8c9e9b27078462d4c23881e2e3c30c803919ba0be42128ccd065e0c2c32885b70d4e36742204619804a1094666403980720bd40384039807201c61a28ccc807301c41ff83fb0686108c6768d93171e0cbc30c86530b761a4c01c8c23068e0ec46738ced19d6150c1ee81771b2b0d245f240398762339c2118ced1b2601c45c7832f0c32194c2dd86930ca216dc2e5864f0b6619e401c80bb1b56033c1b38ce280732e3c2118ced07fe107c0198ceb003a150c01c83dd00ae05ac09480fc8c33103c1854071971e108c676840f084a33341978d951b32193c2d9869d0c32109466682f500e22f9403d8c7b1b36078c02e801b084633b42248db11b3e327a6dac54308d936ce32d864e9b630ff40fc827b047536be35486d70d3936b617c844707ed36ae24c849b19c6036464f4da982d603d26d3c095030e06340e34da5861611b46d1c6531b431b2c3564d979b2e18622dfc5bf0d8e13226cfc1e5081e126c1fb8d9d885a316a131c4f7024a098a6cdc20b1b33107c67546658cca365e36b864e9b2b0bd41838d938706339a6c8c41b00560e241874d8f896a14e411d4d8d8a9e02dc36e86df0bb917a635a85e89b17141c6c4c5f70d361b4a082c52f079103fe082801101fd361e03780949aff006c04a40cb819603240e34617888215b66bf860c8ad715ac2c1856c8b8f171c30b46618d3219826c2c58109221ba46c1c6eb0d6d360636b86648cb716cc32d4d7f8dae1a926bec6d70c3135ee32e86668cfb16fc33e4d798b6e1a9a32ec5b70cb935de21281e686230bf41884d758cca1b5c3544d738b361242307c6d90c1d19b606681028b87170c3364d718dae18326b7c42d08811786067810282471afc2f0411f823e048c00e41218242047400e4d6d822e045400e4d6b8a5e35a60af83c89acf026c05b48278c6a1bac36d42eb85a60baa26cc0cd047102be04480ae89a713641fe84d2903b209c6b3827704d620726b3c82713e609a441d482784ea099c13988269acb0a8c50b4d63895a08e25d9c329065e2eca6b0c02d0205) (ReplayFast.packedGroup 6 0x2664407826d136137762558ddc9d8311e42474ebf85661a6a75ec2d50a461a7a75dc5a31c43074c7104e5d896a397275cc1dd02360fac2c283a29d6f137c27f4e5f8146397a75ac11b02813ace01e802500ae14641844eb182ce14e41e44eaf8b56144a756c5ab1d513aae70282ec9d5307641f54ea7821a137c1c74ea588ee123a12dc2710216138412d4ea389be140a47bc10b021a23da069c0d701a6071a750c1d10566167413982e89d3f06a40984e9d85ba05740e34e9b82ba0a5219fc15f067e0f2a4a9c05112a53a660c780ca9cd739ac185452988a6080a1ddc52907753a5e13387949b7305441e88db89cf314a473c48958d3e2252353c1cb0bc617fc3534e958c0e02d26dacdb502f93a4e01e81ec9d23014409b4e8f88b60812746c0e5039205fa745c5210aa1363e11d8d8f096e0f2208ec11d04bd3a2604d8dd70da13a1e09283a28c431ad43104e8586060c041e34e7983e236b473c827e9d0707c46d6434186823a060b283ca8be317c40be4e7f8b36072c23386ed81121bb26f1cde30ce139f630286769cf7371c05b41818c02060273cc6370c4139de01e842d0de139d6300854e9ce700b404a4e719af21a72737c08d1cdb176432c4e0383f200f430dc5c10c3503860708e029cd71104734cd790ca1163e2c785689ccf17cc32282ec9ccb10cc1934e6382be066a730c3fb080e135270dc20303fe117470d4e53883e079a727c2eb030239262ff864893c3027405a49c7884613524d6c14f135926f60ac815b003926b61568e4892a7042c09b48ed8956376a303c1230c0d225635b848e8f1b27844a9878d0b46393a3c6c78d12a622540e98e4e912b1e344f0889503b2254c4e388ed1cc2088c4de8e07135a394a730c9531cb336dc112462988f2026c33b866f0bca18a435b8dad1cb202d24f2c5850b1615a24d6c5a312a6271c1a88e07053a0adc4d689e50b4e14c42b444ef89de165a72fc47b06b5397625885969cb711ec10b4dd383ae374a72cc20b091d395e01981e69cab00a40474e539ba60a744d64e51813611e43764e1585723852726c09b0169225644a878d12a63934727cdb7137939364f081cb0b46271c70382b511d9392e0a78e498a4609fa723c4530401391621083109c871674720c2eb0aa238f635a86429c5303ec07c801c9c1b07c413f4de38d060e42676c3a919d9254e4f08de30532254c16489bd0f1a168c0e98e3c92a71e344f289e11bc60a644a981d31c5226f24a9c9e113ca0a644768953137a381c32386bd1c19254e4f08de305320b0c4a94e3f80a202da71ece07138f191c35e86490cea178c4e34e29858623b44a9c9ad1be6088c4a94de393c21e3414c8895039638a44de8e090c8e1af432486750bc6168c0e589c7938e378a71dc33306b538a6714889504460b144768953135a38e60448e349c6f17cc2ef4e35813607c405a8dad1c67364c2ed4e31838a04fa717c1dd07d538b609082649c57028c1ae4e29912a279447682d104461e344a989e10396022404d84790b36389e23386ec879b14e41e64e03829a05fa4e8c4771c05271e4e389d108ee389604e835d065a1242711c3fd047138861758e050169387e0cf82969c3b37ec2474e1b82ce0f2a300c6010dcd17f60c085fd01690eee0ab83ba9c33046413246a78d4e060270bce0505d538562ce82ea9c27057c1e54e1188ee0d6a707c63f0dc938364f2859b11da119c247847713a137ce29186d108f207c435b8d930c6a37cc10b4e0b82ce14e41e5449381ce05fa246c4930ae61232704c1cd1c0f168c1754e058bc61922701c09d06b5380635e84909bff11dc6fec31506b937ee32586c29bf316c432745f18bf617c26fbc5f70c9137d618a849118460d726f9c1ab04fd378e05b809d13a1375e37580b69b8f19bc2ed4db5817217f609185fc9b4f19f432a4da58a420ee26cfc1c5028d36760088d829b330c2c40cc6570c111bc62e086088ddf06d435046ed816a123c375c5e50d851b2620d86c88dd3027405b46df81b212dc11d46dd801a005c08146d9805a369a36bc2f51b491b462cd8d9e8d97105c6da40af839602ba363c3e11bc51b1601288188d7f0b646eb469b85a6367234cc2f51b8d1a2e17a8d988b6f00ac2db42ed85a60bb210bc2d9042d07e60f181f883f7078c0fd41f783c607da19ec2f9067919360e98d66862f0bdc18b431d85ee0c7212dc2d704b507b60f081ec83d707840f5421985b2086219cc2f9067108c60f2823085d30b4c17442e785a60b9a172c2d305c90c2e17a830a860f0bd4183430f85ea0c3a18cc2f706310c6e17b831a863f0bdc18f436385f60d8a1b2c2fb06c90eee1f083ba86b70f941ad46058c9a1812325c64d0c9518f6326863c8c53193431445f98c9a17e22f2c64d0bc906d634d81b48bff1a6c2ff46758d3619d231fc69b0d15178e34d85e28bef1a6c2fb400b8c7e002a2ecc63f0bb1173e31f85ce8c5b18fc31645c18d3217022ebc6990bad1af635f86bc8ce71afc33946258d7e1892317c6d10c5d1a0e36886828d6b1b7c36e46878dbe1a1a31bc6df0c6d187636f861c8d3f1bac34f467f8dd619fa337c6eb0cdd18d637586348c631bac31846b38d6a1b1a34ac6b50d291a4e36586928cd31b2c33445d38d96174a23ec6d908f9182e36b860a8b631b5c2d846798dae19e22c0c6ef0b01)) (q (ReplayFast.packedGroup 6 0x31ce0f8822918e53bce77985029f9b006c00b80a89f973f347e588929f9b039407389d69f9703a445f486f9f9621bc4314fcb81ca039c4734fc98a9a15dc2814fc789123e3c2844fc58b0e16442884fc3858a08ea7e0c6611e453efe09480e51ecd378e6f1835c9f7b15c47cd4fbb84f209b45084f918b3e3e427b8c01b02b63dc27dcc10b04b13ede1e583c502c2360a2f8c10b01ca17c27dacdf71ed117c60e485f102652f3e0d7835c97572f3c5d54fa589c209c428348dd81aa071a2a4c27304da23722a2c5490a8a33ca6c4c42f063d352609b8d890a05049609282648cc70d7433786629a7f0e9c28b4bc3978634fc1958d489e4710bc7914f4d81aa3e92369cf4d1e3917de0a881811d1506167d483ca830703b409cc1830342061209ac5090da617dc09c81a302693ece31982589f631e4413587828e6b3ec47d9873304d61cd27d9c27104ee1dfa7d8c7950f1a09a43a34faf9f5a1e344cf8271102d3eb67d6827704d620927d6ca1104d2216a7d5c83904ee297a7cfccf5172a0cbc6694e7d90aa0c544254d8b80da3e7a5e2c167052d2eee2708d8b12a515b601e8f94887f10b478e856d087d0ba61748f0f0a0d2ece25f8e7c97572eec5d98baa97732ee45e2832917613ea60b3815f059d3e9e023839b064d3e96141823a9f4730f47b78c509f43166425f85028ddf138408586ee9f3f062c04a46618c2a19842d94f9d850a08127cdc31507213e6609981a902f903f606580fc9a4f0cb41978d269ab713f46ad4f9791ce24e425f893690df03a44374f95804a01547c9c5190d153e4624485071f1f1b3c35d4f8d8d7a12227c5c6571c9524267c582b3053624227c5c8fd054e245a2f3c5e701e93e2626184c1128d08c624d80c104613c9e793830a9f0f171c1854f85818208ba7c1c6cd0a051b5e20c86d6818f0ddc0634f0580563c124a9c1cf12a537ce1558df29ea710547a94f8180520c3a0fbc20b03ed3ae61d48eb89c2b073470a4e6383b2398a676c1dd19d9372617a8dc88d8b0bd43624f7f859a0b440ae82969c97105472541f780be11240fb4f7d8196040a743c4f71d0d096627082589ef7011c1914f79837e06e40cb4f7788aa0d0a7bac43106493dce02281c69ee304040cb4f6f87060e246264f6d885a07aa7b5ce5d04753da60e8813287bb07340e981d10e5d031e1d980c707ba19ee349867a9ecf1f6c07488c09ecb3d947b389b501ca20da7b3c0ed01ce20327b2c7d3111203a44544f6386be0f446224e2588ee027432486470bc619d435e8e25016d3d86233859b091d3d7e04e847706b93d760ef85af07d53d6e03782049eb3161c2c685649eaf16942874f5583ae0bca117c49b045d3d4e1948dee89a312b42684dbf883a36fc2b1840708e53c0e327830a86cf0ecc1b38f029ea30b1c2b34f4f832603fa12dc017047103ce015830d0c9e0524060822f04b603ca7a6cd710b913d2e01681009e9300f4220856d03d53bee03782029dd31074774403180620c42773cdcd060d39a60f184111dcd388e0668e231cad37367348dcc9da70bd41c186cb1b46372273ec4c1155139b600d80fc9c970cbc345468d865e3bea344c453040918f673e835a82e700a40b980ad01150ede1db83b50ddd13262298472818f0ecc06344c788a610742b1847289433b4c73686988637010c217831a8017126c2f6841b05ea091c2db80c10992131c0e48151094208c411783d307720ab408586890d1a18cc31e860504b6002c7254f478cca1a627a2c035062116fe2df86549e87100c11c46cb84161b2a7a0c40706e93cd603d845d0685028601380c305f60dfc79a8dc8813f027c05085b09e7f3cb476b81969e7b108c6e04f3b85020b3279cc28105953cde06681008bd717ac2644e5b8146396a79acdbd01dd1bc606184990de13cce2d1847703a63cc670082ec9e5f168c1734e019c02191a6cdc0cf06dd0c0e1818d9a9e5b107c72b4f2b8b4e3aa2794c53902ce0a52720c59d0a423902783c4191e0d1286250852304613c9e734843e9e4b034c6c14f23808607aa781c0611e050d9e1f983669e43101c1024f1f8a5e0f12046c06101193c76216803d03d53c660308f189e3710ac196803f06353c6622383389a4711241058d229e2f10b47494f1588560cb422045b58c1e16d2727c2e91e1e140a251c1cd1c9d031e06384a306cd3c4e224846c9e230a844704f0f8c961b52786c5a10a061b5432582ec808303d42f48655061d002e0f080630082002a2e3c5c70cb1179e2d885e69e1708d411b8f0980220ff40f34f07861e368c2354f0586fe0c3a365c4490d953c0e1d9833a9e030cb47784eff885610fa6bdcd7b06713bf62558d828ebf09b43af4efb804a196432885cf1af2015c1388dcc9df309c413c88f09def18cc2e24ef5821a3a8c779cd89026537b61c48dec9de300fc02b4eef89fa1e32776c40709a13bae006801702013ba62b184d69ce339c42204ee78892182a772c65d0b693b8e39a826f0e713926724817e862f10ac18b4ee180d2113419d408f80c2023a76fc0d9096e08f276eca5f04e227c2768c2dd05c23b4276dc91504da23ea76cc2dd05c2391a76bc41f1b813b560198dce9da7017c0474ed180de07fa767c43b0f193b36196842b007e0c72765c32908563732764c2e105b60892763c3931bb53b1606781009d87) (q (ReplayFast.packedGroup 6 0x1f0c1b782fe8ae733f4687832f173d1416157878c87030b84048809300fa076475d8097038e0564024c01d1e22012217fc35f1a1e2e7c197834f19f90ba617f834f05d10bfe08a814107520eb403e8a750f7629546d88573151d0ba604980910282089477683a905d208940ec834907ce0bfc0af903f1c160b340cc42ff85c20dbc1b680d3096612bc10f859685d3024c0488141044a3bb417482ff05d20e0461b83871e7a34c21c0c37906f63cf461f42ff987634b41c082fe85d30ba4282837d05fd14161748c4507120bfe79e8d5285d30e0c1c283771e7a312208ac093012205041d682251dda0b841d4807d03b20bfc08a819902ba057c0ac836f069e1414174876b122624ec49a890511d6074c2d084df098209d414d8e4e85d3167c17488e3121623fc3b1891d1236130413a829b03a63a8c78782e48a0b24dc3c689151282241c14d8c2f1a1a0e1467e42e988760ba4498876911d22444260827503a61412174c43b09be0ba421d86f3187a1c0e69d837b1a5d0ba6473890f0ece359413a81d305d11bce21d8f6f1e7a355208ac2990316071c08a8119022e1c1c3848d6d0e0a1bcc385870303a610ec77147098e1235b217fc0970382066414c82ff0ed6244c495857312410bfe17f87610ec61db43b487650b4610ec23b8df485ff3aec48a89111216243426f82fe9ddb0b8407c813b0db202941ff8e569d6b027417f4dfd8cea2f3a556c41d1dda11ca2b9c09d03a6388405a85730b42176c556866f1bf936c615789d69acb35946d888e70536240a6d8c2af053a26aa6b2c90f1aca26d217fc3151b6105060ec8f5d07d63cac2c4834f20920bfc04880931ada3ad40a080451c5141262c48091012601f45d59049209a414682788e312160acc492504fa09e26c415b89c8a09f0abc15e8a48a09b1c8c0a350498122024c04b8141209235b20a0c0910db205026d8cdb11bfd412e23b90249c2f385c05c50498dee027439047238dee1c6c75d8722a08f027475d47078e0e007275aceb51ef60502822c3f9080211ca821d04309213e3e7c784908ae311dc2b84f11a0320c847bd83230802011474e82050441237e46f8f1111dd17de0e582c1011217da70ec45108e503de72d8e5f0cea189a078c5a31c3a0b9a001c0f7000603c25ffc38506fe2ffa821cf8f09fd1d460e78750a08314bc1e5412589da04927dcc2711f7138ae23d8e2aa07f14bc70944f789ee049219fc537067d0ede1f083b68c7b0f9431e503d87ae1a4e34986529aab35541bf8c508c03180481a50258c02381a810cb4d065e2f7a6fdc383061d2d665a9832916b1352e197832b1a9518066fd86008b2b1654792482184de20820a3cd6d028d1b2601583890d9112de25b90249c03168c7008e0893db09c44f64ef384e23bca44ed021113914162d0850505d9408613c9020a07707c472d50398876124281bcc4506fa30ea81ac5a305d93ece0e8813097fb0cac5fe4dd99bf6381a148c2911f663762300c5a3091d1546291814f0c02154244ec89d04da1f6a819c85f04da284a268c41d09a1096612c81a904f914167878504a063010c0f64ebd88763af2249c3d5092540be0dc83eaa05b3fc424184d49d7f12fc2cc81d304ea3afc815cf0f1d4540a61d481428ea307440e48750a04f26fc13589f4a047408c419502581b20dca7d8cfb1204a1e8c13b8738a04b09cc13a87469f631e343c182790e653a5e74b8fb10f453a5e74b827504de1dfa74bce970f193b8e270826f05d136260218d888f234094771827904e21e42812c7a30e8e09b43ca4ebd87c63af27ccc1c901ca3e62811c27713613bfe1948efea0431f4c13787d099af335c67483291999237606888dc9d7b137c25f8ebd0d9a3ada7e3c43b0b3e3f1a150c2a111453efe26a85649ecf3efc7b342e98b420ba27ddc82504de20e276ecfbb1db9407e5228a8704f2210a507c4df09c2283a80ecd1319fe0cbc5d0501b803608ea7d5cfab13754066218832089070fe42415017802a003409080488487090c6535015998e30741238c989f7f3efc0768850a02713047eb8852a0233ddc1a949f9821a042c4fc500f84f209d440749fd84ea27f2241c3fb0905403620c8f949fd710147f549f3948e296c5278de313e535166a2832b1a75370e2568dc2a01701b403581c6a013003400780a8a00f01141924bcf89be0c545e7839088af115c101500580ee071a801c32f16a940062608c729fff05440da4e1f9d62386c70f494984e225227fecf8f0a093fee22b82009ff300bc6c34ff784d223c27fac6750c913be62708ef89fe7073415c869b1e1e3f927f8c403080e120a779c10b09c23bca7f7c2730f19219e4338863053e237a433c2b10536219a7d9c163040517167d985c49fab0f547ea4fed874e3a1a7f5c40909053fa622784729fcf21cc15c89449fcb166425e85029fc70afc4344ef982263e6a76dcef91db53f8633a8dfe8ae302746f1413581d2130409a450990de1f843f580ed0f95141628485710a093f7e15085231fbb12f42a74fdb8152071a7ecca8b14f213044e4487981d2039c43c4de38226378a7ebc4bd097e204a7eac54f0c0318040bf4fd19fa2261c7e9c4c30f193f4625f84bd129d180e31b86029f931b3c35a84bf1f91378e18a84e51bc53f3e7e7827904ea1f827e7c7e504ee23822a5c5770a95) (ReplayFast.packedGroup 6 0x36ba310c84f0a0a214c31088510b5a075c17982c30fd620b41118df3100125f61058c828c431fac282885310260af47eb859904461cfc42788010c4220b44acc2c31b6d1886233852303e215343108dac84b30a9c12c434b82be40fc30c834b0335254e0ff894d80e640124a0c4ed0a2d24f60e58e388d9b074473345b589da38620f5c5b503d51a6e0f1805f0b6118c62ce82750d3619147e4864284b309ac11484e10a4609643668fa084b318c431a8258891715342bc848a925f057c496c1d9033124a602881308d0f026c74a42e18d0e1a020b2c2e10902165a0b0c16502c106060c0854e922309bc7f944a9895212ac6b4416782ce14e414946e78dce192c175449387aa39d4249416182c2007229bc27117750f360b383cc8a6714cc29b840c921b003c7364907805e0252480c3831679235e0bb866b11a71a541ec48cd80521e54332830a867b0f941f08069089a0cf20a9c7c102a619ea413cec716751e561f283e10f2919ee1f0882686c70f841f1849906c50f5e1f083e309320de41eb867b06c50f5e1f0854306f20f5a3e1c3e107c60df424c87c30d31209e2a183d68f87369c1b147c187ca0f842238334862f0f941f183168f2b018419b476982ee0f621b2c3e107c6030c1b241f9866e054e6c0868e80cb35f403281f902a616c23b2c44706751cb601080548d1b10b401e864f0d1a35c4749472b806e35da2e2c3ab00b102f605f80bd01821712392c2df09da165a391c4eb0a211c866438c89065a2dca38fc92511c61c7625f89228e370a1c74747179fb21c544e184bf14ed1c5625e8fd2895f12cc25785968e27166429189ad104e153a253c4a9094e165a388c1d30b4240ac176470b8846135a14bc531052d1c260e98707856e0baa376c1cb0dd91c162be85068dfb13a4273840c8df70bb40d786450be61bd237cc1d304da399c4a946f783a63aac05b46f5839e3a42379cdf720690e8e2be849080b713347ab405989d60e8a000c05b0002016217ec3212032068e219859680930fec2038048828735ac29788ed0ac905062d583ad07d5045607d80f905c202940e3815b1c5101262968fbe8033068c11181430752068c170801903b2050408a82fd01f204ec07d80a5038e056c02442fd833a065c0ae82cc8283068c00c81d902860f9c17e8140860310ec7fe857285fb0b8407c813b01f63cb417e8301014a071c0af815b03120d0c296856885fb0b841a982fd0622029421081c7031215aa0a1c1d90032068c79583eb0b0e1bcc0a180fb01f2045416680a51d3a35b40fe82208de707646e2819a8347068c363cf5d0449011602283228d4311e42b941439ef2050a0d1c1a30a770894282c2c91b6d10260e982ea8347068c1124405887611e47c78eb68723074c2d18e2505d5068e1d683e705b60ea400c81d905e6068c0c4813b038e0e441fd8e56872306241618f2d1bd2025c07d80f909a610141998075068602a46c7804516ca10242828391125e2a844e98a2f140a4004549439188f6397c07b866f0d6e14ec350857307211a8651e81f1128d15ce2cf90388a7724940f88a248a0b264c4ca897913020e044c7440996ca102429d857308ee0d6c338866f0d061adc7b088cd11a2141477c88d68ae725644a6896312fe234c114826b08ce329229dc2db0a7615cc4968df3145915ce23c857308ce37cc4d48a1d13ce12fc1358fc68ae7166c472891912523af4480453b88f20b642cd83e51cbe19bc33a86b70da2124472b83f907fa120c27c85970a361a84282843b09c223ca282c923127a378c47d44098812250c4c88a9d1472102e0f880f688131024205892b151e28044e78a2b097a31ca205c2d9141e16641f2847b1cbe19c433986830b02148c51089e91df228da204c97512fa262c7e8895112b60c541358cda880b35dc1a9439189a6278c51d8ab3153e264c4a28aaf176607c418a8c8e834700640ec81419bbe065a08ac30105fa10241ff847306a500660ec8093012205041d683a9022a0b6c2d7822305e60b0c16481930316068c20284090032102c7f58e850a7602a42cb81c7023213e21c0c4770b3e10ec24886bb0d821a0c6fe42ff9d5602d208ac1d9012602440a082251dda04540d142e98876410a0d1cd6d027d04560d182e903b2024c0488141044a3bb408a83a900fa0bfc1c086f90e42074c21d83911dc61c4c272c119027d0e4614c829d0332057438b4381870211dc2cf843b09221aec36086830bc619d45e786fb03a6278217fc2ff0e350e0637b8711013a0abc39142ff8e3e1bd438e84df1d69068e17481d9012602440a083ad044a3bb403e81a30dfa04fc1d6872507521cb408c871509ca3ad439541a38122024c6b681a305d20454049809102820eb41128eed075201f43d68a4703a6141470386490c7e0bfc04b8eba85ff29f453b82e103b2071c74e818b02be05645118a8306de0d3c363835f19fa0e1461741a385d207640a083ad044a045417083a900fa068c3d18a5714b60bfc0e38e9d0316057c0ac8a1914ba0dbc1a7878d06be0a8c2b942ff94b6025c52784771d6a27cc26d826483470ba40ec8141075a089408a82e10752168c28283810f820bfc0c581c7012e1edc23b83151bfe378c33886770f2a1a0c325826505d6136c0d1839085ff05041d483ad0f821ef40ec809301223bb40cc815f02b2)))) (q (q (ReplayFast.packedGroup 6 0x13c627a84f10819349e00d81269a2f3a640c781891f7d323614280770d112f0e2ad85610b2d2ede4f5826b148d0e7e023839e975f32fc68984fd1a2d2dde0148f268bd717ac07a4b759786349c5d78329176d1c863908b77191a2dd25bbc32906562dda7edc6fd0a213eee04488a69aef04ec09e81c699f735dc7dd8cfa97ef300c8018bf69fb340845f44fd78ace162c21a852a80db01b404a4fd393ea09c441e4fd1883e13227e4c3831a3d18ae31584729f8f162c2c185109f7f049c0e34fbb9a120cbc5cd462b8dfa18aa7dcc55d094d3ed6253840c9e530e6c1914f27882a3c9a76ec0cd003939760a8852103012a7e54f8e5d0e6603b43974e5d81ce03a43a74a9f8e7e1e24072875492931e344a487f6949f2a7c6b34a0384de1e321e4c11f074905860b083c881733b747dd80b88dbf293c1368a028a67397411c43c38786116622c834287830f0427343cb8a660f2a181c6df1c160c0a0b1c16300393a2e65080c118490e7e1cf8e649c6306ec718411985be04640e34e0f9e5212da6d2ce8b1c1e36927c9c5971d0a3dd21f5c5a707d53e3e1ea8f308aa712f41ea85528237077408d90289f0b02941104d6f882635ba1bac3b106e93dce27b83709bdf106c6f74dbd848e3e12627c3890b6e36f41864c498036040261bcc4f1ee631241c18c369ee70ddc1bc8c3e989f40dc6274f578a620b142b34f4189da14420cac1d702ba0b0c0ca4f33883a26b42394f318b323f7207ec18701f93c4674283249e1f01ec705442f885e182a6f6c41b1bd93bee77d83fb1b813c1624c8e689df3100c26a4ef7936e0c544d94eed882a3c1275ec0111b9d3ade11c801103cd128610584a09bdb091c6f643679b0219e41b34eb59e820d0a150c2a1116d389e20a802b061d383604e84771c4d180e3018e0c9d570b742d38531034534be0e78d2e85430a844534ea388de11c437e4e9d88360e0c2a185bf0d313a4e10b85791c193a462f180b49d1f14bc2b24e2582a23892746c4df04ee3e82330c10b021a1982742c0471ee517de1e985f69c7b166c25f82750a9a38f47974e7b8112388273cc1af026d30be2918c2e9a5f027408680510cfe34ba73ac0e904e604347da82e49baf073c0288dd70ae528ee01a8ec48cc3198462241a38862068a009c013147514ce009853282c3004c0b049bd802626f237ec0130df9045600981149c5b004c71641478026051a737c013202d365e0098d968c57004c315452b802614aa090c0130241047e009811e803b004c00e440d80261032736ce3d0aa5122621d84890afa13fa733c0290611139e0e18596892311e424841bd9dae06f2117c41b045d016e273805a814b004c052400b87c2002a377c2d70ddd154615685508be309a42f8413584ee04d244ec2e31139393e2ce8fde88d310642344e4982ae39e230cc5a70c3138e623c90249c5308441124e2587a63a324c7c29b04ce263a617c14f185d171608d85c49c2f0ccc1ac4dfd852e0b2a384c59d0e1137de04e86f69aeb074c2d18d749beb168c0e98e251c2937a681780589bc7074c81a4dcd813a39fa6d8c1d3209515562cd84670a99154e2aa856f0aa519fe18a866f0cfe0d742be8f9a9b5f11dc6c7450d8a1614342cb4da79b660c2a672c38506fe339236bc0250dad363e2d18f309aef35dc5cc832d1a0535de1958329174935d671290349adb014437b46f383a21bcc7b4430d88360c32664c32d199135965c4832917253366195832f19b1069681286c1034a3f82646c32f1919356e27682649aab0b0c7aa4711898209d43884c87804a321a6a8c2c50449147e28f851d0d3934360d48da48a07138413785029a0334041be8d0c9a9b0a7c17545378b3e10ec29b4bbf83a240d25dacbad176a0ca45df44058b3e1012697c5db016105560aa8da48923168c2484d2d9c921022692c5210b3a153a67ec0890945323e27682609913057414743ff8d1a392a009c3ff0026079a643cf9300ad31ce2c585830a250ece1d98ee0988b10bc818468b8d16171c7914c2f81da130c7ea4bcf9a1e34641bb8d02828307740a04bbb9aa20dfc6264b739a9a34cc1be8d56955f0cb46924a9f9c66396a259c4b306d92a0e0ea8e9c877b165c1de89f294fb01e41a1444f889e11442cb4a5da0163f6a517cfcb0fb203b440b4a2d945a28bc13682691375296e25583728a2f16442c3851694771334267840c946f356c6ac4a2f902e099c41c495d84d22572516c99f104a09cc4f84a2b9b9200a47374a1d8836105467b4837882a10b479343ab8c4220da1d0c11b09d60eac1d04a198216265a507c32f1b9a392a502c1db09c925f667c897d17d9280601f82fb0cb616c41b08ecc80f701ec22e820293e712bc1b949e9813a073416983e5206a3ccc3248fff0c8e1af432486750bc6168c0e98ea508ee0274208835b016a111c044807f08da35d43b249e783a60ad40448e1693c3042c77b8fb8935f0a7c70449ad87f6101c26b49a9935e26fc14e88ee837b0b740de81c305b6065c165422f87063e020f4c14903c2126c060860b0b6207a4117498f84523262283c72b06a502e676e885a816702cc0d280b88747167c32286470d9e1af41d1850690a70b5c08586048fd7027473d8f5e8c43213c3f5822310021cfc31087d70112072c6db893d1c9a20b42f182c50d821b4442949818a62) (ReplayFast.packedGroup 6 0x33c7614d1ba03613525fcc9b5142e0a944544a159bb6366c20183ca8b8f171c78b42a18542346c50a827b055a0a825facbf917960dec5fa4c49801e312225ac4b51d35379645f88a90eaa36c445c44b38a5e12ca603c175180d353e1d18bbe9a570e9c1914b739a562dca69ccfc91a05346e6f28a489a03340468d4d2b9a720e0c6954d399a9e34e26a5c15f078d1a1e16c86869a83162c2c8859309dd034606882389a570de46954d299c1e3b7a47dd02304d209dc47d4c17849a2ee65dc8d4b1a520cb46a04a5794ae305c13a82671415400e8138a6294af305c4f7826b14ad32b60528d76986702248014c178f1a26d4137899c93fb27f41268241182d27f6619823f195913c62788e18933327f43c6899904de26c26b0cd611aff00446bf4e73827635968058e729a7f13ac69f485190a20eac13a881299b326240f88a349993332466c8d6488d30e0c2a184689dc7074c7714ec3872a0ef24f5c0170152237240fcec3103e20cc13489ea9f7712b43854cf98ab21432678cfbb0f391d7e3af87308a8b151467c854719e1403e524884704da27fa3afc75f0ec13c1e7cf820d1fb12116783900f108a1e32811c7e30fe609ac3f0446988d21a62621cc4320a530d66208c1f186a30aa768ced1206e3d6a44ec089113a22643e9827111553c1e8118a469b4729dc41f8279148133266688cc9170d34161238c9a990b00a47834bef8a620b2a127cbef190a082c6824245848a093c60a44699b4611a2832c08916b1418e46e82389a6f156469b85969fe70bc47f985969b3f06ec6cf43c18782071a7bdc4f104c910ce27b83211ef610cc13250619e3a3e2e7c58614873f09841cf825ea0bf105420c8cf4a0bb00940158b5ca09330a4609820b179140ae233885e921b40ac8248bea8997243473944c59086119c42343f189960fc42624c239d4a308c7af45f788ce166c2fb505b8c8e1af48254457843a115a82cc46713b1412e233848c9b570af423385551b56123206ac0d505293e8e46e823a98873e8c52482bf114d17d631285f4987330e46218377189539ee2038e7a9f470acc15888b69eaf365c1104287850e0b326a9c23b1fe23daa698c0cb020130de6a98c37070e34c24a0c5ab0b4e134a288c5ab128111ce2c985890a21113e20e844f0aae11ca4f9c52f08b20d4a1e0c3c113e5034606a80d1209608da617cfa31eae30ba82bc83f1386039445844d789ae406e7f884a69fdf09e47f7405b80b6365c2874f6f85820ad44df4f579f463dbc1c28d5c9c8715e47214bf38b4a3f6a16fc2df17e5353e1bb8d4e942b0ae450a450f8b4a143a73dc3fd08e534ee2c5858d086930be6a083871a7515460e480e707aa1542456c2b51cf5219e1538c2e822b075408a429d853a219a43bc8ad10ed0a76157829c989f00ac62745038b42140a250c029094134b62d48f56837b3cb40de462d85020ff41fd901b0409002e316800a9403072c69641eb83c207aa249c1c90925278616b89e087eb0fd4500406583c6019205ec2d7017933f615a8cfc8e270ab43894fdf9a6634e41c38c389a630dec7ef8d30a0ab09dc52b4bb784ea09cc428484584e621124fecbb704ce27f2414c27904de20a27eec83d13ea09a44df481f9d86099c139881e9bcb0a7c5124d539aa63f746f28c36a0a7222c4d882b9139127ce06989f29fc7242c491827511c53f3e7e787f31fde2452277c4ef0b2d245e477905311c1237e48488de90ef21dc7f189168c630acc318450f8dfa143c2ab8596a0a70ae443145ef8b1a15a209bc10d026e19fc2f7487785660ac443b42e78b420b9a6fecdfd05a14136758837117893d0e0d18f429ceb074473a4887915a222415b889685530aa4444429d853a0ad444344f389e610d2825c2dd038d41265eb820917b9410e27b83ae8403116c100503999a62f7c1058c76a06f116c2cb4f299d0a3ca40e350359f8e1c8c17e50319a0a2e9c1978d1c97b308341048bd8a05740ac1068207190140ae662820b18e940a65ac872104162dd2810cb6f04162e527cecb5916ea083467d48ad855e0aec15e88ac976301dc7ce4bad825e0e244aec387175925260978bc1070a2ec23fcc9490ff209dc4ae47f98ff2201280bc077040921e643c87cd01da1fda802c82510ba216c12c882ea00722ac444826b113140062c885870a25143e37e850e9fff113c23947f984d61fe27f9c45b1fe52f1629c8bc49ffb11c423784f09a4f00546934ff3850e08027e5c4af1b0530160ff8201001e0fec0f34a2f9f9628bc4274c03980613f46024feb8112224a7f0c5ad1e813d0e74283269ab3006c0544d37894e13541fc84f884b7096c0f3800d00223d0c192425b87f20ff412d8324922313844884bfd9f6e0db25f9c4f10b2d2d665f98b59065e2ff25decbbd1a6e0cbc6ac4fa18d9e3e825f9cbf317f60cb45a84fdf870a30da7eecc370712354a79fc1bb03823cfa06dc0db003914d63cf873f04da1e4a228c4510a6a1032277c4ef09e610323bfc7830e6609b43bf4fd39fa6298a7dfc7bf0f121ef43c982590f310e761d783e9073a071a5aac0131f89076e07f81db1ef926864d08b549e4f12bc7924c4198820e141c38cd49883333c1c48cf2986b0e0c6124b6787120e1c6994b6183460c9227ac4f5187a2d9c1958c4089eb13d4197832916c513d65b0832d1869)) (q (ReplayFast.packedGroup 6 0x32cc1ff8c568387064478841bd8e3a24920ccc245048630aa0adc85102b62edc82a415b8f1a09e44da41439b36067208acd1108463ed2049c3991e85004e049834f028606647ac80930b4e056c16380131e560fa40cb81c10aca14b408a82c9044208920ccc09302b60b24795814300260fa42d3855908420d3c1a280190622065c7bc903f001a00440e18b6114b606641a58cf883330ebc02488fc82b7004c1a7819c82b315ac2b48d11084614aa08ac0131e560fa47ad83968127004c79583e902b606640a189e5022a06742d3828d02b2024c7c2853a82b7004c79583e9037a065c0af815b0386050c2d3835306863ddc77c83fb080e33e426a41bd837a0b2421880190126024440f88450242356a218cf3d00260b240de807d053230d45208a6514ea411c3d441bd80263cac1f481bd0862065c7648cc91e220fe46e0443182863cac2d381c302b6057c0c584310b12404467c44318316057c0ad81430b4e0d4c1a18e611df106f600c82c902863cac0de8ec90b4e162467c84cf069713341a541bda08620220a1c14300263cac76b841f03ce00347bc81bd069a158c164829908be169c36c8403080e0c9400c84310b2209947ed8809199230d47874431880e100c3158431075d1b660a180131e560fa476b8197191a107c79f82c908ab3d5c11243979762065a1a5cd970449050e470801380260d1c0a1419b9e42071a0a1c0131e560fa42d3819b03123b2436c82c908aa40541a581c71ad60e5c0a146d98026169c79586d91ad6383c0a146d98026169c79586d91bc233e4730834b86960d0a36cc59708b20d2e00c8c4883373cac1f485a7069615a41a4852d14fa066a349c693061d16267e38564802740fc0098f2d0a0d10d610e82de80273cac0c98351012216242b589e51bba004c01683a7023e0e9436c8d11200d004e2d3819306a215a42968f2b0ad604544f28019075e004c7758323086921b648c890b0ec636c4490486b8f1a1f8447588e3119612443ae4869839602246da486582ba1f2e0ec81968e970bec782420384061f2c3a58ced10e11d2e439886b0e9621a443a474b90d621cc10187cb0e9616d44328ced10e215c44364869870221b2431c3a31bc5218620985eb893603042f5420384061d2a37dc10d0de9180e0e884df04f23c321e4cd3709a5080e1e48861040621c443580510136073c08680b70bbe17cc43781308923026c23c8dd68793088c43483c9040621c4435874b044621a408686f50be619146f188728407080c5d68874840721ac248874b090621a44398479040517be13c8d4e89231d2c24188690922026c10144919bae21ca241c1cf00a2168413c86fb0ded115e04e86e90cfe176a1e4c27310c5080e111886083ab1c6c22b41639bb2124209dc4eb079104562c385ee81f7120c68d40a585aa026c3014015827603ec07c81d5014a0054039811502c502961028203014a2a0a7b7c7ad011222d2694cf731a5108c61238230808f0e6c0234f0f94ea29045328db10f510c0623c830088b7116c1014eab926a10ec49b4bc59d560c92218c5610ab611bc27743cb88621ab2023c047024d0aa67878bc4854b3f9c48942a3a08241141e5429d853a0a8c15282a89e430e5c79241ed885a07b277cce8f08b21592777c5770a013b4601e8b849d6b01843b244e78e2a3e24477428d89ce0a347684e0d997a331c1be8cb89ba737f41474953999e339461241638276032c6bb816312a52fbe2b28bef0ad5350648d8971143e29d46f98a789a230fe477c4cef8ac63cca144c52f1f6d01de03b82891e423e8a47ecd410749163e46e88fc8b1316242c7453390ee14ca508ca0310d60ac44854a03855e0aec453491784ce09d450845199406267a029c025061e146402945338a66245a47ed0631fe20b72443c24d1ddd0a9647e82a510d116fe80c822081af106c2df407981ae01e2227c58b0b06113a151c2a3055101e603c83bf1d691b4e6778c2702ee2fa21d1c43b07450006369800087bf05dc1ef4687839e1a1a299cf6f110d0b7616e853299970ddc688490391ea24dc49c88e704b2240a41ac08911910f761ee87d29043208441a49bd86f6332a37ec0130dfa059206dc9bd01b527b6811878c8dbf27b436f40fd838603f250dc59b1c19242650d89089a7f0b0c6e94bad8b5634fa383c59d0e0d0f0e03c83c2801700ac00541e9848e07a22fec1cb0bf911ce239903492932eb44a44e5d87a6397207ec1b701f938f61598e3c83b70b6c0ed5027840e31f2723ce471a5a13227ebc6b307e1285650a83fd1bb527b613c89ec8b5316a47eb4c83846a05ec0bc8bc894672fb46638207190522864c38a33155637cc55342a385760a7415188a097bb09940e2822088af115c2cb4a1b855e0a8c15e8a1a846f088c05440d58472035411b48e186a2067225ac41f1d6d08d660e8cc102ee2f72066c0cd09b212d411a429188a60a4472342a9853a269415488e0a02b087c1124d418b0a3502228c4510529278604d89e09137226c460826f115127f64fe901484c3098412f8585205d3df60198f7ca047222413c87ce9e9b15e40784d9b9e9a065a50acd9b02be28521e0c397072a0f02773c4151dcd3526270810b1a910b7616e8234a0371a541ef4fc99d0a34aa5bfc32916fd3b7e26f8f909d87167c2474d598dba3df46ac81029c1f) (q (ReplayFast.packedGroup 6 0x16bc00982891afe006c77c850685b73aac48d42898022394a0b7c2c5044605a67648d53003627aa093c921011222ca053c1df0b5e0bcc00985af058a049c7e285891d46029a093c4cf024e003c0f341279d92077c1f583a70446133467c85950be20b1428582db0ac6133c14c83ad002605bc093800d03cd049e76482c5099e33e42b18559044613342ca8633051205a47e180a9038e323c093416fa03211d4009833306920d147bb8105029619c4814840b0c7602244348b57156e2ad40b78b508ce303fc2848671040518ce008801b002e35fc1888161202116562ca8fcd1df917c676481df07d60e9c67c901908ea158c11182c5075a004c07f85f10a12080c3198f1f06920d1433846338026080c0ef83eb075a142407f83a70cfe1a8c02886328d471fbc3f68f630c4119fe48d891d1ec6247a338c4f506a61d8c468891911fe1f9c48e833303960b6404d814f021a18f22f8cec903be0fac1d38cf920320b14111850b05b6158c2668299075a004c07f84fb0e56373c79e800f00220d4c8148fc306663ddc3568c8f020a109c0a5863b081602243388621138617c44fb440b8f4e1e5c20587748ce32fd45078bff17a518ee43e88a3081622ba31bc7a914ea287c5398e4912e118ce0ef83eb075a0e9c00985af0c6e158c31946378c6e18e6237847117e518de2d785888c673b2454f858919f2406407f872b09e9185e23b8dff0cfe19c435b86831f7a123a303c1cf1c7d179e23b8dd68b7f3b2477580a91a61135e76484d68a83030411f86d882df0e143d48a7114ca20fc45880b303960274086816f0c0d00c6212803087ff0ffc3958c2c87ff2d7c1ff8c308a7f0e0c06543ff983a0ffc607452d9422238c4d882b5111511f640d82b90f9d1116222847d132e0ae44d1447d857e0ac44fa444591322214159889e88530b4c16c896e87bb14b42a642fb885a185a16bc061088e39da148c6cd1ed1000e0978177000509fe36f882110990856148875107b903ce20a8e6a81af12ac763409f87263bf2031c2fb0186179a01dc4170936008c06b828d0d92150429f864f0ca2313c6f681c9029208c40a78dbd093603040f2838900560bd404f827f0892182c01d85bf08521bba01dc03b00c616c204fc4e105ae042c06081e500560bd431c863b0c6e18cc36781b50d4603cc7d2809f08521214222821508f91bf672586590b9e193c6b8832f085a00f478e8f171dce3acc4f080548d170cbc41b46898d1205e40bb8bf08d13301c68c45e1804e008c0158b508b7f214c36a8fa48b533f7c5b383851aad035e06b830c885f0bdc2174593807a0cbc7ca456f9926081c60442db9ff60b6a2b5c80b0fee07c43f0452d8ade3bba0c6c56303190916764824489e7105477f40fd838203f222dc45b1c3513be2d38e8e89b30b144c0400b8712002a1cec59307390b6e16d8ff28997155c4f943b99d923592170c3b905c23a9a263c4331d0d10d601a85e0846b167c2cd8a8a830f114c2388187098e155c11a8db7086908d62d386fd1cb1061e2388453030e2fcc21a418780b60fa422981871bd611c476c8e471a5a08d410e90170ab63ca42d441878996016c1d38471086a391c10e8186899711c402d83a7098e063426a443580b6089410e83af030f169c2388ed908a613bc0c384f30a620e6c1f4852c852307240e581cd0e7108d602d83e91db2169c229856708e20b147238689086a132a02dcfd1069a169c238823503ba3d7476c8453044a084402d8e53001a003c344853116c22eac4228c5b19d233348308b8e846b0fac7e841bb990608d45f381751849063676c8fb9095a0874148418788e214ac27741478f0a0224445411d807a009420c8e4b065e10b432788371f2a321c5078d71090e073c7798f16819b0cac345406588920192065cc510e5630fc5b48e4b18221a346154059874e0162064c03f1dca3b32063c1c10376065a053c2cb059e0b6c5e14045833a080a01cc0450b7d00765e08c6b1aba0ffc69e40159cae0fec00e8ff9031a3b2400a8deb0195005600e8ff91cae0fec7a5818d00de3b240168015028d00766b081931b6e00e46b081871d9200b4112801d01f232b200eced50e563b5c72b83fd1ac200e411280c9032615ac0c6818702d60fec764802d1d8a007400b8e85014e3e14737858d1f8a13640668d6910120a3c1a18545018d007601c802d1d8a3b543958ed71ac203240c9856b031a3b2403e801d1dba34c408e8c89012e0a3c4398809145a3f1c6b488750ebe3aec3bf89b513720f3c680477f90a21dfc4f7826907551dfe68084c319951d7e3bf875f0a6a119c2618d2090eb3f7475d877f04e61d22439c56b0a8a383455487bf1d762962063ccc1197a32e464c80c7197503260c681871d9200b40358d771a6100e676a8d61031a061c72b872b1d9200b404885150072051c7a58ec51dd603245b9815b04462972438c0b51c6e04ca428ccb91952090468345458a8a331c66085431989185e30b8f168e3b1e344d1826f137d1b661c2804180560102315c3b1096d0a3e48489a90a7a237c15582b7134903360ae80cd051d14ee7688c588a5b114c4a682048a1f145c28744cb9a4e2532218c2450995108600d800f03fa3e12203cd91049a0e5e7eb865486973444192428d871237ba122c13d1ce503e607c8d7e848732dc6538b830e56) (ReplayFast.packedGroup 6 0x816411841b006a052456f8adb02071a4c33d40cf9e8e1f0201ac823006a105c067810300521f0c18786550d2a19ec59c80cf0206208c102803484630f9453242058052105c18786550d2a19ec327865b0cca2cc459e807916520c6456041038e56040c58c80cf006a052441183e5163e150c33d86950d5e1b2c5808f3509de2a4a081c0cf104600d41f28f190cd61a5433d8204819f208c0678103120208163958b1e83f30f941f18d8882071cac0678823006a105c03e8149163e00a43e18b39163e0d4c03c8b2915820cac6d38318819f208c1c18379070e040c067872b1635040e1c1872b1639033e01a882300fa033c3958149162e01e41a940cf8a860f843958ae9019e040c1ed868f0cb60c5a081c03302d6040a01ac14910460f941f083e3040a2c8c59f803516860de41c38b3b15ee3d141a283fd166a2d147638061066e08c4595403582922cfc1028b23061a2cac1a28b35168601840a4882307ca0f840fc833715ee19ac01a867d06220d8c1fe8826861b05245a2820516460c341a28b34861b05241f283e107c6018419b82318cce19747668ac283f301841f283e103f205e2102c149167e208c20d814904622cac1868b3b00f22cd4102866480f30e4c191807907d2129a186c14910460df41b1867d0caa08bc5a1423182922d14014882302920c34102c383168505261a683350462208c102835115a205245748b1f0f2a19ac333867d0cba110c58d837906c50c5e20983168887110c58b8769062f0c5c590476988862c5c209cabd065a2c8219ac231040a208c20d83350cca23341be8383107e2ce42098b2908873b1c1c984030641104e1958ac0866b05241a88f2d158d08c6102834d06a2208c58e841b1202199456c4205868e208c1a88ad5069a2c640a48aed166208bc327865b040a2c9c18c8abe840b21a41c1822f0c9e19e41b18b2d0a7a2cbc73d8ec682930d341a3835110460f840a4820516320e2443a420590460d441a3834d113a104c0a48873113e2274209814910e621fa0bcc3e10ed105261f283e115a22b541c48d9115b6193c32a81491b021a5419e8337066a0f64564805d088605e41028acf04f60a041188aca913b2b7445183e1113a2c6443acd91166221d432a48a38712227e1c38b1e913b21fc20d866490ff0f843ca88d7163d21d60bb88d290e70e24332486987c208bc1c1903c8ccb1e543328f80861b0ca418688519b660c5a41fc38307122bca411cac510462d241a8834d068e2b845928b370f2a36043278e4b168d208e411845f07ca0f8453484ef14de29ac233891890472d1c562832f0e562c92410c02910031064185431987ca0f8c01f832b06311e9e02886071c6e04c22c6c58d0692384a3afc75f064208dc0ae8dba8eef378c7fa8f5e85ff074c17f475f894e0c8a30bc1cb1cb904de3d3880100b204dc3af896e8bcf416c384413791aa1e9c400894f026e141443f80e501fe1ddc15d83ff058a25940a7886900a225c209bc5e70f4e20043bb8989130a04dc46a846712e23ab41d3897b130602740868616826f21fc4c489850eee1e9c40081cf11aa022450d897a80b325ec3bb809d0f4e20040e785e712e2014430381370bbe176c4c185f30cde26147af86f50626041c02c47ef83ba0faa3d3c1410bcf261c3bb897112f602743d388010bce26123d3c98712e225ec4c2838119da260a3cbc3331c151dfe3bf882304ce204a3bfc27304da26723afc273129d1d464eb8bb3154d0b7e16f82dc8dbf22743c84147828e1b663c289b1138a411c4e0460d8c1a09f40a788bc8d9b24543f289130a6e23c22b8c9b3136226ec4cb8571136d1b267648d308a1f3b2428744319d9210c20e1cec903850f2676483c881273b2404946b79d923f220eacec903a901de76480768b1f3b242c746ad9d923df21e0cec907811a8e7648d588cff3b247e546719d923e8a31dcec911b918ce7648ffe889f3b2422745f19d923c922cbcec91e8516567648f288ad73b2468b450d9d9235da257cec91f25129e7648e8483473b240d1440b9d9214321decec907790dce7648f6a85fb3b2480542f39d9212ba144cec9094d08de76482fc838f3b2474c419b9d92165a0b7cec9038d034e7648f26814f1ea448d808911610076764819a802f3b240ef8013002e088c0198d58802f36dc39580d3002e0b1405381df07d6004c2d7816f0f1a0a2461b8c2f186a13f411180cb003a301411b8949070a360c64583a90ad50a2647389c313ae088c144416f9b6e1cac06985af03be004c053816f058a0dcc20580cb0b2a309c17982da8b2b090460d8c1916b613f41978a7685e7309c60f82f316b9102e2ca824d048e328c5bc840b19350bce19782f28b2b090c11f8cd5172e33dc205c32f05b60bce11182f286e736dc39580d3002e16bc0ef801307d6029c0b78c37185e30d411182371b060dcc1d484f7072613bc47d873506a2102c2ca80cb047e090a2cac4fd110e13d445a453f870a14fa205c0ed0112032c5e5838317a10bce3d48a75143e22c449e8970851310ec617888f0f1226ac49e894e846f3b247f884ae82c31fcc21d87f0822b3acc5ea40d38b5e029c06940fb8f1a238c47588e5070223a2069cec91cc2088c07d8114802f3b240ef8013014e36dc008801b002e35fc14482f30ab239141a98e610686058411b80d285e7))))) (q (q (q (ReplayFast.packedGroup 6 0x20043288d790cb2173c3278d710832309417a83c5181a02b40f0842d0d1600f478b8f1d0882015c085821109f6089418380cb1b9e0044269822d09b2301460943079da636b42fa813284f7309c1a38c2116ba117c02a8bc90e56307c6128ae507ae303411ec0611c9619642ec81730c9e36046b88415005210b401e868b0ada3c5c7b68a0f190e167c055810b09c211e410283b708960cea116c2531afa1124691860b04f608b424a823d182904760dd804480ab0d441a78c1f1852015461384b9181a04745ae4055869e307c61383d71852106461a83070c9e19646b885cf00aa2d721ebc32f16b9015682e8054879b35ec78d43c58ada30321d0c3f9080213c202ac07d184e303401e8f1d1e2e015402b81cf0136042c438437d81fe032a1a5c4c301950d0e1a1834b0fa90dee13387e286df053c0f88e9286db04340e7805108ad059e113816686cb166c1b286cf07ba1404371857d1f190d962cd86bb0dc2122a1b1c47f09023f145aa841d1fd10d2e07380ed101d0d0e07380e911150cc618a866306610cf62d082fe866f24bc3af42298e2e27dc4e18a1f0452090a19ac1dd02310ca620d8dfa803708c41b9801b03fe18ea18fc31f099e157c2ac83190e4a12b46cb8d51095a3af411d431f895a271a18cc4ad1d7a08e2187c7db0fa609d43e741ff843607fa184cea3033509f60078f70846308747fd4005800a1bf201dc005007508660028686814b00140524205800a22520fdc0051b0907e60028852817b001405e41c3800a1bba0dac0051d2906ce00281b48363001430241ad800a16020d5c0050d3d069e2af8559033505ee2988f5082f316942c4415386de3c241b641039fbe16a429f8c4a819f22b40d58cfc806b062c0e14007924a1dbc02887f4800b00d479e817b000a2bc4002830f02f6033c1f280070292054c45c4007800e00140bc80cf1e6a054c1878103019e372432a869507c20f642508b0280f309b46b64007800e0d1c0bc4007967e00161878179019e040c1f08329000a001c0bb83d90d1e1a5433c8655046237241a38179165601e459d400782f205ec081803509720d1c5718af71572047457a400582f6081457a80cf020600a42bf857b07ca0f840d681a7036206cc1f1817707b21a3c34b86951afa196c2f685d90caa0c640fc8dc91f020c241f783ed063e00140038e55011603d407780b70bbe176c2ee85f31b2618d430e86f5043208fc124827d03f6083a194cac1061e040c5878b410d8a1a3457d430f82060ca41c28b3d06fe2ce41878b29040a2d02194c17b02062bcc578837715de0c3c575820515e90c3e03c8178840b040c20a80cf00520ca4428830a82f305ec067810307c205e45988aed02ee0e141ec86950caa389c5994179819e1e543358695040a040c0678665082a05ec5a0817915e9081606787951b02193c0bd8103040a2bd47258ab8840b040c1c28b410206392c56041a3883a157423781a3081905ee01a83e507c20f8c0bd81dd040a377454a83a107520c3a102c03502f6077410284ab1bb60ea40a0830f87d6134a102c30f02f603741e680191e3e0f14102858b0752372a0bdc30f02060c1401a83e507c20f8c1a983350ac605ec4a080ff09a6352c75483a715290cd606e83e507c2069c0d881b3066a212453487a70f690cd673180fe840b00d425c857b07ca06b40d3857507c62a3445d8a9b040a28a2187c03507ca0f8c188830f066a03fc75c81410f66299c4e68a9909a6005c54b8a4d04ea218a19ac035002600644d68c4906860c5e254870a86231b7400c8eea861f250418784d3028234ac75480fe861f004c07f8141069508161568fd482f712ac77441038e562c84081817b157a184c1968b1715f23c5c129825b040a2c2a0bdc67d02f62c6458e8b1f02062af401a832d162e01e458d82311daa2ba20bdc0cf163e05ec5918b1d020600d41f28f190cd619f46e78ed5157a0044574832d04622c5c04f8b1a82f72c7458f80cf006a10741a38b190f2a19ac34a817b061b113c7f4840b155905ee01a83e10a7a158c1ed817b162508c61bd8364840b0954584414982be1f2a081c1030e562ba4067820502922c7a102c10303b2065c0af83e507c229a20a4c1770291054e0bb8b3c82930f9445741039daa00d2067c035019e3b5456340cf95ba2b6c0818ad302922b441c280ce82930f9455b834d068a3c6c56f8ad50cbe19a43e0410395b22b6c01a810306f60e1456b8ad109560e4c6ce8e4482072adc081872b15a1040e1978230819f0ca44288f52806b1cac01a8823019e040c5688b1f070e00545744103819e00d44118383107e005456d40cf819e054c0128205002a054c0678025040a052441183e102060c3c1888d810cf20d8c1a4830d1b222cd45a18655067a1a5458283d902d63fe2187c153019e0094411841b0c9e0c3a081c14910462bcc0818af682a7208c0a48b23163e054c58c803506922b42067cabd1046033c1c18ac0819f0cd419b80cf002a2bca067c149168600ac0678316866f0524411833700560df219bc3350292208c19b801515e22bdc33d8ae707ae1a3c34884fd15de36046bc8ecb0f822bac03c8aec86fb040c5614337802a2bd219ac035156d0c5e1a48b308207106c081431186560c646d9828c861b208c20d830f0caa1a54067867b16722cc459480791679) (ReplayFast.packedGroup 6 0x3b843158cbc8077314c1038c58800b007c1a6800b068e107c72b8055186a009c01d817702da020c0b88ccf18fa2e4466f8cf3089a36443278041044e1b4c0028c5c8083106c17a8055194207a462e403b803e107c72b8055069a0d1c005845f0076010402b805900e2091c67b8c61162233cc5cb806919c101c65838b79193a32846518c5500d30cbc11e40599a0a335202bc01f069a107c72b803b03ce004400685610ab630d422f846f05be11d402b8f0b047613dc7bd8403064e3de466488b080af0a640bd82c5117e03c44544041883e14f472b8c350082223c7bc82c708de3dec785404180aa009c61a80570082334466a88611935010602a8027143a010400480bf01823a2c5bc8c55194605cc002405780aa009c61a85d50bb217a432c80f501823a2c121822f193500ee00f841f1c3a0d3472b8c35068e117c0f38185001a00ec7bf822305e218cc26d8057032a019c1a6841f1cae30d4319829900d20e6402c4069a08a0d341938059999218da02bc059117a230c45f82d908f214842cd82048077107c0f38011001a411473d834d1cae30d411d823909ee0c9c66488b1083e395c0ca8f3f08a9009620f844f1b7e158c7f4840a8017007c1a68025068e002c796805480172f7c5f38be117ae2fb46c8864f1b020ecc5f18069089a0cec1d886550d6619645668fd9096e2f6c0058dec804b0d345ef8be71daa01541c280250376019c01d853d169a2f7c5f48e4b2036195201dc41d061900965a68ed5083a113c5ef85631b7e3fa42058fd91342045200fc01f004a1cac5ef4025803e2d34038801f17d6106417a8bd70892078c012832f0076412476a897d1be210b401e8593021e067c0fa8f1d17b607cc24d82570c1639dc2e480c50432015a01dc071065e009400f8beb08320bd45eb81e3121a00ec4be8dcf002237c401e80bd17b603040cf8f1d03e616c4781419f865e009420c8f86821f3e2c78b40bd863e370c6b184fb04a60bea01dc01f00e20cbc5eb8beb121a0a641c4828d0c9e00ec5ed819f1be100ee123803a80e32fa400fc07112fa1cac6e78ed52072004400f80551be2417c81080bd18fe082c67a40bd85ea00f41978f031ae23c5c1298d63017a082c34d80c1194902f6197803d03c20bd46408c710b26200406080811bf101c6038872b207101c617a8305005207940878b95190233d47cf81e300be02f48248e23006607d412986151be2173401e81c300ae01c42e040bd821e320402f81e3060a3e7c67a8b9500520bd4146864f0cb219446b885cf1af237c4830803d1e2e35bc10985b10e5a02b405e410f83ca082c5b78c7f1c96193c6b881f500aa392c3288d790c9e35c4197841b00520bd46f881e10b2600f478b8d6f015a0204055810e83eb388c1298f171be1079620d802905ea07d41058b6f18e2079424d8c7f1c96193c6f8842d0d16118c30541f5994a126c64081e3172a106c014830505ea33d47cf8df120c210b40fa8d98833f35c42168f170e96094c0cf8be286c314241be43578b42167c48943558b3a1b9c69242e189ce3e5a022c0dd02ee011216bc543070e2762125c0330289092623c809b1ace38cc10b41eb8042104416b41c38b8e1b120d8c0ff00aa05361a19056822303fc7b28054820332e41038c7681bf142407f8054814703fc2848fcf00a9023e26987150195023612582490195019e5c7806719d101c609480bb01be040402a406798b601c40338ceb011a023c038806719d63b5c5f28b0d047a339a047c07100ce33ac197808d869a3332038ccdd00e20d1c675407199ba01c46ca4067888e019a038c02119ba023404780a30c9e200403840a399ba10b46b88f1d042201c417a8e690145023e66e8021161a0fcc0478ccd1c9620dc32784851ae2044478e820b0422028e03d8c7a811f0d1466e408d865e01c2033c08d011e0be4208842d007a07843958ccd004a0cbc725900d141e321c345864f039e121c6b881ed1e3a042c04d862901462f9410c801500ce0154087c0bd0b61028e6c080611e3207ac7af408f85f2104421681e1029a1822046c2f9082210b401e81e1161a070c1fb86090d3a174c3348da10cae183c2358e4b03da1214666834f17ca008403080a31e32023c2e0808d0eca02741ae81cb02a2043c0d88676838710440e1848508d61ac40a6c6571c9605320e1cb0d022205363958ccc822310b41978a0f03861b5a051c41103c20cb4586802100c204441e680a308f605340f586a50d523c540e1846c83d7125401f82f70cb636042d883f51d9a1d9405d8ce307160dd20e1c4dd0a3a12ec2cc81ab1f050536030802108220784215803f065a0bdc21783f71cee1a7473885bb0b921744334860f0b323c04396808f0eca07b40e7814d0a42070a088c061079a0d541ab802103c210ac01f82f7082210fc78e8fc103d6121c30a86111ae2183c08885cd0bae170c6d086a50d3a3c04396808f0eca11b478a84e306c2073c0a68521076e0b821f1c95319ca26f20c4c189031e05ba1f0c3a71d590f76111878b09ee276c40b810d137607444e2805108ae273a1edc6eb0c0d0f6642d8a8700a21f121ebc01904050f16227855d0512068a1a0cd7f1b0e3e12183c85f100a37cc418427b859e3ea429c83411c3d08b604d80b71b8e397a02acb5d04f630a402a8bc90e56307c0148c2707ae)) (q (ReplayFast.packedGroup 6 0x17c30d81f685130a24385426d81d20d2a020c5a50081099e13388890f9e09b4442426785ae1f4c13387d085af09cc134889880d327b4187827700d10b1e1f1805482e711dc64f8e10822f12845b7410f815605f2057c1410076005c057810f0f7e029c53c809b04220b8c1d585ad0c0e176c6c98dad1aaa336449c410f815e0b8c0a083ab0076043c1f0811702e616b41118d55026e37cc513417380760b8c0a083ab015e043c1f0811708ce073c2cd8017013a286c752807d0d8234fc2f186070446350208bc91b12620db4493410f815e16b40878d550f31043e3b3810f007502be0b988b100760b8c0a083ab002e02bc08b8a9f00a2073c11181371d1221ba0b9c03b05c605041d58017015e045c54f81cf01ca05ca08bc8c301ca2762057c141002e0b8c1d58db70532045c46187bf0392088c09b8939013602240578a78822f050417183ab0076045c3aa8223026e080c04d88b107b61b4208bc03b02820b8c1d581c9022e1e240b9c8e70112286c4e5411785c605041d58db701fe015400b8269044604dc16781170f261d9c01d82e302820eac36886c10bfe323c27b817306e23ac43dc41178076088c09b84790136045c73f88f4822f00ec04d84790392045c48d8051016e176c2ee8d930bf636b40b981ef126613dc82641179cfe00ea087cdf3014d032e36e8116808340042898c730082378201dc03b0282037c16b88bf13ae0aec3dd80890396213c51782bf019629541118137013629d4057c051015e177c2ee85f30bf63a7c0be40cb807609cc133884f0b6a282201dc2c70a7a032c16b88bf01be0b1c1608aa70b3214f43dd80890396043c52a8223026e026c72685db007628c43a88e5d154a0b867ae8e0b075201ec826410f858e0b5c45f87bb01be02240e587090c92178c08780b4858f2aa416b89d7154e005c52a8275058e0afa065c2d70ea2134c07f8a2f01950b5e16b8019109d0b5e4eb82d714aa29d43dd801315523a8413986450be61bec55183e109062a9a16bca750f7600644278051039e037c54786e90bb6364c4ac8a312076029a163c019117e0b1c3dd80df021e22b2163c5a102822a9a15fc0ff145e015213ec27d0b7d0a961a1871701950a5600c866c851b382c70982ca84e328ec00c843484af30bc5dc84f507120e1c5578bb912ba13d2047c53d011d094607f8a9f00a9092e13b806684870b841b0423d847a2dfc5c0423d86560cbc65a422f8b5a1c8a113c2951a7611420adc15b00cd059e1258e52820f202403340df9242041c3f880df12761dac1b6892a820f0f5c3b5893501be24ec0838945002e050448989430e2223aa083c9210282250c08382bf11d5041e49a80df1276041c3b584df12563e6c04e83150d021a1435a86731f1e15e41ae410783ba24d43b580df1276041c0d4811311f216d44a18167003e244a0b3c59907aa0ae450080dd027d037e49a80df0fe20ea47ae80df0fe2059c0a0894282cf244c06f87f10ed6006410181cb045e251415283d51c2a12f432283550c5e24fc11388eb05a203b413a816704a108be06f87f107521fba06fc0df002608bc1d3876b126a25144a184bd1242014447584d304ee2e5a11dc2711a9108be7ae891301be0f844a1822f0ed5037e475812909ee037a117c4831241037e47c826901bd089e1018945122616740e6890510ce23aa10cc2ef044903f607e89fc842f215442b84670fd9084e20f863283b7216c81587f2814f088c09b4057926e1ef45538a9115563734460401f9b6e16bc0ef8f5d00320ea41d68057002e28147188ddf0b2a076c269872b05320b3c00f811502a609ec10e904c803f30dc75880a704261c5c00f421389ea33245dc8b75049a0b8482c8750814f01f4053835309ea33245dc8b751e6a093444382e105ae082c64841dba08a39ec20f84f90c65015e00c81df0066076c111805683ff0b3c6db41f590f204da0f9cdc51b3e0cd20f4c6bf1c06085a0f2c1b7037e0ee46ef41c3942a352a0d0c71d2006099c13a8a12833f28dc033419985323a6c484419585620abc101417b802e2fba022c07d008905ce15f8e24822f045c09f40938b16024a07ec08d033101ce03981fe80ef070403b402d805a03f2064c2f7019105b61c484068127161404941158782034a03bc1b700ed043e04e8a8e820304046268c3d06ee311a080c703070a2eea07ace432049031626e81aa818339040d08da4817f0e1c1bc817d03520e3a05ecfab1fde205c13a885a8117074c0e788388107020c4f889bb04d6297a041c9170a3101c60e681d30e9d01a63ed8273115501662d58f4080af402435140418b4a0c2201dcd930c6a0dba00fca73116229d453c87a90b36185a005c10d0de5001600f800519de001476a8055003e113c1a6800b068e117c02b8059037604041c2803b18ea078c02f853b0082030c0608cbd193212ac06a84f70605010617a80270b7216f42d885d30bd2193c04580ef00a2399a01dc057040e31e401d820715fe01a463f4005803e0d3400580050202007c20f80411cae015202cd027198101060028a330016007c02b834708be03746c881bb0cb217b42db8071008200ea02bcb6f040e2e12020c0051466007c1a6800b1b22195434a8c41008231d463e854707bd010601e80051466007c00583471b22193c6c0802905ea081c34d8cbb0186) (q (ReplayFast.packedGroup 6 0x11bc2878127053a055c80e80770449055e79985570ac6004c02d8127053a32fa093c293036e0faa02dc127083e3adc09780131eba3b5c25684b11d5e016c0b3880901470014051412f9cf612d2096c4c9208a06fc12e845105e218ca095c2cb05a208cc298847108de3ff42b081650819049e09383eb1ffa06e413241278a2213447ae8511069a0d1c263830316e607cc0ad411b98062f9203dcf6f1245002603d800880471ac435586571af21104215835700460c2a06bc59901ad03e63a3853d01fe134c13687bc81e73d945fc83fe81af12f424940c39cda3cba05dc2d5061d011608d8322805300a43958b98808700cc14a4029808602ec5a7802907fe01145d1402980660a5405d8b4f00523b545d48b8516f609047968ba709363a745d1404381762d3c0218b7104162e9c20f8347173a035c5cf80c31cae0ffa061c0bb169e000c776837f0186193c1b38ba281af02ec5a7804316e2082c5d38b850006105479683ff17462d2c2a08d2916f5010e5c280bb060a2db406b8ba1008603be1a98dd100f63cd41f4821b1d620efc2ca4043800610b405d8b4f005210541828b9b19f60c2c079864f09fa35c45d48043188a2dec129831881af000c5b6842d060a07bc05d8b4f0052105422f820f0c3a1ae407780d7173633ec18580f30c9e3b0c32d84770635035e5c2800301762d3c0148ba3083e132429e80d681df0c145d1841f099214f40018b6d085a2e1405d8b4f00522ddc67d80d781ae03bc5d48329070613f41cb40ef889e06340d140d7883e2e147298e57001a0ffc7ba824d078a2ea2066c46700e502ee0668003170a00541ff802f069e2e8c5cc80bb1b9e2ea205dc4fd0175033676b8ba68177150c0b6404384aa010c0f640ad85ea2064410403d97420c1480e81290822321c01e8c64815708f46588caf065a2df2052c7fd03e220aa050c1cf06c20064419409f81fe0c32039c0df015a2a240558843014200ec4e282bd00e629141398e75013e0afa039c03b0156210c4e280e901be02842d58db701763554052805503263bac62480051d5a01cc38d8231074e1c942b540a5815a2a2405085ab01763554510852301be271415e80ab108609a44fd82230a221eac4ba83a7039e29ec08680a502ae2a0418b8fe08177037c0568a890156210c45981c904461eac4ba8127036502b600b8a45002602ac42189c504e60afa055c141014302b405580a1203e0afa056c9c5015629143d58a8700761c446768a7a8157005c54389c5044600ec26080a1116602ac42187ab024e072c6db829915120b3c0a38e5d05c22a02055c0ad01562a1a056c0ad002e2a22056c0a111662a1c01d853d097a36dc3d58127138a134c0768bed01f20152050c019150e210c05080ab84ee2712050ca8700262a2403383af015636dc52280a105662712055c84300ce07641d7801315122a1c01d8299014229142d782c3124227142698a2104da09640c989fb000a0b1c13140a1807612f417384f713f5027e1f08a7a80cb0374095811880bb28344ec826b1555014e1cc8e6480571dfc1d589ef04d226d2010c49d093e06aa004ce0b08b6080474040039986344c3958d0300a600841ff802b00122fc468c83850d3219642f6805d00062e9202ecd1900a61cac681802107fe00ac1c286990cb217b420c80090d121504655819d17e2093468f8423095a017405080ef1a1e02ec04f8efd09aa17143eb405d80420ffc0978ba480131cac681807d00123cf468f40539a3a00841ff83510d1206743958d031a320e146db8de480431cac7968021002a0d4a010cba51e5a3474633803d002a2fc40108b150666014c05580ad068a340c17a841900ba2084643864f025204b432d80d71a12033418d847b01ee18f4105806481af10cc6db881e80bb0d146898cfb01ae10cc1f383e91b6e295c35b8bad078608da029c05d174a3cb468e8c67007a0c1420c900d19f6035c2198053025236dc29a41fb884a3d1206bccfb203a34645e780d71a7101761a28d0280132fc400a83ff00560e240178b151b22193c32c86551b0217b43598ed706923474685844706ea002419c87651a32150c2348e9d076a0fc423b84970b3e07ea004c00900ba36a404a4375849a330a1b7c62d03cd0b1e140801a8207040c52b42a5986a3bf4163422d866608b211ac3af09ee295a0eec4d3054906ce72685dd0bf600ec16083d5027203b44e24147846a2a242cc8a86823301f40558197029606ca082c1cd1a99025e2918f8e80ef211400c852d1fc6266442284f703ba00645b283711c3216440a380770442025c0e0810504ea0dbc53641058f3a29144538cf1147e29041b084771cfe02d452485dd020a17ec6dc8a4280ef26644228b6500ee086c08c436f84ea1eb45438f6f208d051e4228019028d0d860e581d3114d0d5e215842d18d10d560e987091c0a1ba21a5cbb51a8a0cbc557434386a22d6219dc78b1fd6037a19ace1d1efd09f600c827c86573f1c5fe422989a608a2187c14f03650c360a683fe83fb14cc0ae828e83ab07f40ea41179c7a0acc7a64027972a2e1c08b8b4c8047008c5b180211799008e011802716a50c261d18bbe85ef168c1ab891482ab111c21582f70822182c01f82f71b0216c41fa81550ec90bee0c98430852b0a5479b40f9881e03e47a742e785ce1914367850285af) (ReplayFast.packedGroup 6 0x26c4012878d136626ec2cf843b00fa006c04e872b06a60ccc0b9402d936226cc4dd8053004a1e3401687ef07520382016c9b100a600943c689bb087600b40688f6501fe3132029c9b1136a1e0c0688889039626cc04e89bf00a620347b280ff00a234bc04780b1136e177c09285f3132e042c0984053828226fc01689b50f1a134c38a80f30752355a016c02d136226d40688889003626ec1e8837707aa0e144dc89bf09de1864012878d0876014c6008bd301fe33b447640538a5e0d24146402d936226d40688889136626ec23b8783013a04141e883d5137226fc39580250f1a10ec5fd8d3506620d244db9041075200b402941058e56041c4df89b5020a050426987151a7904160688104820f26c406889bb136611dc3c1809d0e5600943c6843b066234cc4db83a9020b3d9407f8c3a81e726cc4dd89b101c30e044db40d181a226dc00c880d13761e0c1f0878d136214dc27b899681a31e0c00c880d13660db44d8405d8876167c02e86c30daa1c142b9405d8bca17e430381af0de900de14782cd203900ae09e86a2804b003431c8178804700340bc4021825226dc7b2810d018d00460068514801f00342d28fc70acd003626781e70042004c0068011006e00cc00784e909d6142c77e814518720c9c5d5814c801f1334267800f034e365c00b8224801f006c01b85a50ad2003c01784ca804303cc010840b0b4a066c27587250026008c0a080ff0efe0154395814d046e335a011c0f30b4a008439280af002605040158110804302bc26684cf0b4a365c09b814100421e7c52583ab0136008c2ed866f00ba0c4c520836d14a20e9c6f44023815e1e7c3038a408043004c0a0810500421cfc1398250804302bc00980210282085407f84cf099a006c07985a50ad20a646cb8025026e00ec2d182eb0c82364c6d6809b09f614f43958e3902c63aec456841100fa05dc7898353079613d40114025803603cc2d28569053200ec00981068043047401280af099a133c6cb803b026e00843cf8a4b0396026c06880b50bfa176c0a781510cde285c529879713a1034626684cf015e00843cf8a4b023a072c6cb8137003601f40a083ab0e5629041a980510459008608e8025099a133c6cb803b026e004c0e68e090c9219042ff8d9300421ec472d81ef028203fc54f83ff02fe379c18f814b052e1e62010c11d004a1334267803b015e365c7048649026e10a423a8105097200843538089124d008670486411b2636b40f186bf0136073432485ff01c219d42f1864b0b4636c482386e913a23d7c70080cf0892021403f82f901a203240f484e30a4e08ac01084a4823b0094057803b00261d54454810791720e444584025820a02bc0098025032a22a2012c10505620aec0124105815e004c44789b5023a02bc08340f3815e004c2ac85310aae14bc079888f0f1226ac4ea89b5053e050407f881300760ffc2d181050c92178c31f812702ee270c02880b2824f0a7c0a784a3077601f4199850681e704ac31a86410a621564057801302820854079803b024e381a095c4cf0a5614bc29885590a3602bc009814101fe03cc09383ff0256183411f8427000613ec3958029141e32e2079c0ff01e504ae41680e51149049e14d82b11149047615a88e6820b223c08289aa812f0ab404b40a183a6028208ac019048904062b8878281a307840f540cb8d9a1d82063c1cf0f4d027e12385ea80d3034c7e6867e80bb04dc7158a4a80a73d9461e404590ba0aac4174025815e243a00dc01b008a0d1c796872b1dae009404f805d01962d640298224804b394c0088f2d0e563b5c02d805d07d20f9c065822500a6009404f834b09ea05dc03483a909ca0c0c6b18c371135027e219825a804b394c008800d00b60eb4695836302b600941b94053813e01da012c0250446394c0088f2d1dae107c11082dd0382031c0958226804b16142c38bdd044204bc0e085611ba9006e0228025044a394c0088f2d1dae107c02d83e907ce032c029800508a6006c10e828b05bd032e02d83e9002639ec0a140539ca60034796872b1dae117c10181bb05320b2c1688bc5199221b2012c0451ca6003c7968ed7044614a4002811d1ca6088c804841f00b6009410c82f102d2163c1418d2d00a50176729841f00b636dc2d781df044600940b49009050634b473d80d100a704b40b7404580b6117c20f8ed7069a0fa41f38347008a0b8c6db801702ae3cb47298fd11fd238741098223001a061426d900900a6045400f8c37015e00ec1d58137075e0e74131814b00ba3324002891a80bb11e416c805d0e6a166c0e7809b091e0814361852103f2281a022c34d008a016c1d68ed7083e117c7298f2d02b600340b28d2b0146027c27a834301561c8411f8a2f0a122a7c7b28089040e36c4446409f80b60eb440f852d00b2009404f40a3999206c2022c34700b60fa41a6841f08be028c1d480191ca63cb406584e50022377c02282a302a604041528cc90a5a3c3a080c99914ae020c27a80ab020208fc76740a3869a3b5c20f805b1ca63cb4006815b02ca028c09388451f9e3ec4034832320c9059600983350339056e0c38fd082af005c799412784c60ea44044107938600ec3c489cb072226d202dc6c70e56059c02d85150446041c5d5884500cd041e219810680b73d74799856300b60d342ab8013083a)))) (q (q (ReplayFast.packedGroup 6 0x3ee08980ad003203ec1718071001a04046ba839104de1112080c99b111a24444e540fb815a044c038843b0bce13ec08080fa823301c44e68df51121044e27d8071015a0b8c006800913a6120c6ba83811036068408089dc822300344ec40f5856e1f82056c073015a1e3407a8817090601c207ac0ad00e600344f18019112603d41d0810113b6273c1908315001a134c01d871507aa351a080c3a9098d03d600689e30032224c3c6899f122200ea056c14100e201cc40b8051001a278c17180ad145a0f744a8864d0246191c38480de815b01cc40b807100a200344f1859d020101c60568071004a008400681110f1d02b63c580710f0e11dc056802500420744006878f204a119c3ae40ad80e205043994071801a1e3c03880f50e6600640564111856e1d7207ac071001a1e3c07a8db7022202b6056874e822304443c540f58f1a1e2c3c2843b0bde0082056c3d50f1101c63c68071022636dc3c5800d0f1e088c3b884790eba02b42338f6105861ae407a874e822701c414c8db681eb1ad42a9878880e31e2c006878f00421d7423382b701ea0744038404981fe0122088c50505861e3c05682230ee1043e1e3827106a5042e7bc8264820f1a9c36041059f76323a073c80b0922269a056c7811be61d72038c07103a60064399406981fe13ec047806901ce2a7c0e5853d0486022450d881080d303fc27d808f153e14f43e7822303ea12440ee4049945e023c4f140258e5600342d780af044600940248c370846135a024c00d0b5e077c6db8bad044600941b881531f520aa416781970b1a3cf41a482f3065501060348c36804b050400bcdb703be3d3c111803304fa03fa006c01b0b4e00340078158801b006c2d38013001a0504016872b002e010418f80250b2240b402482cb03aa0a5c8268a7d03ca0d4a012c0250791010600980ac804b2d9470c831f1bc1003600980ff020e1cac2d38025001a01041d38104804b005c0128809020e1cac2d384f7075e041418f8260820f1cac00b8025004608d46d18a5708662eaa012c2990026005c10a80ff057e04440d8805505ca00941d18f670f1904162b284b3186d03de7e988292065033e27d84d2819b231404487c4813f105c04f40bf8eae119c3ac40bb8e92119c3a240b1819a0022056c5a702f5017e3df803b14b20e4454940098012211c0a0800b1492017c54582751391017e0058a490012211c00c88b70f5e01cc02f8a8b0b6a2eb44ff8a7f14de044c4f4405f801629243d780731bc619242ff86450d06168c0048847003222dc0e58a7919da24946218a7f0112033c26f80bf1e19002e004801f108d00263d780730012002c2d78d55124a22dc044805f14dd002600487af039e04a40398a25015a22dc0588a49201e0a844d786450c9217cc53c84f701ce29fc08680bb1f6502c60ff80ad944a0b5400487af039e01cc0ec800b1b6e0a644e4892504ee2a2c5d6822314fe29e44bc810d01d239247418a850c46189c2f98675026202c408c81c306662744537400b8012041c52440098f5e01cc00580ad1492002454280f7144a36dc14c8e49124903de09480ad149216bc07b4009825202b452485af0012289407bcd550361002600587af039e08443d78073124a0024002807d1c6902b600582e31c51002e0568a4901ee2a2c4e480730b46002c4ff810b052203a453c400b80e6049453f800b14f103de0568a49020a22dc0ec80730b4603da082c16b0f5e01cc0568a491bc619242ff86450be6272462181051f31041e13989c8817717fc0a7810f0175041604489248203074417686450be639e437b40f783a209e417680f707461eba07bc1d104f20bb432386bd0c9219d42f186450d060b4c24187290e4e29bc04e86e90eee36bc4e88ea505fe013c0258439086e111c032806101e6032408486f281e709e408686031d4e1bc4379400b81d209cc00540e19f5e0afa06cc947106a1f2205bc12104bd00ae00c802a815332541058d5e8133026405b40958032025203ac0750151027e0bb8543013d034679c828100260b3202fc09d08ee073c05a8a1b0bb617744e4866f0bf60d6c19980d1116e0aec072805f02fa05447058a8481a3073c50d80b112b22892058c1cf1c6a02b6111897880bf073c45b8a2501120b540a781b5021a042c53f84f713fd014e8038220804f009c3958b86804f009c00d8b94804f0c145b58b93085a07845c3841905ea009c00a905d06922e2c22380530d32193c30584951e7a2e5c24d849916f22e3406c830309ee08e2029c05300a9009e5c3802700be015476a8b9707062e42013cb8717262dac5a6802703de10b40f084191576372432786510cb635c46c08d7901622e2466485b3063613cc7658f2309be11dc2438e5b01ee189403084470eca06b429280ac8163009c22f80ef00cd017e0298b86804f2e1c058802700a70e145c8402781622e1c5a68b6f041611240298b9300be106422f8dc9190a350c0138a2b0c9e194c243817502e205dc6be8da103ee3c4c04d85231b1902c602a80531daa2e5a029cb4d16de2e1c7698b90805b0ea47174021805a26fc4d88783137626cc23b809d004235cc36085e30cea181c7af880d19da3bda010c9bb136210ec3c689b30f06034404e8053101a3d9401080c7024a2862029c9bb136210ec3c685b5175a0402016c783005a) (q (ReplayFast.packedGroup 6 0x166082805880eb36c45364071844a08442168f4880db26544648a3d127a1f2202bc0a91815012e5ec856e8083012c79e80571f8a0bc4117822303ae0d3c00a8041015d01ae60b84f480af00641d78021009600bc79e801d002a0d3c0eb822305e205a402b850505c601ac1c9806d11f61fe47d6873500e20eac12b81471056131403a4071804209a413b8a0b14262524047406d869e005400e8c35199208a2035c04b004200bc79e801d002a0d3c0eb822305e205a402b8091023e062c282807d01b630dc253803b0c42240c7df8137074a073c26d88a11c9a38d413b85df1f4228d202bc091016d012e0eb8021002a00747aa85850b0600bc0f38f3d04460ff407e8efb0ce203540358e2c8093166c2338c22803b00946db801d058635fc207401d803e3d746db82c3058a0bbc111807100420d3c1d7802f120e079c036806b05fa13dc1fc83fd003a3e9c07080a30ff211e461b862104ee015a022c00d10ba037c02287d90582000404481cb0092212c04e80b50bba17ec5178138808b0124006885d0076037c025802510b6212c2cc84bd12b220bc02285230a9e1b6c6c9903b00f1012e024800d10ba00ec06f8001011620e438382b70c8a192432186830c7e19d435a804b10b21484798885b07c201cc42a8e7d06be34341c6404b856e167401d800110960274025885b1c9e3cc441785791c76382a025c001109602741f080731cfa38841ac807d0666012a024c00d10ba00ec06f800107aa0f3c3ec885910960274024802507c2022c41c80731cfa167438382b71c42192403e86751c2e012a024c00d10ba00ec1ea87d9009225647ae83af004213dc80240498076216c000800d10ba0f3c42c884b0b3202741ea87d901be022c41c82b71c4201f4731814900420b3405e86311d7e3ac4024821680f3088c40140759d82187c7414071801a134a034c22305920b0c012830680c30af4010400180021cbc3a28731001a1d2405d82c10e7a11dc03480250e8e3d8435c86b500c101a63a2873d08ee00043978731001a1d2416080bb0e72085481240618aa61cfa000c061004a003401087490e8e12fc00087450e7610ec6d5873080c31cfc006874900c20f840344001801a1d24291873712b2000439f40698e8e000439b852300421ce43a2873108ce38f2030c53d00c202ec39840618e7a01a43a2859b0e821ce43a2873b08ee069424740018e8a1cc423382250422076403083cf0e860cfc758873d08ee01c43a0904d1bd60874010801b0be2034c26184ab0b562f1c63787471f620e0426f80011f2101c63a2873d08ee1ce4034873108ce0f8403884f70f2101c6078874480c301c45d68069044a01c42d581d90e8201843a18e0b209a3ac422e8deb043a034a030c7310e8a119c1af806080e31d14398846700d21ce43a384bd1f62030a034c739056e1cc2030c7450b36030439c404b83860522024c36906d6057c00d81d906223d2c087806707ce0e5400e83bd043e01d2010c049007601240258021004a1e3403889c300c201e41d5406180960084012878d00d2166402480710032088c44788e7026e072c0304069822201260258021004a01fc0428049001a134c3c680690096007c010407f810a0124006800900fe225a042c085003201240258021004a00343c68071014e002c111894b12b237cc07340a7801a006c04280190092012c01085af014e206c6aa8223101637cc3fb40a78092012c0108025001a134c3c6807100a2124411189550e2a119c5e340858032012c0108025044621aa024c04b00420094024800d13c61c54111804b004216bc75480710032205c0e780250f1a00344f1859903be01cc1d780510476267c131895902d101260258021004a00344f187150f1a166403888930092072c1118db706760b3c14c8e5d05c2277a03fc0710396012c01080250f1a003411188ef12aa022435086eb1c9901e624880a680c3119c0448e50809f137c7f2404b80e202b4025806100f20064027881101ea0e42027c04f0f1a01e41f08061009601c403f82b711ca0db4474407f809e1e3403c8071015a012c2d186f900a20f840e98391081227344cd86450c92043427685f30bc624a405980dd00fa042a03cc04b015a168c038807900a201fc1c8888d13ce239203fc07902520184025804f0f1a01c405682e3057222346ba836d04ce049408c4079809e1e340a0804b015a01c4006881108fa0e42030c00d13a601c4056804f0f1a012c00681411036018402885a303a60b8c04e839106da1fac03c89dd06263fb4222406180e200341f089d306da2772025c9c1001a272405680710096179c471404b80c2203c386870f001a272402780ad00e2012c38488e28097027423b85a303a60b4c32486410c8e178c33a86bd0dd20d74752804b085611942308e710882147435281ab0cb6138c18e4061809e05043c6404f80e202b40e982e3001a044c07d870d138211dc04e804f025200644458c431c2a38046d886d90c92021403f85e30c7e19d43748e1106ba3bc42e48d8102aa0f4c75a404f80e203ec4e0809d015a11dc386870f022613ec2d181d305a60b8c422880f1bc637dc6c787770c020cf432286490c82013c0258439086e118434186751c2201840798ecd0cba147c062869c81f713ec03880ad05c6120c07d88111aea0e0440484f71029) (ReplayFast.packedGroup 6 0x12bc21085cb08b100de00b8035001a134c7e780dd199200d400680df05ee3f3c48587e70e3e0a4466d866118c100d60088224806312f400684d31ab900be7fb87e4804709dc01040158396072400040059b6e0b0c002822318090016111801500420b0c020800d0036003c002827700460064022843b2026015a011c00f0036002405884bf0032029464b4015801a033c0074011804600c40088223001e00bc01a80231e7a005403384fb175601e408140238022019c1118035006e1cac0688022806f088c008802f001e13ec010872b04ea2eac5fb839f103a3a5c00c8c32806b00d4008802f1e7a01a201ac01100ce00440078baf0036067c106811b002a02340104011806e0d3c017802100220bec6e08f3d00d60fe47d3803507d20bf44834037805a087410d80110446003c27d800d07ce0a1c16882cd03360064142839c805b1cac011c005005e006c81480390446003c27d800d19da0122008c02f04460044395800f007610ec27d802d004600a467d8037086600e467680b8805b00bc395800f007610ec111802f001e13ec00d8f9f16ea10cc0414023841200bc007803b08761cac008822309f61c841f38433007200b400680230172009a01dc72b0022088c017800f09f6000c01d82090e4231fc1f38039005a00fa01dc011000600ec3958223005e003c27d801b19ea00545ba803907360fa409f803f801a012201dc01b009500be111802f001e13ec03b8066805f003c27d807700e6084400683e9016200240178117004100be00680090162003c039859f0f3a1c6451f80a1013a11dc6118ea514361bb435d86c119e2020404385f30d061b3c2f180190dd220cc01f802f00760434753804f1d1a018c099403b810e020400d8fc101922bf40848065026500be00d8c6d1dbe3f02008c00f09f600ec008822300ed0046008802f008e1cac03d4047802200641118021001a21da01dc2230022006c010872b005e006401d8a03198a0034058403b804e01b401b402f805e01bc04a403780060cbc3958cb88047011402887a1056e1f1a008c00d0446003c010872b0022008c00182bd055e1e9441e8a6104ee0172011c02109f610ec05e8045004e014419787a1055e32e2008c00f09f6006c422905101623312007c72b00fe003c1128299007601c400d8011002a00bc79e8d8b1f8a3f1c1a08013032216ac5d6859716ea2ee41a582570a86017a008c07f001e00ec03880230a2a004476a803710ca0b42011c07f044a003c01d80710036008c023821b043a014c27a8b7516b2178427a800d07d216ac5d68f3b01a60d2c14480ab186e027c5dc405380fa011e03f8225007601c400d80752051008e03f800f044a00ec038801b1cae3b541fc8fc50046014c81440239cae0fec0108ed5003618b45d88deb191e143401182d1038e0624023808599922ee412080aa80ff009401d406b80d6332203ec01b01dd01b600d8f06801f00ec012803b00e2006c112800f00da1cac7ce8075003603bc7ce407b80363e740148003065e03bc127406d801e01c4034c72b00362fdc80e820d1779003e112803b005e003c28b8ead0681003e1a782250076003c038806900da01d61d3803880db01c401d800f069e01a400a8ff9001e0fa42d58bad066d01a600d8cfb16ea0824390807b1ff100ee006872b00d200ec112821100e2006c03680292062000c197841118c610b478e8d710d4a10f4233807f154101b601d82d1003201b2034c06d003200ec034406d807601c4036800d00ea01f402887a3056e1f2203ec83b056e217a03ac07100da0f6401d807480db01b401d802900fa004c034c069004101f601d806d0052009c030885f1fde298a03dc01503fa24b2036c00d00f600ec036829900e201f400d872b16e901f603e807f0f8a297c1aa8ab280ff119c53183910f9101f654e8467154101ee01d829900e20f6403ac07b0f4600043db81d108ee4094006807480f7014441d8391109901b6036802707b201c400d800d00ea1cac7cf407588ce076c02887c880db00ec112806d09ee00e4068839e80db0c4c14c803b00e201b436f8013009101b63c880b900ea02cc028806d107501e601784f7007201bc1b780b680eb1e4405c85db0cde3d7c13f4049862610cc05c80f70f22012413f406d872209fa034c195057622aa01dc22300e201a403680751322033446287c5039636dc14c8e4d0bba17ec010803b07aa060a03ac07100d201b400f807500f2201444181c90112286c4bf407988f21b4404d86c11cfe178c30387da80eb007c038806900da03e4010406d801a232455980d900da00344ca87c90396026c05a85dd0bf600846db829900ea217c00687c903962aac1708db9156101d60e580b50bba17ec072817d0352031a034c5af001a01c400c8d5500ea01a442f89950f9228f40f88051039e092203ac5af1aaa00643e2804513220f6451c81cf03e2293c54e40699b6e16bc6aa801900e201a403a877b00a2009c3fc84f7131a0db44bf40759be61e6c02881cf1d1101c6039800d001201c401285af00ea355451182231be625da03ac071004a1eb4006800900e622d403d81cb143629b2038c00d209e01cc00680b100e21eb403a8a4680e301e400680b100361cac0a0807d103e317c67a8cd320be01c203ec00d00b101e6112802700ee009c0068141103e))) (q (ReplayFast.packedGroup 5 0x342d58bad00b200bc0198037199200c480c8288806f1f9c074891a806316ac2398cc8805f00bc2a4837a802300a40b0400980220022016c21104f500ae67f803d1a2900a606f812900a23b6c06583090ed9005e01a80168047167c23c82e8803b088c004c01d044a009400680090046037c46888db0fbe10ec00c8203026e0f540184023801208940248023003e00ea011c225001a007c403401d844a00940234009804204dc074813700120894012802b005a0894014801d1a7e00343be83d50e9900260068037001e12f40118993001201743be4037844a009400688db097a2362015c137044a0094015802d805a037c46888d90b3e0102016c1cf001a003c0168ef300463bd401b897309ee255a01bc02300ba256c27b898a80570894012800d0ef21dec3be87750eb610ec2338779044a00943bd859f001a1df401586bb0d721b3c35a854b09fd00ae246877880530094014803700961f7c00680df0056236c38086ff0eb6236402180190b36148c101814f026e234425e809707aa3f54372803f0e26060407580e30bc60b5c02680988097003402481fe8077000440187cd002a022450d87fe806f003401d8025132a236c6db8037059d00ee014803b004a264406f80430a4604dc0248881029e035a024c5af000a3aa201dc0250076011e00788d88077166c01d8467026e2344020c75b0876014409a8020807704dc2cd80290086148c25e85511eba010401d4043854e0082020c005097a166c2a6803f91a21b8c35e86e10d9e122201dc20300c21554371887d0d7a10ec8254029807625ac014887b00321fec01f88cf006f001401b403f807625ac014887b00321fec3b9895f09062582014c961005200ec4b5800d12da25a43b9843b119e01840448107209500a6006802912d900ee3b9800d004a25b401d887b00321fec1f0896712c20db44b1403b92be25a43b982b912c20e444b140398042039413b8032806f092c010403380ce004c02a402d8b3e16644c9402b8eb6073c0e583d70fbd00a61ea81368037000477188631049005e7e78066802700840098019027a0454019872b1cae3b5402186ad07f20fec5b281c11bd6401c042802b005a088c479890b1ba637f44c788fe8027005c0128ed5002e3f1c00980ff03b200cc3644013844a005c07f80131dd631240fd84fb001e008406e81c50436356c0cc80331cae010c76283f91efe0c940148cfb0276207c06f80070b36006c01b80010fca35d43f4403781be23dc02886f30ec1006e48587e713f20a4200bc1fb002e00d400684d300363f3c1128037004e001c2a282fb059a0b440c7815d094e024c1a98f7507ce) (q (ReplayFast.packedGroup 4 0x2c00280170eae00e4000400d8016000c003800f00120084002800d1b6e0a6400b800104ee00e43ac80bf0ea612fc21d83648013000c0048f5c80173d7400140098006007c0018013001a001c002800f0012231c01c885c8013000c00580070012026c00786a100221b0400a80891d21004e001801f0006001c0028021001e004c0228277057d004e0018007001a00146db8009002600643ea85f7108200b4003800f09f6410a00cc021000e003c25f80090876008c2bb8daa8027000c003800908f2008400780050136375c13b81b0800f000c7ae800300420034003876f004a1db425f80df0ec6005c000801d04ee0c02003c003003a005c0098006802f007c00140138006009406f802100261fcc3f384bf0602101447d84f70fd9004e04d80df08f200840098033002e375c01b40178006008401980e9004a24da009c003004a008482188fa802311e43ac87dd0136375a003c00301be0094006876f128e1fd4248800a800700840038019001a21dc16880030026016c00840138042001c00c800d10ee0b440098035075a0ffc10180ed05b50046010872b000e21dc0158002800f001c0178016800f00bc010803520863f3c013800d000e0044491890b11e641440de82e680233f3c01380cb002200a4159801b0fe500be010872b006a) (ReplayFast.packedGroup 0 0x60024003800f001a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20644 : (runProg 6 (evenMask 217) (s20644,get4 s20644 0) p20644).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H4_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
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
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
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
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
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
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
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
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z739 := (m.upC 14 0 [6, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z745 := (m.upC 14 1 [15, 30] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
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
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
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
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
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
  have Z2189 := (m.sepC 42 (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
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
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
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
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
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
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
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
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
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
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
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
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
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
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4253 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4255 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4381 := (m.poolC true [25, 35] [16] 0 0 (by decide))
  have Z4383 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4585 := (m.poolC true [35, 61] [16] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5953 := (m.poolC false [3, 5] [30] 0 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5981 := (m.poolC false [3, 27] [30] 0 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6053 := (m.poolC false [5, 27] [30] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6121 := (m.poolC false [9, 27] [30] 0 0 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6279 := (m.poolC false [18, 45] [46] 0 0 (by decide))
  have Z6285 := (m.poolC false [18, 53] [30] 0 0 (by decide))
  have Z6301 := (m.poolC false [20, 27] [30] 0 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6401 := (m.poolC false [24, 27] [30] 0 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6473 := (m.poolC false [27, 43] [30] 0 0 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6489 := (m.poolC false [27, 57] [30] 0 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6521 := (m.poolC false [29, 51] [30] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [24, 27, 36] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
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
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h44 h82 h84 h86 h88 h90 h92 h102 h104 h106 h110 h112
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u18 := (R u82 Z864 82)
  have u20 := (R u84 Z970 84)
  have u83 := (R u88 (R u84 (R u82 Z997 82) 84) 88)
  have u68 := (R u88 (R u84 (R u82 Z1008 82) 84) 88)
  have u116 := (R u88 (R u84 (R u82 Z1009 82) 84) 88)
  have u24 := (R u88 Z1182 88)
  have u38 := (R u102 Z1924 102)
  have u40 := (R u104 Z2030 104)
  have u103 := (R u112 (R u104 (R u102 Z2058 102) 104) 112)
  have u100 := (R u112 (R u104 (R u102 Z2067 102) 104) 112)
  have u120 := (R u112 (R u104 (R u102 Z2070 102) 104) 112)
  have u72 := (R u112 (R u104 (R u102 Z2071 102) 104) 112)
  have u48 := (R u112 Z2454 112)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have u111 := (R u127 (R u112 (R u79 Z2437 79) 112) 127)
  have good : Claims4 f s20644 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4959 u106 106),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R (R Z1071 u81 81) u86 86),(R (R Z5629 u103 103) u120 120),(R (R Z1071 u81 81) u86 86),(R (R Z1071 u81 81) u86 86)⟩,⟨(R u113 Z2530 113),(R Z7024 u116 116),(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3458⟩,⟨⟨Z250,(R Z5099 u120 120),Z250,Z250⟩,⟨Z1478,(R (R Z5780 u100 100) u120 120),Z1478,Z1478⟩,⟨(R u127 Z2850 127),(R Z7432 u92 92),(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3718⟩,⟨⟨(R (R Z509 u90 90) u106 106),(R (R Z5355 u86 86) u103 103),(R (R Z509 u90 90) u106 106),(R (R Z509 u90 90) u106 106)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6311,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z3093,(R Z7693 u110 110),Z3093,Z3093⟩,(R Z4255 u86 86)⟩,⟨⟨Z695,(R Z5487 u103 103),Z695,Z695⟩,⟨Z2146,(R (R Z6815 u68 68) u116 116),Z2146,Z2146⟩,(R u63 Z3247 63),(R (R Z4814 u72 72) u90 90)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4983 u103 103),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1181 u83 83),(R (R Z5669 u100 100) u120 120),(R Z1181 u83 83),(R Z1181 u83 83)⟩,⟨(R u113 Z2575 113),(R Z7110 u92 92),(R u113 Z2575 113),(R u113 Z2575 113)⟩,Z3538⟩,⟨⟨(R u15 Z318 15),Z5127,(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1504,(R Z5837 u103 103),Z1504,Z1504⟩,⟨(R u49 Z2930 49),(R (R Z7574 u92 92) u110 110),(R u49 Z2930 49),(R u49 Z2930 49)⟩,Z3769⟩,⟨⟨(R u79 Z555 79),(R (R (R Z5379 u86 86) u100 100) u120 120),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R (R Z1812 u100 100) u103 103),(R Z6559 u116 116),(R (R Z1812 u100 100) u103 103),(R (R Z1812 u100 100) u103 103)⟩,⟨(R u63 Z3127 63),Z7732,(R u63 Z3127 63),(R u63 Z3127 63)⟩,(R (R Z4560 u100 100) u103 103)⟩,⟨⟨(R u15 Z726 15),(R Z5519 u90 90),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R Z2238 u111 111),(R (R Z6834 u44 44) u68 68),(R Z2238 u111 111),(R Z2238 u111 111)⟩,(R u63 Z3271 63),(R (R Z4856 u72 72) u120 120)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z5016 u100 100),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1292,(R (R Z5710 u100 100) u106 106),Z1292,Z1292⟩,⟨(R Z2671 u20 20),(R Z7142 u116 116),(R Z2671 u20 20),(R Z2671 u20 20)⟩,Z3614⟩,⟨⟨(R u1 Z414 1),(R Z5176 u106 106),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1520,(R (R Z6015 u68 68) u110 110),Z1520,Z1520⟩,⟨Z2981,(R (R Z7639 u92 92) u110 110),Z2981,Z2981⟩,Z3831⟩,⟨⟨(R Z613 u68 68),(R Z5410 u86 86),(R Z613 u68 68),(R Z613 u68 68)⟩,⟨(R u102 Z1906 102),(R (R Z6691 u110 110) u116 116),(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨Z3188,(R Z7767 u116 116),Z3188,Z3188⟩,(R Z4745 u72 72)⟩,⟨⟨(R u79 Z748 79),(R (R (R Z5543 u90 90) u100 100) u103 103),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z2340,(R (R Z6880 u68 68) u110 110),Z2340,Z2340⟩,Z3325,(R Z4892 u72 72)⟩⟩,⟨⟨⟨(R u1 Z201 1),(R Z5073 u86 86),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R (R Z1389 u83 83) u92 92),(R Z5751 u120 120),(R (R Z1389 u83 83) u92 92),(R (R Z1389 u83 83) u92 92)⟩,⟨Z2755,(R (R Z7342 u83 83) u92 92),Z2755,Z2755⟩,Z3649⟩,⟨⟨Z465,(R (R Z5329 u86 86) u90 90),Z465,Z465⟩,⟨(R u127 (R u79 Z1599 79) 127),Z6099,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u63 Z3025 63),(R Z7666 u92 92),(R u63 Z3025 63),(R u63 Z3025 63)⟩,Z3876⟩,⟨⟨(R u79 Z657 79),(R Z5444 u100 100),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z2099,(R Z6738 u68 68),Z2099,Z2099⟩,Z3218,(R (R Z4788 u72 72) u86 86)⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R Z5584 u90 90) u120 120),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6974 u92 92),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,Z3395,(R (R Z4938 u86 86) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4966 u90 90),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1085,(R (R Z5635 u106 106) u120 120),Z1085,Z1085⟩,⟨(R u113 Z2535 113),(R Z7034 u116 116),(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3465⟩,⟨⟨Z261,(R Z5104 u90 90),Z261,Z261⟩,⟨Z1490,(R (R Z5787 u100 100) u120 120),Z1490,Z1490⟩,⟨(R Z2880 u40 40),(R Z7450 u116 116),(R Z2880 u40 40),(R Z2880 u40 40)⟩,Z3737⟩,⟨⟨(R u15 Z513 15),(R Z5362 u86 86),(R u15 Z513 15),(R u15 Z513 15)⟩,⟨(R Z1734 u38 38),Z6411,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R Z3097 u44 44),(R Z7702 u116 116),(R Z3097 u44 44),(R Z3097 u44 44)⟩,(R (R Z4304 u86 86) u120 120)⟩,⟨⟨Z703,(R Z5493 u106 106),Z703,Z703⟩,⟨Z2156,(R (R Z6820 u68 68) u92 92),Z2156,Z2156⟩,(R u127 Z3252 127),(R (R (R Z4819 u72 72) u90 90) u106 106)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4990,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1236,(R Z5681 u103 103),Z1236,Z1236⟩,⟨(R u49 Z2595 49),(R Z7116 u92 92),(R u49 Z2595 49),(R u49 Z2595 49)⟩,Z3543⟩,⟨⟨(R (R Z349 u72 72) u103 103),(R Z5141 u106 106),(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨Z1508,(R (R Z5851 u106 106) u120 120),Z1508,Z1508⟩,⟨(R u113 Z2943 113),Z7578,(R u113 Z2943 113),(R u113 Z2943 113)⟩,Z3810⟩,⟨⟨Z565,(R (R Z5391 u86 86) u103 103),Z565,Z565⟩,⟨Z1821,(R Z6587 u110 110),Z1821,Z1821⟩,⟨(R u63 Z3140 63),Z7740,(R u63 Z3140 63),(R u63 Z3140 63)⟩,(R Z4587 u100 100)⟩,⟨⟨(R u15 Z731 15),(R (R Z5524 u90 90) u103 103),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u112 Z2275 112),(R Z6838 u68 68),(R u112 Z2275 112),(R u112 Z2275 112)⟩,(R u127 Z3294 127),(R (R (R Z4861 u72 72) u100 100) u106 106)⟩⟩,⟨⟨⟨(R (R Z139 u68 68) u83 83),(R Z5031 u103 103),(R (R Z139 u68 68) u83 83),(R (R Z139 u68 68) u83 83)⟩,⟨Z1300,(R Z5716 u100 100),Z1300,Z1300⟩,⟨(R u49 Z2707 49),Z7162,(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3618⟩,⟨⟨(R u65 Z434 65),Z5192,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1542,Z6043,Z1542,Z1542⟩,⟨Z2990,(R Z7643 u92 92),Z2990,Z2990⟩,Z3848⟩,⟨⟨(R (R Z617 u68 68) u92 92),(R Z5418 u90 90),(R (R Z617 u68 68) u92 92),(R (R Z617 u68 68) u92 92)⟩,⟨(R u104 (R u102 Z1954 102) 104),Z6711,(R u104 (R u102 Z1954 102) 104),(R u104 (R u102 Z1954 102) 104)⟩,⟨Z3197,(R Z7794 u116 116),Z3197,Z3197⟩,(R Z4750 u72 72)⟩,⟨⟨(R u15 Z759 15),(R (R Z5550 u90 90) u100 100),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R (R Z2344 u110 110) u111 111),(R Z6889 u92 92),(R (R Z2344 u110 110) u111 111),(R (R Z2344 u110 110) u111 111)⟩,Z3351,(R Z4903 u72 72)⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z5077 u86 86),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1397,(R (R Z5763 u100 100) u103 103),Z1397,Z1397⟩,⟨(R Z2774 u38 38),(R Z7353 u83 83),(R Z2774 u38 38),(R Z2774 u38 38)⟩,Z3665⟩,⟨⟨Z475,(R (R Z5334 u86 86) u90 90),Z475,Z475⟩,⟨Z1629,Z6131,Z1629,Z1629⟩,⟨(R u127 Z3049 127),(R (R (R Z7679 u44 44) u92 92) u116 116),(R u127 Z3049 127),(R u127 Z3049 127)⟩,Z3880⟩,⟨⟨Z669,(R Z5451 u120 120),Z669,Z669⟩,⟨Z2121,(R Z6747 u68 68),Z2121,Z2121⟩,(R Z3227 u110 110),(R (R Z4793 u72 72) u86 86)⟩,⟨⟨Z937,(R Z5595 u120 120),Z937,Z937⟩,⟨(R u112 (R u104 Z2498 104) 112),(R (R Z6979 u92 92) u116 116),(R u112 (R u104 Z2498 104) 112),(R u112 (R u104 Z2498 104) 112)⟩,Z3417,(R (R Z4944 u86 86) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4971 u90 90) u103 103),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1129,(R Z5650 u120 120),Z1129,Z1129⟩,⟨(R u49 Z2542 49),(R Z7067 u83 83),(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3501⟩,⟨⟨(R u102 Z282 102),(R Z5109 u90 90),(R u102 Z282 102),(R u102 Z282 102)⟩,⟨Z1495,(R (R Z5821 u103 103) u106 106),Z1495,Z1495⟩,⟨(R (R Z2884 u24 24) u40 40),(R (R Z7483 u110 110) u116 116),(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩,Z3743⟩,⟨⟨(R u15 Z525 15),(R Z5367 u86 86),(R u15 Z525 15),(R u15 Z525 15)⟩,⟨(R (R Z1762 u100 100) u106 106),(R Z6489 u92 92),(R (R Z1762 u100 100) u106 106),(R (R Z1762 u100 100) u106 106)⟩,⟨(R (R Z3119 u92 92) u116 116),Z7722,(R (R Z3119 u92 92) u116 116),(R (R Z3119 u92 92) u116 116)⟩,(R (R Z4384 u90 90) u100 100)⟩,⟨⟨Z711,(R Z5506 u120 120),Z711,Z711⟩,⟨(R Z2214 u44 44),(R (R (R Z6825 u68 68) u92 92) u110 110),(R Z2214 u44 44),(R Z2214 u44 44)⟩,(R u127 Z3257 127),(R Z4827 u72 72)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z5000,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1260,(R (R Z5690 u106 106) u120 120),Z1260,Z1260⟩,⟨(R u113 Z2632 113),(R Z7125 u116 116),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3572⟩,⟨⟨(R Z375 u40 40),(R (R Z5150 u100 100) u106 106),(R Z375 u40 40),(R Z375 u40 40)⟩,⟨Z1512,Z5868,Z1512,Z1512⟩,⟨(R u113 Z2953 113),(R Z7594 u116 116),(R u113 Z2953 113),(R u113 Z2953 113)⟩,Z3816⟩,⟨⟨(R Z587 u44 44),(R (R Z5397 u86 86) u106 106),(R Z587 u44 44),(R Z587 u44 44)⟩,⟨(R (R Z1839 u40 40) u44 44),(R Z6615 u110 110),(R (R Z1839 u40 40) u44 44),(R (R Z1839 u40 40) u44 44)⟩,⟨(R u127 Z3154 127),Z7758,(R u127 Z3154 127),(R u127 Z3154 127)⟩,(R (R Z4735 u72 72) u86 86)⟩,⟨⟨(R u15 Z737 15),(R (R Z5532 u90 90) u100 100),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z2295,(R Z6847 u68 68),Z2295,Z2295⟩,Z3317,(R (R (R Z4876 u72 72) u103 103) u106 106)⟩⟩,⟨⟨⟨Z159,(R Z5040 u106 106),Z159,Z159⟩,⟨Z1311,(R Z5732 u106 106),Z1311,Z1311⟩,⟨(R u113 Z2731 113),(R Z7171 u116 116),(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3633⟩,⟨⟨(R u65 Z446 65),(R (R Z5317 u86 86) u100 100),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R (R Z1552 u86 86) u90 90),Z6063,(R (R Z1552 u86 86) u90 90),(R (R Z1552 u86 86) u90 90)⟩,⟨(R Z3013 u90 90),(R (R Z7649 u92 92) u116 116),(R Z3013 u90 90),(R Z3013 u90 90)⟩,Z3861⟩,⟨⟨(R u15 Z622 15),(R (R Z5428 u90 90) u120 120),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u104 (R u102 Z1966 102) 104),(R Z6721 u68 68),(R u104 (R u102 Z1966 102) 104),(R u104 (R u102 Z1966 102) 104)⟩,⟨Z3201,(R (R Z7837 u110 110) u116 116),Z3201,Z3201⟩,(R Z4757 u72 72)⟩,⟨⟨(R u15 Z764 15),(R (R Z5564 u90 90) u103 103),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z2355,(R Z6897 u110 110),Z2355,Z2355⟩,Z3372,Z4908⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z5082 u86 86),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1404,(R (R Z5768 u100 100) u106 106),Z1404,Z1404⟩,⟨(R u102 Z2796 102),(R Z7411 u92 92),(R u102 Z2796 102),(R u102 Z2796 102)⟩,Z3683⟩,⟨⟨Z482,(R Z5341 u86 86),Z482,Z482⟩,⟨(R u88 Z1647 88),(R Z6151 u44 44),(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨(R u127 Z3057 127),(R (R Z7683 u92 92) u110 110),(R u127 Z3057 127),(R u127 Z3057 127)⟩,Z3885⟩,⟨⟨Z682,(R (R Z5466 u100 100) u106 106),Z682,Z682⟩,⟨(R Z2133 u106 106),(R Z6782 u68 68),(R Z2133 u106 106),(R Z2133 u106 106)⟩,(R u63 Z3233 63),(R (R Z4799 u72 72) u90 90)⟩,⟨⟨Z1025,(R Z5605 u120 120),Z1025,Z1025⟩,⟨(R u49 Z2511 49),(R Z6989 u116 116),(R u49 Z2511 49),(R u49 Z2511 49)⟩,Z3433,(R (R Z4949 u86 86) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4977 u90 90),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1154 u24 24),Z5661,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u49 Z2547 49),Z7097,(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3517⟩,⟨⟨(R u15 Z305 15),Z5116,(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1500,(R Z5826 u103 103),Z1500,Z1500⟩,⟨(R u49 Z2920 49),(R Z7567 u92 92),(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3756⟩,⟨⟨(R u79 Z544 79),(R (R (R Z5374 u86 86) u100 100) u103 103),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z1787,Z6539,Z1787,Z1787⟩,⟨(R (R Z3123 u92 92) u116 116),(R (R Z7727 u110 110) u116 116),(R (R Z3123 u92 92) u116 116),(R (R Z3123 u92 92) u116 116)⟩,(R Z4513 u100 100)⟩,⟨⟨(R Z720 u110 110),(R (R Z5511 u90 90) u100 100),(R Z720 u110 110),(R Z720 u110 110)⟩,⟨Z2223,(R Z6829 u68 68),Z2223,Z2223⟩,(R u63 Z3265 63),(R (R Z4842 u72 72) u106 106)⟩⟩,⟨⟨⟨Z88,(R Z5009 u120 120),Z88,Z88⟩,⟨(R (R Z1285 u81 81) u90 90),(R Z5705 u120 120),(R (R Z1285 u81 81) u90 90),(R (R Z1285 u81 81) u90 90)⟩,⟨Z2658,(R Z7132 u44 44),Z2658,Z2658⟩,Z3593⟩,⟨⟨(R (R Z379 u24 24) u40 40),(R (R Z5165 u103 103) u106 106),(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨Z1516,(R Z5959 u68 68),Z1516,Z1516⟩,⟨Z2965,(R Z7633 u92 92),Z2965,Z2965⟩,Z3827⟩,⟨⟨(R Z591 u44 44),(R (R Z5402 u86 86) u106 106),(R Z591 u44 44),(R Z591 u44 44)⟩,⟨(R Z1894 u38 38),(R Z6659 u110 110),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u127 Z3166 127),(R Z7762 u44 44),(R u127 Z3166 127),(R u127 Z3166 127)⟩,(R Z4740 u72 72)⟩,⟨⟨(R u79 Z743 79),(R Z5537 u90 90),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z2318,(R Z6855 u68 68),Z2318,Z2318⟩,Z3321,(R (R Z4884 u72 72) u106 106)⟩⟩,⟨⟨⟨(R Z166 u20 20),(R Z5048 u120 120),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨Z1364,(R Z5737 u106 106),Z1364,Z1364⟩,⟨(R u113 Z2743 113),(R (R Z7332 u83 83) u92 92),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3641⟩,⟨⟨(R u65 Z452 65),(R Z5325 u86 86),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z6083 u44 44),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R (R Z3017 u90 90) u106 106),(R (R Z7657 u92 92) u116 116),(R (R Z3017 u90 90) u106 106),(R (R Z3017 u90 90) u106 106)⟩,Z3868⟩,⟨⟨(R u79 Z645 79),(R Z5435 u103 103),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R Z1999 u40 40),(R (R Z6728 u68 68) u116 116),(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨Z3210,(R (R Z7846 u44 44) u116 116),Z3210,Z3210⟩,(R Z4767 u72 72)⟩,⟨⟨(R u112 (R u79 Z788 79) 112),(R (R Z5571 u90 90) u106 106),(R u112 (R u79 Z788 79) 112),(R u112 (R u79 Z788 79) 112)⟩,⟨(R (R Z2370 u38 38) u48 48),(R Z6943 u116 116),(R (R Z2370 u38 38) u48 48),(R (R Z2370 u38 38) u48 48)⟩,Z3380,(R Z4918 u120 120)⟩⟩,⟨⟨⟨(R u65 Z238 65),(R Z5088 u90 90),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1413,(R (R Z5773 u100 100) u106 106),Z1413,Z1413⟩,⟨(R u63 Z2815 63),(R Z7426 u92 92),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3697⟩,⟨⟨Z486,(R (R Z5349 u86 86) u120 120),Z486,Z486⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z6255 u83 83),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z3068,(R Z7687 u92 92),Z3068,Z3068⟩,(R (R Z4020 u72 72) u103 103)⟩,⟨⟨Z690,(R Z5472 u100 100),Z690,Z690⟩,⟨Z2142,(R (R Z6806 u68 68) u92 92),Z2142,Z2142⟩,(R u63 Z3238 63),(R (R Z4810 u72 72) u120 120)⟩,⟨⟨Z1048,(R Z5611 u100 100),Z1048,Z1048⟩,⟨(R u113 Z2525 113),(R Z6997 u110 110),(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3439,Z4953⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4963 u120 120),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R Z1072 u81 81) u86 86),(R Z5630 u103 103),(R (R Z1072 u81 81) u86 86),(R (R Z1072 u81 81) u86 86)⟩,⟨(R u113 Z2531 113),(R (R Z7028 u44 44) u116 116),(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3462⟩,⟨⟨Z255,Z5100,Z255,Z255⟩,⟨Z1479,(R Z5781 u100 100),Z1479,Z1479⟩,⟨(R (R Z2855 u103 103) u120 120),(R Z7433 u92 92),(R (R Z2855 u103 103) u120 120),(R (R Z2855 u103 103) u120 120)⟩,Z3719⟩,⟨⟨(R (R Z510 u90 90) u106 106),(R (R Z5356 u86 86) u106 106),(R (R Z510 u90 90) u106 106),(R (R Z510 u90 90) u106 106)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6335 u110 110),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R Z3094 u44 44),(R Z7694 u116 116),(R Z3094 u44 44),(R Z3094 u44 44)⟩,(R Z4264 u86 86)⟩,⟨⟨Z696,(R Z5488 u106 106),Z696,Z696⟩,⟨Z2153,(R Z6817 u68 68),Z2153,Z2153⟩,(R u127 Z3248 127),(R (R Z4815 u72 72) u90 90)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4984 u106 106),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u88 (R u84 Z1213 84) 88),(R Z5670 u100 100),(R u88 (R u84 Z1213 84) 88),(R u88 (R u84 Z1213 84) 88)⟩,⟨(R u113 (R u82 Z2576 82) 113),(R (R Z7113 u44 44) u92 92),(R u113 (R u82 Z2576 82) 113),(R u113 (R u82 Z2576 82) 113)⟩,Z3539⟩,⟨⟨(R u15 Z320 15),(R Z5128 u100 100),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1505,(R (R Z5840 u106 106) u120 120),Z1505,Z1505⟩,⟨(R u49 Z2932 49),(R (R Z7575 u92 92) u116 116),(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3773⟩,⟨⟨(R u79 Z556 79),(R (R Z5380 u86 86) u100 100),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R (R Z1813 u100 100) u103 103),Z6563,(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,⟨(R u63 Z3128 63),(R Z7736 u44 44),(R u63 Z3128 63),(R u63 Z3128 63)⟩,(R (R Z4580 u100 100) u120 120)⟩,⟨⟨(R u15 Z727 15),(R Z5520 u90 90),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R Z2240 u111 111),(R (R Z6835 u68 68) u110 110),(R Z2240 u111 111),(R Z2240 u111 111)⟩,(R u63 Z3273 63),(R Z4857 u72 72)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z5018 u100 100) u120 120),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1294,(R Z5712 u100 100),Z1294,Z1294⟩,⟨Z2700,(R Z7158 u44 44),Z2700,Z2700⟩,Z3615⟩,⟨⟨(R u1 Z415 1),(R Z5177 u106 106),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1529,(R Z6023 u68 68),Z1529,Z1529⟩,⟨Z2984,(R (R Z7640 u92 92) u116 116),Z2984,Z2984⟩,Z3832⟩,⟨⟨(R Z614 u92 92),(R (R Z5415 u86 86) u120 120),(R Z614 u92 92),(R Z614 u92 92)⟩,⟨(R Z1923 u103 103),(R Z6695 u110 110),(R Z1923 u103 103),(R Z1923 u103 103)⟩,⟨Z3194,(R (R Z7788 u44 44) u116 116),Z3194,Z3194⟩,(R Z4746 u72 72)⟩,⟨⟨(R u79 Z749 79),(R (R (R Z5544 u90 90) u100 100) u106 106),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z2341,(R (R Z6881 u68 68) u116 116),Z2341,Z2341⟩,Z3326,(R Z4896 u72 72)⟩⟩,⟨⟨⟨(R u1 Z206 1),(R (R Z5074 u86 86) u90 90),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R Z1390 u92 92),Z5752,(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2757,(R Z7343 u83 83),Z2757,Z2757⟩,Z3652⟩,⟨⟨Z466,(R (R (R Z5330 u86 86) u90 90) u100 100),Z466,Z466⟩,⟨Z1606,(R Z6107 u83 83),Z1606,Z1606⟩,⟨(R u63 Z3030 63),(R (R Z7673 u44 44) u92 92),(R u63 Z3030 63),(R u63 Z3030 63)⟩,Z3877⟩,⟨⟨(R u79 Z658 79),(R Z5446 u103 103),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z2104,(R Z6739 u68 68),Z2104,Z2104⟩,Z3221,(R (R (R Z4789 u72 72) u86 86) u100 100)⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R (R Z5585 u90 90) u120 120),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6976 u92 92),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,Z3397,(R Z4939 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4967 u90 90),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1086,(R Z5636 u106 106),Z1086,Z1086⟩,⟨(R u113 Z2537 113),(R Z7035 u116 116),(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3467⟩,⟨⟨(R Z269 u38 38),(R (R Z5105 u90 90) u100 100),(R Z269 u38 38),(R Z269 u38 38)⟩,⟨Z1491,(R Z5788 u100 100),Z1491,Z1491⟩,⟨(R Z2881 u24 24),Z7452,(R Z2881 u24 24),(R Z2881 u24 24)⟩,Z3739⟩,⟨⟨(R u15 Z518 15),(R (R Z5363 u86 86) u100 100),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R Z1735 u38 38),(R Z6455 u92 92),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z3100,(R Z7709 u116 116),Z3100,Z3100⟩,(R Z4308 u86 86)⟩,⟨⟨Z705,(R Z5496 u120 120),Z705,Z705⟩,⟨Z2189,(R (R Z6821 u68 68) u92 92),Z2189,Z2189⟩,(R u127 Z3253 127),(R (R (R Z4823 u72 72) u90 90) u120 120)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4992 u100 100),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1242,(R (R Z5684 u103 103) u120 120),Z1242,Z1242⟩,⟨(R u49 Z2597 49),(R Z7117 u92 92),(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3553⟩,⟨⟨Z354,Z5146,Z354,Z354⟩,⟨Z1509,(R Z5852 u106 106),Z1509,Z1509⟩,⟨(R u113 Z2946 113),(R Z7585 u116 116),(R u113 Z2946 113),(R u113 Z2946 113)⟩,Z3811⟩,⟨⟨Z567,(R (R (R Z5394 u86 86) u103 103) u120 120),Z567,Z567⟩,⟨Z1822,Z6595,Z1822,Z1822⟩,⟨(R u127 Z3151 127),(R Z7754 u44 44),(R u127 Z3151 127),(R u127 Z3151 127)⟩,(R Z4644 u103 103)⟩,⟨⟨(R u15 Z732 15),(R (R Z5525 u90 90) u106 106),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z2278,(R (R Z6843 u44 44) u68 68),Z2278,Z2278⟩,(R u127 (R u112 Z3296 112) 127),(R (R (R Z4865 u72 72) u100 100) u120 120)⟩⟩,⟨⟨⟨Z146,(R (R Z5033 u103 103) u120 120),Z146,Z146⟩,⟨Z1301,(R (R Z5725 u103 103) u106 106),Z1301,Z1301⟩,⟨(R u49 Z2717 49),(R (R Z7163 u44 44) u110 110),(R u49 Z2717 49),(R u49 Z2717 49)⟩,Z3619⟩,⟨⟨(R u65 Z437 65),(R (R Z5313 u86 86) u90 90),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R (R Z1547 u86 86) u90 90),Z6051,(R (R Z1547 u86 86) u90 90),(R (R Z1547 u86 86) u90 90)⟩,⟨Z2991,(R Z7646 u92 92),Z2991,Z2991⟩,Z3854⟩,⟨⟨Z618,(R (R Z5421 u90 90) u100 100),Z618,Z618⟩,⟨(R u102 Z1960 102),(R Z6713 u68 68),(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨Z3198,(R Z7795 u116 116),Z3198,Z3198⟩,(R (R Z4752 u72 72) u86 86)⟩,⟨⟨(R u15 Z760 15),(R (R (R Z5559 u90 90) u103 103) u106 106),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R (R Z2345 u110 110) u111 111),Z6891,(R (R Z2345 u110 110) u111 111),(R (R Z2345 u110 110) u111 111)⟩,Z3352,(R Z4905 u86 86)⟩⟩,⟨⟨⟨(R u65 Z221 65),(R (R Z5078 u86 86) u100 100),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1398,(R (R (R Z5765 u100 100) u103 103) u120 120),Z1398,Z1398⟩,⟨(R Z2776 u38 38),(R (R Z7394 u83 83) u110 110),(R Z2776 u38 38),(R Z2776 u38 38)⟩,Z3666⟩,⟨⟨Z477,(R (R (R Z5337 u86 86) u90 90) u120 120),Z477,Z477⟩,⟨(R Z1630 u24 24),Z6135,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u127 Z3050 127),(R (R Z7680 u44 44) u92 92),(R u127 Z3050 127),(R u127 Z3050 127)⟩,Z3881⟩,⟨⟨Z671,Z5452,Z671,Z671⟩,⟨Z2122,(R (R (R Z6767 u68 68) u83 83) u92 92),Z2122,Z2122⟩,(R Z3228 u110 110),(R (R (R Z4796 u72 72) u86 86) u120 120)⟩,⟨⟨(R Z940 u20 20),(R Z5598 u100 100),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u112 (R (R Z2503 u110 110) u111 111) 112),(R Z6980 u92 92),(R u112 (R (R Z2503 u110 110) u111 111) 112),(R u112 (R (R Z2503 u110 110) u111 111) 112)⟩,Z3418,(R (R Z4945 u86 86) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4972 u90 90) u106 106),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1141,Z5652,Z1141,Z1141⟩,⟨(R u49 Z2543 49),(R Z7070 u92 92),(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3503⟩,⟨⟨(R u102 Z291 102),(R (R Z5112 u90 90) u120 120),(R u102 Z291 102),(R u102 Z291 102)⟩,⟨Z1496,(R (R Z5822 u103 103) u106 106),Z1496,Z1496⟩,⟨(R (R Z2885 u24 24) u40 40),(R Z7486 u116 116),(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩,Z3745⟩,⟨⟨(R u15 Z531 15),(R (R Z5370 u86 86) u120 120),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1765,Z6495,Z1765,Z1765⟩,⟨(R Z3120 u92 92),(R (R Z7724 u44 44) u116 116),(R Z3120 u92 92),(R Z3120 u92 92)⟩,(R Z4440 u103 103)⟩,⟨⟨Z714,(R Z5507 u120 120),Z714,Z714⟩,⟨Z2217,(R (R (R Z6826 u68 68) u92 92) u116 116),Z2217,Z2217⟩,(R u127 Z3259 127),(R (R Z4831 u72 72) u106 106)⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),(R Z5002 u100 100),(R u82 (R u65 Z69 65) 82),(R u82 (R u65 Z69 65) 82)⟩,⟨Z1274,(R Z5691 u106 106),Z1274,Z1274⟩,⟨(R u113 Z2634 113),Z7127,(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3575⟩,⟨⟨(R (R Z376 u24 24) u40 40),(R (R Z5154 u100 100) u120 120),(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨Z1513,(R Z5872 u120 120),Z1513,Z1513⟩,⟨(R u113 Z2955 113),Z7596,(R u113 Z2955 113),(R u113 Z2955 113)⟩,Z3820⟩,⟨⟨(R Z588 u44 44),(R (R Z5398 u86 86) u106 106),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1871,(R Z6619 u116 116),Z1871,Z1871⟩,⟨(R u127 Z3162 127),(R (R Z7759 u44 44) u110 110),(R u127 Z3162 127),(R u127 Z3162 127)⟩,(R (R Z4737 u72 72) u90 90)⟩,⟨⟨(R u15 Z739 15),(R (R Z5534 u90 90) u103 103),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨Z2300,(R (R Z6851 u44 44) u68 68),Z2300,Z2300⟩,Z3318,(R (R Z4877 u72 72) u103 103)⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z5041 u106 106),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1341,(R Z5733 u106 106),Z1341,Z1341⟩,⟨(R u113 Z2733 113),(R (R Z7295 u83 83) u92 92),(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3635⟩,⟨⟨(R u65 Z447 65),(R (R Z5319 u86 86) u103 103),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z6067,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R (R Z3014 u90 90) u106 106),(R Z7650 u92 92),(R (R Z3014 u90 90) u106 106),(R (R Z3014 u90 90) u106 106)⟩,Z3863⟩,⟨⟨(R u15 Z630 15),(R Z5429 u90 90),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R (R u102 Z1975 102) u110 110),(R Z6722 u68 68),(R (R u102 Z1975 102) u110 110),(R (R u102 Z1975 102) u110 110)⟩,⟨Z3202,(R Z7839 u110 110),Z3202,Z3202⟩,(R (R Z4758 u72 72) u100 100)⟩,⟨⟨(R u15 Z766 15),(R (R Z5565 u90 90) u103 103),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z2358,(R Z6898 u116 116),Z2358,Z2358⟩,Z3375,Z4910⟩⟩,⟨⟨⟨(R u65 Z232 65),(R (R Z5085 u86 86) u120 120),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1406,(R (R Z5769 u100 100) u106 106),Z1406,Z1406⟩,⟨(R (R Z2801 u86 86) u120 120),Z7422,(R (R Z2801 u86 86) u120 120),(R (R Z2801 u86 86) u120 120)⟩,Z3684⟩,⟨⟨Z483,(R (R Z5342 u86 86) u100 100),Z483,Z483⟩,⟨(R Z1655 u92 92),(R Z6155 u110 110),(R Z1655 u92 92),(R Z1655 u92 92)⟩,⟨(R u127 Z3061 127),(R (R Z7684 u92 92) u110 110),(R u127 Z3061 127),(R u127 Z3061 127)⟩,(R (R Z3988 u72 72) u86 86)⟩,⟨⟨Z686,(R Z5467 u100 100),Z686,Z686⟩,⟨(R Z2134 u106 106),(R Z6783 u68 68),(R Z2134 u106 106),(R Z2134 u106 106)⟩,(R u63 Z3234 63),(R Z4801 u72 72)⟩,⟨⟨Z1026,Z5606,Z1026,Z1026⟩,⟨(R u49 Z2518 49),Z6992,(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3434,(R Z4950 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4978 u90 90),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u88 Z1158 88),Z5662,(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R u49 Z2549 49),(R Z7104 u116 116),(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3524⟩,⟨⟨(R u15 Z308 15),(R Z5120 u106 106),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1501,(R Z5827 u103 103),Z1501,Z1501⟩,⟨(R u49 Z2921 49),(R Z7568 u92 92),(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3763⟩,⟨⟨(R u79 Z545 79),(R (R (R Z5375 u86 86) u100 100) u106 106),(R u79 Z545 79),(R u79 Z545 79)⟩,⟨Z1788,Z6547,Z1788,Z1788⟩,⟨Z3124,(R Z7729 u110 110),Z3124,Z3124⟩,(R Z4516 u100 100)⟩,⟨⟨(R Z721 u110 110),(R (R Z5513 u90 90) u103 103),(R Z721 u110 110),(R Z721 u110 110)⟩,⟨Z2224,(R Z6830 u68 68),Z2224,Z2224⟩,(R u63 Z3266 63),(R Z4847 u72 72)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z5010,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R (R Z1286 u81 81) u90 90),(R Z5706 u120 120),(R (R Z1286 u81 81) u90 90),(R (R Z1286 u81 81) u90 90)⟩,⟨Z2664,(R Z7133 u110 110),Z2664,Z2664⟩,Z3595⟩,⟨⟨Z406,(R Z5166 u103 103),Z406,Z406⟩,⟨Z1517,(R (R Z5981 u68 68) u92 92),Z1517,Z1517⟩,⟨Z2966,(R Z7635 u92 92),Z2966,Z2966⟩,Z3828⟩,⟨⟨Z595,(R (R Z5405 u86 86) u120 120),Z595,Z595⟩,⟨(R Z1896 u38 38),Z6667,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨Z3175,(R (R Z7763 u110 110) u116 116),Z3175,Z3175⟩,(R (R Z4741 u72 72) u100 100)⟩,⟨⟨(R u79 Z744 79),(R (R Z5539 u90 90) u120 120),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z2319,(R (R (R Z6875 u44 44) u68 68) u116 116),Z2319,Z2319⟩,Z3322,(R (R (R Z4886 u72 72) u106 106) u120 120)⟩⟩,⟨⟨⟨(R Z167 u20 20),(R Z5054 u120 120),(R Z167 u20 20),(R Z167 u20 20)⟩,⟨Z1366,Z5741,Z1366,Z1366⟩,⟨(R u113 Z2744 113),(R (R (R Z7338 u44 44) u83 83) u92 92),(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3642⟩,⟨⟨Z455,(R Z5326 u86 86),Z455,Z455⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z6087 u110 110),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨Z3018,(R Z7659 u92 92),Z3018,Z3018⟩,Z3873⟩,⟨⟨(R u79 Z646 79),(R Z5440 u120 120),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R Z2001 u40 40),(R Z6735 u68 68),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨Z3212,(R Z7848 u44 44),Z3212,Z3212⟩,(R (R Z4784 u72 72) u86 86)⟩,⟨⟨(R u79 Z790 79),(R (R Z5574 u90 90) u120 120),(R u79 Z790 79),(R u79 Z790 79)⟩,⟨(R (R Z2372 u38 38) u48 48),(R Z6959 u92 92),(R (R Z2372 u38 38) u48 48),(R (R Z2372 u38 38) u48 48)⟩,Z3392,Z4919⟩⟩,⟨⟨⟨(R u65 Z239 65),Z5090,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1447,(R (R Z5776 u100 100) u120 120),Z1447,Z1447⟩,⟨(R u63 Z2826 63),(R (R Z7429 u44 44) u92 92),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3701⟩,⟨⟨Z496,(R Z5350 u86 86),Z496,Z496⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z6279 u83 83) u110 110),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z3071,Z7688,Z3071,Z3071⟩,(R Z4028 u72 72)⟩,⟨⟨Z691,(R (R Z5481 u103 103) u106 106),Z691,Z691⟩,⟨Z2143,(R Z6807 u68 68),Z2143,Z2143⟩,(R u63 Z3239 63),(R Z4811 u72 72)⟩,⟨⟨Z1049,(R (R Z5614 u100 100) u120 120),Z1049,Z1049⟩,⟨(R u113 Z2526 113),(R Z6998 u116 116),(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3452,Z4954⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z4964,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R (R Z1074 u81 81) u86 86),(R Z5631 u103 103),(R (R Z1074 u81 81) u86 86),(R (R Z1074 u81 81) u86 86)⟩,⟨(R u113 Z2532 113),(R Z7030 u44 44),(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3463⟩,⟨⟨Z258,(R Z5102 u90 90),Z258,Z258⟩,⟨Z1481,(R Z5782 u100 100),Z1481,Z1481⟩,⟨Z2860,Z7434,Z2860,Z2860⟩,Z3721⟩,⟨⟨(R (R Z511 u90 90) u106 106),(R (R Z5360 u86 86) u120 120),(R (R Z511 u90 90) u106 106),(R (R Z511 u90 90) u106 106)⟩,⟨Z1712,Z6343,Z1712,Z1712⟩,⟨(R Z3095 u44 44),Z7695,(R Z3095 u44 44),(R Z3095 u44 44)⟩,(R Z4272 u86 86)⟩,⟨⟨Z697,(R (R Z5491 u106 106) u120 120),Z697,Z697⟩,⟨Z2154,(R (R Z6818 u68 68) u92 92),Z2154,Z2154⟩,(R u127 Z3249 127),(R (R (R Z4816 u72 72) u90 90) u100 100)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4988 u120 120),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R u88 (R (R Z1232 u72 72) u86 86) 88) u120 120),(R Z5671 u100 100),(R (R u88 (R (R Z1232 u72 72) u86 86) 88) u120 120),(R (R u88 (R (R Z1232 u72 72) u86 86) 88) u120 120)⟩,⟨(R u113 (R u82 Z2577 82) 113),(R (R Z7114 u92 92) u110 110),(R u113 (R u82 Z2577 82) 113),(R u113 (R u82 Z2577 82) 113)⟩,Z3540⟩,⟨⟨(R u79 Z340 79),(R Z5131 u106 106),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1506,(R (R Z5844 u106 106) u120 120),Z1506,Z1506⟩,⟨Z2935,(R Z7576 u92 92),Z2935,Z2935⟩,Z3793⟩,⟨⟨(R u79 Z557 79),(R (R Z5381 u86 86) u100 100),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R (R Z1814 u100 100) u103 103),Z6567,(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨(R u63 Z3136 63),(R Z7737 u110 110),(R u63 Z3136 63),(R u63 Z3136 63)⟩,(R Z4584 u100 100)⟩,⟨⟨(R u15 Z728 15),(R Z5521 u90 90),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R Z2241 u111 111),(R (R Z6836 u68 68) u116 116),(R Z2241 u111 111),(R Z2241 u111 111)⟩,(R u127 Z3291 127),(R Z4858 u72 72)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z5019 u100 100),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1295,(R (R Z5714 u100 100) u120 120),Z1295,Z1295⟩,⟨(R u49 Z2701 49),(R Z7159 u110 110),(R u49 Z2701 49),(R u49 Z2701 49)⟩,Z3616⟩,⟨⟨(R u1 Z423 1),(R Z5190 u120 120),(R u1 Z423 1),(R u1 Z423 1)⟩,⟨Z1530,(R Z6027 u68 68),Z1530,Z1530⟩,⟨Z2988,(R Z7641 u92 92),Z2988,Z2988⟩,Z3841⟩,⟨⟨(R (R Z615 u68 68) u92 92),(R (R Z5416 u86 86) u120 120),(R (R Z615 u68 68) u92 92),(R (R Z615 u68 68) u92 92)⟩,⟨(R u104 (R u102 Z1951 102) 104),(R Z6703 u116 116),(R u104 (R u102 Z1951 102) 104),(R u104 (R u102 Z1951 102) 104)⟩,⟨Z3195,(R (R Z7791 u110 110) u116 116),Z3195,Z3195⟩,(R (R Z4748 u72 72) u120 120)⟩,⟨⟨(R u79 Z751 79),(R (R (R Z5548 u90 90) u100 100) u120 120),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R (R Z2342 u110 110) u111 111),(R (R Z6882 u68 68) u116 116),(R (R Z2342 u110 110) u111 111),(R (R Z2342 u110 110) u111 111)⟩,Z3327,(R (R Z4901 u72 72) u120 120)⟩⟩,⟨⟨⟨(R u1 Z211 1),(R Z5075 u86 86),(R u1 Z211 1),(R u1 Z211 1)⟩,⟨(R (R Z1392 u83 83) u92 92),(R (R (R Z5761 u100 100) u103 103) u106 106),(R (R Z1392 u83 83) u92 92),(R (R Z1392 u83 83) u92 92)⟩,⟨Z2764,(R (R Z7348 u44 44) u83 83),Z2764,Z2764⟩,Z3661⟩,⟨⟨Z471,(R (R (R Z5332 u86 86) u90 90) u103 103),Z471,Z471⟩,⟨(R Z1627 u24 24),(R Z6121 u92 92),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u63 Z3037 63),(R (R Z7674 u92 92) u110 110),(R u63 Z3037 63),(R u63 Z3037 63)⟩,Z3878⟩,⟨⟨(R u79 Z659 79),(R Z5447 u106 106),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z2105,(R (R Z6744 u68 68) u110 110),Z2105,Z2105⟩,(R Z3224 u110 110),(R (R (R Z4791 u72 72) u86 86) u103 103)⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z5586 u90 90),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R Z6977 u44 44) u92 92),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,Z3399,(R Z4941 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4968 u90 90),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1096,(R Z5637 u106 106),Z1096,Z1096⟩,⟨(R u113 (R Z2540 u81 81) 113),(R (R Z7056 u83 83) u92 92),(R u113 (R Z2540 u81 81) 113),(R u113 (R Z2540 u81 81) 113)⟩,Z3498⟩,⟨⟨(R Z270 u38 38),(R (R Z5107 u90 90) u103 103),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1493,(R (R Z5817 u103 103) u106 106),Z1493,Z1493⟩,⟨(R (R Z2882 u24 24) u40 40),(R Z7458 u116 116),(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩,Z3741⟩,⟨⟨(R u15 Z519 15),(R (R Z5365 u86 86) u103 103),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1736,(R (R Z6473 u44 44) u92 92),Z1736,Z1736⟩,⟨Z3109,(R Z7719 u110 110),Z3109,Z3109⟩,(R (R Z4381 u90 90) u100 100)⟩,⟨⟨Z708,Z5497,Z708,Z708⟩,⟨(R Z2211 u44 44),(R (R Z6823 u68 68) u92 92),(R Z2211 u44 44),(R Z2211 u44 44)⟩,(R u127 Z3254 127),(R (R Z4824 u72 72) u90 90)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4995 u106 106),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1248,(R Z5685 u103 103),Z1248,Z1248⟩,⟨(R u49 Z2598 49),Z7118,(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3561⟩,⟨⟨Z364,Z5147,Z364,Z364⟩,⟨Z1510,(R Z5860 u120 120),Z1510,Z1510⟩,⟨(R u113 Z2947 113),Z7587,(R u113 Z2947 113),(R u113 Z2947 113)⟩,Z3813⟩,⟨⟨Z573,(R (R Z5395 u86 86) u103 103),Z573,Z573⟩,⟨Z1828,Z6607,Z1828,Z1828⟩,⟨(R u127 Z3152 127),(R Z7755 u110 110),(R u127 Z3152 127),(R u127 Z3152 127)⟩,Z4688⟩,⟨⟨(R u15 Z734 15),(R Z5530 u90 90),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R u112 Z2287 112),(R (R Z6844 u68 68) u110 110),(R u112 Z2287 112),(R u112 Z2287 112)⟩,(R u127 Z3297 127),(R (R Z4866 u72 72) u100 100)⟩⟩,⟨⟨⟨Z148,(R Z5034 u103 103),Z148,Z148⟩,⟨Z1304,(R Z5726 u103 103),Z1304,Z1304⟩,⟨(R u49 Z2719 49),(R (R Z7167 u110 110) u116 116),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3620⟩,⟨⟨(R u65 Z440 65),(R Z5314 u86 86),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R (R Z1548 u86 86) u90 90),(R Z6053 u92 92),(R (R Z1548 u86 86) u90 90),(R (R Z1548 u86 86) u90 90)⟩,⟨Z2992,(R (R Z7647 u44 44) u92 92),Z2992,Z2992⟩,Z3858⟩,⟨⟨(R u15 Z619 15),(R (R Z5423 u90 90) u103 103),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨(R u104 (R u102 Z1962 102) 104),(R (R Z6719 u68 68) u92 92),(R u104 (R u102 Z1962 102) 104),(R u104 (R u102 Z1962 102) 104)⟩,⟨Z3199,(R (R Z7833 u44 44) u110 110),Z3199,Z3199⟩,(R Z4753 u72 72)⟩,⟨⟨(R u15 Z761 15),(R (R Z5560 u90 90) u103 103),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R Z2347 u111 111),Z6892,(R Z2347 u111 111),(R Z2347 u111 111)⟩,Z3357,Z4906⟩⟩,⟨⟨⟨(R u65 Z225 65),(R (R Z5080 u86 86) u103 103),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1400,(R (R Z5766 u100 100) u103 103),Z1400,Z1400⟩,⟨(R Z2778 u38 38),(R (R Z7395 u83 83) u116 116),(R Z2778 u38 38),(R Z2778 u38 38)⟩,Z3668⟩,⟨⟨Z478,(R (R Z5338 u86 86) u90 90),Z478,Z478⟩,⟨(R Z1631 u24 24),Z6139,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u127 Z3051 127),(R (R Z7681 u44 44) u92 92),(R u127 Z3051 127),(R u127 Z3051 127)⟩,Z3882⟩,⟨⟨Z676,Z5453,Z676,Z676⟩,⟨(R Z2130 u106 106),(R (R Z6768 u68 68) u83 83),(R Z2130 u106 106),(R Z2130 u106 106)⟩,(R Z3229 u110 110),(R (R Z4797 u72 72) u86 86)⟩,⟨⟨(R Z941 u20 20),(R Z5600 u103 103),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u49 Z2509 49),(R Z6981 u92 92),(R u49 Z2509 49),(R u49 Z2509 49)⟩,Z3420,(R Z4946 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4973 u90 90),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1148,(R Z5653 u100 100),Z1148,Z1148⟩,⟨(R u49 Z2544 49),(R Z7095 u92 92),(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3505⟩,⟨⟨(R (R Z294 u72 72) u86 86),(R Z5113 u90 90),(R (R Z294 u72 72) u86 86),(R (R Z294 u72 72) u86 86)⟩,⟨Z1497,(R Z5823 u103 103),Z1497,Z1497⟩,⟨Z2912,(R Z7487 u116 116),Z2912,Z2912⟩,Z3746⟩,⟨⟨(R u79 Z539 79),(R Z5371 u86 86),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨Z1770,(R Z6521 u116 116),Z1770,Z1770⟩,⟨(R (R Z3121 u92 92) u116 116),(R Z7725 u44 44),(R (R Z3121 u92 92) u116 116),(R (R Z3121 u92 92) u116 116)⟩,Z4464⟩,⟨⟨Z718,Z5508,Z718,Z718⟩,⟨Z2218,(R (R Z6827 u68 68) u92 92),Z2218,Z2218⟩,(R u127 Z3261 127),(R Z4836 u72 72)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5004 u103 103),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R Z1282 u81 81) u90 90),(R Z5692 u106 106),(R (R Z1282 u81 81) u90 90),(R (R Z1282 u81 81) u90 90)⟩,⟨(R (R Z2645 u83 83) u116 116),Z7128,(R (R Z2645 u83 83) u116 116),(R (R Z2645 u83 83) u116 116)⟩,Z3589⟩,⟨⟨(R (R Z377 u24 24) u40 40),(R Z5155 u100 100),(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨Z1514,(R Z5953 u68 68),Z1514,Z1514⟩,⟨(R u113 Z2956 113),(R Z7602 u116 116),(R u113 Z2956 113),(R u113 Z2956 113)⟩,Z3823⟩,⟨⟨(R Z589 u44 44),(R (R (R Z5400 u86 86) u106 106) u120 120),(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R Z1892 u38 38),Z6623,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u127 Z3163 127),(R (R Z7760 u44 44) u116 116),(R u127 Z3163 127),(R u127 Z3163 127)⟩,(R Z4738 u72 72)⟩,⟨⟨(R u15 Z741 15),(R (R Z5535 u90 90) u106 106),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z2303,(R (R Z6852 u68 68) u110 110),Z2303,Z2303⟩,Z3319,(R (R Z4878 u72 72) u103 103)⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z5044 u120 120),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1343,(R (R Z5735 u106 106) u120 120),Z1343,Z1343⟩,⟨(R u113 Z2738 113),(R (R Z7320 u83 83) u92 92),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3637⟩,⟨⟨(R u65 Z449 65),(R (R Z5320 u86 86) u106 106),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z6071,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R (R Z3015 u90 90) u106 106),(R Z7651 u92 92),(R (R Z3015 u90 90) u106 106),(R (R Z3015 u90 90) u106 106)⟩,Z3864⟩,⟨⟨(R u15 Z631 15),(R Z5430 u90 90),(R u15 Z631 15),(R u15 Z631 15)⟩,⟨Z1989,(R (R Z6726 u44 44) u68 68),Z1989,Z1989⟩,⟨Z3203,(R Z7841 u116 116),Z3203,Z3203⟩,(R (R Z4761 u72 72) u106 106)⟩,⟨⟨(R u79 Z785 79),(R (R Z5567 u90 90) u106 106),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨Z2367,(R (R Z6920 u83 83) u92 92),Z2367,Z2367⟩,Z3376,(R Z4911 u100 100)⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z5086 u86 86),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1407,(R (R (R Z5771 u100 100) u106 106) u120 120),Z1407,Z1407⟩,⟨Z2806,(R Z7423 u92 92),Z2806,Z2806⟩,Z3686⟩,⟨⟨Z484,(R (R Z5345 u86 86) u106 106),Z484,Z484⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z6159 u116 116),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u127 Z3062 127),(R (R Z7685 u92 92) u116 116),(R u127 Z3062 127),(R u127 Z3062 127)⟩,(R Z4008 u72 72)⟩,⟨⟨Z688,(R (R Z5470 u100 100) u120 120),Z688,Z688⟩,⟨Z2135,(R Z6784 u68 68),Z2135,Z2135⟩,(R u63 Z3235 63),(R (R Z4803 u72 72) u100 100)⟩,⟨⟨Z1027,Z5607,Z1027,Z1027⟩,⟨(R u49 Z2522 49),Z6995,(R u49 Z2522 49),(R u49 Z2522 49)⟩,Z3436,(R Z4951 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u81 81),Z4980,(R (R u65 Z34 65) u81 81),(R (R u65 Z34 65) u81 81)⟩,⟨(R u88 Z1159 88),(R (R Z5664 u100 100) u103 103),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R u113 Z2572 113),(R Z7107 u92 92),(R u113 Z2572 113),(R u113 Z2572 113)⟩,Z3528⟩,⟨⟨(R u15 Z309 15),Z5125,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1502,(R (R Z5835 u103 103) u120 120),Z1502,Z1502⟩,⟨(R u49 Z2926 49),(R Z7570 u92 92),(R u49 Z2926 49),(R u49 Z2926 49)⟩,Z3765⟩,⟨⟨(R u79 Z550 79),(R (R Z5376 u86 86) u100 100),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1789,(R Z6551 u44 44),Z1789,Z1789⟩,⟨(R u63 Z3125 63),(R Z7730 u116 116),(R u63 Z3125 63),(R u63 Z3125 63)⟩,(R Z4524 u103 103)⟩,⟨⟨(R Z722 u110 110),(R (R Z5514 u90 90) u106 106),(R Z722 u110 110),(R Z722 u110 110)⟩,⟨Z2225,(R Z6831 u68 68),Z2225,Z2225⟩,(R u63 Z3268 63),(R (R Z4849 u72 72) u100 100)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z5011,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1287 u81 81),Z5707,(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨(R Z2669 u20 20),(R Z7134 u116 116),(R Z2669 u20 20),(R Z2669 u20 20)⟩,Z3596⟩,⟨⟨(R u1 Z408 1),(R Z5173 u106 106),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1518,(R Z5991 u68 68),Z1518,Z1518⟩,⟨Z2977,(R Z7637 u92 92),Z2977,Z2977⟩,Z3829⟩,⟨⟨Z604,(R Z5406 u86 86),Z604,Z604⟩,⟨Z1897,(R (R Z6675 u44 44) u110 110),Z1897,Z1897⟩,⟨Z3177,(R Z7765 u110 110),Z3177,Z3177⟩,(R (R Z4743 u72 72) u103 103)⟩,⟨⟨(R u79 Z745 79),(R Z5540 u90 90),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z2338,(R (R Z6876 u44 44) u68 68),Z2338,Z2338⟩,Z3323,(R (R Z4887 u72 72) u106 106)⟩⟩,⟨⟨⟨Z194,(R Z5055 u120 120),Z194,Z194⟩,⟨Z1383,Z5745,Z1383,Z1383⟩,⟨(R u113 Z2745 113),(R (R (R Z7339 u83 83) u92 92) u110 110),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3644⟩,⟨⟨Z459,(R (R Z5327 u86 86) u90 90),Z459,Z459⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z6091 u116 116),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u63 Z3019 63),(R (R Z7662 u44 44) u92 92),(R u63 Z3019 63),(R u63 Z3019 63)⟩,Z3874⟩,⟨⟨(R u79 Z647 79),Z5441,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R Z2002 u40 40),(R (R Z6736 u68 68) u92 92),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨Z3214,(R (R Z7850 u110 110) u116 116),Z3214,Z3214⟩,(R (R (R Z4785 u72 72) u86 86) u90 90)⟩,⟨⟨(R u112 (R u79 Z791 79) 112),(R Z5576 u90 90),(R u112 (R u79 Z791 79) 112),(R u112 (R u79 Z791 79) 112)⟩,⟨(R Z2373 u38 38),(R Z6971 u92 92),(R Z2373 u38 38),(R Z2373 u38 38)⟩,Z3393,Z4920⟩⟩,⟨⟨⟨Z247,(R Z5092 u100 100),Z247,Z247⟩,⟨Z1470,(R Z5777 u100 100),Z1470,Z1470⟩,⟨Z2829,(R (R Z7430 u92 92) u110 110),Z2829,Z2829⟩,Z3703⟩,⟨⟨(R Z506 u90 90),(R Z5352 u86 86),(R Z506 u90 90),(R Z506 u90 90)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z6285 u83 83),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z3086,Z7691,Z3086,Z3086⟩,(R Z4044 u72 72)⟩,⟨⟨Z692,(R (R Z5485 u103 103) u120 120),Z692,Z692⟩,⟨Z2144,(R Z6808 u68 68),Z2144,Z2144⟩,(R u63 Z3241 63),(R Z4812 u72 72)⟩,⟨⟨Z1063,(R Z5615 u100 100),Z1063,Z1063⟩,⟨(R u113 Z2527 113),(R Z7006 u116 116),(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3455,(R Z4956 u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4965,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1084,(R Z5633 u106 106),Z1084,Z1084⟩,⟨(R u113 Z2534 113),(R (R Z7031 u110 110) u116 116),(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3464⟩,⟨⟨Z259,(R Z5103 u90 90),Z259,Z259⟩,⟨Z1482,(R (R Z5786 u100 100) u120 120),Z1482,Z1482⟩,⟨Z2870,Z7444,Z2870,Z2870⟩,Z3735⟩,⟨⟨Z512,(R Z5361 u86 86),Z512,Z512⟩,⟨(R Z1733 u38 38),(R Z6401 u92 92),(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨(R Z3096 u44 44),Z7696,(R Z3096 u44 44),(R Z3096 u44 44)⟩,(R (R Z4276 u86 86) u100 100)⟩,⟨⟨Z702,(R Z5492 u106 106),Z702,Z702⟩,⟨Z2155,(R (R Z6819 u68 68) u92 92),Z2155,Z2155⟩,(R u127 Z3250 127),(R (R (R Z4818 u72 72) u90 90) u103 103)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4989,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1235,(R (R Z5680 u103 103) u106 106),Z1235,Z1235⟩,⟨Z2594,(R (R Z7115 u92 92) u116 116),Z2594,Z2594⟩,Z3542⟩,⟨⟨(R u79 Z343 79),(R Z5138 u100 100),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1507,(R (R Z5850 u106 106) u120 120),Z1507,Z1507⟩,⟨(R u113 Z2940 113),(R Z7577 u92 92),(R u113 Z2940 113),(R u113 Z2940 113)⟩,Z3794⟩,⟨⟨Z562,(R (R (R Z5390 u86 86) u103 103) u106 106),Z562,Z562⟩,⟨(R Z1817 u103 103),Z6571,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u63 Z3137 63),Z7739,(R u63 Z3137 63),(R u63 Z3137 63)⟩,(R Z4585 u100 100)⟩,⟨⟨(R u15 Z730 15),(R (R Z5522 u90 90) u100 100),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u112 Z2274 112),(R Z6837 u68 68),(R u112 Z2274 112),(R u112 Z2274 112)⟩,(R u127 (R u112 Z3293 112) 127),(R (R (R Z4860 u72 72) u100 100) u103 103)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z5020 u100 100),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1298,(R Z5715 u100 100),Z1298,Z1298⟩,⟨(R u49 Z2706 49),(R Z7160 u116 116),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3617⟩,⟨⟨(R u1 Z426 1),(R Z5191 u120 120),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1536,Z6031,Z1536,Z1536⟩,⟨Z2989,(R Z7642 u92 92),Z2989,Z2989⟩,Z3847⟩,⟨⟨(R (R Z616 u68 68) u92 92),(R Z5417 u86 86),(R (R Z616 u68 68) u92 92),(R (R Z616 u68 68) u92 92)⟩,⟨(R u104 (R u102 Z1953 102) 104),(R Z6707 u116 116),(R u104 (R u102 Z1953 102) 104),(R u104 (R u102 Z1953 102) 104)⟩,⟨Z3196,(R Z7793 u110 110),Z3196,Z3196⟩,(R Z4749 u72 72)⟩,⟨⟨(R (R u79 Z757 79) u111 111),(R (R Z5549 u90 90) u100 100),(R (R u79 Z757 79) u111 111),(R (R u79 Z757 79) u111 111)⟩,⟨(R (R Z2343 u110 110) u111 111),(R Z6883 u68 68),(R (R Z2343 u110 110) u111 111),(R (R Z2343 u110 110) u111 111)⟩,Z3328,(R (R Z4902 u72 72) u120 120)⟩⟩,⟨⟨⟨(R u1 Z212 1),(R Z5076 u86 86),(R u1 Z212 1),(R u1 Z212 1)⟩,⟨Z1395,(R (R Z5762 u100 100) u103 103),Z1395,Z1395⟩,⟨Z2768,(R (R Z7350 u83 83) u116 116),Z2768,Z2768⟩,Z3663⟩,⟨⟨Z472,(R (R (R Z5333 u86 86) u90 90) u106 106),Z472,Z472⟩,⟨(R Z1628 u24 24),(R Z6123 u92 92),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u127 Z3045 127),(R (R (R Z7678 u44 44) u92 92) u110 110),(R u127 Z3045 127),(R u127 Z3045 127)⟩,Z3879⟩,⟨⟨(R u79 Z660 79),Z5448,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z2108,(R (R Z6745 u68 68) u116 116),Z2108,Z2108⟩,(R Z3226 u110 110),(R (R (R Z4792 u72 72) u86 86) u106 106)⟩,⟨⟨(R (R (R u82 (R Z915 u81 81) 82) u86 86) u90 90),(R Z5590 u103 103),(R (R (R u82 (R Z915 u81 81) 82) u86 86) u90 90),(R (R (R u82 (R Z915 u81 81) 82) u86 86) u90 90)⟩,⟨(R u112 (R u104 Z2497 104) 112),(R (R Z6978 u92 92) u110 110),(R u112 (R u104 Z2497 104) 112),(R u112 (R u104 Z2497 104) 112)⟩,Z3412,(R (R Z4942 u86 86) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4969 u90 90) u100 100),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R Z1098 u18 18) u24 24),(R Z5640 u120 120),(R (R Z1098 u18 18) u24 24),(R (R Z1098 u18 18) u24 24)⟩,⟨Z2541,(R Z7057 u83 83),Z2541,Z2541⟩,Z3500⟩,⟨⟨(R Z272 u38 38),(R (R Z5108 u90 90) u106 106),(R Z272 u38 38),(R Z272 u38 38)⟩,⟨Z1494,(R (R (R Z5820 u103 103) u106 106) u120 120),Z1494,Z1494⟩,⟨(R (R Z2883 u24 24) u40 40),Z7460,(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩,Z3742⟩,⟨⟨(R u15 Z524 15),(R (R Z5366 u86 86) u106 106),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨(R Z1737 u38 38),(R (R Z6479 u92 92) u110 110),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R Z3118 u116 116),(R Z7720 u116 116),(R Z3118 u116 116),(R Z3118 u116 116)⟩,(R (R Z4383 u90 90) u100 100)⟩,⟨⟨Z709,Z5498,Z709,Z709⟩,⟨(R Z2212 u44 44),(R (R (R Z6824 u44 44) u68 68) u92 92),(R Z2212 u44 44),(R Z2212 u44 44)⟩,(R u127 Z3256 127),(R (R Z4825 u72 72) u90 90)⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),(R Z4999 u120 120),(R u82 (R u65 Z67 65) 82),(R u82 (R u65 Z67 65) 82)⟩,⟨Z1259,(R Z5686 u103 103),Z1259,Z1259⟩,⟨(R u49 Z2610 49),Z7122,(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3566⟩,⟨⟨(R Z374 u24 24),(R (R Z5149 u100 100) u103 103),(R Z374 u24 24),(R Z374 u24 24)⟩,⟨Z1511,(R Z5861 u120 120),Z1511,Z1511⟩,⟨(R u113 Z2952 113),Z7588,(R u113 Z2952 113),(R u113 Z2952 113)⟩,Z3814⟩,⟨⟨Z579,(R (R Z5396 u86 86) u103 103),Z579,Z579⟩,⟨Z1834,(R Z6611 u44 44),Z1834,Z1834⟩,⟨(R u127 Z3153 127),(R Z7756 u116 116),(R u127 Z3153 127),(R u127 Z3153 127)⟩,(R Z4733 u72 72)⟩,⟨⟨(R u15 Z735 15),(R Z5531 u90 90),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R (R Z2292 u100 100) u106 106),(R Z6846 u68 68),(R (R Z2292 u100 100) u106 106),(R (R Z2292 u100 100) u106 106)⟩,(R u127 (R u112 Z3300 112) 127),(R (R Z4867 u72 72) u100 100)⟩⟩,⟨⟨⟨Z152,(R (R Z5039 u106 106) u120 120),Z152,Z152⟩,⟨Z1307,(R Z5730 u103 103),Z1307,Z1307⟩,⟨(R u113 Z2727 113),(R Z7169 u110 110),(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3632⟩,⟨⟨(R u65 Z441 65),(R Z5315 u86 86),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R (R Z1551 u86 86) u90 90),Z6059,(R (R Z1551 u86 86) u90 90),(R (R Z1551 u86 86) u90 90)⟩,⟨Z3002,(R (R Z7648 u92 92) u110 110),Z3002,Z3002⟩,Z3860⟩,⟨⟨(R u15 Z621 15),(R (R Z5424 u90 90) u106 106),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u104 (R u102 Z1963 102) 104),(R Z6720 u68 68),(R u104 (R u102 Z1963 102) 104),(R u104 (R u102 Z1963 102) 104)⟩,⟨Z3200,(R Z7836 u44 44),Z3200,Z3200⟩,(R (R Z4754 u72 72) u90 90)⟩,⟨⟨(R u15 Z763 15),(R (R (R Z5563 u90 90) u103 103) u120 120),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z2354,(R Z6896 u44 44),Z2354,Z2354⟩,Z3359,(R Z4907 u90 90)⟩⟩,⟨⟨⟨(R u65 Z226 65),(R (R Z5081 u86 86) u106 106),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1401,(R (R Z5767 u100 100) u103 103),Z1401,Z1401⟩,⟨(R u102 Z2787 102),(R Z7397 u83 83),(R u102 Z2787 102),(R u102 Z2787 102)⟩,Z3680⟩,⟨⟨Z481,(R (R Z5339 u86 86) u90 90),Z481,Z481⟩,⟨(R u88 Z1646 88),Z6147,(R u88 Z1646 88),(R u88 Z1646 88)⟩,⟨(R u127 Z3056 127),(R (R (R Z7682 u92 92) u110 110) u116 116),(R u127 Z3056 127),(R u127 Z3056 127)⟩,Z3884⟩,⟨⟨Z678,(R Z5457 u106 106),Z678,Z678⟩,⟨(R Z2131 u106 106),(R (R Z6781 u68 68) u92 92),(R Z2131 u106 106),(R Z2131 u106 106)⟩,(R u63 Z3232 63),(R (R Z4798 u72 72) u86 86)⟩,⟨⟨Z1023,(R Z5601 u106 106),Z1023,Z1023⟩,⟨(R u49 Z2510 49),Z6982,(R u49 Z2510 49),(R u49 Z2510 49)⟩,Z3432,(R Z4947 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4976 u90 90) u120 120),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1153 u24 24),(R Z5656 u106 106),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R u49 Z2546 49),Z7096,(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3506⟩,⟨⟨Z300,(R Z5114 u90 90),Z300,Z300⟩,⟨Z1499,(R (R Z5825 u103 103) u120 120),Z1499,Z1499⟩,⟨(R u49 Z2914 49),Z7488,(R u49 Z2914 49),(R u49 Z2914 49)⟩,Z3749⟩,⟨⟨(R u79 Z543 79),(R Z5372 u86 86),(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z1786,Z6535,Z1786,Z1786⟩,⟨(R (R Z3122 u92 92) u116 116),(R Z7726 u44 44),(R (R Z3122 u92 92) u116 116),(R (R Z3122 u92 92) u116 116)⟩,(R Z4484 u103 103)⟩,⟨⟨(R Z719 u110 110),(R Z5510 u90 90),(R Z719 u110 110),(R Z719 u110 110)⟩,⟨Z2219,(R (R Z6828 u68 68) u92 92),Z2219,Z2219⟩,(R u127 (R Z3263 u111 111) 127),(R (R Z4839 u72 72) u100 100)⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),(R Z5005 u106 106),(R u82 (R u65 Z71 65) 82),(R u82 (R u65 Z71 65) 82)⟩,⟨(R (R Z1283 u81 81) u90 90),(R Z5695 u120 120),(R (R Z1283 u81 81) u90 90),(R (R Z1283 u81 81) u90 90)⟩,⟨Z2652,Z7131,Z2652,Z2652⟩,Z3591⟩,⟨⟨(R (R Z378 u24 24) u40 40),(R Z5156 u100 100),(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨Z1515,(R Z5955 u68 68),Z1515,Z1515⟩,⟨(R u113 Z2958 113),(R Z7631 u116 116),(R u113 Z2958 113),(R u113 Z2958 113)⟩,Z3826⟩,⟨⟨(R Z590 u44 44),(R (R Z5401 u86 86) u106 106),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R Z1893 u38 38),Z6627,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u127 Z3164 127),(R Z7761 u44 44),(R u127 Z3164 127),(R u127 Z3164 127)⟩,(R Z4739 u72 72)⟩,⟨⟨(R u79 Z742 79),(R Z5536 u90 90),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z2304,(R Z6854 u68 68),Z2304,Z2304⟩,Z3320,(R (R Z4881 u72 72) u103 103)⟩⟩,⟨⟨⟨(R Z165 u20 20),Z5046,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1355,(R Z5736 u106 106),Z1355,Z1355⟩,⟨(R u113 Z2739 113),(R Z7331 u83 83),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3639⟩,⟨⟨(R u65 Z450 65),(R Z5321 u86 86),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z6079,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R (R Z3016 u90 90) u106 106),(R (R Z7655 u44 44) u92 92),(R (R Z3016 u90 90) u106 106),(R (R Z3016 u90 90) u106 106)⟩,Z3866⟩,⟨⟨(R u15 Z634 15),(R Z5433 u100 100),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1990,(R (R Z6727 u68 68) u110 110),Z1990,Z1990⟩,⟨Z3208,(R (R Z7845 u44 44) u110 110),Z3208,Z3208⟩,(R (R Z4765 u72 72) u120 120)⟩,⟨⟨(R u79 Z787 79),(R (R (R Z5569 u90 90) u106 106) u120 120),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R (R Z2369 u38 38) u48 48),(R Z6934 u92 92),(R (R Z2369 u38 38) u48 48),(R (R Z2369 u38 38) u48 48)⟩,Z3378,(R Z4914 u106 106)⟩⟩,⟨⟨⟨(R u65 Z237 65),(R Z5087 u86 86),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1410,(R (R Z5772 u100 100) u106 106),Z1410,Z1410⟩,⟨(R u63 Z2814 63),(R Z7424 u92 92),(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3688⟩,⟨⟨Z485,(R Z5346 u86 86),Z485,Z485⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6163,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u127 Z3063 127),(R (R Z7686 u92 92) u116 116),(R u127 Z3063 127),(R u127 Z3063 127)⟩,(R (R Z4012 u72 72) u100 100)⟩,⟨⟨Z689,(R Z5471 u100 100),Z689,Z689⟩,⟨Z2141,(R (R Z6790 u68 68) u116 116),Z2141,Z2141⟩,(R u63 Z3237 63),(R (R Z4806 u72 72) u106 106)⟩,⟨⟨Z1046,(R (R Z5610 u100 100) u106 106),Z1046,Z1046⟩,⟨(R u49 Z2524 49),(R Z6996 u44 44),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3437,(R Z4952 u90 90)⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z4981 u100 100),Z35,Z35⟩,⟨(R u88 Z1165 88),(R (R Z5665 u100 100) u106 106),(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨(R u113 (R u82 Z2574 82) 113),(R Z7108 u92 92),(R u113 (R u82 Z2574 82) 113),(R u113 (R u82 Z2574 82) 113)⟩,Z3536⟩,⟨⟨(R u15 Z315 15),Z5126,(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1503,(R (R Z5836 u103 103) u120 120),Z1503,Z1503⟩,⟨(R u49 Z2929 49),(R (R Z7573 u44 44) u92 92),(R u49 Z2929 49),(R u49 Z2929 49)⟩,Z3767⟩,⟨⟨(R u79 Z551 79),(R (R Z5377 u86 86) u100 100),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1791,(R Z6555 u110 110),Z1791,Z1791⟩,⟨(R u63 Z3126 63),(R Z7731 u116 116),(R u63 Z3126 63),(R u63 Z3126 63)⟩,Z4532⟩,⟨⟨(R Z723 u110 110),(R (R Z5518 u90 90) u120 120),(R Z723 u110 110),(R Z723 u110 110)⟩,⟨Z2235,(R Z6833 u68 68),Z2235,Z2235⟩,(R u63 Z3269 63),(R (R Z4852 u72 72) u106 106)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z5014 u100 100) u106 106),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1291,(R (R Z5709 u100 100) u103 103),Z1291,Z1291⟩,⟨(R Z2670 u20 20),Z7136,(R Z2670 u20 20),(R Z2670 u20 20)⟩,Z3613⟩,⟨⟨(R u1 Z411 1),(R (R Z5175 u106 106) u120 120),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1519,(R Z5999 u68 68),Z1519,Z1519⟩,⟨Z2978,(R (R Z7638 u44 44) u92 92),Z2978,Z2978⟩,Z3830⟩,⟨⟨(R (R Z612 u68 68) u92 92),(R (R Z5409 u86 86) u120 120),(R (R Z612 u68 68) u92 92),(R (R Z612 u68 68) u92 92)⟩,⟨(R u102 Z1905 102),(R Z6683 u44 44),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨Z3182,(R Z7766 u116 116),Z3182,Z3182⟩,(R (R Z4744 u72 72) u106 106)⟩,⟨⟨(R u79 Z747 79),(R Z5541 u90 90),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z2339,(R (R (R Z6878 u68 68) u110 110) u116 116),Z2339,Z2339⟩,Z3324,(R (R Z4888 u72 72) u106 106)⟩⟩,⟨⟨⟨(R u1 Z200 1),Z5056,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R (R Z1388 u83 83) u92 92),(R Z5750 u120 120),(R (R Z1388 u83 83) u92 92),(R (R Z1388 u83 83) u92 92)⟩,⟨Z2753,(R (R Z7341 u83 83) u92 92),Z2753,Z2753⟩,Z3645⟩,⟨⟨Z463,(R (R Z5328 u86 86) u90 90),Z463,Z463⟩,⟨(R u127 (R u79 Z1598 79) 127),Z6095,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u63 Z3024 63),(R (R Z7663 u92 92) u110 110),(R u63 Z3024 63),(R u63 Z3024 63)⟩,Z3875⟩,⟨⟨(R u79 Z648 79),Z5443,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z2084,(R Z6737 u68 68),Z2084,Z2084⟩,⟨Z3216,(R Z7852 u116 116),Z3216,Z3216⟩,(R (R Z4786 u72 72) u86 86)⟩,⟨⟨(R u112 (R u79 Z794 79) 112),(R (R Z5578 u90 90) u120 120),(R u112 (R u79 Z794 79) 112),(R u112 (R u79 Z794 79) 112)⟩,⟨(R (R Z2374 u38 38) u48 48),(R Z6972 u92 92),(R (R Z2374 u38 38) u48 48),(R (R Z2374 u38 38) u48 48)⟩,Z3394,(R Z4937 u86 86)⟩⟩,⟨⟨⟨Z249,(R Z5095 u106 106),Z249,Z249⟩,⟨Z1471,(R Z5778 u100 100),Z1471,Z1471⟩,⟨(R u127 Z2847 127),(R (R Z7431 u92 92) u116 116),(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3716⟩,⟨⟨(R (R Z508 u90 90) u106 106),(R (R Z5353 u86 86) u100 100),(R (R Z508 u90 90) u106 106),(R (R Z508 u90 90) u106 106)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6301 u92 92),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R Z3092 u44 44),(R Z7692 u44 44),(R Z3092 u44 44),(R Z3092 u44 44)⟩,(R Z4253 u86 86)⟩,⟨⟨Z694,(R Z5486 u103 103),Z694,Z694⟩,⟨Z2145,(R Z6809 u68 68),Z2145,Z2145⟩,(R u63 Z3244 63),(R (R Z4813 u72 72) u90 90)⟩,⟨⟨(R (R Z1070 u81 81) u86 86),(R Z5616 u100 100),(R (R Z1070 u81 81) u86 86),(R (R Z1070 u81 81) u86 86)⟩,⟨(R u113 Z2528 113),(R Z7023 u110 110),(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3456,(R Z4958 u103 103)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20644 ok20644)
