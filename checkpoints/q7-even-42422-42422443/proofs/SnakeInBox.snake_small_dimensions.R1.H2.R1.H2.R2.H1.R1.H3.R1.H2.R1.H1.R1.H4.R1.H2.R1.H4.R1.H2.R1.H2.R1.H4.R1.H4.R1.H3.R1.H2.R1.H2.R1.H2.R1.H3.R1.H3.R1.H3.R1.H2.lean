import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1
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
private def s28756 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3490127) (lf 57349) (lf 57349)) (node (lf 31338833174565) (lf 6420169578360718196752) (lf 31338833174565) (lf 31338833174565)) (node (lf 16174932113) (lf 1004418174752014344) (lf 16174932113) (lf 16174932113)) (node (lf 16040911055) (lf 972885281584218132) (lf 16040911055) (lf 16040911055))) (node (node (lf 756683911430455428) (lf 3473791) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 131403384971407) (lf 819747494782369816) (lf 131403384971407) (lf 131403384971407)) (node (lf 119311441748167) (lf 1004410480452206634) (lf 119311441748167) (lf 119311441748167)) (node (lf 16577650871) (lf 7748515307749944885286) (lf 16577650871) (lf 16577650871))) (node (node (lf 46731190542357) (lf 864780749122306076) (lf 46731190542357) (lf 46731190542357)) (node (lf 35737953558569) (lf 8855446047466539712540) (lf 35737953558569) (lf 35737953558569)) (node (lf 794719) (lf 1062970465587003455) (lf 794719) (lf 794719)) (node (lf 1153060609606975724) (lf 9003056044246666379320) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 270363) (lf 963877535123947578) (lf 270363) (lf 270363)) (node (lf 614467) (lf 9150548930943806783542) (lf 614467) (lf 614467)) (node (lf 15638257831) (lf 76969840771084) (lf 15638257831) (lf 15638257831)) (node (lf 3375385) (lf 9003074068540780544074) (lf 3375385) (lf 3375385)))) (node (node (node (lf 1335435) (lf 3440987) (lf 1335435) (lf 1335435)) (node (lf 7046766601) (lf 6862972500923845558288) (lf 7046766601) (lf 7046766601)) (node (lf 118211795902611) (lf 1004423672578670604) (lf 118211795902611) (lf 118211795902611)) (node (lf 1990771) (lf 828755793682972708) (lf 1990771) (lf 1990771))) (node (node (lf 1140957189) (lf 878294295977984016) (lf 1140957189) (lf 1140957189)) (node (lf 7583686673) (lf 981886979388424216) (lf 7583686673) (lf 7583686673)) (node (lf 1117015867454570708) (lf 1004418177973239864) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 136905641238745) (lf 118758664798250) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 12282159239) (lf 878301994170105896) (lf 12282159239) (lf 12282159239)) (node (lf 136902151184567) (lf 9150404808059149271080) (lf 136902151184567) (lf 136902151184567)) (node (lf 9445746397716005191840) (lf 7231790284410349322248) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 2056439) (lf 120960775323708) (lf 2056439) (lf 2056439))) (node (node (lf 1237135) (lf 1080969474624847936) (lf 1237135) (lf 1237135)) (node (lf 1035941177349128326) (lf 8265096213702441074752) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 8121032745) (lf 8560054939110678544396) (lf 8121032745) (lf 8121032745)) (lf 3309861))) (node (node (node (lf 10000343173) (lf 3211625) (lf 10000343173) (lf 10000343173)) (node (lf 837765199679471754) (lf 8264979093723850162192) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 51132995510293) (lf 1062972117538930708) (lf 51132995510293) (lf 51132995510293)) (node (lf 68727597867123) (lf 111055640952868) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 13892722831) (lf 981891930814890000) (lf 13892722831) (lf 13892722831)) (node (lf 11289920815357025861650) (lf 1080987063388209176) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 1810525) (lf 134155384815676) (lf 1810525) (lf 1810525)) (node (lf 8255332411) (lf 118759201669170) (lf 8255332411) (lf 8255332411))) (node (node (lf 3959644171) (lf 837765199141748782) (lf 3959644171) (lf 3959644171)) (node (lf 1126004372998078618) (lf 9150593959243499175976) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1925315) (lf 7748461248061741924360) (lf 1925315) (lf 1925315)) (node (lf 8658034753) (lf 9002920942854914785348) (lf 8658034753) (lf 8658034753))) (node (node (lf 12953329821) (lf 963886881576763476) (lf 12953329821) (lf 12953329821)) (node (lf 1663173) (lf 8265123242996786741326) (lf 1663173) (lf 1663173)) (node (lf 7315742763) (lf 8560172032700990390284) (lf 7315742763) (lf 7315742763)) (lf 3424567))) (node (node (node (lf 11208351879) (lf 3424633) (lf 11208351879) (lf 11208351879)) (node (lf 303117) (lf 8855401004873196158992) (lf 303117) (lf 303117)) (node (lf 134704738771093) (lf 129755190755364) (lf 134704738771093) (lf 134704738771093)) (node (lf 16712114389) (lf 1062964968028782628) (lf 16712114389) (lf 16712114389))) (node (node (lf 5570207763) (lf 113262784528408) (lf 5570207763) (lf 5570207763)) (node (lf 134152768077972) (lf 8043600157037493141532) (lf 134152768077972) (lf 134152768077972)) (node (lf 121510733455517) (lf 1004418179181199434) (lf 121510733455517) (lf 121510733455517)) (node (lf 68727732019293) (lf 7748524324844804292664) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 51131384569877) (lf 878307492667850806) (lf 51131384569877) (lf 51131384569877)) (node (lf 516143) (lf 9298023799943902789678) (lf 516143) (lf 516143)) (node (lf 15906709733) (lf 8560181037701221892104) (lf 15906709733) (lf 15906709733)) (node (lf 3260675) (lf 9002956972751445442630) (lf 3260675) (lf 3260675))) (node (node (lf 56628540153895) (lf 1135026965952036954) (lf 56628540153895) (lf 56628540153895)) (node (lf 61028197556295) (lf 9298240000213807661152) (lf 61028197556295) (lf 61028197556295)) (node (lf 16980517101) (lf 972870987932844052) (lf 16980517101) (lf 16980517101)) (lf 3506497)))) (node (node (node (node (lf 286739) (lf 3277139) (lf 286739) (lf 286739)) (node (lf 7046766631) (lf 8855139796094808195088) (lf 7046766631) (lf 7046766631)) (node (lf 16175079569) (lf 1099000913752653832) (lf 16175079569) (lf 16175079569)) (node (lf 1974385) (lf 8117459186528457113620) (lf 1974385) (lf 1974385))) (node (node (lf 1138699) (lf 95668450910254) (lf 1138699) (lf 1138699)) (node (lf 1071961176664260750) (lf 1008898681950502936) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 118211661586583) (lf 1062972119015325738) (lf 118211661586583) (lf 118211661586583)) (node (lf 70926621122665) (lf 972892979373686822) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 10182981046451145187332) (lf 954870333855924252) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 66524279136297) (lf 6862972514117985091624) (lf 66524279136297) (lf 66524279136297)) (node (lf 1843423) (lf 1062977070374420584) (lf 1843423) (lf 1843423)) (node (lf 1153060609204256988) (lf 990899676335603772) (lf 1153060609204256988) (lf 1153060609204256988))) (node (node (lf 221199) (lf 1080971125435793466) (lf 221199) (lf 221199)) (node (lf 1663171) (lf 9298239977124063477814) (lf 1663171) (lf 1663171)) (node (lf 16577781927) (lf 118756651335692) (lf 16577781927) (lf 16577781927)) (node (lf 3522841) (lf 8560280157574954451026) (lf 3522841) (lf 3522841)))) (node (node (node (lf 7158066364012550996100) (lf 3375457) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 128105521160329) (lf 8264925050528321617936) (lf 128105521160329) (lf 128105521160329)) (node (lf 8043744303020015894674) (lf 122605478903828) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 7852679219) (lf 118758664650788) (lf 7852679219) (lf 7852679219))) (node (node (lf 86321394720901) (lf 878301992559493136) (lf 86321394720901) (lf 86321394720901)) (node (lf 532497) (lf 981890277923356696) (lf 532497) (lf 532497)) (node (lf 51133398278219) (lf 1044957721445335096) (lf 51133398278219) (lf 51133398278219)) (node (lf 141303956185273) (lf 9002893906963499352106) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 13745439023113) (lf 927848736896958504) (lf 13745439023113) (lf 13745439023113)) (node (lf 16711622825) (lf 9150422822457658785832) (lf 16711622825) (lf 16711622825)) (node (lf 942187) (lf 765686706262540296) (lf 942187) (lf 942187)) (node (lf 2023647) (lf 1062970465587003452) (lf 2023647) (lf 2023647))) (node (node (lf 1318945) (lf 1116999922857476160) (lf 1318945) (lf 1318945)) (node (lf 4765294601) (lf 8855401031261475225664) (lf 4765294601) (lf 4765294601)) (node (lf 136905372803301) (lf 7305739392490930634764) (lf 136905372803301) (lf 136905372803301)) (lf 3227943))) (node (node (node (lf 13221666949) (lf 3375473) (lf 13221666949) (lf 13221666949)) (node (lf 8633913991695749628042) (lf 7822284257551779889168) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 121510599237843) (lf 122607492284452) (lf 121510599237843) (lf 121510599237843)) (node (lf 13724936103172250681444) (lf 127550328635428) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 13892968591) (lf 1080971122617221136) (lf 13892968591) (lf 13892968591)) (node (lf 16308986035) (lf 1135039055815114776) (lf 16308986035) (lf 16308986035)) (node (lf 68725718605909) (lf 122610043617348) (lf 68725718605909) (lf 68725718605909)) (node (lf 16980599027) (lf 1044953872751984690) (lf 16980599027) (lf 16980599027))) (node (node (lf 10537361547) (lf 927848737299611694) (lf 10537361547) (lf 10537361547)) (node (lf 35738222026781) (lf 7084369475098456277038) (lf 35738222026781) (lf 35738222026781)) (node (lf 1597603) (lf 118756383096840) (lf 1597603) (lf 1597603)) (node (lf 17249050865) (lf 1044953873959944260) (lf 17249050865) (lf 17249050865))) (node (node (lf 303139) (lf 1117009268907638868) (lf 303139) (lf 303139)) (node (lf 15906463941) (lf 9150566961834990714964) (lf 15906463941) (lf 15906463941)) (node (lf 16846266603) (lf 8707754992490189996044) (lf 16846266603) (lf 16846266603)) (lf 3211577))) (node (node (node (lf 13356032135) (lf 3187075) (lf 13356032135) (lf 13356032135)) (node (lf 892941) (lf 9298167898639304491024) (lf 892941) (lf 892941)) (node (lf 8117540287063797563540) (lf 1004400584578973734) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 16443547861) (lf 134154915053604) (lf 16443547861) (lf 16443547861))) (node (node (lf 10134659219) (lf 119859854393368) (lf 10134659219) (lf 10134659219)) (node (lf 31339772796967) (lf 9150422815860589019164) (lf 31339772796967) (lf 31339772796967)) (node (lf 15101305045) (lf 1099000918181838922) (lf 15101305045) (lf 15101305045)) (node (lf 68727329366109) (lf 9002902921859335503928) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 85837127663781805736280076) (lf 954870335600754742) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1564847) (lf 9298167915131978907694) (lf 1564847) (lf 1564847)) (node (lf 15906676933) (lf 990910674404868104) (lf 15906676933) (lf 15906676933)) (node (lf 3326211) (lf 1098997069622706246) (lf 3326211) (lf 3326211))) (node (node (lf 88859811084653856798556166) (lf 1135030264486920288) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 12322848423038629232654) (lf 122608834625599) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 7584211023) (lf 7748461254658811691028) (lf 7584211023) (lf 7584211023)) (lf 3260741)))) (node (node (node (node (lf 1204357) (lf 3359063) (lf 1204357) (lf 1204357)) (node (lf 3825541157) (lf 7084306408210998558736) (lf 3825541157) (lf 3825541157)) (node (lf 63228026216531) (lf 1004396184787566604) (lf 63228026216531) (lf 63228026216531)) (node (lf 13577380161132323242088) (lf 990910675210174484) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 5033517067) (lf 123158389325859) (lf 5033517067) (lf 5033517067)) (node (lf 532527) (lf 864786790262095896) (lf 532527) (lf 532527)) (node (lf 9076798002144061472918) (lf 1004410480989077554) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 13872496543863466164280) (lf 7748434245155675324458) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 1677910035) (lf 1008913529384468508) (lf 1677910035) (lf 1677910035)) (node (lf 66524816023577) (lf 8264925063722461151272) (lf 66524816023577) (lf 66524816023577)) (node (lf 1843297) (lf 630578717038575624) (lf 1843297) (lf 1843297)) (node (lf 1007727) (lf 990900775847247932) (lf 1007727) (lf 1007727))) (node (node (lf 1319067) (lf 954868685058244672) (lf 1319067) (lf 1319067)) (node (lf 15369674949) (lf 9298140900131284402234) (lf 15369674949) (lf 15369674949)) (node (lf 8121032807) (lf 1098955282677268492) (lf 8121032807) (lf 8121032807)) (node (lf 3522845) (lf 1062977069904658536) (lf 3522845) (lf 3522845)))) (node (node (node (lf 2483101701) (lf 3490145) (lf 2483101701) (lf 2483101701)) (node (lf 1044936279962468488) (lf 6863008529720864587792) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 1744981) (lf 81368088805396) (lf 1744981) (lf 1744981)) (node (lf 16577896691) (lf 1062947375842476068) (lf 16577896691) (lf 16577896691))) (node (node (lf 1171471) (lf 878304191582781456) (lf 1171471) (lf 1171471)) (node (lf 7583834153) (lf 1135012667535654936) (lf 7583834153) (lf 7583834153)) (node (lf 104576584825608357357961290) (lf 122608834625596) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 9445854497302812229816) (lf 9002956957358282653738) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 10330320810210796666888) (lf 981891932425502760) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 67624059232307) (lf 8043645199630836695080) (lf 67624059232307) (lf 67624059232307)) (node (lf 1990885) (lf 1062924286098178056) (lf 1990885) (lf 1990885)) (node (lf 9445859000902036996286) (lf 7748524331441874059332) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 6509830173) (lf 954876383787122766) (lf 6509830173) (lf 6509830173)) (node (lf 180326886834184) (lf 9150566950839874437184) (lf 180326886834184) (lf 180326886834184)) (node (lf 1117024664621465828) (lf 891789696731414540) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 3359023))) (node (node (node (lf 2617319431) (lf 3506545) (lf 2617319431) (lf 2617319431)) (node (lf 892971) (lf 8855301925681393827856) (lf 892971) (lf 892971)) (node (lf 134704470319301) (lf 122608700391460) (lf 134704470319301) (lf 134704470319301)) (node (lf 139104933028083) (lf 1044942872669356068) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 88520417976457) (lf 107212852920344) (lf 88520417976457) (lf 88520417976457)) (node (lf 8929061901273685835922) (lf 8264898035527627112476) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 53332555767837) (lf 1062972120760156228) (lf 53332555767837) (lf 53332555767837)) (node (lf 16846315739) (lf 7305793459875714990136) (lf 16846315739) (lf 16846315739))) (node (node (lf 14698111123) (lf 1008913530592428078) (lf 14698111123) (lf 14698111123)) (node (lf 68723570860061) (lf 8264979110216524578862) (lf 68723570860061) (lf 68723570860061)) (node (lf 7047258181) (lf 7748515291257270468616) (lf 7047258181) (lf 7047258181)) (node (lf 17249018081) (lf 8707854102468317904964) (lf 17249018081) (lf 17249018081))) (node (node (lf 1400995) (lf 1080981569252753494) (lf 1400995) (lf 1400995)) (node (lf 1613965) (lf 8265123247394833252438) (lf 1613965) (lf 1613965)) (node (lf 16846250155) (lf 81367887282196) (lf 16846250155) (lf 16846250155)) (lf 3391803))) (node (node (node (lf 1677860873) (lf 3416479) (lf 1677860873) (lf 1677860873)) (node (lf 7315365901) (lf 819740897712504856) (lf 7315365901) (lf 7315365901)) (node (lf 9003002018649834291348) (lf 1004411579695415334) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 8121147495) (lf 765703200144965670) (lf 8121147495) (lf 8121147495))) (node (node (lf 12013723795) (lf 136352529055768) (lf 12013723795) (lf 12013723795)) (node (lf 101717107957927) (lf 9150449837458353291292) (lf 101717107957927) (lf 101717107957927)) (node (lf 15101304989) (lf 1062972121699680338) (lf 15101304989) (lf 15101304989)) (node (lf 114852675792889672658419804) (lf 972892980581646392) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 88521223348365) (lf 1080971125167358006) (lf 88521223348365) (lf 88521223348365)) (node (lf 106115624272032) (lf 7600923349557583544374) (lf 106115624272032) (lf 106115624272032)) (node (lf 7449944167) (lf 8707854069482969071624) (lf 7449944167) (lf 7449944167)) (node (lf 3375377) (lf 8707908146763358076998) (lf 3375377) (lf 3375377))) (node (node (lf 127005338443943) (lf 1135043458626453624) (lf 127005338443943) (lf 127005338443943)) (node (lf 16040714439) (lf 1004384089891045384) (lf 16040714439) (lf 16040714439)) (node (lf 7449927759) (lf 891794094777925652) (lf 7449927759) (lf 7449927759)) (lf 3424585)))) (node (node (node (node (lf 1204359) (lf 3490135) (lf 1204359) (lf 1204359)) (node (lf 57728185999397) (lf 8855193839290336739344) (lf 57728185999397) (lf 57728185999397)) (node (lf 102158438002440724053245970) (lf 1004411577950584844) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16175177961) (lf 91263491948580) (lf 16175177961) (lf 16175177961))) (node (node (lf 11476885643) (lf 878287698908119056) (lf 11476885643) (lf 11476885643)) (node (lf 3154452497) (lf 1008906378532012056) (lf 3154452497) (lf 3154452497)) (node (lf 136904298930391) (lf 1062972119552196658) (lf 136904298930391) (lf 136904298930391)) (node (lf 136905775456473) (lf 972878685990748202) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 5838659603) (lf 1135014318951071772) (lf 5838659603) (lf 5838659603)) (node (lf 12953526455) (lf 7084369471799921393704) (lf 12953526455) (lf 12953526455)) (node (lf 12987084341976450695200) (lf 7305541231908302716936) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 2105591) (lf 118761349333052) (lf 2105591) (lf 2105591))) (node (node (lf 1826977) (lf 981891934036115520) (lf 1826977) (lf 1826977)) (node (lf 6912860231) (lf 9298239979323086733370) (lf 6912860231) (lf 6912860231)) (node (lf 8121032805) (lf 6789167508031340363788) (lf 8121032805) (lf 8121032805)) (node (lf 3522847) (lf 9003056064037875679324) (lf 3522847) (lf 3522847)))) (node (node (node (lf 2483200005) (lf 3260771) (lf 2483200005) (lf 2483200005)) (node (lf 3959775243) (lf 9150404794865009737744) (lf 3959775243) (lf 3959775243)) (node (lf 64327135158341) (lf 1004418175557320724) (lf 64327135158341) (lf 64327135158341)) (node (lf 16577880243) (lf 1044936275599491108) (lf 16577880243) (lf 16577880243))) (node (node (lf 5301723143) (lf 927848735286345744) (lf 5301723143) (lf 5301723143)) (node (lf 1466419) (lf 1080981565829988376) (lf 1466419) (lf 1466419)) (node (lf 8191345281055680184474) (lf 122610311200828) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 8389615723) (lf 9003001993354556440618) (lf 8389615723) (lf 8389615723))) (node (node (lf 1269787) (lf 1116999921246863400) (lf 1269787) (lf 1269787)) (node (lf 102816351084699) (lf 9298023796645367906344) (lf 102816351084699) (lf 102816351084699)) (node (lf 1990887) (lf 765686707470549000) (lf 1990887) (lf 1990887)) (node (lf 8658067553) (lf 8707755023276515573828) (lf 8658067553) (lf 8658067553))) (node (node (lf 4362346513) (lf 1008919579315667022) (lf 4362346513) (lf 4362346513)) (node (lf 12175328519692063694914) (lf 9298167925027583557696) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 1117024664621465768) (lf 990868890009960460) (lf 1117024664621465768) (lf 1117024664621465768)) (lf 3195187))) (node (node (node (lf 9597689991) (lf 3309941) (lf 9597689991) (lf 9597689991)) (node (lf 4093992973) (lf 8855364976076177129488) (lf 4093992973) (lf 4093992973)) (node (lf 134705007239381) (lf 14967046180) (lf 134705007239381) (lf 134705007239381)) (node (lf 139104933028069) (lf 1062958370958917668) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 720655664502898824) (lf 107214597963800) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 16443187349) (lf 7084333436405832597532) (lf 16443187349) (lf 16443187349)) (node (lf 139103322218715) (lf 122610043633734) (lf 139103322218715) (lf 139103322218715)) (node (lf 9298289549712696230074) (lf 8117450199120411656248) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 8043618171440365453450) (lf 1116999921649516590) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 8389107741) (lf 8043645202929371578414) (lf 8389107741) (lf 8389107741)) (node (lf 7315693605) (lf 7453376393276635529224) (lf 7315693605) (lf 7315693605)) (node (lf 3162371) (lf 8560199086184591867974) (lf 3162371) (lf 3162371))) (node (node (lf 10773348921001831055364) (lf 1008926176385433690) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 15906414733) (lf 9298239994716249522262) (lf 15906414733) (lf 15906414733)) (node (lf 13429788193594314408036) (lf 7231871355800711905300) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3350935))) (node (node (node (lf 92918464454791) (lf 3359103) (lf 92918464454791) (lf 92918464454791)) (node (lf 61026049777679) (lf 1080949679992307736) (lf 61026049777679) (lf 61026049777679)) (node (lf 12618104422856248672326) (lf 1004423674323501094) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 16712130803) (lf 972878685722312742) (lf 16712130803) (lf 16712130803))) (node (node (lf 14161436819) (lf 878297595318222876) (lf 14161436819) (lf 14161436819)) (node (lf 9076653869361651925142) (lf 8043735265026314502172) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 139103053717661) (lf 129757339123820) (lf 139103053717661) (lf 139103053717661)) (node (lf 139105067245805) (lf 1044953873154637880) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 990879889489084564) (lf 878307492936286266) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 1153027620231119008) (lf 8855301946572114755638) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 6912794663) (lf 666609714691473420) (lf 6912794663) (lf 6912794663)) (node (lf 3178773) (lf 1098997069891141706) (lf 3178773) (lf 3178773))) (node (node (lf 8486322021408760414342) (lf 864770297587499024) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1974479) (lf 1004403881100640264) (lf 1974479) (lf 1974479)) (node (lf 16175194319) (lf 990873288056471572) (lf 16175194319) (lf 16175194319)) (lf 3293515))))) (node (node (node (node (node (lf 90117) (lf 3539279) (lf 90117) (lf 90117)) (node (lf 57727112241189) (lf 6715317483540607893520) (lf 57727112241189) (lf 57727112241189)) (node (lf 1974497) (lf 122610043125768) (lf 1974497) (lf 1974497)) (node (lf 16040911023) (lf 8117450179329202356244) (lf 16040911023) (lf 16040911023))) (node (node (lf 92368171745412) (lf 3506559) (lf 92368171745412) (lf 92368171745412)) (node (lf 131403384938639) (lf 864783491727163416) (lf 131403384938639) (lf 131403384938639)) (node (lf 119311441748119) (lf 1004411579963850794) (lf 119311441748119) (lf 119311441748119)) (node (lf 2039929) (lf 972885282792177702) (lf 2039929) (lf 2039929))) (node (node (lf 10182981046451145187346) (lf 878307490923020316) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 35737953558553) (lf 9150666010240467468316) (lf 35737953558553) (lf 35737953558553)) (node (lf 778331) (lf 1062972122370768988) (lf 778331) (lf 778331)) (node (lf 1153060609606975708) (lf 891820483057057852) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 270359) (lf 981891933633462330) (lf 270359) (lf 270359)) (node (lf 680003) (lf 8855446061760190873654) (lf 680003) (lf 680003)) (node (lf 16040911047) (lf 882782497342259212) (lf 16040911047) (lf 16040911047)) (node (lf 3424537) (lf 990910679370924114) (lf 3424537) (lf 3424537)))) (node (node (node (lf 1597579) (lf 3490139) (lf 1597579) (lf 1597579)) (node (lf 101716168335497) (lf 7084333429808762830864) (lf 101716168335497) (lf 101716168335497)) (node (lf 133605361361107) (lf 1044957718492545036) (lf 133605361361107) (lf 133605361361107)) (node (lf 7986913395) (lf 93462515236900) (lf 7986913395) (lf 7986913395))) (node (node (lf 1946296333) (lf 783715955024183312) (lf 1946296333) (lf 1946296333)) (node (lf 532521) (lf 1080966172666970136) (lf 532521) (lf 532521)) (node (lf 136354006221012) (lf 118760075100216) (lf 136354006221012) (lf 136354006221012)) (node (lf 136905641238713) (lf 1062942977796046890) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 14429642887) (lf 878304193193394216) (lf 14429642887) (lf 14429642887)) (node (lf 136901614297257) (lf 9297978760649094119464) (lf 136901614297257) (lf 136901614297257)) (node (lf 843877) (lf 7748299118475156291592) (lf 843877) (lf 843877)) (node (lf 2056431) (lf 127557845188668) (lf 2056431) (lf 2056431))) (node (node (lf 1826967) (lf 1080969471201927232) (lf 1826967) (lf 1826967)) (node (lf 1035945575395639430) (lf 8855392024062220468288) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 108807751488355205487820840) (lf 8707628891700623392780) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (lf 3326245))) (node (node (node (lf 13221568645) (lf 3260777) (lf 13221568645) (lf 13221568645)) (node (lf 1053944579064422562) (lf 8855274904083629555728) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 64327672045589) (lf 1099000914557960212) (lf 64327672045589) (lf 64327672045589)) (node (lf 68727597867109) (lf 115454224334884) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 11745222795) (lf 1008895936393117712) (lf 11745222795) (lf 11745222795)) (node (lf 12550856883) (lf 1117015860944044056) (lf 12550856883) (lf 12550856883)) (node (lf 53332555817045) (lf 1004411581708681284) (lf 53332555817045) (lf 53332555817045)) (node (lf 8255266907) (lf 972885283597484082) (lf 8255266907) (lf 8255266907))) (node (node (lf 6107127819) (lf 878304193596047406) (lf 6107127819) (lf 6107127819)) (node (lf 1126004372998013082) (lf 9150666016837537234984) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1925283) (lf 972878683709046792) (lf 1925283) (lf 1925283)) (node (lf 8657969249) (lf 972892981386952772) (lf 8657969249) (lf 8657969249))) (node (node (lf 15100813469) (lf 981901280086278228) (lf 15100813469) (lf 15100813469)) (node (lf 1810635) (lf 9298140911126400680014) (lf 1810635) (lf 1810635)) (node (lf 7449960523) (lf 8707745985290935238668) (lf 7449960523) (lf 7449960523)) (lf 3506487))) (node (node (node (lf 13355835527) (lf 3449251) (lf 13355835527) (lf 13355835527)) (node (lf 892965) (lf 8855419019271705673744) (lf 892965) (lf 892965)) (node (lf 134705007206549) (lf 129749620613156) (lf 134705007206549) (lf 134705007206549)) (node (lf 139104664461525) (lf 120960775323684) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 3422773267) (lf 116561319460888) (lf 3422773267) (lf 3422773267)) (node (lf 16376021140) (lf 8264961085922410414108) (lf 16376021140) (lf 16376021140)) (node (lf 16980353243) (lf 122610043666506) (lf 16980353243) (lf 16980353243)) (node (lf 68727732019261) (lf 972886383511781432) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 51131384569869) (lf 927841589735833654) (lf 51131384569869) (lf 51131384569869)) (node (lf 1581247) (lf 8265069182209072152622) (lf 1581247) (lf 1581247)) (node (lf 16443580645) (lf 8560199052099731406856) (lf 16443580645) (lf 16443580645)) (node (lf 3285391) (lf 990910678565617734) (lf 3285391) (lf 3285391))) (node (node (lf 56628540203047) (lf 1080987066810892384) (lf 56628540203047) (lf 56628540203047)) (node (lf 43435743043599) (lf 9298276029010826690656) (lf 43435743043599) (lf 43435743043599)) (node (lf 16980484325) (lf 8117333085738890510356) (lf 16980484325) (lf 16980484325)) (lf 3522881)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3293523) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 31338833174537) (lf 6420223621556246741008) (lf 31338833174537) (lf 31338833174537)) (node (lf 131956429406352) (lf 1004384090159480844) (lf 131956429406352) (lf 131956429406352)) (node (lf 62129856946281) (lf 9002902902068126203924) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 5033271307) (lf 107214597963811) (lf 5033271307) (lf 5033271307)) (node (lf 1071961176664227982) (lf 1080956277062172696) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 9076798002144061571270) (lf 1099000916034355242) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 66528306077753) (lf 9002956955159259398182) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 14295474325) (lf 963877533110681628) (lf 14295474325) (lf 14295474325)) (node (lf 66524279136281) (lf 7084333443002902364200) (lf 66524279136281) (lf 66524279136281)) (node (lf 1827035) (lf 1099005860212703295) (lf 1827035) (lf 1827035)) (node (lf 1056891) (lf 1062957271447273532) (lf 1056891) (lf 1056891))) (node (node (lf 188431) (lf 1116999922454822970) (lf 188431) (lf 188431)) (node (lf 1728707) (lf 8265006138411358617658) (lf 1728707) (lf 1728707)) (node (lf 15503777959) (lf 990868890009763852) (lf 15503777959) (lf 15503777959)) (node (lf 3375389) (lf 9003056058540317540434) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1089541) (lf 3408225) (lf 1089541) (lf 1089541)) (node (lf 101166412513416) (lf 8855220860888101011472) (lf 101166412513416) (lf 101166412513416)) (node (lf 8929188018558074372242) (lf 1004393986301149204) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 7986896979) (lf 990885382684229668) (lf 7986896979) (lf 7986896979))) (node (node (lf 9731940485) (lf 837748699420712976) (lf 9731940485) (lf 9731940485)) (node (lf 925761) (lf 1008911876090232856) (lf 925761) (lf 925761)) (node (lf 67626206978123) (lf 1062972119954849848) (lf 67626206978123) (lf 67626206978123)) (node (lf 136904835801273) (lf 972886382572257322) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 31337759301653) (lf 954870334661230632) (lf 31337759301653) (lf 31337759301653)) (node (lf 136902151184553) (lf 7600923341861002149928) (lf 136902151184553) (lf 136902151184553)) (node (lf 106994141370981130044981282) (lf 74770817515528) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 1958111) (lf 1062977062656868412) (lf 1958111) (lf 1958111))) (node (node (lf 2214830105) (lf 1135012670153392192) (lf 2214830105) (lf 2214830105)) (node (lf 7047012361) (lf 9150548936441364922432) (lf 7047012361) (lf 7047012361)) (node (lf 132506789388457) (lf 972878683977482252) (lf 132506789388457) (lf 132506789388457)) (lf 3260711))) (node (node (node (lf 882786900221427845) (lf 3441009) (lf 882786900221427845) (lf 882786900221427845)) (node (lf 352293) (lf 7896071233846752313360) (lf 352293) (lf 352293)) (node (lf 119311307530437) (lf 122607894986788) (lf 119311307530437) (lf 119311307530437)) (node (lf 13724918087124272316500) (lf 129749620326436) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 1187857) (lf 1116999919636250640) (lf 1187857) (lf 1187857)) (node (lf 16308920467) (lf 1135043453861691416) (lf 16308920467) (lf 16308920467)) (node (lf 51133398294557) (lf 990899676335603775) (lf 51133398294557) (lf 51133398294557)) (node (lf 16980599019) (lf 9003001997752602951730) (lf 16980599019) (lf 16980599019))) (node (node (lf 12550643867) (lf 954870335063883822) (lf 12550643867) (lf 12550643867)) (node (lf 68723839311931) (lf 8264961095818015064110) (lf 68723839311931) (lf 68723839311931)) (node (lf 8929278100447367282850) (lf 990866690986704904) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 17249050849) (lf 1062968272469459012) (lf 17249050849) (lf 17249050849))) (node (node (lf 319523) (lf 1135023667417153620) (lf 319523) (lf 319523)) (node (lf 13624713357) (lf 9298140914424935563348) (lf 13624713357) (lf 13624713357)) (node (lf 15906726091) (lf 1044953870201847820) (lf 15906726091) (lf 15906726091)) (lf 3277113))) (node (node (node (lf 1122313) (lf 3219847) (lf 1122313) (lf 1122313)) (node (lf 4093943821) (lf 9150666003643397701648) (lf 4093943821) (lf 4093943821)) (node (lf 9003002018649834406036) (lf 1004403883113906214) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 9298276040563618513108) (lf 1062970465587003428) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 10403094675) (lf 123158389325848) (lf 10403094675) (lf 10403094675)) (node (lf 93694038668630720082395158) (lf 9297996768450533867548) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 139103322218709) (lf 122610043732050) (lf 139103322218709) (lf 139103322218709)) (node (lf 68727329366077) (lf 972888582535069752) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 85837127663780156267462668) (lf 981884785264377910) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1581121) (lf 9150666020136072118318) (lf 1581121) (lf 1581121)) (node (lf 16443547845) (lf 1044953869933412360) (lf 16443547845) (lf 16443547845)) (node (lf 3211529) (lf 8560280150977884684358) (lf 3211529) (lf 3211529))) (node (node (lf 88859811120682653817520134) (lf 1117024659922944112) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 12322920488879339945998) (lf 14967046207) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 7584210991) (lf 972878684514353172) (lf 7584210991) (lf 7584210991)) (lf 3293509)))) (node (node (node (node (lf 1335429) (lf 3408215) (lf 1335429) (lf 1335429)) (node (lf 2751766537) (lf 7600815242275805528080) (lf 2751766537) (lf 2751766537)) (node (lf 63228026183699) (lf 1004403881369075724) (lf 63228026183699) (lf 63228026183699)) (node (lf 132507192107241) (lf 1098997066267262996) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 11476770955) (lf 131954482479139) (lf 11476770955) (lf 11476770955)) (node (lf 385041) (lf 1080959575597105176) (lf 385041) (lf 385041)) (node (lf 9076798001593970114710) (lf 1004411580500721714) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 13872528070710259417144) (lf 9002812842170206535722) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 1677910023) (lf 1080953531236483100) (lf 1677910023) (lf 1677910023)) (node (lf 66524279021593) (lf 8855220874082240544808) (lf 66524279021593) (lf 66524279021593)) (node (lf 1585337444088922204) (lf 6272523563778688778248) (lf 1585337444088922204) (lf 1585337444088922204)) (node (lf 974959) (lf 1062958370958917692) (lf 974959) (lf 974959))) (node (node (lf 1319063) (lf 954870336271843392) (lf 1319063) (lf 1319063)) (node (lf 1026937276495052932) (lf 8855446063959214129210) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 7047274537) (lf 747674507984289804) (lf 7047274537) (lf 7047274537)) (node (lf 3359007) (lf 1099005866923688040) (lf 3359007) (lf 3359007)))) (node (node (node (lf 4630585349) (lf 3514795) (lf 4630585349) (lf 4630585349)) (node (lf 127555698237576) (lf 7084369458605781860368) (lf 127555698237576) (lf 127555698237576)) (node (lf 51132995625029) (lf 1004410478975811604) (lf 51132995625029) (lf 51132995625029)) (node (lf 16846332147) (lf 101159096746020) (lf 16846332147) (lf 16846332147))) (node (node (lf 3154255887) (lf 864780748316999696) (lf 3154255887) (lf 3154255887)) (node (lf 7583637521) (lf 1080977167783411736) (lf 7583637521) (lf 7583637521)) (node (lf 104576584825608357357961242) (lf 122609103093820) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 9445854497302006923448) (lf 1044953872215113770) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 10330428900450345598996) (lf 1008913530189774888) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 67624059232299) (lf 8265006128515753967656) (lf 67624059232299) (lf 67624059232299)) (node (lf 1876163) (lf 6789149491433807593480) (lf 1876163) (lf 1876163)) (node (lf 2105473) (lf 972886384317087812) (lf 2105473) (lf 2105473))) (node (node (lf 2214797329) (lf 963883583041880142) (lf 2214797329) (lf 2214797329)) (node (lf 1663051) (lf 9298140903429819285568) (lf 1663051) (lf 1663051)) (node (lf 9150666052579048063144) (lf 909804095509331980) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3506479))) (node (node (node (lf 4764803079) (lf 3178869) (lf 4764803079) (lf 4764803079)) (node (lf 4093992997) (lf 9150449830861283524624) (lf 4093992997) (lf 4093992997)) (node (lf 117112149942421) (lf 122608834625572) (lf 117112149942421) (lf 117112149942421)) (node (lf 139104664576213) (lf 1062957271447273508) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 9731940489) (lf 107213658325016) (lf 9731940489) (lf 9731940489)) (node (lf 12416606357) (lf 8855193845887406506012) (lf 12416606357) (lf 12416606357)) (node (lf 68725987057693) (lf 1099000917779185732) (lf 68725987057693) (lf 68725987057693)) (node (lf 16846315707) (lf 7453367412465659838520) (lf 16846315707) (lf 16846315707))) (node (node (lf 12550627467) (lf 1080959579020197934) (lf 12550627467) (lf 12550627467)) (node (lf 4362575901) (lf 7600923345159537033262) (lf 4362575901) (lf 4362575901)) (node (lf 7047258149) (lf 972885280778911752) (lf 7047258149) (lf 7047258149)) (node (lf 17249018049) (lf 9003002007648207601732) (lf 17249018049) (lf 17249018049))) (node (node (lf 1466531) (lf 1080981571400237142) (lf 1466531) (lf 1466531)) (node (lf 1941725) (lf 9298140915524447191126) (lf 1941725) (lf 1941725)) (node (lf 15772246187) (lf 945837291111481364) (lf 15772246187) (lf 15772246187)) (lf 3440955))) (node (node (node (lf 2751602697) (lf 3441021) (lf 2751602697) (lf 2751602697)) (node (lf 11068532865973654683660) (lf 864776894657298456) (lf 11068532865973654683660) (lf 11068532865973654683660)) (node (lf 1761367) (lf 1004413778718703654) (lf 1761367) (lf 1761367)) (node (lf 8121147479) (lf 972870989140803622) (lf 8121147479) (lf 8121147479))) (node (node (lf 14161207443) (lf 138551552344088) (lf 14161207443) (lf 14161207443)) (node (lf 135802102669479) (lf 9298023790048298139676) (lf 135802102669479) (lf 135802102669479)) (node (lf 139103322218653) (lf 1099000918718709842) (lf 139103322218653) (lf 139103322218653)) (node (lf 114852675792889672658288700) (lf 8560235107285029503032) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 121506840682645) (lf 1116999922186387510) (lf 121506840682645) (lf 121506840682645)) (node (lf 140750441922744) (lf 7896071254737473241142) (lf 140750441922744) (lf 140750441922744)) (node (lf 7986815079) (lf 9003001974662858768392) (lf 7986815079) (lf 7986815079)) (node (lf 3408145) (lf 9003074066341757288518) (lf 3408145) (lf 3408145))) (node (node (lf 100617059360903) (lf 756683904919994384) (lf 100617059360903) (lf 100617059360903)) (node (lf 13893165199) (lf 122604673597448) (lf 13893165199) (lf 13893165199)) (node (lf 7449731119) (lf 909808493555843092) (lf 7449731119) (lf 7449731119)) (lf 3162443)))) (node (node (node (node (lf 1335431) (lf 3539287) (lf 1335431) (lf 1335431)) (node (lf 57727112224777) (lf 9150341744470226436112) (lf 57727112224777) (lf 57727112224777)) (node (lf 102158438020455122562727954) (lf 1004413776973873164) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 17248952557) (lf 118758396182564) (lf 17248952557) (lf 17248952557))) (node (node (lf 13624500363) (lf 756683904920084496) (lf 13624500363) (lf 13624500363)) (node (lf 7583686697) (lf 1080963973643681816) (lf 7583686697) (lf 7583686697)) (node (lf 136904298930389) (lf 1099000916571226162) (lf 136904298930389) (lf 136904298930389)) (node (lf 136905775456441) (lf 8117396148228301717546) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 5838921751) (lf 783718705078321192) (lf 5838921751) (lf 5838921751)) (node (lf 12416639145) (lf 7896026211044618059816) (lf 12416639145) (lf 12416639145)) (node (lf 1585337444088922144) (lf 972854494452875272) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 2105583) (lf 990907372917112892) (lf 2105583) (lf 2105583))) (node (node (lf 1269911) (lf 1008911880586788928) (lf 1269911) (lf 1269911)) (node (lf 5302181895) (lf 8265069192104676802624) (lf 5302181895) (lf 5302181895)) (node (lf 8121098345) (lf 765688906493804556) (lf 8121098345) (lf 8121098345)) (node (lf 3178789) (lf 9003074078436385194076) (lf 3178789) (lf 3178789)))) (node (node (node (lf 4630683653) (lf 3309923) (lf 4630683653) (lf 4630683653)) (node (lf 7181131819) (lf 9297978747454954586128) (lf 7181131819) (lf 7181131819)) (node (lf 46734814781461) (lf 122610043224084) (lf 46734814781461) (lf 46734814781461)) (node (lf 16309182643) (lf 1062950674377408548) (lf 16309182643) (lf 16309182643))) (node (node (lf 5301985295) (lf 954870333050617872) (lf 5301985295) (lf 5301985295)) (node (lf 32439284424723) (lf 1008926169741606936) (lf 32439284424723) (lf 32439284424723)) (node (lf 9224371956933029675162) (lf 127558314950716) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 8389615707) (lf 8707908131370195288106) (lf 8389615707) (lf 8389615707))) (node (node (lf 1946378259) (lf 1135014319756378152) (lf 1946378259) (lf 1946378259)) (node (lf 138001260109995) (lf 8265123222106065813544) (lf 138001260109995) (lf 138001260109995)) (node (lf 1892547) (lf 8707628889501600137224) (lf 1892547) (lf 1892547)) (node (lf 8658067521) (lf 9002902928456405270596) (lf 8658067521) (lf 8658067521))) (node (node (lf 6509830161) (lf 1080977173353726030) (lf 6509830161) (lf 6509830161)) (node (lf 12175328513094792527882) (lf 9150666030031676768320) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 1117024664621449384) (lf 1044912086343712780) (lf 1117024664621449384) (lf 1117024664621449384)) (lf 3326259))) (node (node (node (lf 10134560903) (lf 3342709) (lf 10134560903) (lf 10134560903)) (node (lf 7315365931) (lf 9298086833846011674640) (lf 7315365931) (lf 7315365931)) (node (lf 121510599237781) (lf 122610311200804) (lf 121510599237781) (lf 121510599237781)) (node (lf 139104933028053) (lf 118760812396580) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 1204243) (lf 107214866432024) (lf 1204243) (lf 1204243)) (node (lf 12349489300) (lf 8264925057125391384604) (lf 12349489300) (lf 12349489300)) (node (lf 123709890977949) (lf 1044957722384859206) (lf 123709890977949) (lf 123709890977949)) (node (lf 2072701) (lf 8560172056890246201400) (lf 2072701) (lf 2072701))) (node (node (lf 1286173) (lf 1135002774548742190) (lf 1286173) (lf 1286173)) (node (lf 532543) (lf 8265006131814288850990) (lf 532543) (lf 532543)) (node (lf 7852564549) (lf 7748524298456525225992) (lf 7852564549) (lf 7852564549)) (node (lf 3187075) (lf 972892981521170502) (lf 3187075) (lf 3187075))) (node (node (lf 1368103) (lf 1080983770423492698) (lf 1368103) (lf 1368103)) (node (lf 15906611341) (lf 8855446081551400173658) (lf 15906611341) (lf 15906611341)) (node (lf 16175177963) (lf 7748380189865518874644) (lf 16175177963) (lf 16175177963)) (lf 3375425))) (node (node (node (lf 92918464454789) (lf 3383707) (lf 92918464454789) (lf 92918464454789)) (node (lf 91277957943849737030778894) (lf 1116978477548142616) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 12617996332616565440534) (lf 1044957720237375526) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 16712130791) (lf 118758396362790) (lf 16712130791) (lf 16712130791))) (node (node (lf 1220629) (lf 819744752848519196) (lf 1220629) (lf 1220629)) (node (lf 9076653869361651826838) (lf 8043744272225569259548) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 16980353181) (lf 134154915053631) (lf 16980353181) (lf 16980353181)) (node (lf 141304224719085) (lf 1062968271664152632) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 990879889489084556) (lf 927843788759089210) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 1597507) (lf 9150449851752004452406) (lf 1597507) (lf 1597507)) (node (lf 16040927463) (lf 747674506507878412) (lf 16040927463) (lf 16040927463)) (node (lf 3277077) (lf 8560280153176907939914) (lf 3277077) (lf 3277077))) (node (node (lf 8486322024707295297670) (lf 1080943082922508304) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1695889) (lf 1004410478170505224) (lf 1695889) (lf 1695889)) (node (lf 16175194287) (lf 1062930883168141332) (lf 16175194287) (lf 16175194287)) (lf 3359055))))) (node (node (node (node (node (lf 155653) (lf 3162451) (lf 155653) (lf 155653)) (node (lf 3825541159) (lf 7084252365015470014480) (lf 3825541159) (lf 3825541159)) (node (lf 1843345) (lf 1044957718224109576) (lf 1843345) (lf 1843345)) (node (lf 16040714415) (lf 8560172037099036901396) (lf 16040714415) (lf 16040714415))) (node (node (lf 92368641532038) (lf 3539327) (lf 92368641532038) (lf 92368641532038)) (node (lf 855780147877691534) (lf 963862685005709336) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 135804250415303) (lf 122610043404330) (lf 135804250415303) (lf 135804250415303)) (node (lf 66528440393833) (lf 8117450189224807006246) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 10182981044251920580612) (lf 927831143905607708) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 66524816023607) (lf 9298239962830412316700) (lf 66524816023607) (lf 66524816023607)) (node (lf 778327) (lf 1098999263142838335) (lf 778327) (lf 778327)) (node (lf 1153060609606910172) (lf 909834881834975292) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 270351) (lf 1008913531397734458) (lf 270351) (lf 270351)) (node (lf 1614019) (lf 9298167919530025418806) (lf 1614019) (lf 1614019)) (node (lf 16040911015) (lf 891789696731217932) (lf 16040911015) (lf 16040911015)) (node (lf 3473689) (lf 1044953874899468370) (lf 3473689) (lf 3473689)))) (node (node (node (lf 1335443) (lf 3539291) (lf 1335443) (lf 1335443)) (node (lf 128105521160359) (lf 7822203192758487072784) (lf 128105521160359) (lf 128105521160359)) (node (lf 133605361377491) (lf 1062972117002059788) (lf 133605361377491) (lf 133605361377491)) (node (lf 8255348851) (lf 882798990016725028) (lf 8255348851) (lf 8255348851))) (node (node (lf 1946263557) (lf 878297594512916496) (lf 1946263557) (lf 1946263557)) (node (lf 335889) (lf 927847081589604376) (lf 335889) (lf 335889)) (node (lf 136354476007638) (lf 122610043519032) (lf 136354476007638) (lf 136354476007638)) (node (lf 136905641107641) (lf 972885283060613162) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 14429905047) (lf 878307491728326696) (lf 14429905047) (lf 14429905047)) (node (lf 12953526441) (lf 8264979106917989695528) (lf 12953526441) (lf 12953526441)) (node (lf 942181) (lf 8117233999950018412552) (lf 942181) (lf 942181)) (node (lf 2056415) (lf 129756868476988) (lf 2056415) (lf 2056415))) (node (node (lf 1826959) (lf 1080971125838446656) (lf 1826959) (lf 1826959)) (node (lf 8486466157489704943750) (lf 9150539929242110165056) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 132506789404841) (lf 801717703512834060) (lf 132506789404841) (lf 132506789404841)) (lf 3162407))) (node (node (node (lf 10000375941) (lf 3260781) (lf 10000375941) (lf 10000375941)) (node (lf 1053937981793255562) (lf 9297996761853464100880) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 64327135043605) (lf 122606686879780) (lf 64327135043605) (lf 64327135043605)) (node (lf 68727597867093) (lf 14496006180) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 13892706443) (lf 1008913528579162128) (lf 13892706443) (lf 13892706443)) (node (lf 16308953267) (lf 1135030259721961496) (lf 16308953267) (lf 16308953267)) (node (lf 68725987057755) (lf 1004413780731969604) (lf 68725987057755) (lf 68725987057755)) (node (lf 8255266875) (lf 972886383109128242) (lf 8255266875) (lf 8255266875))) (node (node (lf 6107389979) (lf 864786796906020910) (lf 6107389979) (lf 6107389979)) (node (lf 9224227823600260169882) (lf 9298239969427482083368) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1990851) (lf 8117396129536604045320) (lf 1990851) (lf 1990851)) (node (lf 8657838145) (lf 8117513256112264724548) (lf 8657838145) (lf 8657838145))) (node (node (lf 12953329809) (lf 1008922877850550356) (lf 12953329809) (lf 12953329809)) (node (lf 1941707) (lf 8855446074954330406990) (lf 1941707) (lf 1941707)) (node (lf 7181262891) (lf 972886380558991372) (lf 7181262891) (lf 7181262891)) (lf 3522871))) (node (node (node (lf 11208417415) (lf 3506553) (lf 11208417415) (lf 11208417415)) (node (lf 499725) (lf 9298140877041540218896) (lf 499725) (lf 499725)) (node (lf 134704470204565) (lf 129757338239012) (lf 134704470204565) (lf 134704470204565)) (node (lf 16980549861) (lf 127557845188644) (lf 16980549861) (lf 16980549861))) (node (node (lf 5570256915) (lf 117658683621400) (lf 5570256915) (lf 5570256915)) (node (lf 16376070292) (lf 8855256896282189807644) (lf 16376070292) (lf 16376070292)) (node (lf 14832853149) (lf 1044957722653294666) (lf 14832853149) (lf 14832853149)) (node (lf 70926889558109) (lf 8117459206319666413624) (lf 70926889558109) (lf 70926889558109))) (node (node (lf 85837127537679366701088780) (lf 927848737836482614) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 1564859) (lf 8265123225404600696878) (lf 1564859) (lf 1564859)) (node (lf 15638241477) (lf 8117513223126915891208) (lf 15638241477) (lf 15638241477)) (node (lf 3293443) (lf 1044953874094161990) (lf 3293443) (lf 3293443))) (node (node (lf 88858040197222780681601030) (lf 1080987068958376032) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 61028197556239) (lf 9298276037806919712880) (lf 61028197556239) (lf 61028197556239)) (node (lf 1135039063399416036) (lf 9002776801278559600660) (lf 1135039063399416036) (lf 1135039063399416036)) (lf 3547567)))) (node (node (node (node (lf 1106053) (lf 3342675) (lf 1106053) (lf 1106053)) (node (lf 57728185999399) (lf 6715371526736136437776) (lf 57728185999399) (lf 57728185999399)) (node (lf 1728595) (lf 122604942032908) (lf 1728595) (lf 1728595)) (node (lf 7584211049) (lf 972888580119150612) (lf 7584211049) (lf 7584211049))) (node (node (lf 2885804043) (lf 107215269134371) (lf 2885804043) (lf 2885804043)) (node (lf 8781505959233624260750) (lf 1116985074618007576) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 8191327264458147414166) (lf 1004403883919212594) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 13872528070710259515496) (lf 8707908129171172032550) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 954848892909928580) (lf 981870486713819164) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 35737953443865) (lf 7600842277067709333544) (lf 35737953443865) (lf 35737953443865)) (node (lf 1827031) (lf 1099005867393450088) (lf 1827031) (lf 1827031)) (node (lf 1056887) (lf 1098986069003108412) (lf 1056887) (lf 1056887))) (node (node (lf 778263) (lf 1135014320964337722) (lf 778263) (lf 778263)) (node (lf 1613893) (lf 8855301948771138011194) (lf 1613893) (lf 1613893)) (node (lf 1908841) (lf 1044912086343516172) (lf 1908841) (lf 1908841)) (node (lf 3391773) (lf 1044956074325377116) (lf 3391773) (lf 3391773)))) (node (node (node (lf 872488965) (lf 3440993) (lf 872488965) (lf 872488965)) (node (lf 127555698237606) (lf 9150368766067990708240) (lf 127555698237606) (lf 127555698237606)) (node (lf 8929206032956583854226) (lf 1004400583371014164) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 8255332403) (lf 1044928579017981988) (lf 8255332403) (lf 8255332403))) (node (node (lf 10537279629) (lf 837759150552727568) (lf 10537279629) (lf 10537279629)) (node (lf 925713) (lf 1080969471201902616) (lf 925713) (lf 925713)) (node (lf 67626072694859) (lf 1099000916973879352) (lf 67626072694859) (lf 67626072694859)) (node (lf 9445854497302812360920) (lf 8707755008982864412714) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 31338296188949) (lf 963862690173468712) (lf 31338296188949) (lf 31338296188949)) (node (lf 1531963) (lf 7822284270745919422504) (lf 1531963) (lf 1531963)) (node (lf 1892581) (lf 118756382900232) (lf 1892581) (lf 1892581)) (node (lf 1958079) (lf 1099008059235991612) (lf 1958079) (lf 1958079))) (node (node (lf 2214830097) (lf 1135014321366990912) (lf 2214830097) (lf 2214830097)) (node (lf 7046995977) (lf 8265123235300205346880) (lf 7046995977) (lf 7046995977)) (node (lf 136904835899561) (lf 8560117989505461846028) (lf 136904835899561) (lf 136904835899561)) (lf 3309863))) (node (node (node (lf 1105927) (lf 3457393) (lf 1105927) (lf 1105927)) (node (lf 499755) (lf 8043645186436697161744) (lf 499755) (lf 499755)) (node (lf 134704738771155) (lf 12818284580) (lf 134704738771155) (lf 134704738771155)) (node (lf 13724936101522781798484) (lf 134148203708452) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 10035172900632860393480) (lf 1134996725959720976) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 102816619585683) (lf 6420223628153316507676) (lf 102816619585683) (lf 102816619585683)) (node (lf 68725718605853) (lf 1004423676336767044) (lf 68725718605853) (lf 68725718605853)) (node (lf 16980599003) (lf 118759604322360) (lf 16980599003) (lf 16980599003))) (node (node (lf 14698127515) (lf 963877534318641198) (lf 14698127515) (lf 14698127515)) (node (lf 4094124061) (lf 8855256906177794457646) (lf 4094124061) (lf 4094124061)) (node (lf 1876069) (lf 1062924286098374664) (lf 1876069) (lf 1876069)) (node (lf 17249050817) (lf 1098997069488488516) (lf 17249050817) (lf 17249050817))) (node (node (lf 417827) (lf 981902379597906006) (lf 417827) (lf 417827)) (node (lf 1810629) (lf 8855446078252865290324) (lf 1810629) (lf 1810629)) (node (lf 15906726059) (lf 1062968268711362572) (lf 15906726059) (lf 15906726059)) (lf 3309881))) (node (node (node (lf 1677795335) (lf 3375485) (lf 1677795335) (lf 1677795335)) (node (lf 7315365925) (lf 9298239956233342550032) (lf 7315365925) (lf 7315365925)) (node (lf 9002984002601856041108) (lf 122606687060006) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 2023543) (lf 1062977062656868388) (lf 2023543) (lf 2023543))) (node (node (lf 12013707411) (lf 131952334995480) (lf 12013707411) (lf 12013707411)) (node (lf 93696104730989123407855638) (lf 8265006121918684200988) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 123709890928797) (lf 1004423677276291154) (lf 123709890928797) (lf 123709890928797)) (node (lf 68727329235005) (lf 8117477220718175928376) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 85837127663781805736230924) (lf 981891933365026870) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 4362575929) (lf 9298239972726016966702) (lf 4362575929) (lf 4362575929)) (node (lf 1099008067021611204) (lf 1062968268442927112) (lf 1099008067021611204) (lf 1099008067021611204)) (node (lf 3293449) (lf 8707854103567829532742) (lf 3293449) (lf 3293449))) (node (node (lf 100617059377319) (lf 1117024662070427760) (lf 100617059377319) (lf 100617059377319)) (node (lf 12322920488879339913230) (lf 127558314950719) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 7449960527) (lf 8117396136133673811988) (lf 7449960527) (lf 7449960527)) (lf 3342661)))) (node (node (node (node (lf 1597573) (lf 3424599) (lf 1597573) (lf 1597573)) (node (lf 7046766629) (lf 7895963147455695224848) (lf 7046766629) (lf 7046766629)) (node (lf 102158438020456222141603906) (lf 105012756185100) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16175194345) (lf 8560280123490093989908) (lf 16175194345) (lf 16175194345))) (node (node (lf 13624254603) (lf 107212047581200) (lf 13624254603) (lf 13624254603)) (node (lf 925743) (lf 864791188308672536) (lf 925743) (lf 925743)) (node (lf 123709622509781) (lf 122610043469874) (lf 123709622509781) (lf 123709622509781)) (node (lf 13872528070710125199416) (lf 828755793951522858) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 3691192343) (lf 1080971123422527516) (lf 3691192343) (lf 3691192343)) (node (lf 11511056563710617518104) (lf 9150368779262130241576) (lf 11511056563710617518104) (lf 11511056563710617518104)) (node (lf 1585320401457348640) (lf 630578718649188360) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 115457138689183988937637950) (lf 118760812396604) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 1319055) (lf 963877535526600768) (lf 1319055) (lf 1319055)) (node (lf 1630279) (lf 9298167921729048674362) (lf 1630279) (lf 1630279)) (node (lf 66528037642341) (lf 8560036924712169029644) (lf 66528037642341) (lf 66528037642341)) (node (lf 3440927) (lf 1099008065946943596) (lf 3440927) (lf 3440927)))) (node (node (node (lf 2483134469) (lf 3539297) (lf 2483134469) (lf 2483134469)) (node (lf 1400875) (lf 8264961079325340647440) (lf 1400875) (lf 1400875)) (node (lf 64327672045651) (lf 1004411578487455764) (lf 64327672045651) (lf 64327672045651)) (node (lf 16443662547) (lf 891813885987192868) (lf 16443662547) (lf 16443662547))) (node (node (lf 5301739535) (lf 878307490117713936) (lf 5301739535) (lf 5301739535)) (node (lf 7583834129) (lf 1008922871206674456) (lf 7583834129) (lf 7583834129)) (node (lf 104576584825608357357895706) (lf 122609640030268) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 2056315) (lf 1062968270724628522) (lf 2056315) (lf 2056315))) (node (node (lf 10330428900450345598984) (lf 1080956280485314600) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 94905178124558541550665754) (lf 8855301938875533361192) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1876131) (lf 8560036922513145774088) (lf 1876131) (lf 1876131)) (node (lf 8658067577) (lf 8117459212916736180292) (lf 8658067577) (lf 8658067577))) (node (node (lf 4362346521) (lf 981897979403911246) (lf 4362346521) (lf 4362346521)) (node (lf 58829979639883) (lf 8855446067257749012544) (lf 58829979639883) (lf 58829979639883)) (node (lf 1080992019110461608) (lf 945832893065166860) (lf 1080992019110461608) (lf 1080992019110461608)) (lf 3244337))) (node (node (node (lf 2617368583) (lf 3195253) (lf 2617368583) (lf 2617368583)) (node (lf 2885984269) (lf 9298023783451228373008) (lf 2885984269) (lf 2885984269)) (node (lf 134704470319253) (lf 122609103093796) (lf 134704470319253) (lf 134704470319253)) (node (lf 16980549875) (lf 1098986069003108388) (lf 16980549875) (lf 16980549875))) (node (node (lf 10805715085) (lf 95668450738200) (lf 10805715085) (lf 10805715085)) (node (lf 16443187379) (lf 9150341751067296202780) (lf 16443187379) (lf 16443187379)) (node (lf 68725718556701) (lf 1004413780866187334) (lf 68725718556701) (lf 68725718556701)) (node (lf 16846250171) (lf 7748515317645549535288) (lf 16846250171) (lf 16846250171))) (node (node (lf 14698111115) (lf 1080971124630487086) (lf 14698111115) (lf 14698111115)) (node (lf 8389140541) (lf 7822284274044454305838) (lf 8389140541) (lf 8389140541)) (node (lf 7852630117) (lf 8117450172732132589576) (lf 7852630117) (lf 7852630117)) (node (lf 17248952513) (lf 9003074065242245660740) (lf 17248952513) (lf 17248952513))) (node (node (lf 2751766533) (lf 1117010368419266646) (lf 2751766533) (lf 2751766533)) (node (lf 1810573) (lf 8855446079352376918102) (lf 1810573) (lf 1810573)) (node (lf 1941613) (lf 118757188206612) (lf 1941613) (lf 1941613)) (lf 3506491))) (node (node (node (lf 2751668233) (lf 3506557) (lf 2751668233) (lf 2751668233)) (node (lf 1433647) (lf 981870486713761816) (lf 1433647) (lf 1433647)) (node (lf 65426781003847) (lf 1004418176765280294) (lf 65426781003847) (lf 65426781003847)) (node (lf 8121147447) (lf 828753594928267302) (lf 8121147447) (lf 8121147447))) (node (node (lf 12013756563) (lf 878294296783290396) (lf 12013756563) (lf 12013756563)) (node (lf 7010591510958326464662) (lf 8043708243428550230044) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 16980353237) (lf 122610312216668) (lf 16980353237) (lf 16980353237)) (node (lf 114852675792889672121417788) (lf 9002956965054864048184) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 720662262378037388) (lf 1135014320695902262) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 1153027620231119008) (lf 8043645207327418089526) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 7047274567) (lf 8707908112678497615880) (lf 7047274567) (lf 7047274567)) (node (lf 3440913) (lf 8117513259410799607882) (lf 3440913) (lf 3440913))) (node (node (lf 6715398561535624495238) (lf 783705503086870544) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 8781650092016033906830) (lf 1004393985495842824) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16175194347) (lf 945837291111677972) (lf 16175194347) (lf 16175194347)) (lf 3244363)))) (node (node (node (node (lf 1597575) (lf 3359067) (lf 1597575) (lf 1597575)) (node (lf 3825541129) (lf 9297915697060171284496) (lf 3825541129) (lf 3825541129)) (node (lf 120410953392339) (lf 1004418175020449804) (lf 120410953392339) (lf 120410953392339)) (node (lf 17248952553) (lf 1044926379994693668) (lf 17248952553) (lf 17248952553))) (node (node (lf 7453250302387237781643) (lf 756694357259911184) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 4362461201) (lf 1116992771199516696) (lf 4362461201) (lf 4362461201)) (node (lf 1117015867454570708) (lf 1004410481391730744) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 141303956283625) (lf 882798990016872490) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 12282159251) (lf 878297596123529256) (lf 12282159251) (lf 12282159251)) (node (lf 16711622839) (lf 8264961092519480180776) (lf 16711622839) (lf 16711622839)) (node (lf 15101305049) (lf 8559919828922833928200) (lf 15101305049) (lf 15101305049)) (node (lf 2105567) (lf 1062964968028782652) (lf 2105567) (lf 2105567))) (node (node (lf 1269903) (lf 1008913531800387648) (lf 1269903) (lf 1269903)) (node (lf 1035945575865442498) (lf 8855365002464456196160) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 66528037642281) (lf 7305676342096147333132) (lf 66528037642281) (lf 66528037642281)) (lf 3195173))) (node (node (node (lf 4630814725) (lf 3342691) (lf 4630814725) (lf 4630814725)) (node (lf 102816082649227) (lf 7084387473004291375120) (lf 102816082649227) (lf 102816082649227)) (node (lf 64327135158293) (lf 1004423673115541524) (lf 64327135158293) (lf 64327135158293)) (node (lf 9224480056519836713138) (lf 107756703416356) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 9731956875) (lf 963859940119330832) (lf 9731956875) (lf 9731956875)) (node (lf 63225878470707) (lf 1117012562409111576) (lf 63225878470707) (lf 63225878470707)) (node (lf 9224371956933029609626) (lf 129755190755388) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 8389615675) (lf 828760191998033970) (lf 8389615675) (lf 8389615675))) (node (node (lf 3959660571) (lf 819750800632234030) (lf 3959660571) (lf 3959660571)) (node (lf 855786745484361882) (lf 8855419032465845207080) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1892515) (lf 7231952413996934955016) (lf 1892515) (lf 1892515)) (node (lf 8658034801) (lf 8117477227315245695044) (lf 8658034801) (lf 8658034801))) (node (node (lf 6510092321) (lf 1117005970372755534) (lf 6510092321) (lf 6510092321)) (node (lf 12175328519691862294538) (lf 9298239982621621616704) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 1925227) (lf 1062926485121630220) (lf 1925227) (lf 1925227)) (lf 3359031))) (node (node (node (lf 11208302727) (lf 3252619) (lf 11208302727) (lf 11208302727)) (node (lf 7315218445) (lf 8855391997673941401616) (lf 7315218445) (lf 7315218445)) (node (lf 134704738771141) (lf 127558314950692) (lf 134704738771141) (lf 134704738771141)) (node (lf 16980582645) (lf 1062960569982205988) (lf 16980582645) (lf 16980582645))) (node (node (lf 1812111379) (lf 105564055535640) (lf 1812111379) (lf 1812111379)) (node (lf 16376070322) (lf 8855220867485170778140) (lf 16376070322) (lf 16376070322)) (node (lf 14832853205) (lf 1062972120894373958) (lf 14832853205) (lf 14832853205)) (node (lf 68727732084829) (lf 9002893914660080746552) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 51129237069845) (lf 1135014320159031342) (lf 51129237069845) (lf 51129237069845)) (node (lf 516155) (lf 8855301942174068244526) (lf 516155) (lf 516155)) (node (lf 7852564517) (lf 972886380290555912) (lf 7852564517) (lf 7852564517)) (node (lf 3195139) (lf 8117513257211776352326) (lf 3195139) (lf 3195139))) (node (node (lf 30239724216359) (lf 1117012562409111587) (lf 30239724216359) (lf 30239724216359)) (node (lf 1062970471896088716) (lf 9298239996915272777818) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 16980484331) (lf 9002758786880050085908) (lf 16980484331) (lf 16980484331)) (lf 3408193))) (node (node (node (lf 756683911430455428) (lf 3408255) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 96218744414351) (lf 1134992876326060056) (lf 96218744414351) (lf 96218744414351)) (node (lf 12618104422856248672278) (lf 1062972118746890278) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16712130775) (lf 1062940778772791334) (lf 16712130775) (lf 16712130775))) (node (node (lf 15944596496403) (lf 878301993364799516) (lf 15944596496403) (lf 15944596496403)) (node (lf 9076653868811560468630) (lf 9298122869240100470812) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9298167940976811344028) (lf 134155385634932) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 141304224653533) (lf 1098997068683182136) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 990878240020267148) (lf 927848738104918074) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 565315) (lf 9298023804341949300790) (lf 565315) (lf 565315)) (node (lf 16577798375) (lf 765688905285795852) (lf 16577798375) (lf 16577798375)) (node (lf 3293461) (lf 9003002010946742485066) (lf 3293461) (lf 3293461))) (node (node (lf 1384489) (lf 1116971880478343184) (lf 1384489) (lf 1384489)) (node (lf 16175079631) (lf 1004411577682149384) (lf 16175079631) (lf 16175079631)) (node (lf 16040943823) (lf 1098959680723976212) (lf 16040943823) (lf 16040943823)) (lf 3440975))))) (node (node (node (node (node (lf 155655) (lf 3227987) (lf 155655) (lf 155655)) (node (lf 2751782921) (lf 8264843985735028801552) (lf 2751782921) (lf 2751782921)) (node (lf 1974417) (lf 1062972116733624328) (lf 1974417) (lf 1974417)) (node (lf 8855513644349823500462) (lf 7748524305053594992660) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 92368641532036) (lf 107212852977692) (lf 92368641532036) (lf 92368641532036)) (node (lf 1071961176664260774) (lf 981877083783626776) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 119311441649815) (lf 1044957720505810986) (lf 119311441649815) (lf 119311441649815)) (node (lf 66528440393785) (lf 9002893904764476096550) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 10182981046450943836164) (lf 927848736091652124) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 31339772715033) (lf 6715398561528040243240) (lf 31339772715033) (lf 31339772715033)) (node (lf 778319) (lf 1099000919389798492) (lf 778319) (lf 778319)) (node (lf 1139548161054703836) (lf 118760409694268) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 221207) (lf 1080966176089964602) (lf 221207) (lf 221207)) (node (lf 1630403) (lf 9150666024534118629430) (lf 1630403) (lf 1630403)) (node (lf 16577781959) (lf 945832893064970252) (lf 16577781959) (lf 16577781959)) (node (lf 3490073) (lf 1098997070428012626) (lf 3490073) (lf 3490073)))) (node (node (node (lf 1597587) (lf 3318163) (lf 1597587) (lf 1597587)) (node (lf 128104447402121) (lf 8043564121643404345360) (lf 128104447402121) (lf 128104447402121)) (node (lf 8929206034056162730178) (lf 1099000914021089292) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 7852679251) (lf 891806189405683748) (lf 7852679251) (lf 7852679251))) (node (node (lf 86321394720907) (lf 819744752043212816) (lf 86321394720907) (lf 86321394720907)) (node (lf 925737) (lf 963875879145439256) (lf 925737) (lf 925737)) (node (lf 136354476007636) (lf 990893079265796152) (lf 136354476007636) (lf 136354476007636)) (node (lf 141303956185305) (lf 8707746001783609655338) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 963870385950048390) (lf 927833893154439208) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 16711688377) (lf 8855274917277769089064) (lf 16711688377) (lf 16711688377)) (node (lf 942183) (lf 747672307484622856) (lf 942183) (lf 942183)) (node (lf 2023663) (lf 1044956066809086012) (lf 2023663) (lf 2023663))) (node (node (lf 8191210140627507527822) (lf 1116998271643877440) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 7047012421) (lf 8265105220901695832128) (lf 7047012421) (lf 7047012421)) (node (lf 136904835915945) (lf 828739301277106188) (lf 136904835915945) (lf 136904835915945)) (lf 3211559))) (node (node (node (lf 13221601413) (lf 3285391) (lf 13221601413) (lf 13221601413)) (node (lf 1053944578863022218) (lf 7600923328666862616592) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 12544308438262509879316) (lf 122606955348004) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 112434676557187077582389332) (lf 120952453562404) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 11745222791) (lf 1080953530431176720) (lf 11745222791) (lf 11745222791)) (node (lf 12550824083) (lf 1117024657037197336) (lf 12550824083) (lf 12550824083)) (node (lf 53332555816989) (lf 1004418178778546244) (lf 53332555816989) (lf 53332555816989)) (node (lf 8255135803) (lf 990910677223440434) (lf 8255135803) (lf 8255135803))) (node (node (lf 10537361555) (lf 878307492130979886) (lf 10537361555) (lf 10537361555)) (node (lf 4362575931) (lf 9298275998224501112872) (lf 4362575931) (lf 4362575931)) (node (lf 1990819) (lf 8560117987306438590472) (lf 1990819) (lf 1990819)) (node (lf 17249050873) (lf 990910678431400004) (lf 17249050873) (lf 17249050873))) (node (node (lf 15101075617) (lf 1080980471888609364) (lf 15101075617) (lf 15101075617)) (node (lf 1663117) (lf 9298239990318203011150) (lf 1663117) (lf 1663117)) (node (lf 16040960235) (lf 8117459182130410602508) (lf 16040960235) (lf 16040960235)) (lf 3178809))) (node (node (node (lf 13355901063) (lf 3539321) (lf 13355901063) (lf 13355901063)) (node (lf 892989) (lf 8855446040869469945872) (lf 892989) (lf 892989)) (node (lf 9003002018649834406084) (lf 134155384815652) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 16980549845) (lf 129756868476964) (lf 16980549845) (lf 16980549845))) (node (node (lf 5570453523) (lf 117660831105048) (lf 5570453523) (lf 5570453523)) (node (lf 1499191) (lf 8855274910680699322396) (lf 1499191) (lf 1499191)) (node (lf 139103053766813) (lf 1062972121162809418) (lf 139103053766813) (lf 139103053766813)) (node (lf 70926889558077) (lf 8560181064089500958776) (lf 70926889558077) (lf 70926889558077))) (node (node (lf 85837127663781805736280084) (lf 954863187500105782) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1564855) (lf 8855446057362144362542) (lf 1564855) (lf 1564855)) (node (lf 16443613413) (lf 8560235080896750436360) (lf 16443613413) (lf 16443613413)) (node (lf 3318163) (lf 1062968272603676742) (lf 3318163) (lf 3318163))) (node (node (lf 88859811120685952419553314) (lf 1117015865977405536) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 61028197523471) (lf 122606687084582) (lf 61028197523471) (lf 61028197523471)) (node (lf 1957999) (lf 7231952420594004721684) (lf 1957999) (lf 1957999)) (lf 3178821)))) (node (node (node (node (lf 1138821) (lf 3424597) (lf 1138821) (lf 1138821)) (node (lf 57727112241161) (lf 6862945479326081286160) (lf 57727112241161) (lf 57727112241161)) (node (lf 50033618231379) (lf 1004393985764278284) (lf 50033618231379) (lf 50033618231379)) (node (lf 7584194665) (lf 972892978165727252) (lf 7584194665) (lf 7584194665))) (node (node (lf 5033385995) (lf 116561319460899) (lf 5033385995) (lf 5033385995)) (node (lf 385065) (lf 1134999473395925016) (lf 385065) (lf 385065)) (node (lf 9076798002144061571222) (lf 122607492366386) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 13872528070710259515448) (lf 7231925411090868355114) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 1237015) (lf 981891931620196380) (lf 1237015) (lf 1237015)) (node (lf 66524816023593) (lf 7822203205952626606120) (lf 66524816023593) (lf 66524816023593)) (node (lf 1827023) (lf 1099008066416705644) (lf 1827023) (lf 1827023)) (node (lf 1007735) (lf 118760543928380) (lf 1007735) (lf 1007735))) (node (node (lf 86441664369572614215221262) (lf 927848738507571264) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 11953940565910645915652) (lf 9150449853951027707962) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 7584161895) (lf 1062926485121433612) (lf 7584161895) (lf 7584161895)) (node (lf 3490077) (lf 1098999269853921372) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1409359877) (lf 3473761) (lf 1409359877) (lf 1409359877)) (node (lf 127554691580040) (lf 9297942718657935556624) (lf 127554691580040) (lf 127554691580040)) (node (lf 8929206034056095482002) (lf 1004403881905946644) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 7718199347) (lf 1062942977795899428) (lf 7718199347) (lf 7718199347))) (node (node (lf 702640716170477700) (lf 837748700024881168) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 4362412049) (lf 1116998268757737496) (lf 4362412049) (lf 4362412049)) (node (lf 50033349713947) (lf 122608700391484) (lf 50033349713947) (lf 50033349713947)) (node (lf 9445854497302812360888) (lf 972892979642122282) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 31337759285257) (lf 963877533915988008) (lf 31337759285257) (lf 31337759285257)) (node (lf 33539064487979) (lf 7896071247040891846696) (lf 33539064487979) (lf 33539064487979)) (node (lf 1925349) (lf 1044909887320260616) (lf 1925349) (lf 1925349)) (node (lf 1827007) (lf 7453376426261984362564) (lf 1827007) (lf 1827007))) (node (node (lf 4362346525) (lf 954876381639639118) (lf 4362346525) (lf 4362346525)) (node (lf 180326886850568) (lf 8855419045659984740416) (lf 180326886850568) (lf 180326886850568)) (node (lf 136905372803241) (lf 882782497342455820) (lf 136905372803241) (lf 136905372803241)) (lf 3391789))) (node (node (node (lf 1006706695) (lf 3482023) (lf 1006706695) (lf 1006706695)) (node (lf 352269) (lf 8265006115321614434320) (lf 352269) (lf 352269)) (node (lf 119311307530389) (lf 14965768228) (lf 119311307530389) (lf 119311307530389)) (node (lf 13724936103172250566740) (lf 118760409694244) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 79724190736521) (lf 1135014318145765392) (lf 79724190736521) (lf 79724190736521)) (node (lf 133603213631667) (lf 7084306414808068325404) (lf 133603213631667) (lf 133603213631667)) (node (lf 68725987057749) (lf 1044957722250641476) (lf 68725987057749) (lf 68725987057749)) (node (lf 16980598971) (lf 1062950674377441336) (lf 16980598971) (lf 16980598971))) (node (node (lf 12550627475) (lf 981891932828155950) (lf 12550627475) (lf 12550627475)) (node (lf 8389107771) (lf 7084387489496965791790) (lf 8389107771) (lf 8389107771)) (node (lf 7852597349) (lf 7453367386077380771848) (lf 7852597349) (lf 7852597349)) (node (lf 17249018097) (lf 8560280149878373056580) (lf 17249018097) (lf 17249018097))) (node (node (lf 1368227) (lf 1008923977362178134) (lf 1368227) (lf 1368227)) (node (lf 1941701) (lf 9150593983432754987092) (lf 1941701) (lf 1941701)) (node (lf 16040943787) (lf 8707908114877520871436) (lf 16040943787) (lf 16040943787)) (lf 3359035))) (node (node (node (lf 22541666230281) (lf 3391869) (lf 22541666230281) (lf 22541666230281)) (node (lf 7315169293) (lf 756690501989793816) (lf 7315169293) (lf 7315169293)) (node (lf 9003002017000365523092) (lf 1004410480183771174) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 8121147507) (lf 1099008059235991588) (lf 8121147507) (lf 8121147507))) (node (node (lf 14161191059) (lf 131954482479128) (lf 14161191059) (lf 14161191059)) (node (lf 93696104730989123407757334) (lf 8855301932278463594524) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 16980386013) (lf 1044957723190165586) (lf 16980386013) (lf 16980386013)) (node (lf 68726792364093) (lf 8560199078488010473528) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 86322065875085) (lf 1008913531129298998) (lf 86322065875085) (lf 86322065875085)) (node (lf 96718788228421268288241696) (lf 8855274924974350483510) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1892455) (lf 8560280116893024223240) (lf 1892455) (lf 1892455)) (node (lf 3326217) (lf 9003002008747719229510) (lf 3326217) (lf 3326217))) (node (node (lf 96218610196615) (lf 1135039060579942512) (lf 96218610196615) (lf 96218610196615)) (node (lf 13893198023) (lf 1004379691844468744) (lf 13893198023) (lf 13893198023)) (node (lf 7449960495) (lf 9002839851673342902292) (lf 7449960495) (lf 7449960495)) (lf 3375433)))) (node (node (node (node (lf 1138823) (lf 3473751) (lf 1138823) (lf 1138823)) (node (lf 31338833158153) (lf 8264898028930557345808) (lf 31338833158153) (lf 31338833158153)) (node (lf 102157552558725185994768402) (lf 1004410478438940684) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 141303419347177) (lf 765703198936973348) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 11476787339) (lf 734172510832263184) (lf 11476787339) (lf 11476787339)) (node (lf 4362461225) (lf 981884780365135896) (lf 4362461225) (lf 4362461225)) (node (lf 136903762043093) (lf 1044957721042681906) (lf 136903762043093) (lf 136903762043093)) (node (lf 136905775554793) (lf 7231952432688632627242) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 5838675991) (lf 1116999920441557020) (lf 5838675991) (lf 5838675991)) (node (lf 11511308769138242404392) (lf 9297942731852075089960) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 12987084341976450695200) (lf 7231754255613330292744) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 2105595) (lf 990902974870536252) (lf 2105595) (lf 2105595))) (node (node (lf 1564833) (lf 981890282822516800) (lf 1564833) (lf 1564833)) (node (lf 5839118407) (lf 9150666026733141884986) (lf 5839118407) (lf 5839118407)) (node (lf 7584161893) (lf 8707610877302113878028) (lf 7584161893) (lf 7584161893)) (node (lf 3490079) (lf 8707908158857985982556) (lf 3490079) (lf 3490079)))) (node (node (node (lf 4630618117) (lf 3162467) (lf 4630618117) (lf 4630618117)) (node (lf 3959808043) (lf 8855256889685120040976) (lf 3959808043) (lf 3959808043)) (node (lf 51132995624981) (lf 1004413777510744084) (lf 51132995624981) (lf 51132995624981)) (node (lf 16443662515) (lf 118759604289572) (lf 16443662515) (lf 16443662515))) (node (node (lf 5301723147) (lf 927831143100301328) (lf 5301723147) (lf 5301723147)) (node (lf 11216124835161132302352) (lf 1135023662652096536) (lf 11216124835161132302352) (lf 11216124835161132302352)) (node (lf 9224371956933029675210) (lf 14967046204) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 8389615731) (lf 8707854088174666743850) (lf 8389615731) (lf 8389615731))) (node (node (lf 10330428900450345582600) (lf 1080971124227833896) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 94905178124558541550600218) (lf 9150449844055423057960) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1925351) (lf 8707610875103090622472) (lf 1925351) (lf 1925351)) (node (lf 8658067569) (lf 8560181070686570725444) (lf 8658067569) (lf 8658067569))) (node (node (lf 6509830169) (lf 981897981551394894) (lf 6509830169) (lf 6509830169)) (node (lf 50033081278475) (lf 9150593972437638709312) (lf 50033081278475) (lf 50033081278475)) (node (lf 1117020816129425576) (lf 118756651532300) (lf 1117020816129425576) (lf 1117020816129425576)) (lf 3162419))) (node (node (node (lf 4765048839) (lf 3277173) (lf 4765048839) (lf 4765048839)) (node (lf 7315218469) (lf 8265069165716397735952) (lf 7315218469) (lf 7315218469)) (node (lf 121510599237829) (lf 122609640030244) (lf 121510599237829) (lf 121510599237829)) (node (lf 16443662549) (lf 118760543928356) (lf 16443662549) (lf 16443662549))) (node (node (lf 10805715081) (lf 107214061027352) (lf 10805715081) (lf 10805715081)) (node (lf 16443138197) (lf 6715398554930970476572) (lf 16443138197) (lf 16443138197)) (node (lf 15101305051) (lf 1004418178912763974) (lf 15101305051) (lf 15101305051)) (node (lf 16846119099) (lf 972885284000137272) (lf 16846119099) (lf 16846119099))) (node (node (lf 14698373275) (lf 1116988376039227438) (lf 14698373275) (lf 14698373275)) (node (lf 68723839311901) (lf 7896071250339426730030) (lf 68723839311901) (lf 68723839311901)) (node (lf 7315693637) (lf 8560172030501967134728) (lf 7315693637) (lf 7315693637)) (node (lf 17248821441) (lf 8117477228414757322822) (lf 17248821441) (lf 17248821441))) (node (node (lf 6778331173) (lf 1135024766928781398) (lf 6778331173) (lf 6778331173)) (node (lf 1941645) (lf 9150666042126304673878) (lf 1941645) (lf 1941645)) (node (lf 8389533805) (lf 1062930883167944724) (lf 8389533805) (lf 8389533805)) (lf 3522875))) (node (node (node (lf 79790579942186610048679940) (lf 3539325) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 3154468903) (lf 1008892084880637976) (lf 3154468903) (lf 3154468903)) (node (lf 47834326425623) (lf 122610043371558) (lf 47834326425623) (lf 47834326425623)) (node (lf 7986667575) (lf 7231952430489609371686) (lf 7986667575) (lf 7986667575))) (node (node (lf 14161240211) (lf 783715955829489692) (lf 14161240211) (lf 14161240211)) (node (lf 9076653869361651925158) (lf 9298086840443081441308) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 14832803997) (lf 127558315868264) (lf 14832803997) (lf 14832803997)) (node (lf 114852675792886373586534460) (lf 990910677626093624) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 8117288054694580748428) (lf 864793393975787578) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 140750441922720) (lf 8265006136212335362102) (lf 140750441922720) (lf 140750441922720)) (node (lf 7047274535) (lf 666609713080860684) (lf 7047274535) (lf 7047274535)) (node (lf 3457297) (lf 9002956974950468698186) (lf 3457297) (lf 3457297))) (node (node (lf 8486285992611741450374) (lf 819734300642705424) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1843407) (lf 1004400582565707784) (lf 1843407) (lf 1843407)) (node (lf 16175194343) (lf 118757188403220) (lf 16175194343) (lf 16175194343)) (lf 3260747)))) (node (node (node (node (lf 1204363) (lf 3391835) (lf 1204363) (lf 1204363)) (node (lf 7046897705) (lf 6715398548333900709904) (lf 7046897705) (lf 7046897705)) (node (lf 133605092925651) (lf 122610043158540) (lf 133605092925651) (lf 133605092925651)) (node (lf 1153054011731837160) (lf 1062940778772611108) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 1155085) (lf 756683906732064784) (lf 1155085) (lf 1155085)) (node (lf 7583834159) (lf 1135007169977434136) (lf 7583834159) (lf 7583834159)) (node (lf 123159866687700) (lf 1004411580903374904) (lf 123159866687700) (lf 123159866687700)) (node (lf 141303956283609) (lf 891806189405831210) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 14429642899) (lf 819747502097350696) (lf 14429642899) (lf 14429642899)) (node (lf 106115288719529) (lf 8855256902879259574312) (lf 106115288719529) (lf 106115288719529)) (node (lf 15101272225) (lf 8707493781512778776584) (lf 15101272225) (lf 15101272225)) (node (lf 2105535) (lf 1098993765584617532) (lf 2105535) (lf 2105535))) (node (node (lf 1826971) (lf 1080969471201902627) (lf 1826971) (lf 1826971)) (node (lf 963883583311200390) (lf 9150512907644345892928) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 7584161833) (lf 972870987395973132) (lf 7584161833) (lf 7584161833)) (lf 3260709))) (node (node (node (lf 9463472261) (lf 3178857) (lf 9463472261) (lf 9463472261)) (node (lf 129205167022219) (lf 7600896307069098344464) (lf 129205167022219) (lf 129205167022219)) (node (lf 64327672045637) (lf 1044957719029415956) (lf 64327672045637) (lf 64327672045637)) (node (lf 2007157) (lf 108856349261860) (lf 2007157) (lf 2007157))) (node (node (lf 11745239183) (lf 963877532305375248) (lf 11745239183) (lf 11745239183)) (node (lf 11289920813158002606098) (lf 1135026961187029016) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 9224371956382669815962) (lf 129757338239036) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 8255332443) (lf 972878686527619122) (lf 8255332443) (lf 8255332443))) (node (node (lf 6107144219) (lf 878301994572759086) (lf 6107144219) (lf 6107144219)) (node (lf 1126004372998078634) (lf 8855446054063609479208) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1990891) (lf 7305739390291907379208) (lf 1990891) (lf 1990891)) (node (lf 8658034785) (lf 8707773037675025088580) (lf 8658034785) (lf 8658034785))) (node (node (lf 10805813393) (lf 1135020368882270286) (lf 10805813393) (lf 10805813393)) (node (lf 8634058124478159274122) (lf 9298276011418640646208) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7315742795) (lf 972885281047347212) (lf 7315742795) (lf 7315742795)) (lf 3408183))) (node (node (node (lf 13355786375) (lf 3375481) (lf 13355786375) (lf 13355786375)) (node (lf 499749) (lf 9298113855443775946768) (lf 499749) (lf 499749)) (node (lf 119311307415701) (lf 129749620351012) (lf 119311307415701) (lf 119311307415701)) (node (lf 16712114405) (lf 118761349333028) (lf 16712114405) (lf 16712114405))) (node (node (lf 3422724115) (lf 107215269134360) (lf 3422724115) (lf 3422724115)) (node (lf 134152768077972) (lf 7084369465202851627036) (lf 134152768077972) (lf 134152768077972)) (node (lf 139103053766869) (lf 1099000917913403462) (lf 139103053766869) (lf 139103053766869)) (node (lf 68727732084797) (lf 7453376419664914595896) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 51129237020685) (lf 878304194132918326) (lf 51129237020685) (lf 51129237020685)) (node (lf 516151) (lf 9150449847353957941294) (lf 516151) (lf 516151)) (node (lf 6778560549) (lf 8117459179931387346952) (lf 6778560549) (lf 6778560549)) (node (lf 3219847) (lf 8560235114981610897478) (lf 3219847) (lf 3219847))) (node (node (lf 30239321546759) (lf 1117012567442522202) (lf 30239321546759) (lf 30239321546759)) (node (lf 1695823) (lf 9150666047623862812768) (lf 1695823) (lf 1695823)) (node (lf 16175177957) (lf 765693304540315668) (lf 16175177957) (lf 16175177957)) (lf 3440961))) (node (node (node (lf 79174032212100) (lf 3441023) (lf 79174032212100) (lf 79174032212100)) (node (lf 131403384971431) (lf 783718697226534936) (lf 131403384971431) (lf 131403384971431)) (node (lf 12618104422856248573974) (lf 1099000915765919782) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 16712130743) (lf 7453367402570055188518) (lf 16712130743) (lf 16712130743))) (node (node (lf 46730922074131) (lf 878304192388087836) (lf 46730922074131) (lf 46730922074131)) (node (lf 1515577) (lf 9150566931048665137180) (lf 1515577) (lf 1515577)) (node (lf 1826911) (lf 1044957723861254236) (lf 1826911) (lf 1826911)) (node (lf 9445872513900345131228) (lf 8560280143281303289912) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 990879889489035404) (lf 954870335869190202) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 581699) (lf 8855401025763917086774) (lf 581699) (lf 581699)) (node (lf 15638257863) (lf 828739301008506892) (lf 15638257863) (lf 15638257863)) (node (lf 3326229) (lf 9003056054142271029322) (lf 3326229) (lf 3326229))) (node (node (lf 2751782949) (lf 6198808649475800924176) (lf 2751782949) (lf 2751782949)) (node (lf 15101190289) (lf 1004413776705437704) (lf 15101190289) (lf 15101190289)) (node (lf 16040943791) (lf 7748515297854340235284) (lf 16040943791) (lf 16040943791)) (lf 3457359))))))
set_option maxRecDepth 524288 in
private def p28756 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1cfc282902b081e207440f887b10e220a44098517030611f2817c73f09a23c340d8883502ce1e463f28790a05b0aa41558a18a0570514363840f096540a6367833e8a37140428d439380860e4a80cc5810b6d17de2fb85f50a953c7e416886190c62182786c5010362134428b4a819e1a3c7c541830515013c7e188830b16313c361898309061e2a52745ce8b11a60c444924e8b86260c3c46f4a9d8b0216ca180ca9d06013a1e1c5838508d92ba680c8af1068e2ba26eecddd1d1610ec7434dfd9bfa3c7c21d8f0ca04f24e44d4830d11e135e66da8d79087636ba812c53b003a07e21a0c36506812c8602e807c953b2a74186830316412a7659b830716f50c0654e8a8d06022aba811c015003a01f2810ce5f0866393a80fc50d0a12128280ec2d1005208f40a98342a03701740fc44278a16143421345898b12161439842bf839a0afa80cc34d06a62e3a80bc6cf06810dd63a6837488570e2c215476d904e1db280ac92911c20c344c750138082020a808c3870afe0e82807c1bf09f6402a1a1c365068540361b286cf0685402e0a5817aa013174c04d824685170da4145500786c607041b850058c0617fc2a54f659eca3d241d58f329ecb0eb41d48f64a007155c1c747eb904e1faa3bec8270ef940061be815f1fbe36ac7ffc7ed0eff1f643bf4d739aca35cc21c8d549f7f162c7df4ffd8ac216043644e7986c61d5c73c4ffb8eae071c1bb4ff98e9a0dda7fbc73b06dd146628087430a313fd60e283769fe715847294ff18f6e1de27aac6c90e8e1cc234dc69b0d521cc23dbc8690f6d395672a855d0ab23d5272ace530aaa395207cc0f9085d0bb61af82ec9fdf143408f8029028e069a3d8c87b0f613fb6280851902ca1e3641586cb90e21e32364c6cb0d92152a0fbc1cf03ed3efe0e78fbe86f30d8c1bc44e78d9a139c3824feb827e12d27f3c6d1084612ea7f2c7e1106320cc4184efb808a03a40144ecd8d8e051419a46d586ca1b542fa87309d33142427685209cf3071c1bc417f817e071406c417d82fa06440bf4dab888a1fce06f81068ed7154c0ec4173829e00a20aac79d10d61daa040c0d30101007e00f8ef91c6e15840b9401f9c6e3f9400f81551a851e960e4821b03b10fce408887b0f0105561d68ed6803f0fcc77d81550ad2007a1f9c3f31c6d1d9e299852d07410fce7f3815487771ba4221864c82ab38dc0aa8fe51dad055671b803d06fa07240aa8efd0a9a0fcc0208deb07763f7a1f9ce37007a07241f981551dfa153429a853300521e941ddc7eb0ece1e841dd47a586fa3f7c1c78deb087203bc77843f39d9a0fcc71b803d1dae15a41368efa891302bc0b78171034d0fce02e8e7907e612223b1c3a71dad1d6e1258e988913072c2a68e37040607621f9ce37009a017c771879b0eb61e9402e8e79039615d410181e907e609dc74c43f38a5e14d402f8ee30aea017473c879b0eb61e9402681cb040607a413a824482e7098c77d415582aa38dc2b58ed7007a07242b38efb0a9a14cc29683a7075a3b8c6a1805f07420fbc77585bf02e60eee10a81d8803f007c76b417382e637ac2b58ed70ac63be429a85330a5a328c65283a7075a3b8c6a1805f074201041f9802901d2035c03f41738f421d9c3f5879b0eb61fcc71b856b1dae00f41be85631df21534299852d02e63bac1c78441074e0eb477b8ee31a86017c1d083df0776022c1ea8daa82e715ac76b817308820f0c77b41739c6e15ac76b803d06fa15341c740c58ec6215c32640958d02049417c401f803e3bac04d80951d3236ac12a8e36803f3fb4062801f0fce1d6c3f9837d0a5a02240118017074e3b8c1d083df0776171474c80931b56098471b40c5806e00cc062401f803e3bf40aac5671fd5007e1be854d071e10c47ef843f087237ac77b8ef1003e3fbc77140c59a863f846d5401f804614c400f842d02aa10ac2968017001e328c65283a1091203140d3817302193fbe1d38fed9df215847f5ce371fce3bea7f4c7f310d21f9a7f3c25704de3a640498daa9fcb3f941e88daa9fcb15a41378efa9fc7005c007807e9fc3005c00780d300fd3f7e2ad803b088a0e3a7eec43d01c2041a7edc1b1031e145c3c9887b10511dce43788710ee51dee3cf88470ef51a5e34b869d0e613f6608b8673026a3f5e3498fd58f0e20cc4324fd3832a064c145872705f53f462fd828a9f9f0d7c08a867505de1a4c3de887b10bd021e04980ae810b021c00680849f9b16c4075c6990d4e1cc2074c0eb01d2069a7e5c5650ad239b27e4c369051138ae287860507e91c2612d8e2a8e0f1c1c38b8708908321a43f948098ec620223afc75f10813f1e30c85b48f4f1e9c43587b89f8b21ac3d3428586d20a123fcc7670ff13f0e43487a49f830e141c94777905e04864278776823f047c0918028823b048408e802886ef0d8c1bb4fbf80d207e27dec1c106ed3eee3e7887b10d93ee603c807b00513ede13182610496368a7dace6704d236227d9ced708663bc27d8c193033605ea7d7c71d0e360e1c1c483f49f5b073c00e853b03f53eae0ca819d02f53ea621f84331de935761d383ad1ab93e9e0e78539059e07ea38fc71f0e2e052c1a04fa59f4a269445a82a1128d3e967d28955053a23227d2c29f056a22927d1c71f0e3a3e860308065034d3e7e38e871702ae12ea7cec1bd06dd) (q (ReplayFast.packedGroup 6 0x69a86ec14b0685436e0389090a1b32b2c2628abca1af1d0c2eb86bb098a1bd286ac1c1064a0dd2859c11b2165434e04990b18b9a0912805c4f30386402a2ddd0b102d116e62dc852d0b7543461df83dc83e7031c0f9828aa19f00fc05750cd8a02045c7fe851aa16b181485a50cb850a068417e50c980e204d2863c6bb0de9431609a87870f85430e020807ea1830fac85fc7ff105d42f626781b7217142ee0928490a173413480e86f2a16f07bc83750278e72409a25cc38b071212e285ac0c9051542ce33b82eca0eb41d43fe48038f2a200a855c31f06f21c6438d90aa8f231e440b450b18f1e1f5243bc13d0d7a21dc0b450af85121e4a856c045015d42a60f68287050a1c9c85450ab83da0a2c854c1a105f5429e2c5806907454296302840aa14701ac0ed858d046118e61b28638a1433fb4014509fa03a413209bc1b1020204dc786509d81e200a284dc0b10ed1426640f882aa12f2044414851aa12b1d547fa509382ae069a840c13d06a24202848c11502693fe60e28ff8a01b052c806508f8a3604de2c28136a11b178438246398da60d0431c8730a1170704844c75506ed421e3f088310a35421609e834902d1420e09e90818d7a0cda83fc5cd048541f642b87dca0f707b417d81a11fa141e611b8336a0ef20ec83ac81508fd41ce07d8130a0e3146c2c28134a0df0a1414585ff048d40fe1b7903f026941b605d83eca0d71b5c25f5069872e19dc833c11b08fd41960ab84bc90ef1bd43c8c79110ed418e0a286c7066d41862c081f6a0bf053425e505d8bd20faa25ac6bb0969416e415882f10ae213437a8711042a184282cc0bf1f91415e3c68168a0ab02fc81c50538ac616da828c13d02d1413e2f4839707d940fe3c387e0875f0e5c1d750398bf63f22818c8090fd140ae35d84b2a04f413437a901d90ae20aa801c7eb0f2d400641c88289ffb1da44144ff783820de27f6c05900b6069a3b2c7650f2d3fae0c7883c9fb7211c2954fd38d76209a7e7c7391f3b134c8264e8b8bf60a1a6d5c7d710692a060e9901c910b0da481f4489808a1222441c5011fb507d60e781f4910319cc818487f83623fb243dcddb1e99145e39f8516877715541dd487186163f3a437c2a3207121ae281902a90d33a2c813430195020c02431c1cf1ff921761ad8ff6909f0df4801483380764002413c5031fd5065e0cb8fd28ed707243b54823807636aa040c03f01010bbe1af82ee83d7072c0f541e78396079a0f4c1cb03d107960e581e485d70d7c175427b86c209ea0ecc1c903b10b060e682c08fcb0d6c7ce436f86b60dba1c7c37d071d10661c18418882b0e0c20a44178706105a25ac50309690fae28383ea8963140c25847958fca1e523f1c7e50fc51f5e3f287d68f8b1f943e247898fca1e220c7c833031d1e3e419878e900320cc40047d99066208a3c3c8330f0d002e3ec800a8f471f643d1476f8fb21dba3ddc7d90f751d9641387649017209c405484d909e21323ffc84f0ffd203e431880e902b218c40a47f190c61fc242bc87110dd207e438881e8fa321c43e847af90e21eba41cc87b10711da643d8768903b21ec40e481190f620423fdc87b0ff51f3e43d87ce8f7b21ec3de4847908e215a3e5c8470f951fd642e87f48f6b21743da47c990d61f2241bc869106d1d664348758900b21a4402471591021c5243ec8850e2921e643e8714907b220c38a483b90fe1c5241cc8790e2914ae41c852a906f20dc2954799907a14aa3cbc83b0a55063e3cb818e8f2b1e640c747938f2a063a3b4c793031d002e3b4800a8ecb1d9400547618ec2002a3aec75d00151d663ac800a866b0d7419a433786ba0cda259c503096511e6282847888fb141423e447b8a0a11ea23fc50508fd0fa628383e887db141c1f643bd87020ef21dcc3810771106e1c1841aa09b140428b45138a02144a28ac5010a2940ee0de903aa0530d948144393870a0e4a1bac36306e9406e0e7901aa02f0d9480b500f815a403a7f9c5651fe5412e0dd851881f318ec07c4fdf86fa3f7a74cc1c31d311d9e02f87669d9b0d747664fe78a163f9a7e8c3691fa10a1e1b48286851b0da414643f58a1e0fd2120c1d1048109160e882448487074412144b78a1612da1dfc389077d0bde1b382f685f70d9c17d42fd86ce0bf21a2c36506890cfe1b2833e867b0d9419e41f9839e07e20fdc1cf03f5091e0e88246885f0e2c2174429871610a21d1c3870745124e286849289231434248448f8a1a123a17ac36705e90be61b382f89f7b0d947de42d183a60b42124c1d104910e861c383a0873b0e1c1ce439f870e0e7a216c38b0859122e286848a891b1434246437386c60dca1b8c36306e114862848520897f142c25f44bb8a1612ea25cc50b097112f628584bc874b0e1c1d244278716109a804c1d1201140962a49024a09307047fc409586ce02523c1c1330b0b20b4144c8630f0507d60fa81f90b0a0a22823c7c3103320cc40c47c190c61f02822cddd0c95410e2fd861e9bbb1fac42c4dd99bb23772820c1c106ed40fe3988283034d0e96034858b074940f629d801d03ed40ee28087450a2d40e615282a714a13a063a284d102023c343c690349bb7376c21e84391c01376e70784451e8537666ec8ddb088a3a026ecc43d0872376281bc369017e3f4281ac1af069240ce09e8166a063) (ReplayFast.packedGroup 6 0xda47d1500986ca0da483f4be397c607627d1c09304811dee082877b0ed53e7e01c81050ef607626bac56b08ba0e4a5f1c64b1727211c3cf404980923f025c0d04708fd2d1e1ae86bd10712d063de87da967738941d38e26964b07440e7828696471d3c2d7861e963b1af437a46638ca6198c8024ad1837602d4860851a953b02b40df817a82ab05540ec46d782ae1b5c25d4a8f8e8e196c3584a898e7242e219ac13d0d7a0cd23e9c739098a41323dfc1c30a411ebe27485208e2706ec28d45bb8cee046c1774273838a07ce195871282ff0a2c837871b1f7905ce1ac8237210502ae0e280bf01562d1c7e440f789a605a2079c1170ce611f2055c1c5017e3fe40bf905b10ee42542dd840502e602ac05680f31712076c1b883190bae2a3a079c093171209fc0ed8877013e0d8c5ef8be116020d6456081ab01e60ddc1b88319170603dc7da813902ae1f0c5ed878f164903ce0d58359046a091c5c985d1210604f43e987d50f821e3c7da8169170613340f98bdb0a1603ca0b9c1730b76425482d8405167e3fe40bf81c510ee42542dd8173017e024c5c481db20b608d404f836317be2f845608ad506322e0c7da87bf0f5e2a741bb85b907ae09cc1ac8a89160109ce13982151e552a760498235013e091c5c98a9d069e08541394a6f9c96084c6a64173880a16ec0e2905b10ee05cc1538b4082e7071405f817f01262e2482d8a6f17022b5418c85bb03b6027c1b1837702e62c747da87c30f7e1e3c3e88b2315a202ac07b4ad18272052c0ab8ad1167606ac1ac8b25899a05a2591c235048e2c9429b86bd069e07e419b81391f4505ce0e2837720b602fc0bf809317122b5418c902510ee42540e883630b3a2a741238b23007e01740b980f6964705fc0e2887720b642542dc83d716452a7629b852f0b9a2a725c0c1c506e20c642dd81c510ee425405f8b8903b63fe45474b238b3a2c8a547c40517c61cf45c04a898152052c07b4a6f854e16ec82d8ffb151116ee0e28877017e05fc0498b8920b6027c7fc85bb15aa0c6453781b11f3e2a3c39c8d749f3f29bc0d88ad50632071443b85bb212a02fc0bf80931712416c04f8ff9054e2b1c564873f1aeb134c8044a9da0362a745914a6f838a21dc2dd909502fe29bc05682a714f11c56308884d0e292c8e6ba82131cd929be0e288770b7605fc82d80ad14dd2b560e2837090ef0c9c389c75306f116ee84a8713164606dc0bf905b046a027c7cf909315aa0d6443b82a70b75424e7cf90950e262c8c0db81c5017e05fc0498b8920b60d8c1bb83710632424c26984c515fe02ac0ab80f6a127424c56acb03054e2b52849c7390126027c804c359015607141bb80bf06c603dc09c9008972f1b2c415904c8b772c0c5cb84d3210604f42dd4b29843e084473648778e722ca456a8b4309a6175c43b4713838a1c4c1b84f27836e43426d5cdab20991c4e0bf80ab038a42241bb905b017e05fc0498b8906320bfc7cf868316461ce40db81db013e0d8c07b813907aa146c2dc882d105620bc3e088610d9621347da90930b361a543498f270e261842849cae509a60d640b44f278dd61ba47934f9f815a05fa07bd0250e3a1c5c7d181a703f23e7c07b4b23a1262c8a868c51b213b3ed43e2c7c51069424e7fc81c50e661d0c39f8379064e42545f24b23838a02fc5c481db16463bee18c837097130a2c5a3c71b06ed2c8e82d81c506ee1d4c8448ff916462d1c1538be4964706dc28d882d0f823ed459182a71711054604981d11df503ce123854103a200a40798150a0b707145c25057836204fc2639009a0ae41320bfc1c502fe2e16192837097032f845628b8117093efe18590f29f6b0c2c08a867505dd05fe0e2817f06e12b8e13482631b190bae73682611b9d05fe175817f1fea1d4c3aa80bf0e360a2c3ab8733038a43947fc8ae29f3f074411e909d06812b8e18c901b0a6e14b42dc805d03b6020c0078041048e17948708fbf1f6a2b8c59f8b830b4221c2571c59b10e22b8c7cf8b849f7f2d041538bde9f6b29dc5618ac51582166c7cfc3590bae3caa5c0c59b10e10bae0bf8ff50ea61d5405f871b051601743ab871d038a43947fc836307f60bac0798371063243bc041901b001e14b429b8539048e17945c0842f024e424a5c0cb1b094e112420e90d085d70fec0bf8ff5017e07147fc82ea82a340240e884bf01320544123854100510bae175837096373ed413182611b992a162eb86f68ec73be43b18ee294fb049424942eba1ca1c6c145805d010643c40208011001e43bc3a9875503b61d5c035836305fe0c6480d8fbf0a5a14dc2f282ea94e3131453e42eb8e3a1c64399824705d60f747cf83be85d7130454284a5094e144c24984dd08b220b408782e305121f0415c82eb151a29c454d8a9f152e06c42eb835915971aec8134a8d836e04d2542c48b024e069c19c82e30c7e2a140db904d105a0a244308135022a045c5c08b7f1636167c34a4a858a263ed44168861151a1a5487a85a115092a365638a8d159643ac2eb905aa1eb19cc34750f3822a439a878c041001e401c8708319203603de29b824681e703dc07981a6a1df010c04150ed821605d2875ca7b06b22b2a874c00f002e020a873c73f20e306dc83850e59f920a1438d860306f20c9418c901aa1c708942db50e1829605d286fc3650296))) (q (q (ReplayFast.packedGroup 6 0x10fc67e4a998a1a143c63f83a519bd03be0778cfc921b1434285914281df00dc2a885090a1610fc1c787e9108e03bc2338bc9179e131432740ef887e1544286850b01de444421744558a121434252416384c2316a024c00b08aa2a640248163157e33d20b1c163121a10cc55bcabf199124368a085090a1a127c6754163956e45040b184a912192aee2e685e4921b098462b41638a16027c0cc819f02c605ec57c4163a282058c4868c4e956f32cc1358c54809315ac0244a99957e30ea22ac45504c230a253bc4a91729115622a84650862002c53b8c5118b6315c62a8551006e0e3c25487e7100a2e5416b8c4894ef115423284310016243601a855304d632bc65c8cb5196612a41c787e7100a2e5416b8c8e8017002c5628cf7104b1424286866109490f2634680b790c220ea005c0b700160f4466740b78016333c05b8cf7224a336c61185090a1a06640cf850b0a1e127c22b844b08be33fc6778c3f02ee057c1e48ce5104712a457a839715f50f2665d83c9190e097468440b7816e339400583c1199d02de6118c05005a002c66780b71a1a2a640cc819f0a160e04045882319fe33dc55f844b08be33bc61f81770c4e12a4070815f121a106c036876190121d82411c00b156d02de2188ac48017343400584311575002e005803d18b9002e686855b071e1fa4423800b0c4e02dc32544499e3e1a4a05bc5090a1a1a0c8a6400b816e34342ad838f0fd2211c3f387b70fda2a645f6850d09fe142c677838b01f2325c0058c3f227e33da005c6290efe156c1be882301be193432581ab027e29dc16082bf099a12cc1a88115104220943e087d70f2a3ed40059082816f34342ad838f0fd2211c3f6877f0fce1edc1be8a9917da14342858ca919de0e2c07c8c97039a18a42248cff19ee44fc61f882301be192c0d5815d057e02dc269864c816f142428684ff0a16143c5e88bc1023603cc05b88150f2544fe227913e889334343f488470fda1dfc2ad915f0db645842248cf6a2c31434285838b01f2325c284913f09fa30fc0ad8822a2bf3434286850b071603e464b91598c521932654cd0d0ab60e3c3f388050c4e2e5420d8c9701c230fc8ac8cff19521c7439482ff0d5e33dc22d901e995330fc1698ca8a2bb045c0db87390f0641328accd0d0ab60e3c3f388050c4e106c0708c3f172a325c38e872922b233dc80f915b85a61aba8accd0d081a13041c684670ab60e3c31391578fd2211c8aac5090a1a0ef632586830949000e2df880710121fd43f483bd0006213a8a9c0510eb12aee2228439157630fa5e5c6e917950ee62df84a90771454621484271f8300442988fc088a311448a0514f8d4a407a892c50d0a1e44da86cc0c50fd1114e229913e9977142c287809b0ba60efa54cca9919ee2b14218845b08ae112422c8c3f199e33bc68680e108ef00ec8928fde88eb11dc23a83e307c23faa562ccf7157f1424286849e957744fc6774ab7879a333a05bc0b701721d6254fc8610d252a6655b8cff0a12142c54f8a71153206640cf82d902f12ade55d8c3f1a1a33fc284850b153e29c4085913f197633bc3768435156d2aee67f85090a162a7c5388199033e03ec0bc4ab58a1a142c89d4aa18a1a142c287839d073e14dc00b83be953f1c9438e8a9f0e052a66284871d0e522a64357850d22992a6667f85090a162a6454f8a7194e22a8455d84d3157d2a8626384cd15892a7e284850d0cce2a7a54ccca919fe1c940d1871d0a1214340cc819f0e5232ec1bc817902160b5c17c834115322a7e32e84a119ed2a662858a9915522a841a58abe953314242858a9f158a2aac54c84c9060a2ad43308ac2953f13142618ab1153e2adc182866121b145362528cf6a2971abc2525125a24a1fb28a4d13b08dd451e0c1851aa28b0174041514381de10ba421c847108544fe286850b227d44d689a8c22a28318d4213513f81de10a289ec7ed02c21dfc083513b871603e289ccc19074a303a89bc05f073d44d6286850f074e30641d6839f00be2fba37bc7390ded44ce3a584f30f7d44c61d5869294ef18b435e82c094eb140426786450a2e3c7c3474a7194ea29c453b4ff181be18a40828ff1058144be1968246a25b015c0f4512b8a52106a894c6cd096d449e0a684be85e30bc40fc475d9f8a1d72892c77f0209199633287008f6b1a0453e47a98f6a1ea2891d031071d44867e2879ca23f1e843f5911d807a157c1c7511b8f321a3a292c55d0c52076415f81e78f6e1e6a0f0c1e10f3607642928523057e1e9c0f341e19f861edc88d41df8396077c0f08764972b039c317841a9723439441e4aeb8d5616c23ccc7e310cd02365c88b95098e2baa02ac2c10f761e62005c1cb011a0154005511b83ce149c15f5119807a424a88bd0310831445603f822aa20315848805093a1260762889c68b0c954446310864aa21f10ec1c75093a1261e82886c08b09520ef2885c44d0d65442614982a916b9441e02e90c2a20b1a842d85103894a189c341864aa20318642d850ff81a6430a87ec11721ea43ee7ea8132a1f3211c32550f788c21aca879c819107943c6018876aa1df214c1dd50eb8aba0762872c5070176063a4fbc9f7060a27e23bdc0df0ef5438601c812f0ef54346249849ca183120485cc05f0745171604885c50779424e3f5838ea0ff0f5c30f4fa386ca) (ReplayFast.packedGroup 6 0x3ba213c80508310ef6286850b0c6a10ba1c9c05d00fd086e1c9821b18a20ef460b826b195d0ef610d8393077a104e1eb8cd0877b086c1c9826318a10e4e22e8abe82531cfc82b40f981de04a42c680f9005a0f4460740f981de03e40944163895244ac88640f982c631d407c8c77009a0e4c22e845718fe31e42a7862707a2303c1e083cf18e631f4004c5bf00110e4e55f8c7682c731dc077816302530e9c6374119874e0eac5fd40f981de0e9c21880f9228204a408c8cc7086e33341e9826319a103e60948039023210c407d80ef0a1a142c10d8c6f19a610f4663838b01f210a42138c9101b614e41d58bfb05c2302c17382150a49086e1d380ee825304640948c51088a319a094c1290862450462b4129823210c421d8ab6823304a42188531084e15ac1e68118825310c41c980ef08620eac55f8c0282330464683843d19d90466221843719e503be077850d0a1e104a077c5bb0232313c0778a990c4e14a45fa80310436154c284850d08622bec0ec879f108e0ef2077c52917ea086c2c680ef0ff216f457d871d033211845f58c2106f208cc596836d0ae503be2de85230232313c2948bf50062086c2a990e10d1203bc3bd81d902521e6c3db88050b251a262948bf50436148c87082d51841046608c8a992282113457d41198a1a142c1c580f901de1a243d28431088a10a42138fc102311e962948bf5043643c43cf884715f618a42a991548d1316343fc913f15f50466286850f023116f621885bb957e2bea2c9c62f057e10642dd86771701148e07080df0a46313c31d80ee8ae714342878c688a534494629857301a614a22b9c5090a1e102c8928c530e561c742c6861f07ae14a61308c108a47143428580db01c210bc62744158f6e073441b82c10b7a44ba077c50d0a1e3172026c5750aee15bc2c68c3f15f6164c20a8c2318e2010c5fa804d01de1fe2021c04315e901362ba857717ce2a6457d8593082a2f8c2b985710a46149c28684ff0a1600bc29487a50f361e843cf88050efa211c344804d189d1a26070843d0832041420d864b0c9a045c34486bb20ed2f9e2c984150aea15dc57d8c3f08ba453a2c9c5750aee164c5f38431088a10ec54c9141189d2f9e2ba857715f630fc5f38a990d4a15d42bb845515f52f9e2c9803b0b2214a25f1c50d0a1e2fa41d28be68b2715d42bb8afb187e16343fc8529227e2fac01e8c4f153210e42c8c5230a4e16442c98be298d700e40824c6999620e946364c3f8aea15dc61f8afa98bb324c1d28c68989f14342878c75074a335a61fc71d0a121434394858d2296142428684a5187b198424f4bf58a1a143c5fe83a517e9308e286850f07393086286850f193e0e946354c1b843643c2608c50d0a1e44e2605c223203514a6286850f0a513016049824497db0db44924beb8d4a118480f4bd1a26a305a3fcc00b005a302c3fc83d11865210e42185a2979f0e9c6644bcb982232ec60d46ef9a1e341c3778cc0901320245824bc999ce12a467849dd87ae3082016c02d078a2774130802d19762e5612e8c46958b1ba432349dd801600b46208aa119ba0e9c67c80ef19a11fe63fc83a7186920262638be0809309bc12a8c88805b00b40248269101233e422d8abe90130f4c01648038b9a091a294c5770aea104e62283a518a501260168049079a30cc1d3800a86fb1d642098836809300b40058c35224a2fc41e683ad186500b60058049005a30f461b837d186614a461a87f9a24a0eb45f84529874e30ca1becc43001630ec2a781631872189c21a8529186a15d41be45298a1a143c1ce856f06fb00241e785bf1881058e286850b009b112c8a8402d8092058c016837d0a5203bc229800b0e3a1ca435684ff0a162fac67e8ceb09522774401804c8a53058c024802d06fa114c00585290ff233f42a78ceb0c4e10c400585910012200e2df83cf19f11fe667e87250e3a142c675843509520f3c37f8bcb19f11dae67e868b194914a634185090a1a117c24e437d99c603be22f8abe805b058c024800b01de44fc016837d0aa200dc294876b19c233a42198627071e1f9c3fc8837039231523fcc50d0a1e15dc2ba8c73074a33523b5c00b0aa21fe41d6876a8ff300dc219910d1fd20e3a3b5c00b227e300489283a719ad14a60b1804901de00b401b800b0aa244fc3b58cf3087e0e3c3f48847227e33cc29491548fef200c1f5476b80921fdc674816301de00b40058529006e1544219876a8fef058c02480ef005a00dc005855108660e3c3f388050e3a1424286872914ee1fdc64d915b09491fde294804902c603bc0168433006e002c2a8876ba2ae0e3a3b0c781102211fa016c02d198900262548381221a1fdc3fc88090f2e002420d44158a1a143c2bb8575023331bc1d28cc2809b10d425486270a9e0e0488687f70ff2211c40487970c8e105420d85710ae615d436e86e5023241da016ccd3227e331c21a800b01161c7439484550d5e00b466183ab17f62be463781cb00ae0b4c6488761006a3142016d13f198e022c286850f074a0e7c637804d00be072c5fd802d0ec20b4c6484761870229dc073876081df332439480490e3a1ab40b1800b0aa200dc562838f0fda1e8c67e80ef0d1632945ca8c5904061daa5cac00b15f631dc57c83ab18052bee286850f18ee0e9466c4af980822bd61119144958b)) (q (ReplayFast.packedGroup 6 0x33d472c4fcb87e201a41d04cdb9cda336c6984fc19a5a393c1d48e568fdf0e5c1d7847f10221fba5a0cfb516820dba737c71b0e4e197c2d686ae950306d45404e31837a2f72686c093050934263c1851a9a0f0e5c23f4ce789de1bfa660c1bd15012ade55b81a101b132e681d8fe50fc92a063a290870fc9202624d840a8ad707141bc42818d8e4002076c4f50dfd02a6299852f0e461c6c2b580a91012099c1288ccf1c9238cc711856301261c04122827f05022a04076826704a2388c2978ccf0126091413f8e19040a158c72687230e361c046734a8186e60aac15685d715022954069822a97bb112428d48099012158c1338e48956f14bc296872d19e6036455b80bf0c0d20261338808976720c42894af38cea1a4a54fc675153d2026391871b0e0214bc296872d0e56392472685651c7a09446678e230f4a024c12286050502330411483251a562bcc65c8bbd05520ea45368e3f01aa404403381a721be055c5ee83d5080a20247234af385560ab42eb8a5507aa10141e383a9015a391c5dc8e451c7e2bcc263839d176612040ab84be99830944711852f0126091413f8e190e362a046608377208207148678d2b040e339e65c8b4499831c6c5408cb9168a0a8c5de4cb98dd21b9a647d0031fbd318e02f901098bf0aa41528b3495030aac15685d7054e28747fa8b388e2b0ea471f46e787aa391a19cc1bf015a036205bc14b068102a62b585330a5e392c05b80a9067209346678e2f01260914140827f01db08ac01f872d0e560b9416e80ed1f7200a402d8488867315ac72580b7015238ec1b6871b06e61c8c380824d1c5e325c70f8205191e2cd205bc5631cd902a62b58e4b1f9614cc298852f0e5a1c8c395871b0e020ce47368e6f1ca608a4698824d199e38bc04987a5048a0a0419280b705520aac1a98355160a29b418d814b037e02a41d48341034e39641638067150102de7258ccf1cda08a469880b7177a0d645568aef00e202b452840b79c96333c73685ad05fe0ab418d85e7016e2efc5be86df8e7a32e205bcc6318be179c1ac86e70dbe02dc0568adf0e2a2bc205bca53146619d405b8692997319d4308869310c2212a38ac6750e2932ce05f828486731c8c38d87011c9614cc297824d199e38bc04987a5192e091470f8c8f19ce0ce41638cc119660a8c65c4cc1849a38bc6678093208202ac8678d31040e330265cc72d0e562cd443782071a6200fc06890a0991f333c38d82a7191e32e2426c82f0fe72134308456b8a5e1c6c2c687f306e6341c307826704a234242b58e3d199e38cc7118093043e091413f822d166a40b41d680d31a55342668387f304a2099c307858d0a5e1c6c39386af199e39347198e2301261a2c10f8245168609fc1164d078e361fcc1b9858d0a5e341c2b58e531c96333c71d824d043e0db47178093048a09fc1168b35055a0eb450880d31a61341e38d87f306e6163439386af1c9638ec737824d043e0db43458e2f166e2eec116827f19ff0aac14a8b5e99ef2d0c1558b3699eb0e9c7294cf38322067406c4cef874e36c2676c11720e133a602f83a099cf1c8c38d83410322052c1bb8cb305462ef41ac8aee99672d141aa8b348fe71634297872319661fcc1338251199e388c1e880930f4a15b4122827f045e034c867814b05aa0d023f9c58d0a9a333c72583d507a21fca672c3fb0c0d33861f88b808fe715b47358e5305b2375c01d8441071e3ffc3f94cdb875639623f9c2d905aa375c718844102c21fca659ccb3199f333c13382651b1d333e6c082691c9533361f88766992f14bc2968c96996714bc391871b07aa0f1c3828cb304ce09347178093048a09fc70f8209191e32e4660cb4506b22b4a65cc2ab055a32c41bb81c5143a0d644ff4cb38e461c6c3828e471c96183c1288e2301261e94122827f1c3208246478b4515a613348328b3c99632ce41ac8ace9953037c2144c9784fe07dc00b82448ccb1c8c38d8664991f02b48169041166a32261568a10990f06dc8474c7b836e433263cc54f2225164e26185928b2300f42c84ac58aaa2b12571c03b221d29d639a8a7495971314565477b80721dea175cae305d52a1639b8a8481ef06c407b4c758e7242f2639c1b321b52276149889c979f15ec5e748e78362239a2ddc4c70b7531b601c81d8806f00dc1c74c6986c2439228bc5010a2d30461138c1098bb1d541bc444d8d02113219ac3510669313e0d88fce8fcb1d143f240f981f231ea44ec28f113930fe00980150bed308e837824098431a0485d4c118ac61a8480c457d8af615f43984beb89c22faa607c67505d92fd682690bf07d92fae20e8be9829a12ea5f3c075060e2a325f1c53b0a6616c2368c6d1029a109427284ba979f171c2b0854a9703160c1d04b2d8aee07a257ac2d302f12ade28780c1034d2a660da813294fb11f482390b2889b29f4092844d0921239e263904c91cb2394473854a8bfb17f42a54823838e1d5c29047a58126091a344c71b0e461bfa2dec7470d5916ee09f85248b2721ac84c85148ae706c40b3452983761f4a292c1b102d1148e0d7908488af1cfc87a444399d232ec64544298c520afa1e6c73f036e425c079421b81de06640cf858d043610a42288443183e33ac01680fb079a05dc2c6802d19ea057c286850b0a1e0f044118ce288870f44214c21b179e) (ReplayFast.packedGroup 6 0x14b4170822f07e230147e5911087e314b464b8d3a85c314bc29686070a6a02a4130824b04c61594297912f180a347c1f88dc2806b14d46b580a904c2092c13181f51a6e0e8c01a915f045900d62968605074633a413a81fd0a9a159411380350746089c659856300f202fc29a85330a5e1cb439580d11a1a1e940a88fb9029e069c07882e0874708cc115856504fe0e8a69bc5351ad602a4130824b04c6097c0fa91631a6d424e253803d0862424a69bc52f0a5a08cc11585650746301468f8dc31f9644fa1d1c52d2271047629a81f5023a0ca408e853503ea0c941d1412781d2049a1d1c3a3023a0aac29a80a904c2098c12f81f51ad6458469b822f22c7034c6de4d3785560a5429a80a90496098c6b581f50a5a076c111916304fe34dc64bcfcb192d45862c682ff0bce0c6c8a6c4051b932edc36f8b768747047429a81f50652047429a80a903ea0e8c19281b70e860bfc15582630732146c8ad882d05123724117806b151a045418d8ea78b362dea6e4c24b04c6097c13f8ea2874714d405482630b1a0e660db85e71099047629a81f51cde0aac14a85350152098412582631ad607d48b0811d046608b48af871b0ad60aac14a9162823b16342b28ea7044e04741d1852d0c0a33a438d856b03fa15342f38399080a2eda1ccc73d0c22212c3f8886107320ec633a830b0d250e660358b71076200f40ec879b1f86034c1cc43a38e3615ac8b1411d80f601e438d856b03fa14d4299854d0a5a1c9c17d8d9d023a0e8c8b18d0d006b365c6e4803522993a9e38d856b0456076c8b1860503de09fc7538d36a2c714bc296860707fe2d6a8b0c71b0ad6098c2f381b7109a1634119822d22b6457e13f80d31f6d456e15582950b362d7a426c743109a146a8abc74520e1425e334909681eb03d40d351518e8641c280ec745207d3396297852d19c93f5609a8fd50d1d00d601e80351b8535ae0548d6b20394536896912103b1367609282fa9a27344c6ce83ab1b410fc61f8913f87523722438c73d10e144ae01e81d88733365c6e4839b073207a26e7cdcf2256370a89ac031006a347a888cdcf1a3e0eac6e44d6b83ea02a46b5852f0a5a44d4131824b2222181c6028d3b07e244fa8a2c73f229d34de69d827f1a6d44d638d8fe32082433a897c3f122694446302840b064a39e26b5c1f50152097c131824b203e45148888d6aa10710ec7cf4d6ba03e181412582631ad608cc115856504fe07bc69d8ea79d4e2e048974d6b8496098c12f901f0c0a102c1e89151045e16342b185ad19ce423c84182a91ad5420e8418a50a28b407c054824b04c6097c0fa82ab055a455c888d14d0a5e088c395914522223a8a8abc52d07a2455c115827f2271455e1e885e722a208bc2c685ad14a61cf4308884b10c2455617f86930cea0c6c5195151844a09fc75d8d3b075a3a9a8a7c1bb0a361dde3bb80cca25b15e4896514d807e1cb4395807f1fc601640f7805b045a12242b182e4a28b00fc03f8fe300b2016c867906f0386437a8a1c3270ad506be0d7835710b907d60fa8f71a03a02a22dcc3970b363dc20fac5b903ea4506297852d0156339289fcead07560ea475d85651d4d1e4609f8791218d16e60fa84050b7135b66b68f4b07523d9a64bcead07563aea2dcc0a90b72325a89ccfcb226b34ec753912f87523ab264bc24b04c6097c7518c971cfa07fc8978b3f15a60f54391871b0e0a3ca42698b44a25f0aac5998acf07aa1c8c38d87051e52134c59c45b9815a07d20c0c6ab0b7105ae0b5818102d907d605481f520393a6624a8e98a2570e9c6e45113827a40ba86dc18702cd407612f878d84c609846de456d89a6313c80e8a8485ab134c627878d02d907d662f90db1432317c29687230e360c640fa800d001e07e42b682d506ee06440ca834120dd15b662f8319143207d402383270b7215b20fac72d0e360ddc8208195010e02bc142801703e944467f1840b0c0a0912887c2ab055a2922886c2ab055a294a884c14f1f713a6e1288e9aa1e31d0481f50e596d60a4c53550e194360ab45a150db9cf243368528a18a03f407c15582ad052a288a85ed0bb05460c4c55650bb95160c4459a508795162cd41818b1ea0ef39b48438d3099ef33dc15182a71775363e15582a70bae2ce23d4d0771b1d0ade59687a9056d428655c8397156540fe0da903ea13310141c88329094d425e1c8856ca11f29ac1548bba9913322417583a719ea09a46c14c899b0a09a472c4a1994320ab414a82a71415317e62f886f05563222801cbbb16f22ed433a8d2f8e7e2f72589cb1305560a541538b0a9627400c59a8291162507de03481f69a4f349c1048d2ea10f0eb472950859cce09447144d6b8e820bfc18d8a371ad627ea3ccc79906dd420e5de873505fe0c6c5bc8aad1faf19d47eb8c7299b7420c66d82511c5a0eac7134d8f9c5e093c6c74d0d81863432841cd3104a234a283bc26904a235f25a0c741036a2d026b5c6751abb06d41b787990d252dfe08b811516fd28ae6b58d5d1aa5286683b8a19051e28aa83bc293054a2c4a033c067090e0e8a832c0711ae5411e5d18baf09922ef2816cbb505222d9a80fd10914a20a44515500385460a3c5ae4c5f98be21bc50c4ce78e461c6c6734fff837e02b455b4fe98cea04547f54fe580ba016c17e4fcf8e7e06dc28d4cf59cda)))) (q (q (ReplayFast.packedGroup 6 0x38e816829116d601ac25384a51f7e2d3466687b5089e0b82050c183009600c42b085670e361c9c236887b203e29443028b9d0142423c35783230d5a126417f8b7916fe1d845d440a1a03e18145ce827503fa01ac2f387b11b2e023e52880b50a0e06cc4d1899f16f20a0c1af811518e61e043c287bd0ff61da40908c0f07d60fb4071808f019a0e6c89680a10eb9365e255901e90f7101423647b185fe0c2c11681ed16f111b623690a5203d11b601885610ace1c6c3938b4108d9178e39c85e3177911b60c18bb5009601ac0188bbb08da3efc4248b7888db060c5da8bbb0e7e012c03587b108da21ec6768ba890f72eec0358d971b8111b60c18bbb0e7e012c0db806b006215a42b3830b16f2365c5d481170a360f34416840d051204c407d846d174610ec43d4d97999a30823d8c183176a2eec025806b0062129c2528d970f6237067df8b788f632eec2b08b5d0bce0c6c11681db0e7e06dc03590e70a36062c41487b104f6092c12780d31afd365e0c18bbb009600c42b3872705fe0c2c5bc81251b2e33342494d97889e0b923b0cc73072e19dc3b04d6b822e2cf41f9c3f30269205e269835719711ffe27c870285c30c6c17241838556060c62f804b00620a9c2b0856715060a9c035871b0e4e0b8467b86af0ffe0bfc3a19071022a0c7458c42e1854e17542f3859b05c21ffe2028b3285c306dc42641838556205c80f86050306012c03580310ac2159c38d872705c21abc19186ad09320bfc1568a4713f228cc3ff8a4a85c3205c80f803105c20ab44fc42e18ac217542f382ad221a1cf42cd8611109621848aa822d03b607b41708a32902f10140c147ff822a0e5c33b847f102e206c3ff8789209e061409a48519ca2034c1308dc08307012c03580310ac2159c2ea871b0e4e0aac1568183149e1d0c428910d0d5e0c8c17f8a33156e27e2428c2ad0556293c2f389f9036e21c20c1c0310ac2159c393871b0556060c14a8b5b1682214268fce3f074e38f2428caab0baa179c5db859b10920e665bb830b1b91060e02580310ac2159c38d872716821d0c03d8079055601ac2ea85e7015202fc0c18399155e166c308884b10c21a4c33a884915290e663a182ab00d617541cc9071022a3a9c424c561095707b418d822c8307175405486050e86140415585610a6a14cc39687230bce0bfc11681ed1ad62a545528aaf06be19d42cd88710c2206140c181a90362214442487ef14e620c44008839154e3fbc68f83eb0956052426083b3097a2aa26b5c5d5073206dc1558d37105a0a242b3859b16f6045409880fb05c902a60aa80a896830ca43574ab7822a41c2025c04b18be101455b4b3d822e07ba55bcb41156e012c62f803105462cf2689c71b0e4e0bfc85d86af19ed2cf659f81bd0baa1c8c7ff8ad306a6178c1eb83c507a62d1467984bd15962cf2658c2c3202d2d060258c5f080a2adc0258c5f00622ed42ea87231ffe2bbc2f183d7078a0f4c0d88cf3097a2ef45d7835915952ce608a8c0e956f0aac0258c5f080a2ada598c2b9181d2b3e0d8834d20a12ade0258c5f006217543918fff054e2ccc56781b10bc60f5c1e283d3167232c46798acb097a2cc23b7c7230e360d4c38184f31411108651b82a916f107d65728b78809700c42b08233065207d40188561045e1dbc0f681db04660bfc025908f0bc60a0c1548a3714da27ec1aa8b40850729445bc8aad00e204547da81b32189012e0fa8031080a012a0f7c397013b19cc23f404b8ac208bc0f7828304fe18145c085690ac21c9c1eb83c5156e33cc04e819300963f0412582611a25012e2b485350a6612942538493089e1084025802895cb2a6c5c18ae506a62a023b7c1f50062158411781ed05560ab43b78a3305560ab42b0822f03b608cc6b58329221935ae17089f89a6f1d0c28d4d1f8e86144a3b7c0310ac208cc194876e945704041a691128edf00c42b0823303ea08bc30282ff03de0aac5c0876f14562abc08a8405055615a42ea8fff176e2bc42f183d3073245445df83ad0756134c79a4a2b8ac208bc0ed8405145533967ed864c945717542f383d7156e06a41708aab10e3166c426476f83ea00c42b0822f046607b417f82ab0baa179c54a8b7b0b360e648a643f183160fb21d1cf6514550b862cd887083eb339480f4155852a0aac8ad839916b500c601885351ee100c6018853501a635aa08ec3250ad500d601a80a9852a0aac5484035955a0a4454940318a6a02a40fa8263006a0b841308d6b0a9a047401880cb03fa365c68f913500a2055403b403185c214d46b580a903ea00d408e822f04c6181412f80cb03fa15942a6852d1cfa3534785803100a20ea403b8f131e4a1dbc1ce84810fda0f5478e838f08663ca208ec26304960e8c11283f0806b14d40fa8035064a047264bc03d071d04762968c970c0a14d405481f51ad6097c131824b04c2047401a8d3719d208a40698dcf2132373269bcd37045e0fc613f83f09a6f16b42c68d37080a0bfc5da8bdf036a3f2a69bc5ad0b1a0bfc28881b71a6d3f2e3a0836f0fbe2184349867506362e0a69bccc10636400a64bc0350a6a07d4192853503ea00d4170806b1ad614bc296860701820bfc08e80a904be1cb439580d31f6e090c122815301ae0ffc0d3902d021e439c80e832917750b8629a80a904c2092c13181f50a5e) (q (ReplayFast.packedGroup 6 0x18f2797c59b1b313ad60f687a7024a33a417e8e1d0f693a9e211863c8f4f07b418d823085df18fc31e40ff8cea045418881b506b620b4414883505121f0443088390fc604cc09a82ef05da36641b780ff00a20cc459687a70581123e16282f68917107c091c48f0916048c1d04e6f87160e1c2454e51858a0b0c802802320dd38760e9838b0c76152a0cbc31f215607b40cb4dcf9e4e3efc8518af29b9b0b1417c41858ce61d0c5ee8693030a21946e4c801209d36661828af29b2f135c25b4783836e04043c18f0c9a6b19cc408885f0d25344e20f84a69a1b17ec8524ccd83a2073c6594695857218f2348c6950e1a1a42644c66309ea1a225f3cd591eb20eb47974bd794220a4c5ad4b8799d233d25bfc34b0d7a19143794b6f89c612f250dca1b054a0a3c5164a1b962a0a4c50d499f933e42125a0c11517cd2cee0db811507d52cde05d82e182360b82593c355198129ae593828f14d52c9e5ad82a316212b961aa831110b92ae684f8b1c95670d54551c31115012a4e54982a3051e2a42549ca7f05222a0a535c29116650b861cb867705c128de51b82a3051e2d7a51bcb1505222cda4cfc24b04c63ad243dc21503fe34d23ffc73920e11ae635c81e300a9025633a8bdc803f0254203801e8f5304f47f44221827a045444142078442081c1098e1c812b007c20180948b573edc3d440958ffe007c2fd899f1422007c2fd87ff133e268c00f85fb0bf202542d587ff133e177c51b852f052221ec84b8a2d094e0c4458d8a81180a097c8424a378bce291c51189f9017606dc43d8a530cbe20b441488150ff62cf41f68a4b072a425c2538b1b18420f445198f651f7d28560db8a750c8a1c3c63a4a11949e0a4451449a393ea0a444fc499f8ffe007c04a85ab0bf217ec2f382a905262a445ad8b53036602d443d8b5f0cbe20a43fd83ed072a0aa41498b5b152206cc5af865f105a205439f80b50bbe01c459e914f1f7e2d5c04f826116921ed46108c890896129a43dc3291cdd21460388d6a909343ec34747ff812a1ec638d86de8ee71dcc066466585fe08ca32fc73f0a350fae3c18514812b007c2fd809505ab0b541f582a3051e288a1f5c2d514160a4450842d5854a0aa41498b0a812b007c2fd83eb0cbe025414789f5145a0c4c03a85a1003e17ec1f58a2d0bbe1994517908b14020b543c2c40314510b5639a83590356313c26990e717ba20ac0c3870f0d96409c13480f6812b197c4f9801f0bf2284c2fd8a0b07d6286c84589ff0bce177c33287850806285c2698735017606ac62782d510522fd47df87cf072e025216ac73506b202ec0d58c4f09a60b54416882917ea04bc43087cf072e0eac579809582e628545068a0f06320b0c04a465f803e422c2fc85fb05260a9453f8b0d159a06cc03880b501460334090882f0bf6422c56685df0cca1e146278403162116a609282fc85ab1ce426982d517ea027c134826107520eac7f982ea87d716a432f83ea8f0b2c5c1498a1c8ecb06ac39a84d30ec3427c37b475d95260a3c54546df864a0dca338c2a7052a29fa337c11b08f9178e686906e8a9b04541448861026a088457944ab80de3efa1f5c71b0e4e0c9c357404b854e438200fc01f1ff6012a1cdcb43054a29aa025c01f0e360dcc00f8325009508f618f83728307060c6bf824b1b31060e130824f1c41044e533829316cd0446504829315b902862cd86de809743348a0801e80630a541568a2c803f012c00f803103060a8c545404b8062060c5564031803e317c0c1804b00d600c42b0856701420a8c6898405167e1d145409157190e0d1c08a80fb164e2c7c16182e28143007c62f84050306007c5898605173a2ed401885610ace1c9c38d854d0ad2012c62f852d19d2028435782ff00d60c745bc81150bc641c2050cb350bce33dc2d090bd080a268c4cf806b176a06dc39f8bdd1ad6439c28d8c872006214433786711752062c0888113105200ec3da8c210ff6129c1f5841d175e0ed41db8764803f00c42b085670e361c9c5a0801f0306028411e8aac85c341d41f640a18062012c0c1801f080a00d430280a1081508f615489fa814314b401a860519d2179c5568ab3158e2b043a081bd0a3620b441488150ff602848508ab907da19cc0c58d06814306f43a0851b105a218405f807b00f215a429a85330e5a212454d830515e633041a3835304be09345518a79167608f40df8fee803f00c400f85610ace1c9c38d8b40803f02841548183009601ac01885610ace007c80f908f0c0a0b84205839b21e204546cb8a3687370d543b78a6c803f101400f42e18956038e1888303170d007e07186050142060c025806b0062158439382e1003e0e6c5ef8bd70e8a045c838830309562e1a1cdc7270062012c0c180a101c61814170801f00d61584395839a88db097c1328d8887370c4405f81b5023e12ac141411f978a35ac5ea401f8a5a33a403d806b0a6a14cc4248491021e047c00f8bdf170e0c0c8ab401f80d61d04188903f003e097c13282231a1a3622170c0bf00d6159c253884905c22f7c5c38303022a455a170c2e106221c8c38d8b83022a43c41aa835317c21ffc58042e18e560a0e1888a8122ae3efc1a3810f15ca2dbc0df90de81c7012c0508291030600c42b3852f0a5a181c5b583ff205a038c188801f052201ac7df831b1699) (ReplayFast.packedGroup 6 0x28cc185811509d23cb4794867506be1c8c2f38727099a1b74526883b08461f04598863c826f06ac1ac81010c8a1354542887310ea203c3c7844702ce103409e813f147a293426b86d681c743cc59e40c58e6a0312053c0ab014d03160d581010c8a33ca053cffb1a1901ee26e8fe6809717ec02590b700f62b1c1558aae80f742dc025801f0bf601ec47788ed155a0aa415189fb1516029c54d830519822c9c1a98ac9028e29e2053c5fb11da23bc7e5407ba16e012c00f85fb20061cb4391872b0e36179c15382ab055a2a0c46f88dd13f2401405f80c5152a038c09b817514e606fc19c807900f6029c165802901d20b6a053c2ab055a27e40ba8a73037e0524155859b055a27e4288817514e6029c87684a71e4609946e5417583621fcc4388ab10baa45a209bc6750b361cfc28885e701422f7477c85d50bae06c42538ab1213229ca071ca950bce0bfc05085d50bae407455840c58b36181455285ff0c061c9c70e8eb505fe0614553404b803e17ec062804b13d627b48028137211e2eec67b8fb701c62a04593835317ca051c581404b8bf6181406281b7003e400c28886030e4e0aac3a1804b026e269c8a6910d173e401428d882d102a07d45bd811520d22eac14182ff046633a415b8193033606dc3a1851b105a0a24035813101f620a43e780d302ea06dc3918af11ee22e9420f82b905922e3c57483351d9a2efc8b38bb0856f124424942838e8607d45bd8115017e1c8c393907100d60ce4578856d0f062efc5d28655209d07d62fd8605200617fc30187271c3a1e9c75a82ff00d633b45d54137818a1ec4025c5fb009602ac67b40ff86160c445bc40c5a16e1124852801f0bf604dc06282ff06160c4470e8b78818b04dc0fe90b70892429466680bf019614442fd8275003e1cac2f382c505de401431080c516f207d47f78282818b06dc32f882d10c21cfc28086751f7e3c9c579868f00da2cb42cc82b70f562acc07f80c485df14444d28aa305060d4c035833912290b1609b801f214a0c6c70e4137a16e11248528ccd017e14442fd801f0e5644bc80282c5026e0ce403582831b8104de85e81b70cbe20b43e0851103ea04dc08a8b30858b007c66685fb225e401485e80bf0e7e17fc3918727058a04dc19c9085015a01ac7f28c87010603ec00782470b560f4c0be41378e7e0bbc09b82a30d2a2a8a09bcb3517522bbc03a841f026e2e8a224c01f214a333485b8d8f036e197c4168815055617ec80185110c0618142f3872708920bfc1858e1d12c22dc4802859b10e22cf42ea85d704d22dcc8b98b7c9c3b333405f87271ca1112628885fb036e42dc32f882d10c20aac39f801f2006179c224859b10e21a4457985d50bae09a431f917116f9112600f90a5199a42dc0db865f105a21842248fb71b1d1126155873f200a166c2248af31c3a25826c7c1b70cbe20b440a82ab054e17ec80185110c0618142f3872722262cac2cd8871200a2cf42ea8d8f04d22cbc8b9c65322e345bc34446538c6a194c2538122a2df0f5427a84a71b9542de05590a58bf61444852501d8caa4072165c5470a8a0b2c16490b7005145b62608fe6a2d7094471151698caa1c0234ac35315a515b62eb8115036e1d0c1ac8c4f0ada134c3c18acb105a18fc8138ba517621f0438784230d2a0bb23f9c5d70e860d64627856d105e1a2c3f95167884a138c25d51658f06061c81740b7859202da5f4c4e117d1458e21182c90c790bbe0db865f105a21843918727079a0bbc87a502f820240ba8b0c30b1b9d457e46f830b12c145364d482ab13d9112639f82ab11be26540db865f0ce611228a0c8a90616225289cd139118e0aa44d0513985560ab44595135a26a269415488c8a26b0aac15688b4a25f444c4d282a3126d444e15382ab1249432e45082ad126d0e6e0e881cf03a6432a025c04b0735387639381251c3a1ed41c39005039e074c17e4e1d8bfe180c393838b1c3a40140e782fca1470e5c851851aa1b715ec2da50a3a17e41b2816ccb90982428a29fc5390a7e181a35cc1ab0d720dba2fac5f50e460b2486d46b98fbe1f84144878f205904ee33a811506c21cd40d587bd0ed220e47da8c0f02761ae2888cb81092533ce08a8675109111ee1cb847a828f02b427d8a9d0292051c7dc8cf2a1cf13ec87350fb8cce344a873c5e10d11438618d81251b99427e0a5909e8687052c1a150db86860cfc78fc1530489344e391871b1a251536269854d105a4132689c5e101d9124668984909b9f06dc32f8f1f1b9d0bbe20682eea19b0ae420f4dcf8e7e373a862c71b068642ee0c88376868717d439183410686074c1648245004617da855c10f0925428e2f086fea1431504303509f8e4643748288174a1331c8c38d84f90ca61bfa53ac1b714e9171e2e385e4a12f199c827508582960b0c1a05075839e074c17b50518b9e3012827c7230e3613d4381502da1b604ca80ec7230e361c026f6c78710ca166c3494deb9bd614746f650038af616c27ffc31f0ad5180633086b08bfb18042fe4ff38b623ad27f7c06b067121460d98850891712542454fdb8e6a19143474fcba00a3ede393848e9ee3134408085150b0a04c231dc1250c761ed25f4c42317d139460f68e5105ed3d660a590169a6b34d459e448f8636123a31dc63b05f9123e0f6848e883f1c8c393841f0cae))) (q (q (ReplayFast.packedGroup 6 0x2c3a062c71b1fea031417f871b06e50316053804b0e36031409b81650306422c56d4183a1162b5c092811e82cb410456e4137818a007c38d85e7035604dc2fc90c502ca28a45b48b6316962d4439a86bd0a0e02d41af87a882cb1b7c0b2417589a62e5c07b41658e7e06ac0b28a0b145e153450f4165854a2c5c5868b071612134c05a835f044104de5b38a19024a2d32062c71b026e0524062415594520a945884149a116052209bc15b026e052600f871b0e4e431418c812306f241d40c98dcd187e17dc01180af030504de38d823d143104961928dce823f28041528acc818b2b7450c81c1063e0de2054c73f0189029e02580a7080a0aac0258295024a2d7c08f80a716b604dc05482ab052a0c2c5a4873d128e25143048b130292051c56c4149836e1344786810110561b2c0a4902f04ca05920a4c139027a32c45a741378096049414a82ab026e2b6408f80a70c12007c056900f0246400c8ad815504d209446d040a981522d5209bc2ab052a012c0928b5f0e7a2d6c0628b55023e02a633384f50d1217540544125823e012c7fc80a6823f012c0538295054e1c6c08f8b15023a33fa091c5cf0485047e08f804b080a029a08fc04b052a0aac08f8b610bae02a208fc71b014e15ac14a82a7023e0c94588411f8e36029c2b58325036e0a5415385e7162e175c43840c5836e13448b281011e1a1e0c132882b030e1b2c0b240a78c12407c047c7b11431012e2fd804b014e023c0628aad15820aa420289fa818b023c053804b05560ab4555840513f1023e0478405011e333405f80c5026e029c02585fb0c06181400f872717be27945da900505462cfc08f8653209e048a08fc3110e8206d45e28bd5023e2cf4035881b06721f8c580835306dd048e2fd8bdf094e2f341888741199a279480286030c0a1c9c091842517b60a0c0a38b00811f031409b80a7009617ec3018605003e1c9c8478c5f226a44e480281750292023c15481b50e822964092866309161dbc530836f167a20643f041258bf604dc053908f018a012c0a4808f003e400c89c9135200a317c2fd87270c06181439185e7024a195467341258552297452c8507036a423c0ba818514c604942518a61073a35ac1e78f64830b1d040da82a906b605d41418a0907ae402c52183470d8e0dbc3ed818510710a0e1a9810109961ae2092c4ef084a0f1425b408f8bf61c9c62f801f227244d4802817510de180c30282750bce2e74528807110a2023c5d481ed024a18ec17e83a1059e07d600b80c720dd05265da82a914cd03160a484050292007c2fd8137014e180c3028727211e317c89a9139200a05d406282a9036a29645368ae50fbe20544308b3d14c2122c52e8fdb030b19d42478420818b1c9c2fd80a7026e423c62f801f227244d480281750292180c3028b9d14a203142458851175105d624780fe818b18142fd8137014e007c89c9135200a05242e386030e36179c06281c3211e2ef45d18645173a294405a81b30e6a13c4290807109461b445d790470d7605d413382690ee61bca0bac735173a141c3788d011ae23e6c4368ce90c6a20e43da867516f103162fd8137014e2e8c5de801f227244d48028c5f211e1c9c577848f01fe03145bc4149826e029c02585fb0bfe180c302801f0e4e2f7c5f08bb50e6a0d541518311036a2cfc1b787df10c205243e088150bf6278c4f290050c0a2f145ef85ff0c061c9c59e8bd51fe62e0c33a8115219a0bb20a4c735179a19147ed90f50d2219d45ea858d1d6a2e0a09bc149080a052466681370556029c025899d030a3224155804b014e2edc0c2801f029233344ce9005026e17ec80181750b3609a48b786550d11061600f82ab014e012c5db873d0c0a2e6c1538b330bf617fc30185e70e4e1754801859b0c22212c40a8b3d174e3ad41cc4149855a0aac053804b0bf6180c302801f0e4e443462f91352272291c527873d200a06140a4848b0b3634d452541498e4e029c15582ad221a17ec62f801f227244d480281850096293c09b87230e3607d450284f30e0a007c2fd9139226a401462f82ad0556179c393814883eb0aac1568a49003e17ec89c9135200a1cf462f8727035604040fa8ce7030a18fc31b8cf321fa28cc52581ed0b5107d615582ad0e4e17ec62f801f227244d480281850bce05262ea80a1029106161858149891e28ca09bc2ab014e012c00f8137029210142fd85c7176e02b4801859b05d505d65db9003094e166c7c84149826e007c2fd85c7055a0aac053804b0c06181438d910d148e293c52a85d702923a648018a4b073a16e20a4c0a705560ab409b8a55003e17ec89c9135200a012c52785c7029102de1a780b71479052615582ad1492175c886871b09e2400c3df859b09463e5c36884c9149904de15582a7014e012c00f8137199a052420286050e461c9c5db8aed133a2ccc5cd8bb90e7a0d6480285070bae195c2478b77061604540ba86bd0d762e2c8b18bac82eb19d41af87230bce1c9c41c883b10da1f0437a8c0f099a0ae47538bac8293012c05382ab026e10143918bb715da2ee45d081ab06b2040432284d5150a21cc43a880f0f1e111c0b3840d027204fc5d684bf078612ea09bc01f0bf6171c15682ab014e012c3028727221a317c89a9139148e293c52a8a050e7a401428385d706b204dc8878657091e) (ReplayFast.packedGroup 6 0x457a1f6c45b05c90f0e38d87270cba1aba1d9c65d0d610e668148f1f202d0e4e22d84a6868719cc23c416b82d623c219cc645099e2a2219ac13f18f50c7e02b81ea8637042c0be42fd8e6a3e72177c0710b3619cc08b87ee85db14143398fea85d703ec09942cf89b6417a165cf950a3a3e6a164c7230e3613ac0a342c5837a146a15bc8570de103c60788028850700fc1c942818eee413213dc03f00fd08f611e89f706220c2c519423d94a627f41818a38844306ec69741e38e8238c20b6d15f060a23620b5c9a9060625ca07ac4d3157103c6396872b01e203d20a9c153221105563a0836e828f199c38141298e823572091cf471ad20ea47b140ffa27611aa071c72709260adc1c585fc818b14ec85040bd9ea63e641d38f6e816f166c6b78f6b07523d3a054c673072e0fb43fe87fb102a20a48a38d0680c7018c1d040a78ce60e5c1f8847e811f336c12582631d763ab41d58d3a80f7098c751404b8096023c0b5807b0ce21d7203dc04b011e05ac38d807b023a00d2047c07b0096029c062828f02d602a4589808f168502a60b580c50522029c03d871b023a26844d280a9028e01ec05481bf02d6031414880a70e3604745dd836100962ef439a80b70216427c5c686bd069e02f45da82370522048a05ec71b0bce3a645d483ff0a0a19cc0718b9c816f1c6c08e8bbb177a1cd40df8723174619142028bb5036e133c0a4904d171a20b40a590dd210a0a242e780ff017902a60b580c505221c6c03d811d014e2eec5778405016e2ef43938bb50152425c5d140b785221c9c5da80a917461cfc0d5835909a602dc8268b8d105a20ac40a885702522ebc0aa840d083a03cc5d440a981520bfc07f816d177a06145158b8c830b0b0c80b819b05f105b639f8f0d10561b2c268810103560d64322876504d205b2091c1b70e7e1c8c2f383fb173a428c32f8ba910522fac3e79063175d031603d816b0096029c0918add12aa254c5b58405018a2d9c5ae8b131566051c5b6412382d6029c0258b6b00f610140628b6702462d72047c405011d05ae203807a82931af41a78c7482470c441a98cc080f7012c38d807b0226048c149828f0dbe27ca05bc4d302e602dc3ea82690f1e2b3a091c04b00f627d41528a7f0f62044e4d1829305522a4203dc04b0292044c03d40b786b205cc7dd8b1c80f7407c0c1818505260a4403d8403149d01ee00f8293052222cc80f88b50bee29541b08723036e01ec50280b702462924267864515121af41a18a3c82471c8c00f88b3203e22d42fb80b70e6a17e4523850705aa179c27b8be9149a1aec2628a89209a20b4414882b10c220e442b83430d0a1a1c863812322aa3a6a03dc1b70e6a0a44149835909a64134414882b0f9e1b2c42b8173025228f4526807b14920404322816b04d21bda0c2d01f0306007c3918185114a288c4518a2f0bee0d543c28311102e285465c8a01144a13145f48a26830b407c154818508062d6a0c2c1830bce407c2fc82a916a62d8439a8713105220ac3658ad10766007c4a289470bee141c16a87230e4e061456c8343169e2d1c339867516ae43845a4418583660d6405184d301ee415c0b6813916b2040425e84dd16a90526025801f0292407c0c1818504420aa44a289470bee078c5eb873f0e2620ac36586550bea2d3c2f090e70d122b6426080a3159d078e4a2894703c508860c2804b0292060c80f801f0e461c6c4528a23114617dc1888221142219542fa8a21068e40b2110c8a3114a078a0c2c04b0292060c80f829305220614527801f116622d40f1c5f70caa17846734185803e0a4414988b3203e22d42fb86550bea28f40c290e71409061609e834d205e344c5244183830628b41548b5e83070a4c1488a528293012c089c71b02261b7c50d41139ff6023a088c3251431023e0888ff9018a0a4c147871b011e1b7c50b408f811e0444062804b20920a4c147871b06e6044c19289fe82271c6c1b982ff02921cfc0db85010bf21b6c149828f003e179c05490c5064a284c44d889f141a283c11b813d022a044a0a4c71b06320dca047c11100963fe4047413b8a020a0447341138cea0d8405d8c690f66219441e827b15e61a3c36086c503c6153c6724111818a012c0888113212a17e4149828f06c2007c38d85e70e4e29a446288c314ae285c39a85f70a0e410419290c5140e0de4520819302e61af46e687d1146a19d443c41138222031414780a700961c6c089811d167d04460628293051e029c025801f0e3604ec08890950e364104393889713fe22642fb832506f2064c6e69161140504468208111023a2b4a09dc0c500961c6c7fa873f036e0a4c00f871b011e431409d82ff06160de40c98149147628c42698dab02e505263938dcd05f241d42fb82b9119e22c419a84d31b5504ee00f90c50bf21cfc149828f06c21c6c2f380a9029204ec50e8a5f119a233c52d8a4514760c942fb80bb027a04541bc8165110606448b68a6482771cfc0db850106c2134c826882d10521f0443087cf02e622ac4578a31147e19d459c80bb10721a3c3168643027501ee0ab807a82cb131c09f8882817b1cb43958245012602f40d380d9021e01ac09a415589ba1b5a094c4d30e7e04a409bc269218d047e1c586d713c10316025871b018a41247fc837305fe0c9408f8155143202a487d8a25054a)) (q (ReplayFast.packedGroup 6 0x1314437897f140e272434a899302f60d2c45d82b5138e32e417f8303061a0a744b4892b129619fc83d4a0790de25fc25c89c31396131447181b70a2e20d43f18a0713260d2c18887e4940f20ac42b886f12fe12e44e189cb069e435c84589c690df12e44e189cb098a238c0db886f13261a544e48517105a1f04503871f2081281e15c82c30c2225a2437c9cb11c612e44e184c510de0d5465c417b815a05ea437c17b0a820bfc1888303061a27244b4892b0cfe0b0c17b833d03da30120f2c2c303c906fe2ad886e82f705ec0e08993037e280e15488ba940325a43da89c090ef26c4715894a8f8b07040bc478d836e0bf43e286108ea311b472245ff87f21cb22dcc34b0671161e85390b5226d112627a846e872b42d45c0828a853f0fec3964085853e1cb41fd8084853f0a7c02f90b517020a2c05f8084853f02140fb829f08920e5402f808113d61e346674449880e281a1cac449072a146e2968a02889314dc50143959ff2101c2f2429f853e0fec631429f81ae21dc14f42b189a606c4813429f853e2804203806b080a2834158429f9402161c20381f700d60e54344829f07f644dc1c185b9022a283c35987330ea20ac40db84490bfe146a507c29f0b72045424c82b1036e283a508c3fb226d280e1fd8ce88b0f161c33e90b89403034c0fb8a0104c2093c1348a0321d242c470b82091c59280650881ff140128466ca82151af517fe41483030ff62c2c2ff8b2a941f1124181908716162cac69b90bf0bfd283614f82ff0892045418e85b8940f281c5894a0b822a0c2c54649ff93fe0dda504c19303422e22503cc5f009627d2502ce4504c236da23cc47915ce0d5c5cc4479869211e21f9c677022e0fcc83346598ca219642a54a039406082410a8e1e940739b40ff8e8c8b8f0a2c7e8801f0b8d27e62e689f8940308246c649ff832a0a2a4fec55b0aa23c024fdc629058127e64018243012e0a2a4fbc11707e602724fac0bf05151e962e687a48cbf06ec32f49f386be19d441e49eb84be333a1f7c3ef0e59278e02e89dd844e020a4d3c77d0009268e18580a091db04f41a881688f2313343c848dd887e00da466c40500fd230e29c85310b6d03de3e784d3027a42041a88b1d04ba03da459c35f022a1e52457c6cf0e9622ae80583d70e0918de3a98636913f175c31d489b8eaa0dca2a6c4910a991e160738784910317a41704127824e069a425c84b1e6516ce29e85350b650a360e8828c864716bc3a783230d65079633f82f883c307843cd80071f86079243dc6a120a521e62f98b3690d721ac62d48718a1a143c3fe486b90d609844ee486f887200dc6ee848e90d7098c68148518e561c741e7861e8ec31ce43b0484b9ed210e47ad481f8eaa187a40dc4d303622a22409c4c910d5203e0c983788e171c34385840f08fa12cc400c81f10251ff62bf839c8fef1a8425347f38fe60c441828a968fe72aa41858b748fdf1bcc83e81548fa30bfc1bc47b386163f5a3d8c1a10925055e0ab906a8f57138c25b47a98026009408647a7843231b23c7c19309191e1631782be8f071d341b9436786ce19fc3984777880202fc7e8872d80d21cb23b9c67d0d5d1dbe7d081fa8ebb36fc6e283a71b951cb62c583a0818717ec7e880c3050d1c4e29b852f0b6d1c060d9806f1fb11bde0fc8fd08dbb0e5c5e146d7872e2bda061c0c3048d18ce808857f00c601a47e846318c6618c439846d1844a4062362c1ad06b2028c0b446c18d76132437843f186ae0fc235ccca51946069a33dc5610b6119e633d86790a951a563a983271fed027608b809c8d131d4c2b5468783664322342c7430e25172e2e583be8d03161c39846718afa16c2146c1cf0519198e1c4838507b9195e7bf8f9909523e2a32ac40f072e3d72053c8191002029a329c52d0a6e179231dc1ad06b2028c3c845c98b92179231bc32706e5042607d90348207086c0054005821200140814181844a060231ac1951fa115ee2bd910488f30d2c58242b1856211e2316c4c31101108e2ea84228c2b1d3436f461186162ce22ffc5f320d90e0e3408d9c83ef162c0fb437d87060df223ac50708e917f628387f680ab073402a45f78c4e038488b448b8cce11ba00cc613091500460088019010517d600e8082883f09c420f45cf93a6276c20789c684e3099c1388d8104ae366a138c26f04e116f602f8b8088ff3c8c73d82031c8911268a89157166911165c9864e883b10e42228dd281db1c9c20e861501da1122158c47f052e0ac45b3447988f22cca14fca8b15060a7c53f45b996322c1c14f8b1e883b012c32e87230e361074380456d84d6368a138c25d04e2388a20ec727083a122c2b684498892012a1f5c1b707d516a61e987028adb1014391871b07a61c0c333865d094d09566db8e4504aa3a822abc1c506e9081e103887b1a4d15366f38def087237a2248c491088a10ec77a44919dba10f476a448f8c4e1932245c57b0ac216d223fcbb505362d6a23ccb3f053e2c4222dc7b50949112632e85bc883b03b4025871b0e4e0ca41d940f183a603c2076c41d01da1014391871b094e197438044478c4e1922212cd8307523612211c5571ca910861d68f0a81db1c8c38d866701d9107e6de8ea304aa392a20ec7230e360f4c20e804a82d705b40b5441d8cba1c0a1f8c13f098e15ca0b6c16d0622) (ReplayFast.packedGroup 6 0x1ef441c8c0f0d6a1b8415c84b7119e22d446086c71161167e1c2838707163dac79b84331ebd07ce464820b117214cc29d83870816071c411849903e622fc8118895114216d41cb80750b3e3582492c899029a23020bfc08102fe249251fca3f13ce1d0c4f64a3f8e7a1cfc4f247019266279c4f288eb139e16743804a3d93de26fc4f888f305de275a24bc49706351c7e1c2838b021611a21bac1c106e90a1e4f7898d137e27844f888f312ea17a439e835d028a141c05a86c703663fa20bfca3d0382007429d817f1df607e20bfc1c106e2008c0bf819d038215048208af50e361c7c1238286947b07045c249258102008c00a80af1249287650e89e8947724c4263893294731b2c4158c4f12660acc4f24125861604924b0c8fd0f6a242a492c92512c20a9447a496192c2198c49281ad054a24ec2ea85330a820e241c585e508060d644998acb056224c435a84b694671c5c1bb4a1d898e278250ac2a52195258633185e104163fec20548858046150439186cf048e3f2231ac74d003a14ec4b08885116a226c84482f10c692216013801d0046150429d80c3048e05640fc9039032a06940d0837905e622124b0c0230a821b3c1238961211126a61c4838b225124961c2838907ba249436fc7550dbd25860ca9038924b14cc2a086150bc922d63a690bb202d196e32d84cd09a6276232dc911098a243a31dc63b09aa134c4e2463b9212133c48843af943a2422040c8b5010217ec51c431b8cfa39ba040ca3b080626741c48385075e22d418d83dd00460054057815b0c7626b4040809f0416263c05a8a33228a26a432d87068c7705344cc809f0416263c0dd80b50e721314140806b0c76099c50a463b870a0e1c7b683a91ea10c6e2ea85e1135a18ec18d47f1821611ba18dc90307ae0c6c040463b89a618ea1d7c3d3075d1f4e16182dc8c7706ec39c904d10561b2c1c4838b06b21b1431d82b10272266435a84be875f1304105898f116a28ec201899d037602d44b084fb09ca13dc4d6899913261ce43e986bb105a0a243f88a3d05020ebc4d4826506710ebe1d78924947b258451d88b5147a01cc492cb23124928f627d89ad0806267445a81bb09ca26643e9882b10ae1aec39c84f7132626a4322833904ce1b024b0c4c114790ebe105898f070e0e2c3a790430b1a0ebc4ca87b512c22d0446f4a3d9206082c4c788b51476100c4ce81bb016a008c1c28015070e0e241c580af014628f459189a90e7e453c826882b0d962b3c4bc8157133216ec133913f1b8528f645a82a5124928ee45a8a39855a269251ac66708cd136e26d814c946701c446f4a318cfa12647374a298f562662510c4a91acd1eae1c4838b0d9a1eaa50fc4e50299082e3028387071203241fa408188061e4c50f908b144228a4040820a945b02b40be4a2b870a0e2c516443d870a0e2c5118f45087a380a511c3870716288c1d38f5d08763822511cf8908763852105c545003a14cc1c28015070e0e2c24f8f831ec63d1c0918439074e020c7c78f8d0b5e19aa040ca2b145228841c3838b0f6a28c433e8e6f0926066c0c981a11f6205e404086a50d42082c2fc8a170416027c2038a33144622d44c789ad11be06ec05a873900e20a02519ceff075a3512511c36d142917e61c383890bf20fd2105c01d002a2a7403f4081803a0e141c3838b010228cc7b780bd075216bc8098d7281030e141c58f09010235cc50b85af0d56409476c8e8504162fb2040c74f003a02042d78a22946700741c3838b08723d741d490ff1ac928c65108a2f8a8a14cc1c2838b0cd6129c516cf831e8e10e47c74a2b945228840a685450a6627644f48a2b139e28b433589e70c8a129c7c74a2d870e0e2c3da896f133a19f44758493036a0c0c08a819b032605e407d8a9905121f7c1aa885c94570e1c1c5840f1eba0e5c1fc89b8945317845144a2387160e147a2801d1ea610f470186af0652404a3fbc7490e0a1c8c38387f70c3d1c2651187091cd528a63a487050d9e008c2a08a210e46091c383861f0fee289e7908a231cc528961c2838b1f063d1c21d8e109447094c1368eb6944305341c283891442276426489e90bc20f7405688c520920aa44ce4a21829a0e141c484cf098627842f083dd015a230415490491331287e3c98027002a04342038a1d91a200741c28015113201fc0388a1b143a355421d8d24943b10dc2198d2094370e141c58d231aca11046a8414d829a12e250bc385070e3d3c6aa83ab1e6928561c283871e123c441d48d4a941f22d4149894690df0aa414888a48f2724240bdca03138a05ec47181b3080a22ea0bdca03138a05ec09c814b12fe0d740a689c30a0621bc0be80fb07ee238c20289b1140e22ec05a80710f260a240984a0382f605344e18503029625fc1ae819d032204e450788bb037621dc50189932092272c262908911c6271c5038ffd2095284e1c383890bce17a41fa89b09407280c507c86f02f6052c29980230a820e141c48247141e264c84a83dd20921792507c2911296415415589c690df283c4c982a910dd283e84580ad141b22ec15689c690ef0e1c1c480b3016a21da0bdc17b138a28347fd899282f7238c0bd81b7140e28344c990d50d2a1f1449589c901f60c4c39f8d08941b2a745014a07870e0e2c08a8117140121be05688ba82f7238c25c89c31396))))) (q (q (q (ReplayFast.packedGroup 6 0x91480640ab8f620fd2050c055141d02565d9883c81032ecc43a40558142015404080ab135a05fc4bc86bd017202544d289030bae0ac4202899c82ff028402a8081015626b404a89a50e6e0e2c1c481571332240c26680b90bae431c43a8831080a313c4ce40b980aa020405080ab135a0d6448140a58cb6287448c40a180aa3fe451480a107a60204481817f133a0284105898f027e131c0d885d50a0e0e141c3838b0a2a20a441a81970bc226942f48743109a163c2cb80a51e8a332c79a84ad07c60e5c41c8795132a19b485540a5832e0ed41db84c7036214544168289111a0e1c1c583ad074e3d745fa83d7031602e46e388df02620294571837d0fcd065e26381b10a2a20a440e85d5070a0e1c1c48f3d1eae209c1d387111ef6213430c89a482ff101402a40a180aa1014050412389b226a2050c0811206267402a8385071602844c984f50cc626a404f8999080e131c09f89a50e8621fc07d848a814302844ce8081120613442188055017e22141c2838701a60f5409187050e8e129a050c99d0102240c26881b100aa198c20384e3134a266428c813f10561b2c46f89eb020215ca04ac40700a9020602a8407010201540118541201e091c07690588103015405589a50a6615044d685e500aa175c0408e4b04c202b46de4081815a27aa02ac0810142025402a817e824b02bc2d5405585ce01542608197024a100c8458919122206ec39c904d105a0a2436f88f516822342092c05505020bcc48a8125056623d2092c3251cf22444092891706431d4c1b942f380aa130434a811503660d7c173820b003a14ec1c3838907163fec8039041147e0bfc19287190e2e1c6c0fc912714120a2c24980b10e02140482688290ff61da41798937095627b2179c2b3125224bc498893920ba12bc1e6428180aa23444779007064a0acc4694197832e1d3400e853b06ee18540ca86f6832f01543a683770c2a0c820bfc0950102028402a817f070e0e2c14087b5032e0c641798525122a24dc4e986951fee01bc08b89ed1cf21ccc189907113c91496159900711e90c860e088f505662452179c31911350a0647e81c1200e0c9449082b3211225c20bfc8d9012a23440bf8080812b020405082f3012904de28388e0812b015410581370806025414082a512650a0605181ad09820c8405a828100e601c4469428185020a9439c893a86430a944944095826e100c02a80a302b6008c00a80af035a13041058197064202544df88e106b21ce4038817503120a02190c9b912de23ac17e80b5003a0e1400a838700fe01c468b80cd1a320e9c3ba8d1d051216bc09a830b13cd02560d6809506b202d405184c107120e2c39c8c4f050220ac36588ed0b7601c40b4c8e902ae236a04ac1970eaa100c4ba89e911e60f4c2fd9043164616344f8873f0616025209bc05502b6008c00a80af0982082c1908197055a14cc2a085e501460e241c589bb13de25c41ac816913b6055c09b416986be02d428381ad027e05a43c58769022a23ba190c05502b6008c00a80af0a6615042f2802307120e2c4f585ab048e055c7fd80a309820c8415689db13de28e42dd432193ca27a44ec8737113d0bce04080a100aa0bcc30a8a1485e7226c30a874d06ee17ec1b48195033222147e8873105e6409217ec3870716045408b82f192de06a63da89ce80ab01547fd88c4826f008c2a082470b55015602a88c90eaa008c2a08137048e40e40ca8376826f015446481a911320e241c58157118204dc4159089113606547e882f11136065c19588a9148a232a178c8990362007429d863503f2233c19082fd119504de0d4889900aa2324178838b0712055c460813f03621304365885702ce14942ca88cf0e7204da31bc2690de90bc600e853b06b2422444d88cf032a22d419282f11fa1015602a86371195165627a88bb0202225207bc8a90f6a22fa02ac05511620d743a184c1035222640d8820b1172413441588570d9620c441485e90a0e0a9c4508197115203dc33a88cf107a138c36388c080ab1d0c26081a9113206c410588b9209a20c42f4850700aa0a9c450819713e622a202ac38b0712055c460832d09821aec36186bf119e1d3402a8cb1063206441bc405591521d0c0d8904d105a21843e0837b112a450459d8f270762184407e85770b2a01520d4c20b1172141c2608389071605fc454835f0d2a232c39f8675035223242f48823105220e435a912711821aec27d88ce90471cfc28941a983821d5462e8fbd148505fe0e08efa814302040bf80a10eaa41040d488990632208c46580a1035222540cb88a106260e1c1c587b5117e045c20188c50e7e082c45c838918ba064425c88c1098e04fc7728eed194e0f8c44141a9915206a441188cb014241244d488991182291620188c50e7e42240ca88951fa2076c84e88e6835322a441188cb0142100c46288cf2116422444c81a9032a225417e8fd1105a076c3e08fb49487150419290250185208e193889b014107ce1c2838b1f1a3e142198f488143082c45c88c90bd2141c00e8015070e07cc4658be30e7a166c52088bb0816208c24a88bf112a01fc05083971a6a35840cb821d11412906464859b117217a428383870716167c1cb88bf0f6a0286454867506be166c39e801d070a00541c383890716450444a807f01420ec408a80b710be) (q (ReplayFast.packedGroup 6 0xd5472282630ec102b607d814d04b613144ef88e9156605342628055129e05f405682930561096e07d873904b641340dd81b7145a225212dc14d0e7220ac41a88570fc6096c0db846301421f140a586f70bae1afc379834f21162622231c35515ca0b644ef425b829a23a435d86f3069e0d5446d80a101cf052c3e240a581ce0294085825b029a1ce431f80230a8237e426289df11d206dc231831100aa02844a787c50296260c11b82451bbd118e1c3838b21fa33cc15bc9cd0f6a25b212dc14d0e7218fc0118541069e0d5402a80a1048a1f140a5898311b61aec26281b71bc6413412d8253856e20aa073c0230a8211642318dd51bee0d541298055048a3782052c0e708c2029223ac81b151206dc46840a58e7214441c38389071602946f98df1186237d46fc84d30cb6234425c84b7036e04e40cd819d0e421ad4391849307ea242c23a8906814b1ce431f8511095602941ac88d1121e06dc35d904d1056215c13386f08e0b0e9c34644ab8e720e1c1c4838b02ae12e425b819103361c8438b849309560d441a588d1122e242c0508117036e19cc1bc82ff109112ae39c898b11b623fc4c08673022e06dc1ab88490fa2028216bc359069e23fa073c51107120e2c07384ab05ae3b1c76084d30cb60d3c0ab88fe8e03412405040c181820fd237bc6f10d7f1af435d89828cc70d6c1b0805512a118be4ec8157130917162f485eb0b2f26e410589508ae702d445d4527939213b448b447f856a0a8423f451989ee13d448c447f80aa253221bc20b129510562f589ba85b31aec39d86f2858339e4050425984b209ac1298d9e84b3362412c8e2881cf0e140738e4f04be3c1a073c0230a820e141c4838b05b2396c72f8e6301ce18bc25490210836203440387bb0fea0b042e2832d048e38a216cc2d904be198c79042d984be0b6218bc03d0abe0c5a16cc03d0abe0e241c58f19082a3c520f0c38503c2149c2b982d91c6e3b5c2af803d0a310b6610983850a760e2c21b82d908d227241938329063a1a8c32e80a11256302c4e5835508fd10de16c8385071612ac512843708823d0a2b9c527070a0e2c23385730b2e28ac810825f0cc70e141c58f1908663c1a2cbc213003a00544e48329010515ce0f08385071638dc76b8ef11dfa157c31784390c96216c3d181e703fa15ca293c5271c8a1d4413383db1ccd149e12f826304c23c941ed8db68a330e141c4838b1dae3bc47758ef71f660c5a255c38507120e2c70084691c1a383c70884a9086612aa20acf21062f448c53b41e183c20c5c10882051c350c5e0f081fd207a0a8c02a41e78abe44aa0f0c0230a820e2c28c81e100aa0c5c12287c70f6e1e1472f824b1d5d078628c84150426007400a82ab052207840f3859713ba149a2cbc4150a320a440f081e70426007400a83871cae0e9c4ee8e6483c30e1c1c581e11cbe165c72b41e18abe00f40f0912a83cf0e2c70d8e890abe1e140f3912a8a33007429d82e705d2198c02a82a905561464450893703f240da331c0230a823eb41228e1b049639ca28cc2e9082a084c155836d0a32089c73d4519870e1464293c0230a820e2c2af824b22561e6c3ce87b70ebe149c7c28eb301ce18bc3314527804615041c3838b074e168c7ad8eab0a4e039c331c247065a0b0220ac213003a008c1bd83850a760e1c1c58f331e86393c073862f0cc61afc17382e91d0640940fd822700aa3d2412582ab0aea154c75285a3082a20fa35fc3850cc6393c1c58f43070e3ccc10987850f723f143af87c9063e0c5c7418573044e3d242ba85530556168a331c3850422393a31ac67f05ed165e2cb87848beb3f0c18f45bb80aa252a2cbc7b91f8a0c7a2cac14b0679163e02a891c8ae7084c292c0150be9146672b83a71cc9138e1c283870716212c1d38f8508723e4a257c07f042512ae1c4838b138626a425c814d096e272c0c887170a4218ea109c213070a12ac29d84af1c9e44041318f4a895f0e141c383a28427084c255838506523b5c2578f0684270e142558d5309c6084c72744e3870a0e1c2558f330a6614ec1d185b50b6e0fe418d84ac89b31ce40ba44af86da0c8405044ad925e0e5c49444ab870e0e147e084ab0752098c1308d6d07ae346a255c4ab070a0e1c2578fc089570e141c38fc1074614cc29d84ab044a16d430c851889570e141c38fc10abe12ac27183a30a7612b46a1821103b21e7c3e584d90d06440428cc2631ad9136628c8316895b0e141c38fc10abe12ac27183a30752084c77184ad03b22f8c3cf86830f96136418b451986da3522271c385070e3f0427183a904be3522271c2e7070e0e141d1801d0a6614ec7e084ad095e16d411281fb1dc6015426cc36d1e1d12be1c38385074614cc29d84ad0b6a2f8c194822a895b18641318f66864719fc19144ab806600f4696448b8bd617a44de83e3841625621e6c38907161c5c3a684b713c10ece3a383b2863f15e418f43b7870a0e2c6ed8f4d1c2610ec7c3437d8b1a187a179c7b513a90ace4ba87b513ad0ac626084d3098a2492140c25d2101065e28a882d10c2144400e8533070a14ec00a8387071616c451f819701060e8c25287b50502234c49b89391242166c1d84281802a00740418055207a081a0cbc0a1038a2e14050417f86be0d8449f40a180aa251c0508407052a269205cc0230a82) (ReplayFast.packedGroup 6 0xfdc47081171365095600e801500fe2f8c0d4c385070e0e2c0d481e9072e095413c82c100e2232415988ca85830e141c3838b11e223bc159c59b016e12a47af4279870e0e2c6af84a91ab5095646089db11d20bbc4ef41e98a8a14cc2a083850a760e1c1c588e513aa22fc4e989cd00e2166c51080b68353151429985410a760e240d4839711ca275445f89d3035f01c42cd8d6283530e141c3838917cd065e03881b31ad60bfc18882c082d3100c4f740fd800603f44f48143880a233c20183f70286125451e40fd800603f447589e7032e23140d4895107f626e405d85f302d106a60cb88c50e6a0e1c1c4838b041601544dc835702e6141c3ed87dd10ae101c4f285c5035227640ab84dd096e261425c8721168e066c2498673139d06a626685d7218d065e17e816702d217144f283f9137217cc4a8805506ae0c4403890f082e70c440d741698e6a06ac17e8663070e0e241c5816913b2137425c84b70272066c39086b509260bb44e741698e6a06ac17e8663070e0e2c28186bb027e063c7f4883d12de19cc0d44167816a02cc2cb4143842600742998541002a01fc20485e50213034c58d40fd82b6008c00a80fd080a02ba07ec5330a8203f420185e481fb0e141c484e907b901461c4838b02d1013e1b5805512860c64192895f124607747da400380a203f402780030286042402a80a109a61ce40d8904d10521f3c0b389df129e065c07d81e902e6260a0f4c4d30e7206c4826882d10c21f0414481e912da1e347da8a0b07620ae410782df064a24c20f4c31905860b7a0cbc4d30e7206c4826882b0d9620b414483870716065c4c181e90266457408a82b683d30bfc18587d312d9065e1a8903282cf134c39c81b1209a20ac3658385070e0e241c5815709ba11bc25c84b701f604e40c8819b0e421c5c0b3849306a226041bc82ff22b9042626987390362413441586cb070a0e241c588170622277c0ab84dd131604242374143827e1aec269873903624134415885706b218dc0ba4141870e0e2c4b287b5136503de1c3838b01ed0376459811705e625ca028c0fd009e134c39c81b1209a20ac365800301ba23a435d8051112a134c0d8814106ae028484a81968283134c39c81b1209a20ac42b86f5080e175c47740dd870a0e241c5815709ba236c2378351027a03ec0b3405189a61ce40d8904d10561b2c09f86c4809f000c1c2838b009e0504468404f80060e141c5804f0282245a027c04f051220b47e7404f81fa000c1c283870716013c3da8051028214444858117151a01ac252821280a30bfc18880a1200e014456a889880a30bfc44d82ad1229013e02782ff061605ac80388fc809f06dc39c83850716014423784c1209a20b4430804f141613dc47e405181f6042c099811511f9013e0db87390a020dec1c2838b0f82013c06e8143022a19d430883b11f6a04cc34781cd01be153c107857700a203ec0178fdd08de1de42608fc30f6e20dc8268b2d03d220a42f78b4682870e141c588fd0283042c27b846e81bb18ac320868e809f1f040db8385070e0e2c0278133022a23f4085806d9bfe0ea4703404f836e1ce4280843106f60e141c580fb005e11bc260904d105220d402780dd020e1de43db814104aa05140a181e9111601b43ac41e98cea18444fd868e82830dec1c4838b02ae138447f888711fa05048a98fb4809f2074260802f08620e241c5902b04aa055c27088ff04b223f45a386930c2222cc7da82790ae2037c027820f03d2041c3be87ac84ab0e141c3838b12da0ec41d583ad1e6103f612a851911e606dc4f8873f04aa1304826882d10c21f04144800308620e141c3838b056603ec07e8e87079a11cc3da89750616184450583b10b32047c31483ab075a1934798842710a50f3628884a4856706dc39f84c1209a20b414480a5026604c417f806b07da084a12ac8f3014a27c40db80030a220e141c3838b08ce11bc07d8fcf105a0a24099830b08b625d2052c3870716045c08a82b2800718fc00188f313e202947e7882d10c2047c17f8311200e0282052c00313e21cfc47981b70c7e14cc0118541123202942608459209a20b4430811f06220c4c02a80a1127609144cf86df0bc9029639f81b70a020e1c1c580a500aa02844ae836104aa219408f8313061624ec4ba87b513ae045c7e78829079a059405880b30176233c4df8faf1ffd0f361b089e1079a12e47ff8139119e02cc3b4425590623f3a08fc73f070e0e2c08f40a58e7e06dc1c3838b0622029408fc68f08ae02b633a82b2814b219443388310fc6239c1b7811f06922632001c431014a02b412a800285af166c4b842b1870e0e2c49f87b51299096e1c3838b125e1ed44904259870e0e2c339867512c1000e31f80030e721444280838707120e2c269865b11a2245c0ab84b9096e06dc47f81390336067439086b50e460d741fa8493120e242c08b867304a623e402a8ae50622446a129c5f31721000e39c80230a820e241c5825900aa091400183590e120b5c46885d502ae06dc487904d0d76094a001c38507120e2c23a86b50d761adc25b89df121e23a43b280fd1e123c5c78d8003083509661c4838b037a0d5481d8a89105620d435a86bb10ae1f8c25b846311d1095631f84c108b2096c011854100aa09144cf83db04b20952056c0a50c7e13dc056425b837a))) (q (q (ReplayFast.packedGroup 6 0x4cc05580e30262101c7e7882d10c20e1c1c587b50e7e0e140b381150616055407d86750d1e18fc224416780e222a2098c003009e02e41c3838b02661ed405580e31f7e101c1fc88a90e7e0e141c4896509ea17841ee80b5013e453a071c003009e02e41c3838b02661ed40558407112a050c46c813111a6038c2c682210c2a05aa098c5a106120882071c0ab00061d242f0813081570e1c1c581330f6a013c05c873f00060bc40b380a10e9a05fc20580e30316070c416886102b218fc381838707120e2c39087230155070e7e7865f1129062e3a687d081c7152429983870712064c0ca80e307e905fe1f6816785e20e1c1c581330f6a013c05c836b02d60e1c1c587b50e7e0e14162882d10c2056431f846f01f6059c46c8f2f11dd059e0de838707161ed439f8d09021e045424982d70cda078a0acc68f0d2219d416b4155836e3422099c04f00060e141c584a509ea28d2027c4030a8214ec02780030a6615143a584eb024e23944e9859b0266007400a88cc8267000c3a584eb024e2f8c1ab8405071222fc0f480711ac5049e1c3838b092a1e3c29040b9809e000c1c3838b02fa273c3da896f11d60c2c09380b9147e279417989111bda23ac0d5838707161ed44b7811500060e1409980fb0cce112205cc0b9036a04e684a80a0817310044dc830b022a0d5c4ec85030cc604e43de8fb503b640dc4a880bb0ed204fc0a289110172261209cc7db027226140aa82f31221055684a80a10692055209cc13912224254050835302a904e627c82ee824f23ac1c3838b0f6a25bc185811506ae276446281b3024e1e046394127918a059c28186630f7a1da40938c0f028a0ae47ac89848263012c30f40f390521fec416881503de0e5c0c583e881830e1c1c480c0809f11cc0018667009e000c1c2838b09ea1294233404f88e6013c00184eb0385027639f88e6809f0bf40018357070a0e2c08b8667009e243c0d5809d0f0220a4098846f01f603cc099413186ae1304275851713b10276408809c81e70c4c18883b1126102760018357009e199c08b8473013a04c44ec409d86ae2cf41fb89b6809f000c333811705fa19cc282838707120f6c04e80f30566013c1ad8741062243c409a89f70f020a243de81270e9613ac16487030d6a1b3c41d81390ed202c41f383f512fa0d244834139827e04e2027c2b3022e02840278781026a0bfc3c1404f81421d341b180550566199c08b850508e60d5c013801d00460e141c587bd009e049e4888663118a04fc0b3876881e702741ed8003079a0fb408b86730a0a1b6c218837b06b61d040da81351faa27dc7ec87810512153c2ba881101e610442478853108e3f0c2cd85a1074e049c29588910812224a093c01d070a00541c486c31076170c2f78d4f1da644b404182231cfd02761ed82fd0ce6000c17587810f0e2044432809d024e0f341f687412261049e408809d0ce6049c3a083112261049e15987bd0cce045c282847306ae009c00e8023070a0e2c02a80a106c61d3422b804f8a1213ac0e38e7908de1c0c18c86cf02fe05640278127028a426a175c3db0006199c08b82fd070a0e2c21382b308360154050845709d639e423782ff05d5115e462895100de24cc192889b0542279220dc667070a0e2c188841a884f000c3338117070a0e2c1e683ed08372a6407d844887db000c1f1cff901410f6e0018667022e11cc2888131894a04c21e6c2ff0622155c0504131836e0e141c582131d0e119c03580fb098204c42c28516827304e40a288ff202e32c415c861111f90ec630a80a086af137c4d442fd80060bce27c83850716199c3f841c39352007400a8405080601fc5f181a903850bc627a800285df1d24367908c85bf25544b8887913750ace0d581b3113102b61c3838b0ce602b212ac389071620e45a386bb0c5d050e2a285330a8214ec1c3838b0ce619d447287b511b104960118015024903f62f990a281cf05f433185c50b360f22001c00301ce279c07e89110286279408589e90e6a0e141c584f70e3e11bc31f8196835f02843aa8ff6832f279c0be88eb05fa0e1c1c58407118a12940d980710f6a3f54185896e828718240a1417d870e0e2c339867505e1050e00180e701fa244408589e50b8a27a44f387350cc60e141c3838b0b3613dc38f814d08de12944ec863f0f6a140c35d83c90cea25ba073c40501fa007400a807f042612540d780e711a22264485819707ee241a073c01d002a01fc10984950286100c0be83850716136c08584ed04aa11bc07381c303660fdc45c41c387ee23820d7c01d002a01fc1098495028603f4201817d08620e141c5852711e2245c465810b0366039c237417d8e6e1cd44f640e789b609541c383890386067407385e707ea26ec47088b9136626f42f5859b00e225247ec831100a9039e26d82df01ce0bb412a863f02fa0acc0d783c905de166c46442ef81660bbc1058055056a26ea177c59b12a90ace46589bd01660f8a0bec4db05be070c09c80e705da0acc0be809f035e23c44ea88cb022e01c43b48771019906be00e801500fe2f8c2a285330a8214ec1c4867311ca22fc4e981e9035d070e0e1817881cf0d6c1ae836100aa0284073894285db141428189cc85bf1ad435e86bb0d7e421402888c113b6277c4b682c18b361eca159c4db04aa070c0bc81391fd6) (ReplayFast.packedGroup 6 0x4346fe40958f560254202809d01bb000c00e8015094612ba04ec095013a03742018be309de0514281804f070e0e2c23987b501ea03dc098c04f000622ec4e3896902531cf416040f7803a005403f83df06ba04c44648a4101ee45042cd80a10cea0d1c0944131816a06cc038812712e2045418590af18e5049e1c283870716166c05b8d570866359a07ac8ef055a225206ec095080a03741fb804f0006241c45c91330806128c47089bb08e61cf42cd87b30281037604e8095009e000c00e8385070e03744d884cb09de100c4dd8be30b3602dc7a790c3144503761fb8094813f013c0018387071604c204ec04f013a276c39e8003138602541c3838b080a13bc1fb88c117c626dc2cd859f072e27343da896d0f6623a204ec403012b027c04a809d080e230204ec2a900aa0a4c4a74095813e0cb400180230a82178407a8095080e0aa446240958bc2000c04a80dd009e000c484809d10561b2c41487cf098e0cb40938349206a32e476680fb05fe0ae416d41278006008c2a080f580aa0924253899e81bb13ec50140958bc20cb400180230a82130c04a84fb048e1fdc51340958986013c316873f07f2178436385030e920d741c3838b01ba0964483890b0f6a23f407a805511f217cc04a40f58e7e40ec416882910c220e46cc85e706f9037626181450d8e013c04e882910561f3c36580dd00aa0d24291824f066d0376261804f0c5a0fe42f0832d00461504124899f01ba02841a48cb9060a101c158829d01ed03760d8804f0e7e0514363850306ba037484a80f481bb013c04e883503620514281812712920ac405a80dc824f013c39f835d00060e1c1c580b302ca043c09381410be604ec33690d0824f027441a81b10e7e0514281835d0cea22cc09d85f311c103d645c88a501ee02ec2f98fe91129027e0278003070e0e241c58a3f013e271c4f289db0c5a130c4e987b512e203d42f3812700aa25542f989bb07ea0684253848c824f0c141a38cb881eb0e1c1c5862d13a61ed44b886750d8e140426180e386ba025204fca3f0006038c4e189d9013e26dc1fd82ad1181027e280835d070e0e2c04f890f036204f47868835055601544a780bb11d231ec45982b681c728fc1ae804f00060e1c1c585030d8e038c0be89c50b8a20f440c80f51372049c4b787b5139e103c1cb8342824f140c51f85c5009e05f441c885f08163cbc1f14121881e19ba07ac3fb118a082c150895081c728fc027800301c603d41fd81210bd217ac4d889490c5a130c02a8141060a40ec416860d153d048651f804f00060e1c1c58121024e04c633986751401049e1ae813b121213ec0bd4121947e038c07a811d809e000c5f184a70426034c58d859b07a607ca07ac6c70a060d740278003117618b426180f70cea03d441c8829104503d62f485eb1172082c45240e3828a1b1c281835d009e000c0dd86851052038c339859301e9038e071804e81eb20e42f485eb086e26c2071c50308fe1a1441a882903760e1c1c580e3023a20e43368493021e1e5405980b501e904762f485eb01eb050410582b081c71a1441486751072179c2f485eb01c60ad402a40e38d0a20d40dd8387071225241fa80b101bb22cc46b40cd8bd217cc4aa40ab870e0e2c3398675056d013e0558959009e0a544f640ab809e27b41558054813f0aac380404f809e279c00189c907120e2c04f81570f56262c4f887390156139448b81b11e1a0d4409e882901ea05d43e782808157013c4f3809f0f5627c400189c9099e28ba04fc9df013e013c4f380ab000627242618a2e813f02ac02789e7000627244ef84c307f226f41c283890bc20f74203809f119602d40dd8515105e0484066807111e102ae02789e7000627244ef84c307f226f42808387071602ac27d8917036204fc0718829106a047402a895906c202ec47880dd0ed1047620382a91195038e027851513cd02ae02789e7000627244ef84c307f226f42a285330cd627c427e86bb080e232c055852913aa20b4414840f102a2074259818708f502ae1c3838b0f6a013c4f380031392130c05583b7009e02e600184a68157013c4f3897301f623c459d908b02d5013e2018003139215142998be3009e19ac4f880ab13be136c48b84d509ae009c1c28015070e02f4086843c8157013c4f885450a66000c3358be3139200741c283870716132447880ab017a10f420290c320ca232a055c01d002a14744668212809f0fdc4de84ef02462f8c4f6848b003a00541c3838b080a013c03f89730f6a06a2027c8f1003a0e1400a8387080a232c03f8071009e35546af83a71add013e20288cb036602d408a835f0246277c28180031392132c48b88af131605142fe876909521e048398a1a8007013c001805512b202e414988ca800702ac02780b91196000c4de820b053a2562001c04f0172232c05a800301c6279a001c04f0172232c478800306ae277c00e8015070e0e243a584eb024e275403f8071072e09e46ac40e386b60dac02788f100060d5c4ef838707161d14660816b0f6a0bcc4ea8335122d02e6027840513ce02e44ac805506d6047466080e310d1047602780b912b202ac02a40e3809e02e44ac805506d6000c0b581ed01da27d205cc0b90522028205cc0030e9a04740278939053642544f640ab809e000c1a982f3122d013e02780b90006)) (q (ReplayFast.packedGroup 6 0x272c39a89c5098a208c41486bb013e031441c882b0d9620742a285330cd6056c7e984fd016903161ad83610b7502d6001838b071202044bf815713860ed4262888f009e0dec1c283870be20f842f98f351ede252c321864100aa20dc1f887e71fbd02ce1b08252814b19d405a409d870a0e241c58f3d1eea10e47be409587123df428e8f788103020400183870716029c20187b5080a025409888e2812b0254040809d09e210141c3838b014e1ed420185450a820cb426d86d90a12013c05287350d7a0d7432280b300aa02841b1875707ee2f8c52080cd018a1cc433680dd05fe39e206ec15910ca217c3c38839031a1a1c09b40b38d7a0dac1a5816d016606e40da88948167191439a836f0fde1f7c264886101563f6a04ec04f014a1cd404e80031212096405980a10696234418881b50f323f6a059c003004e0054086809d06d6015447c80031212151429980950cd6013c00e83850a760e2c46880b311fa07ec1858dd90a9a077419288f4816702742a28533000602543358909076e0e1c1c587b509450206040809d009e02944888003121203dc02a8023065a150412486450a8a14cc04a866b004e0e1400a838b01663ac4754843b021a3792059c09d009e02944888003121203dc02a823711f1020605280030166053404089c513b2132407a4081816602740018793029a013c05287350d7a15142998003012a19ac19680270046150432284cf01ee037402a82d104923b2c75c832f010102d61858a748167130402780a50e6a1af41ae800309ca0374059809f138a25a428080b48167130427280b3009e029432280f501c605240a140e38982048428087350d7a038a090c0f7014201542608735070e0e241c585e7024203341fa81a10a26124c416871910c23f6c17f8ff6819b033420a8948824303dc84580a08103020437940f78d7a06f42dc40f5814a013c32287350d7a15142998003012a19ac1c28387071605f44ec8503028a03d425a80e713ca0fe44dc80f707c2065c42540f78e6a1af41ae883b107221844368fdb16fe0bfc0d740e78c8a1cd407340f582fa1cd435e835d104220743ec886110da20f47ed8b7f0b8a0bfc050889b13c902ce06e80a5009e03d405989cf02fa27644b781211002204a059c0a5009e037407a86450a8a14cc2a0853b0166052447240f585da013c05287350d7a0d74001809f138a25a405ac0f513622ecc3f0883d0be6252c02a834b0169037602780a50e6a1af41ae8003070e0e2c3da82ed01ba027c4e289c3028a03d44d88bb30faa1f8441e85f3129601541a587e5061e0cdc17f892b046a42a207ac20b07f60fe44a588bb138e1a142f5900081bb0e1c1c587b505da013c05287350d7a15142998003012a19ac1ae83890c8a03744e7817d13b2204c20787d91eee3d8441e83e10b8a26e41fc89e481bb02940278645070e0e2c3da82e70e6a1af405989cd028a0d3c19c86f3037a21b402a87cf20f20ac2059c04f0c5a02940278645029223a2052c09d012a013c00183870716272c48c80a50f6a275c05389e90c5a287c4f040a7880a0372052c04f06ba025404e8919014e25d405989e909b62784052832d0806101414388ce814b140c056820b07fa25744f7813f0e7a21f43c488f307fe02941858687119d02ce07a8095013a2464053804f015a000c4e5835d0a021cfc07b89e10986208c4148839026626fc10580b2826717cc4ae834700a903d604a809d1232287c07a40f7812a027450f891881eb02544ba809d1232013c07b89e913c203d4099895d027604fe2f985eb137e0ff44f7413b828a140c05380ad06ba21f43eb9078826702b41058055137e0c1409987db06de06d447941338a06029c1ae88390bd205a207bc09513c2140c4ba809d1232029c02780ad0006272c1ae873f0986208c4148835107202cc3f18055016b0c143f240b3816a2572053c38907161ad4363912713c102762a2853300060254335832d06ba013c01380230a8204f404e89cb014e02cc4f4873f0362413441488350fc603dc0998055049204ec168813f205e23ca09fc38507160ccc1988e8f1d2610e4748413b813a025409980a1009e02cc4f481b10e7e0d7400189cb014e413441488350fc603dc35a838907161b1c4f084bf03223bea099c095013a02cc4f4800313963a0447940f78f9e1cfc28080ad027a0d7441c80b512ba01541a487e5060a0cdc17f830f12ea08d4854893a816b17cc2f589bf07f227ba059c04f012a027405a80b301eb1cf40b440b587120e2c35a86c71b2e2782059c095013a02cc1fb89be8167025404e8169012a02740598405119d02ce283804f012a0274056835d0bd204f40d680b51fd6029447940a7815a0e1c1c4838b0982132c26889e113d212e425b83f70806066c39086b5137e27bc24985070bd21cf44eb80a7107902760ad835d009e000c1c3838907161af439a809d098218ec26684d5080a100c4e1809f1176271c25c84b707ee066c0ce8721136221dc50984930a0e20f46e489c0813b027400188e3013a027c1a8804f0e6a1af409e835d000606ac50380f5129603dc4d8813307f602cc45d413391060fdc4e240f78a0e094a07ac003140e06ac027820b00aa26c41888cb902e6141c4e287e1031e10142b9409d86a2013c0ad85450a66000c04a866b004e0e1400a838b0c8a) (ReplayFast.packedGroup 6 0x27e03888a0812b01b402a830d05522282036c2ff00da01541818055013e007400a807f03da08aa036c01d002a01fc04a806c814b44840f34095804600dc2a082490426000c35385af0a6615047d2861520821794092406d803a005403f8664806f00dc181809500da027e15488a880db0254036409d880e25c204ac09505fe00dc0da830d013a020600182c30c6a07b4040409d80060bfc161867f030a0e2c1c481571262228449d86bb080a24cc26282dd06aa18fc5444095855200da040c1e50336008c2a08245067901b601b8303080e0aac4b840518cfe0bea027c689000500de17f80a10642000e0288037000617845f1804f0426034c1c283870eba11b41308e44809f013c05c4003809e000c2538109042501460278003003a005425384ae809f00dc0408003004e007400a804f11c6236c0288095080a13bc201810d11a22f8c265807f1446285a027c405006e13bc20180a7003a005403f806d070e0e2c3da80370246013c001802717c604c404f8095021a027408080a513b6232426580711a4902961c283870b3602dc2198e04813f02040278989013e22c2036c0370102013c001801d002a1014277840317c601fc03688af12fe262445888db013f01c4093406d814e007400a8037080a01fc2018be309de0e1c1c587b50102013c0018027070a043404e806d11c6014447784cb016d02760138015021a0eba036c131070a0e1c1c58a1b020201b204ac6cf0e9613cc4554037814a00dc4f4804f070e0e2c05384030f6a23cc20289ef12ea04a44674037806e020404e80ad09aa033404a809d080602ac04f8081009e0e1c1c589db014e17a43da8051134625b2056c09d006e013c32280bc812b013c04f85070e6a1aec2a28533000619ac01b8645013a132407180ab0d8221b406e809507c220e433a80ad1f1e02d407240ad809e151429980030cd600dc322809d099202ac1e982ca813b02ac01b804f0c8a1cd4052809f0a0e151429980030cd602041c3838907162614331817d02ae276426486c1015a21b412a83e1013a0f4c7c040ab814a00dc040838907160314264862f018a00dc26486e109aa013c3228735013e141c2a28533000619ac040840317c6033405589db0bd2166c68583c8819b0e241c5815709b623fa062c037009e191406280cd017b151429980030cd600741c28015070e100c2028be300fe02f428e821281cb013c1c4838b080614745f182d70cad038e67d851d1a0903761c283870716212c28e8f6e819b00dc02786450e6a029404f850701020e241c589850cc605f40ab89d90d761bcc439886d10c209547ed85f312a2015418888ea818b00dc02786450e6a029404f85070a8a14cc001866b0dc6031406680e7032e2792066c5450a66000c3358037009e19140628037009e19142a28533000619ac1c283870a3a033205ac38707161ed405a40cd88062f8c05e40b58006128a056cf6f07a63dca052c5450a66000c3358511009e1cfc05680b5006e133c411882b10ae0294066838707161ed4001870f0de61bc425080c4819b0e1c1c580a50f6a013c01b80b5099e208c4168861015a1cfc28885450a66000c33583850d1a163425080dc814b013c01b80b5010203344af80a511b503360278037016a133c411882d10c220c439f809f0a0e0204066835f0cea02947ed830500aa038c41e86bb00a1038e2f988d6819b0e2c1c4815712da151429980030cd602b4027873f016a00dc26788231056215c36086bb0de6031428884a6816b02b4027803707160e24040898d02ae27842618823105a218408f8511070e03344ba87b501c502b602780370c8a0e2c1c48081131a055c4f084c3104620b41448511070e02d420388cf01c61ed44ba80ad0d1631cc47940e3813e00dc2a28533000619ac1c283870716275c24e8397109502b60568221019b0c2c47940b5806e144404f83df13de0474205409f806e013c04f8645019a26fa04fc0b5013e00dc2a28533000619ac1c283f901722f8c06ec4e31e990336105895d07f60fe446782a113dd03161368e68816b027c01b8081009e0e241c589bf12fa26e439a81570a02133c41189b7105a20a441588310d762054430881d10ae1b0405a81410ce6103c23e8187205502d639a835f0cea1a3441e8fdb0c160bfc18289bb1136028204fc0370a8a14cc001866b0102013c1c4838b08060fdc4dd8be3137e25f42cd864502ae3e4c4db851d0cad00de00180371362082c1fd83f9129622ec15089c6806f00dc0018403080a283201bc00313960e242a285330cd60e144e280b51212280c01b809f1e823c141e986eb1e7d027e01b804f0006272c1c58389010225fc0ab89c3138a131441188290ff6207425a818907d21aec25880e50a061cd404f80c5107217c42f6882d10c2223c1bd80cd0c8619043cb880b01e61062066c04f0006272c39a809f0e0900de00189c5016a242402789cb07160e24040897f02ae270c26288230a061cd441486bb013e031441c85f31296015450185e9138e17c42f6882b10ae223c2a285330cd60dec1c383e107ca037406680371c160e4c7b44037809e1cd4001888f06f6190c32088370fce0e3c01b8033229e101c45d40dd870a0e1c79d8f0307a61bac79c40cd819a0d5416c40cd8c86190464740b580060e2c1c4808112fe055c4e18503009e)))) (q (q (ReplayFast.packedGroup 6 0x13e0278037118a22a439c8ab7112901b6001806d00e219744ae89ef080e0a4c467407180da009c00180510652013c039895d13de25d43a780710ee626fc43c89d680e7000c0288329004e01b4027874707861dcc039895513a60b7c06080aa80e7000c0288329004e1d1c3b983b1006e000c0288329004e007405c804f00da21bc1488409127e25344a8811b22ae235a038c4010bf2065462e886f014101b600e80270006014419480370d060e2c03880731de601b44fe8f0100ea111a036c00300a20ca401b8027071201cc777838b1de601b434f865d13de278482184a907a63bfa03ac1fd006e216c3d1912b1c7101ce03983a7003901ce00e80270006014419481fd006e1a0c1c3838b1dce3b842a880730cba3ba4313864910aa1d7c2d18387006e0e2c77084390b2238d2039c387006e0e2c001805106523b841c48edf004e27bc4f0874f208612a41e98ee480e30154011854107120e2c0ab82470f5627bc82a82a9119d007600e807100e627bc038801d00aa082c01b8387070a000c02883291da201cc1aa89bb012a0e5c4f28a3113a501ce02a80370552101c20188c5164e233a038c037070e0e14001805106523b440138edb0aea0e2c76a81fd0d061b6c32e8edd0c4e153c4218648803b000c0288329009e007429d81fb045a009e00180510652013c01b801d004615041c2853b070e16bc0388ed1004e271c24b89d3072e26ec105895503f639dc12282771d2d009e1c2800300a20ca401b838b00e23b5403686a11dba16bc218854d092210d40018027002a23bc086807313ca28c426d85ce80e3000c028806d0d420ca403882dc80e7013c4b88037167501c600180510b5e013c4b8806d006e0ae403889c7092e126c4e989e511de19dc85981b70f8620643c39067075201d2038c00300a216bc03686990d4200dc1c28387071610c42488fa900e228c424989e511de043c1f5407187160e2402780270a8a0b440ab82b912e200dc4e985cf0cee046c53e406d80a207f4027803700061a0c2a28027070a0e241c5831b00e20b440ab832900da3bc471b8ed70b5e157c01e81d913a6173c4ed879f0862198420888470c963bf2038c0030d0607841098051006e0e141c38ebf1d863b1411483a71d9101b601b8003070a0e1c194876280a3007400a8083009e0144038807300da007429d81f90a6602b2036c01d0a7607e403688a905460202036c0030e9e007429d81f9006e40dc04f80a1052e24fc20489510e8a2adc036409fa286000a040c0370006015405088a503ba408c1938d3280eb00dc8484073854a01c6028804f126e248403888a1006e000c46981150d0e06cc144882d00e624cc51883fd125e12b41f94073806e14443ff91570a2a24ec05084c1209226a451d88f480e310244698115006e24cc8ab813880a3014420388ef00ea24da027c003063a013a028c05100e6234a028c075013d013e0278051126e23bc01b801d0a660e1429d8015070e020c2da8075017a34f2028c04f014e000c1c3838b0f6a101c0408051207a082c038407380e62252040c1a10bf20e1c1c587b500e3408c01b83870102234c45084ad00e1020601b8387055e22fc44a8081117102761d48bf8810301d4062404f814e0274001867f070e0e2c3da804f016e02042048c3c8103000c33f907b10dd01c60388d3e809f029c04e838707161ed400e801511de013c071807e809f013c04089e4809f037402788c88103029c01b8cc1068e02044c4404f870e0e2c3da89d3013a00dc0018027070a005424d83ff138e26ec02783970b9e033476840e393a6045c0da803700060e1c1c4838b00d604d43c0881101c6279424d83ff13760e5c6838ee10e1a173c81f815709b6048c23c40e3806e455a06ec8ef013a0e1c1c587b5006e000c0138385002a126c4e3804f00e2173c69e80cd89b610ec219810d1bd503161cb8d3e817b34fc1d38d46817300dc1c383a9075a3b9a053c00301421d4c02a80a7207a203c02840a780aa000c0508273014e000c2d7895501570a4c46440a78466000c050801d002a1494139807e813b00dc01185411c6e027402a82450eb5027604e88ef070e0e2c3da89d3022e084c0358037000619fc0da81350512029c3ef8989068e0ecc42e89ee814f00dc001868303c20b0c75f409d8426000c00e80150646020a04ac0371981013e01b8385070e0e2c7708ed50752350201bc03705fe000c027805501421d4c2b588950526235a027c04f006e0aa444a406d91a60a5c46b404f806e0aac20388ee806f01b4202806d006e0bfc0554037812a084c03682ff00060e1c1c5809d0f6a19fc24f8661009e028401b830d13ca02dc4994037836e0274173809500da00dc17f80230a8202841868745014e24dc12d8401202a03f448e824720a9029e0db800304260e1c1c587b5093e198433f80b7070e0e2c3da89d30e8a08ac0f680a6816f1d3c2d786ae813b01b405b80a10606027205bc06d05fe013a05ac2730141029e4aa80fd07f626ea04ac06d05fe000c34480a1060600dc04a80a68157000c34482ab0141029e00a801d0106008c2a0824700061a2405082ab052225c48548954812b101c036c01d0a6614ec00a807f00da025481e80a7061a0c1c05080ab015b16d410340ab85fe000c3a78379032601444548299127d029e45082931239) (q (ReplayFast.packedGroup 6 0xb407d883308de043e55a8c4881f309845e840f781f203da086c203223103e6395871d20fd03de07c800b04120694395828b020203c426087250e3a143c1eb86ff01ee319430786e9168a08bc62c80d31012115207bc1a50e560a2c080810900160f5c284850f0816034c13180f7180d04261e88851001613040cc819f021200b40af80fb02ee09841e784c10e4a1c7437f8c650c1e1ba4582410989821c940d2871d0a1214340cc850f079e102c37f8c2501b2183c374912517b22f1c1cb8c188203319c130824b184e322c13190d31a1d03de1d68cd081cb154401d838e8183030413180e521a633e207ac6b9180604bc61d40f3a23e079a078cabf18b2097c65b40e9875a002a073c55b208a325a072cc1f04c23162071c6e901bb1bb465f40cf8e4a1c740a3404981ba033c65d8049172a3192067cbc904de033a06ecc25181a307412b84a91795033e62a84a918ad033667184a919d503260b08cb4818b11c44868466818332141258c58817b153c2a98c6681732ad464840b786ca14243a586cf014d02d62ed85df00dd02c6070843b083102b62ad843f0dd24364427409b8136174c122400783b616242c0810280030004003810480e3004c1b2809f00e2034406782c705b60d0439280e8815716040e785630d3a1a5c31885d100dd029e2c186808007000c32c40a3800619e2050c00301e1027e0018152812b000c5e7408f8006054203ec003200901ee001886280eb000c7aa407380061b22038c0031f7100a6001802880df000c2a540318062439202dc1b109b101562198316806f158c2bd40258d9a2dba010c55b11b9006e2a987a68027016c01282950026074c0e880732052006c7fc80708037101c009c01b068e00dc03980210e92004c02a89970bc2139a02ac0370042100c4cd801300e607442f084fb0e0e1c24333807c8037074c0e88073205222b400d8977053a0092010c01300e6412489c401380260934125806e8027074c0e880732052004c010807512ed00860e981d100e640a40128055052622b2009c07300263fe40e88021069a388c039802505220a5413189a10bc23a8a02acff900e50086009802500420a544894021804a425414889008027074403980250042004c057827100aa225c150891300f617840e8856d1c5d01ee03981d10bc2107a02ac34d00a901d6148802480e7074403981cf011e0f5c03a807303a2025403d8e22812b09dc012408f80aa01ce047803703a607441aa835900e61654480408f804a00dc14889aa80df00940e781d11c4609dc70c4037806e01bc00d9095004a0a3c49a40759ce2386412b8e7c80df416c00d4037852a009200dc06f006e006c0e78013222901be1928037913a009601b81cf03a232cc01b806f004a01d4205407d8986264203ac1cf03a23a2a039c9ab069e25da038c9a1068e261a037c0c90c0a0a32012c037039e07446668b25216a3a2c1428727073601c403984f100362e0439182cf034202c438d8547004a004c3df806f085a01d403f84a31f560f5c03e8535039e14f42da80818d5608aa03ec1d1011d01ce0e883c5078e16aa038c037164a1c9c1cd81d1039e0a140ca819d01621c8c38d8e8b216a33342a380250042150c0388073077e135c25d8521085612640254073806e333459281cf216a0744745828501620654393839b00e206840ce87230a8e009400d8073097a10b403a807d116e231c4538881117901f601b8b2503a2073c142819500e6006c66690b51d161c8c0ce8ce1097a02c4393839b00e2074c1a285e700fa141404081ad012a258c4d7897b136a0d7c33b811b027a132c363870b1fd502562a38025085a0b844b5896709961952040c90505c223ea03ec037199a2c940e790b503a23a2c14280b1032a1c9c1cd807100e61c8c0ce801b0342151c01284bd085a01d415689d080eb1c9c888407387aa07441e985aa80e31c6c3d7806f8bce006c29a81cf0026126c24a900300fe081c117892d124e0b8448f406d845216d201bc03700b7074402a83d700b6092c03d405b83a201668b58e4a80ab074402780519b02093c711404f849609846cd4037809e25141a38355128200dc4ad404f80de24f446a805112ae0c2c027891b00b2074c29a854303a20c9416e82db113638cc74a805b04ae17947674051809e246c037893d00b2074c01081cf00261d4c195827311463fdc47b80af0146364c6d382e91b49013e46a806f127a0164027894111120c1c036832703fa235402c801b002601c4028909500aa228a038c059039e074412581ff1ce101b60e981cf03a238cc75e8e9500da39d2037c31903a6073c17b82f50e32203a036c23b04720af415d81d703aa077a02dc66706ea1ea202cc04f12820d3c1a6895b209223da02ac07d00de34aa028c91b12ae254c2d9859d1c91013e0e981d1067a0644519833e806f074c0e89028804f1604113901a80471204853401d86820cf42e88c04802b43fc0698fe100b6016424440038046005400182ab016a0072011c015052a0a9c155858e803b005414a82ad05560154452401580da013c038804f006e0e1c00180510652009c00e8023002a232415480a10d2a02bc48a80a31b5a0e9c6d4404f800601441948027003a02e4036840700e602841548403009d01ce36f805080e3014401b800304e610140508b2713c9) (ReplayFast.packedGroup 6 0x1304036846f009a00cc04483a917e10226003809d156a022406f83a917ed0226045808901e210c43bc87e7020a3f7c0978c08811703c42188bf7193604bc23b40898f6e03c4218808900af18a402b8ca881130ea460440578ab63f7c23b87e9061643e201cc1a3000e1ca407884c100da11bc55a82f9009a0dfc218850b0a1e32746198cd31922073406f86290072015c5fd8053025e3fc4082832d0ef21df43ac885901120eec66885cb198a022c0488c170f4a320202bc0df000e3274026802718de15e402b82e908521ee47e2820503d500e6619803918a100ce060803b00662fc2060cc33005e2fea046c0f1086231ac00280e1019101b600486a108a901364388c5310e2330c07884310abe4464003800910e2327c07884c103461434394850b03fa080410b8c7117fa3044013805d05f2404c8a4400980120694395828b01823162021cc5901e21194078843101e63322004c009000e03c438e872903b61604026822700da16c43588a8f00862bea036c61919f2098c62c404d8012001c078871d0e52180480c4043800e066407884c10a12067c285804308ca0f440bb8a71009306940d18199033e03d2021cc0307523322004c56300d9001e02481db0012001c077800b044a1604021806d0b6a186402680070a1a143c02483a50086337c2ae81db01de002c046868301e210c42858cdd0dd2031442288470c8e03743138c932276335a062c0c5000e14342878049074a010c66f8cdd0dd2076c077800b0b020894004806d0b6a1824026855d0bb204842df8cd4818b001c286850f00920e9466e804319be013400480f10982330c062803d0c4202b2036c0f1098214c4036408d80920894021800901e2130480c88c300db1594062400780120124078806d011a001c0678cfd079e1ba467c40cf81e2012400380090a1a143c1d284c108e2031457c85310da20e8a003c1db0e5e1c9438e8007020619a4871408d8092002438e80f10cc21ca43568581065201b426080cf018a14c47e3808c819f0124004871d01e2198439486ad0b020ca403681cf0e4a0e442da80cf05a6114c046863d0169033e078866101ed01b607884c10332067c06780ff00da03ec0b0817901c501b60048c3b01fe130407880cf0e4a067c08582d3068201b407140ff801232da07bc00901e21304286850b01fe0b8a071c50d0a1e1b5c57e408d8982038c377404d80123162021c1db0e5e1c9438e80070206158c35190e28013012407884c10a121434285808d0012088c021805d15f21294008846f085e14e418e81f8801301240ed8117001603bc04680f101ee112c1d5804d01e210c46048c010a9e189c1e88bef079e0f04603800917fd03de02481db022e002c08c80ee811b076c39787250e3a001c081822510f50126284850d009203dc62c8115011a002c08b8c771992157c078843103fe446208ac049022a03c2046c04901e2023408ac45d02030f3c1e88cf904de307a046c0490436080c284850d011a03de35284a4811b154c078843122323322036c5090a160d341ac808c809303dc0248101022a158407884c1022e031429c83d700d9036626080f1018a18842188cfd1992039c62c406d834a0664203806d01b1045608a85090a1e102a08ac0490c3203da080c3cf009303dc286850f009204043fe8cde8203012408a80f701e2040408f8871186a117c66c412199760f2c641825d1831047e286850f0ffa330a080c04901ee143428781010dd21ff466e4101820215740788431192e1fa4423838d009203dc26080dd023e045c233411f8a1a143c55a87fd192503762ae91588093040408a80f70092037408f811706fe03c426080c50c4204842bc8c7d18de00f405641218aba072407884310242325c668864d10a620dc2df85c1198a32ec64041218aba436208fc0f7022a0404024837f039203c421884c118fe343c66985790846325c3f38117018a188408f41178a12143408b40dd81ee14242868117022a0404024837f039203c421884c1018a188406e84230dd231fc6698579192e1f9c08fc8370b7e170422140dd81ba343a024c0f10092310422f8cf8809303c438e872509821bfc286850b0a1e047c22f844b18861ba402486dd17a5012661c84a9009230da08fc71d0e4a130437f8cfd0a16143c3748c3b08a6047c36e80cd00930f2c024411f8a1a142c5e983c10199040608a80f10862319c6228c651852155408081cb023a047c62a8121070220dc4298ac50d06142428684a518b1047e6328cbb04a2311a08ac11518ce3114632855503960474087811f18aa32ec6238aa118a60dfc2bc87970fd609747ef8c0d0796314208fcc67021e072c6328121023d043e3138629021e315a090c50d0a1e15bc2bc839d18a5047e1c0811d18ce155441b90ee823b16fc2e08c551976311a08ac1150ab215746874115822a098c687411b87a2309a08ac0fb01ee03c426085090a1a0454206811708d5045608a826318f9045607d80f701e21304284850d022a11c408bc6ab094904560ff80f1007207643cf8847022a1ba4678844b19f1045607884310c9a18a413181098a1a142c64c913b19e104063108627121a315a07cc0f101f600e40ec879f108e03e42258c1e81f303c421884c10a1214342359103183903de07884c10e5606941458101021203dc07c8c51181a))) (q (q (ReplayFast.packedGroup 6 0x904038826704be02741b680130166407c030806b219e00fc0a5801d08062f5c0898e6700ea01742528383047a0a4c5af8fbf169101d6163802880c302cc4f580930482301429b826704be318404e8013045634c405c8113025e375c856804502de0074030809100e902e64f5809304ce097c6308193032a01046eb812f022502ce4f580930482301429b900706e2021c8678191001a08ac00e82c303f501c659180710642407a038c26704be31844f580710116399a038c0710465002e102821d1652387c0058d3081570b5444d8a18815302a404ec09d04be093413382651c4238ec8698d7e81532b5451b8301015202aa056c46d140902a656a8a3701522c2c1888a9281532b54589840914d607dc2008301146e0a4459585f3017602a45978c210f6a129c22780ad05c902a639f80a8815b28dc535873f15260c440db8b0b165603f45978c21089a129a055cb13070610242008a9314d60c440db873f16162cac07e8b2e814f02741088205043a087c70c8d2b0016392204ece330496098c1308e951d9e434c6d34091859a08fc014407f808601fa030c06500c2006a047c0d5009901ee2b0807b0b91001600280aa811b00140534015800a0052045c00501d50226002867080eb00143b7406d800a0d9a02dc0050af9015e00290de809b00140474049800a18e2021c0051fd901060028488807b001434d4039800a01d2017c0050da900b60028fcc804f0014398401b800a069a004c005039e1be437d85dd0b1201ba002c0050012006c61282631819006e004826104d23192005c05d044e4182002c00507aa21aa004c00507a621aa003c55115c5001600280f10036119400481030016001c2188027189632742a9810c804f002400d8103000a03c4230800b041a010a00dc0050072142428684a5000e0024005876b01b2040462c4005804e03c4412801b0012002c081820d0ff2001400380f1086214342878049005a332402080e505d21f9c7e1831f226e3362016c009000e1ca40d1810303b60bec228800700121c7439486b30ff2001400d84c10332067c28583d1078205dc60f80cd02be2bfc1858ae080370024005800701e210c4260801b193a1544016847102060434625402d8a1214342528009000e03c438e87290cc21aba00dc009000e03c438e85090a1a1ca40178007034a068c0cc819f0d710016004801b0ff2001407885090a16199c0858a70803700240028103001600b4101855301e210c46368f9f0f42036c3be83bd01190016004800b005a154c07884310982001400d8219007a03ec3bd846f223202e201ec0090ff20024005802d003608640028729000e1c74357855301e210c4284850b2232334c345810b14f62af42638ac280370014004800b005a154c00380f108623274656803d192e1fb43d1821521d500160168007000a0f4460983cf04de32aa002c009009a1fe4078800b005a154c218821900361dec7cf87a10f3e03843be8847000a057c08d80f90d160f6432786e902110136078802d08be0402017c45d229500b6026802f0012002c00380f108622fcc6258c5100ae319c1e8810f181a00b40af8c79134e216202bcd7518b10136004800b005e2fcc89283a718a5010607884c108d22ad464a402f801200bc3fc8509007214342528009005e002c3fc8041017a00e400380f108621424285876b157a2b0c62c8cfd098a111460d40418012002c078810308c2083c02140398012001c078871d0e5243dc357402f8012001c078871d0e5203ec0208039005e442c357402f81f6010401c8ab50332068c003802f0012002c0788431034a1424286819f094a325435c80df020a0eb43be8cc910b2114467e862918f100e600480f1007203a4663845d19d5010603580fb0012002c078840d0072040c10780410952013433080090016142428684a515420eac66c404d801203c40748cc508ba0332020c0070012040c0ed850b04622a1a01cc009000e03c4260871d0a12143439486af094a11aa008c841100a058a004c00901e2004422f845d004f001c172401180223144657826b04da104c60b4011802200e402089e3004e004402b810f0ab60024284850d094a1a0c02680f10862311432585790396043c2ad837f10a6216441b87eb023a008463283d71819015e00480f108c2319a01cc027009a0ea45f940338fce0c2c2fa402781e210c42af91190422004400480f108c2001c656844f1942189c21885090a1a129434180e718950046026800701e21304036846f156a00e40198089007600446568c8d0c5220cc0568c1307ae32aa008c0890076068c0038729156a0be401380f10862015c64d8c7f05d200441c7855f18cd004606f850d0a161f9c7e187b7063e0afc0fe8621002210ba02bc1a3000e1ca455a82f9004e002407884310a1a142c2ad8fdf0fd2211c02b805b01b610bc29c86210a62192c34185b703fa4464624405b81e210c47ef87e9108e1fb43bf855b00761cac0d285090a1a13fc285850f08ee041c095812d02be05740b084a50d06192c327828b0c4a188c37286e900b61e445b280b31781015e7ef87e70f6e037c02b40898346001c3948ab505f2009c0788431185e310c6168c2b0ab60ba40448c9718510226314850d0a161f9c3f48fc30f6e211c18f84290c9607f406d8683118610ba019c03901e2) (ReplayFast.packedGroup 6 0x301429b8e49203e0fe41e88ce91a3d009612682671c5d003e007800b004a434c1ec803300a2093471683ad1a510146007800b004a434c1ec802b0065003e01280d3001d0096007800b004e01441e7802504ca34441d68d82804b0094028c00b00a6099402390b1079e360c80480970132035c00d83a700a23612029c00b008e42c41e78e3d2012025c04c80d700360e9c71f80518ea2121c508404780a209341328d7c801f0f5c0058027001e009413280459a220eb41e78d82804b002c69583ad0069003e005800f0016360412780251c4500ce71e824d1c49009e72482651b19003e1268265004a35f2005c00104be092c1318261001e002c0138ea3197a36f48288c050a6e14bc2e8803d080e16c2013c00b001e00042b08027038a42547fc83770ca61aa42d840278016003c125825f000200cc86983d91d3a009c1148d3907523a8474f86ab0afe4402013c027001d00ce130825f009e42c400b8027045234541e783fb1b5e40441d48db0804f1864589400b801e0984131824b04be00040058ea3197a36f48288c05012614dc29785d1048200f42db85b10452353429b83d10c3a3c2c01783a91e4a3c4c00ec48507f20e72005c00f0002002c30c81108017002c007c26304be003c00e80d3004e3cac6a683d10841009e1eb800e803b003c131824b04be00041eb8ea31e564144602853707a23c2c00e881f0221007680f83ad1a9a0fe41e88ce91e160e9c789400f801e097c1308dbb04be09841318dbd009e42c41e78daf0132025c00b8c15074e0eb46d88d15015a035c00d848707f60e7a007c25f04c2098c6de804f21620f3c6d78dbb00130eb47f18d148003000400e8033001e34ac013804704560f4471e800908021cb438a4009806600040228027001230142e8852f0a6e4144626802d1c89011e0228009004e30142e8905100660004626871301163912022c00f0089009e0078033003a2b540048001199e0f3c71e802700660004007802b9a560eb4724400f803a034c00480010066313400e8013199e360485885cd001e005c04b80990486011c2b0808300562aec36d86cf080a0fec1e780d71c7a006c3a8805d0116022425286fb0906014a02ec53f0129014e72681bf1c85011e0048033199e42c404c80970002313400e8e49008e08b406b83cf003638f4018c3a71c7e00c43a84047801200cc66790e9216100d61e78e3c80670074004800104c600d47d190d320a2301429b852f0ba200cc203802d1e4900ce0198045803a2b541198407162500d6019826104c6007456a8009000236f401a8027804e18641158b12806b0004130803304c636f41e78daf1a2a0eb46dd4033803a034c1308263001200046de90b10b9a003c00b8099048600cc04180350057184c0154035803a098c00082611b7a0024858800f002e00cc04185610b9a090c60a80a715761b3c20283cf07f636bc05680350b4e181c04540358abe424a019c263000209846de8001003a0024858800f002e025c6dd8083045a026460a80d7079e006c6d783a71b6202b4018c58b00cd00a61e78dae803b002400080ab003a08cc1158581004e00c46678c050a5e00cc0048001003a02ac119822b0062009c667809304823014695901f07a2187471e802f075239140148e3e8063009c2c0826304c236f46a68c050a5e00c4019c89b06e61d4c2d84031812609046028027203e0f4430e8f0b005e0ea47928f130053121485340278b02004c85885cd0ac2005c04c824300de3e9c3698340803b02ac0048001014e02740138c4d0052407c01890d320a2301400e8e4b164614dc70c818307a20f541fc8e3d1c8e33a471f80151ba200ec220884f0066044a018c027001200946674029804e00248038fe32162433c6674027801200040538263004e3e8c86983d107aa3c2c794855f002a37ec2209118803b00fc02e801c804f0004004826304c236f4012cfe32161007660280930a6e0074120400980120004711824f1b0209441eb8e4a8017186480f40098002092c027826307ae3a8a000c265049a097c0008d7d04ce0f5c71740018052101c0148ad50002173412190b1002e402486980131626002400586cf0e8e009405180ed004d009629685ad003e08b403681fa80172c4c132825f0bca16b42b482331b1a360c1d3851b1b0900260148ad50002434c8588b13006a17341218099002e402404d8265013a0db412f80310616002c2f2900f0d9e0e64012840500121d4433d8089094a160437e83831b161fcc5bb84c715bd0026005822d1b1a3e9c34580091b2100c65af8295177500a600090b1015600a402285af0061011605580290002173412190b10132012c01580319fc608ca015c0130b4a158430b804900dd00a600085cd21a6099412f809d203e0dcc3c187530bca00c4005c5610ace36343458d908003099c04e836d04be27ac630800b20a230142e8800101562b540548b13161610043a78b2b004e01b433e8b1910f22cba000c9eb012609046028537013a097c133800b06da0184065806b045634c4014800d0056011402381fb1bae394c173812f062a1f343be876d00ee014c0008e590876399c0118e608053099c12f8d3113d600740348e5907a20ea4729401d802600a40fd814f059a0072035c0930482004c01f8079013e01d400e406193d641440498c050ba2)) (q (ReplayFast.packedGroup 6 0x34c008800504ce34c41e88e5307520a7c72c4013853e38fa008c3d70005003e0028e6704ce3912005c005004a0162004c0051bae099c6e840078126002c8564003800e101c0008007017e001466780470b9a004c0018009004e0f3c0088d83001e0eb4688400f800a333c02385cd079e00446c180130002001c05f80030012009c1b480d7074e1d446c280850b0e121c007801a8023001466780470b9a0f3c0098001000e02fc0018009004e0994008802b1c79000e00985c705161c6c391804b0c06000c2d44011800a099466783cf1c7a001c06b8001017e011c1b48013074e00c471f801b010a003e04c809f1005001e0028ccf008e173400083690026001c132800f0ac218642f28009216a102c3a58d890ac2173430c83d30bca00444fc86cf00b600b2008c723006e1c0a007c00704ca00146678d8d008a001400382651b1a333c00083cf1b060e9c3a88d8500be161c86184811aee361c21d80e100760f4c072913d1b15001e0028ccf008e17340008013000e42d470c80110ac218642f2840b079e0f4c007874b1c7a391c0fe80151c7e15fc6318073220208ac3518702802b00146678561008e17342f28d8100020da413a912d0ea21eb43f580211c9a1a8437c8088802300146678015000a392466783cf1c7a0e9c71f805f0002001c85a839f000a333c1e28e411c9236042a88751218612046e88e4301c210ec57187e700220f4c7234007800a011c66780010026001c30c80098ac217340044007800a333c72480071c7e0e9c01a4007800a392466780690b16429c2398007002b00ac01a4007800a333c01a8005199e011c2e68013002a01bc3108751218643046e88e43000e40c40584015800a333c2b385691c9a38f43a890c321823744721841d0bee3f7a002c00104be092c1318261000a36f47518093003a005405f802f206e0a2c611801f0096436c019822b0d563c92019c723002600fc0688079013e02841a0402f802a0074131825f0496001475182611b7a000401780bf06d2157c0698d4d14de0ea47898f250eee01a40118181011e3c747678dfb01c204bc8414015803a098c12f824b000a3a8c1308dbd000200cc73e81ff005e39f485a80151a9a0ea47898f250afe0e84319806700c600340fa840b010e147c02b401586d209d46318f13225a1eb43f583d5002a447479484411bf500ce1b4827d00523534537802f0b02024c1d48f131e4a008c0338f1d008237ec21d80f2805300fc1138b20803b098c12f800504c236f479580290002007485a825f000a098c79582611b7a0f4478583a7075a3c4c6a685bd002e0a2a00ec25f000a098c79582611b7a0074014c029005f0f447854029875a034c6a6401d84c6097c0028f2b04c236f41e88f0b074e0eb47898d4d00d209ea005c093008205c4032804c800b0f5c0028619001617340008005003a030c7e8819d0bf6186c024825f04c236ec1b48013079e0f4c1e280b51b5e36e46d983ad074e34546d880ad0b0e0234240833b1b6a01546d2401d800a186412f82611b76001412f8261079e36bc1d385ff1b61002600485e4800b0f5c0008005017e002c2e68013003a15842f2800901da0a2a004c36904fe1604004401d8002001405f8013003a171c145871b0e46007c025807d0ca216a200ec25f04c236ec002826104be0f3c6d783fb0e5a33ba00bc0c704f500262d880a3007100161eb800b0b9a098412f8001000a00242b085e5001e005c014401980960a2a00bc56104be09846c981ff000242d413a80170456318c6d880a52259005e130825f045234541d48db100a602b2007c01918be1d344ff400984c2097c014825f04c236ec0008005216a002c2e6800f045e102c1d380091b62200c3b38ce9016e1792002c00b0b9a098412f800106d2004c13f80171b76158403d85810bca16c401e808b014600143a386b0802f098412f80290002003c0f8838d0aa60854130825f074e0eb46d88d15015a441c8608d792231003e130825f074e0eb46d880851a29002e12f83d7009d000601782670066002c0078001199e09347178c050a6e14bc8288c610ba200f42db82291a62024c1208017003a0f44729401d8a6e0ea472c801d1ccd00be005800f000200cc6678e4b04a2388c60285370a5e414462685d1007a16dc1148d2b0126090400b802f07a238f2017c537075238fc722801d8c3a00740174033802e18640074017801e002c00080330ac2005c02883d7008d01460888ff9157500ce007800b0002333c028824d04ce38bc630803280a3002c667800f0002313472582511c4600ce8288c050a6e14bc2e8803d0b61005e0078001162608a4005856100a2093400b90d307b234a401983a91c4e014c714401780a209940078001162608a480f800b008e34448588017079e0fec808842480a3003c2b08001162608a40058d2b00a2434c1ec8033075238fc72280538afe2baa028c00b001e000458982291a56407c02390b1002e0f3c1fd8e3d20221c52007c00b001e333c028805304ce0f4483b40538016003c6678e4900a234ac1e883ad1c790146005800f199e014412682671c5e3184049824100a6034c6028537203e0fe41e88b8680a3002c0078ccf189a392c1288e2301260904028805381a600fc86781c1029601fa028c00b001e333c069800b001e333c72582511c46) (ReplayFast.packedGroup 4 0x41b480050006004400580930026001c85a800904ce003c0068d2a801f000400280030022004c003800904ce0f4471e8015216a0ea40078e3f0c6615fc1ce840b00c6126400c4015a16a392401583a7002e38fc2de828a8013000400390b5000600440058013012600141b480091a62003686780170bc63f4413d814b0816003c28f80428013000400280030022002c049801307a2001c0048e53216a0ea40078e590c6615fc808840b00c6019c00681f50a3e015c0574009a0ee33d400b805f0729001e00180110016004c1e8800500020da413e8007001200547258e3d0076006c0148d2b0752003c71f802307de1cb47218e4107be10ec42787e710820ee4373401b800a000c00983d1002a38f4141802a802b004400083690006004c005827d000e00241e8800504ce394c01d8015005234c41d4800f1cb2008c1f790a70e5a398472e843b07f2038423981811c7604bc082877907aa201473584a9082d005600280110006004c1e8828320ed004e0088003000a000405f80d3002640dc145801f00960f4400d82671c7a0054015401b8006000405f80130516007c1e8804b206e034c008800520ee005686d8081001d004e00180d3000a005469583d11c7a0ea400940158006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28756 : (runProg 6 (evenMask 217) (s28756,get4 s28756 0) p28756).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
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
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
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
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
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
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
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
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1031 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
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
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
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
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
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
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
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
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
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
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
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
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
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
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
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
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2539 := (m.upC 48 1 [32, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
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
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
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
  have Z2647 := (m.sepC 51 (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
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
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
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
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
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
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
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
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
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
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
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
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3902 := (m.poolC true [13] [16, 32] 0 1 (by decide))
  have Z3915 := (m.poolC true [22] [16, 32] 1 0 (by decide))
  have Z3922 := (m.poolC true [26] [16, 32] 0 1 (by decide))
  have Z3930 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z3958 := (m.poolC true [47] [16, 32] 0 1 (by decide))
  have Z3962 := (m.poolC true [55] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3981 := (m.poolC true [7, 19] [16] 0 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4001 := (m.poolC true [7, 28] [16] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 28] [32] 0 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4169 := (m.poolC true [13, 44] [16] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4541 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [44, 59] [16] 0 0 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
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
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5934 := (m.poolC false [43] [30, 46] 0 1 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6125 := (m.poolC false [9, 29] [30] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6225 := (m.poolC false [17, 53] [30] 0 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6477 := (m.poolC false [27, 45] [30] 0 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6553 := (m.poolC false [33, 45] [30] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6685 := (m.poolC false [43, 57] [30] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6693 := (m.poolC false [45, 53] [30] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6697 := (m.poolC false [45, 57] [30] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6705 := (m.poolC false [51, 57] [30] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [18, 40, 43] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [20, 40, 43] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [27, 34, 40] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 45] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  intro h22 h24 h36 h44 h76 h82 h88 h90 h94 h100 h102 h104
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u86 := (R u22 Z1076 22)
  have u26 := (R u90 Z1288 90)
  have u38 := (R u102 Z1924 102)
  have u40 := (R u104 Z2030 104)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s28756 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3686,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z972,Z4753,Z972,Z972⟩,⟨(R u104 Z2066 104),Z6008,(R u104 Z2066 104),(R u104 Z2066 104)⟩,⟨(R u127 Z2849 127),(R Z7132 u44 44),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R Z190 u100 100),Z3884,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z1171,(R Z4924 u76 76),Z1171,Z1171⟩,⟨Z2217,Z6312,Z2217,Z2217⟩,⟨(R u127 Z3063 127),Z7356,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z472,Z4146,Z472,Z472⟩,⟨Z1399,Z5187,Z1399,Z1399⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6693,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R Z3225 u94 94),Z7686,(R Z3225 u94 94),(R Z3225 u94 94)⟩⟩,⟨⟨(R u15 Z726 15),Z4492,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5641,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2624 113),(R (R Z6906 u82 82) u94 94),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3432,Z7817,Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3737,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u24 Z989 24),Z4801,(R u24 Z989 24),(R u24 Z989 24)⟩,⟨Z2113,Z6088,Z2113,Z2113⟩,⟨Z2912,(R Z7190 u82 82),Z2912,Z2912⟩⟩,⟨⟨(R u22 Z259 22),Z3984,(R u22 Z259 22),(R u22 Z259 22)⟩,⟨(R u24 Z1192 24),(R Z4997 u76 76),(R u24 Z1192 24),(R u24 Z1192 24)⟩,⟨(R Z2291 u76 76),Z6472,(R Z2291 u76 76),(R Z2291 u76 76)⟩,⟨Z3111,(R (R Z7439 u44 44) u94 94),Z3111,Z3111⟩⟩,⟨⟨(R u79 Z555 79),Z4204,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1427,Z5245,Z1427,Z1427⟩,⟨Z2503,Z6738,Z2503,Z2503⟩,⟨(R u127 Z3253 127),(R (R Z7723 u44 44) u94 94),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z751 79),Z4542,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R Z1814 u100 100),Z5734,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u36 Z2667 36),Z6943,(R u36 Z2667 36),(R u36 Z2667 36)⟩,Z3495⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3794,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1070 u86 86),Z4845,(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2154,Z6164,Z2154,Z2154⟩,⟨Z2966,(R (R Z7240 u82 82) u94 94),Z2966,Z2966⟩⟩,⟨⟨(R u79 Z335 79),Z4032,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R Z1260 u26 26),(R Z5051 u76 76),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2348,(R Z6532 u94 94),Z2348,Z2348⟩,⟨(R u63 Z3137 63),(R (R Z7583 u44 44) u94 94),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u15 Z632 15),Z4322,(R u15 Z632 15),(R u15 Z632 15)⟩,⟨(R Z1496 u94 94),Z5308,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u113 Z2535 113),Z6823,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u63 Z3271 63),Z7747,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u79 Z787 79),Z4652,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u104 (R u102 Z1951 102) 104),Z5828,(R u104 (R u102 Z1951 102) 104),(R u104 (R u102 Z1951 102) 104)⟩,⟨(R u49 Z2707 49),Z6998,(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3575⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3860,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u24 (R u22 Z1088 22) 24),Z4891,(R u24 (R u22 Z1088 22) 24),(R u24 (R u22 Z1088 22) 24)⟩,⟨Z2178,(R Z6226 u82 82),Z2178,Z2178⟩,⟨(R u90 Z3007 90),(R Z7281 u82 82),(R u90 Z3007 90),(R u90 Z3007 90)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4092 u76 76),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u90 (R Z1338 u82 82) 90),Z5122,(R u90 (R Z1338 u82 82) 90),(R u90 (R Z1338 u82 82) 90)⟩,⟨Z2381,Z6608,Z2381,Z2381⟩,⟨Z3185,Z7654,Z3185,Z3185⟩⟩,⟨⟨Z690,Z4428,Z690,Z690⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5463,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2568 113),Z6853,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3323,Z7786,Z3323,Z3323⟩⟩,⟨⟨Z926,Z4708,Z926,Z926⟩,⟨Z1989,Z5870,Z1989,Z1989⟩,⟨(R u102 Z2793 102),(R Z7077 u44 44),(R u102 Z2793 102),(R u102 Z2793 102)⟩,Z3618⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3703,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u24 Z977 24),Z4765,(R u24 Z977 24),(R u24 Z977 24)⟩,⟨(R u104 Z2076 104),Z6028,(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨Z2859,Z7141,Z2859,Z2859⟩⟩,⟨⟨Z194,Z3915,Z194,Z194⟩,⟨(R Z1179 u88 88),(R Z4933 u76 76),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2230,Z6344,Z2230,Z2230⟩,⟨Z3082,(R Z7383 u44 44),Z3082,Z3082⟩⟩,⟨⟨(R Z485 u26 26),Z4164,(R Z485 u26 26),(R Z485 u26 26)⟩,⟨Z1403,Z5210,Z1403,Z1403⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6704,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R Z3229 u94 94),(R Z7693 u94 94),(R Z3229 u94 94),(R Z3229 u94 94)⟩⟩,⟨⟨(R u15 Z732 15),Z4504,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5651,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2635 113),(R (R Z6912 u44 44) u82 82),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3439,Z7837,Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3758,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1016,Z4809,Z1016,Z1016⟩,⟨Z2131,(R Z6104 u82 82),Z2131,Z2131⟩,⟨(R u49 Z2921 49),(R (R Z7197 u44 44) u82 82),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z284,Z4000,Z284,Z284⟩,⟨(R u24 (R u22 Z1196 22) 24),(R Z5007 u76 76),(R u24 (R u22 Z1196 22) 24),(R u24 (R u22 Z1196 22) 24)⟩,⟨Z2300,Z6484,Z2300,Z2300⟩,⟨Z3115,Z7452,Z3115,Z3115⟩⟩,⟨⟨Z567,Z4224,Z567,Z567⟩,⟨(R u90 Z1435 90),Z5256,(R u90 Z1435 90),(R u90 Z1435 90)⟩,⟨(R u49 Z2518 49),(R Z6749 u82 82),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3258 127),(R Z7728 u94 94),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z758,Z4548,Z758,Z758⟩,⟨(R u36 Z1822 36),Z5740,(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨Z2684,Z6973,Z2684,Z2684⟩,Z3501⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3826,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1075,Z4852,Z1075,Z1075⟩,⟨Z2163,(R Z6184 u82 82),Z2163,Z2163⟩,⟨(R Z2987 u26 26),(R (R Z7245 u82 82) u94 94),(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨(R u79 Z346 79),Z4040,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u90 Z1268 90),(R Z5055 u76 76),(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨Z2354,(R Z6552 u44 44),Z2354,Z2354⟩,⟨(R u127 Z3151 127),(R Z7624 u44 44),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u79 Z646 79),Z4340,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1503,Z5432,Z1503,Z1503⟩,⟨(R u113 Z2539 113),(R (R Z6834 u44 44) u94 94),(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨(R u127 Z3292 127),(R Z7760 u44 44),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z4668,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u102 Z1956 102),Z5845,(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R u113 Z2731 113),Z7007,(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3582⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3866,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u24 (R u22 Z1092 22) 24),Z4900,(R u24 (R u22 Z1092 22) 24),(R u24 (R u22 Z1092 22) 24)⟩,⟨Z2184,Z6244,Z2184,Z2184⟩,⟨(R u90 Z3011 90),(R (R Z7286 u44 44) u82 82),(R u90 Z3011 90),(R u90 Z3011 90)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4104 u76 76),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1343,Z5136,Z1343,Z1343⟩,⟨(R u102 Z2385 102),Z6628,(R u102 Z2385 102),(R u102 Z2385 102)⟩,⟨Z3194,Z7659,Z3194,Z3194⟩⟩,⟨⟨Z695,Z4444,Z695,Z695⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5505,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2573 113),(R Z6874 u44 44),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3327,(R Z7790 u44 44),Z3327,Z3327⟩⟩,⟨⟨Z940,Z4720,Z940,Z940⟩,⟨(R Z1999 u40 40),Z5918,(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨(R u63 Z2814 63),Z7112,(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3637⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3716,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u24 Z981 24),Z4773,(R u24 Z981 24),(R u24 Z981 24)⟩,⟨Z2095,Z6044,Z2095,Z2095⟩,⟨(R Z2880 u40 40),(R Z7163 u44 44),(R Z2880 u40 40),(R Z2880 u40 40)⟩⟩,⟨⟨(R u1 Z213 1),Z3958,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u24 (R u22 Z1184 22) 24),(R Z4955 u76 76),(R u24 (R u22 Z1184 22) 24),(R u24 (R u22 Z1184 22) 24)⟩,⟨Z2240,Z6412,Z2240,Z2240⟩,⟨(R Z3095 u44 44),Z7417,(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨(R u15 Z513 15),Z4176,(R u15 Z513 15),(R u15 Z513 15)⟩,⟨Z1413,Z5218,Z1413,Z1413⟩,⟨Z2454,(R Z6714 u82 82),Z2454,Z2454⟩,⟨(R u63 Z3238 63),(R Z7701 u94 94),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u79 Z742 79),Z4526,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u102 Z1755 102),Z5701,(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨(R u36 Z2655 36),(R Z6916 u82 82),(R u36 Z2655 36),(R u36 Z2655 36)⟩,⟨Z3458,(R Z7846 u44 44),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3762,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1021 u88 88),Z4826,(R Z1021 u88 88),(R Z1021 u88 88)⟩,⟨Z2136,(R Z6125 u94 94),Z2136,Z2136⟩,⟨(R u113 Z2940 113),(R Z7225 u82 82),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z300,Z4004,Z300,Z300⟩,⟨(R u24 Z1200 24),(R Z5011 u76 76),(R u24 Z1200 24),(R u24 Z1200 24)⟩,⟨Z2316,(R Z6500 u94 94),Z2316,Z2316⟩,⟨Z3120,Z7478,Z3120,Z3120⟩⟩,⟨⟨(R Z587 u44 44),Z4236,(R Z587 u44 44),(R Z587 u44 44)⟩,⟨Z1454,Z5263,Z1454,Z1454⟩,⟨(R u113 Z2527 113),(R Z6762 u82 82),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3263 127),Z7735,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u15 Z762 15),Z4624,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R (R (R u36 Z1844 36) u40 40) u44 44),Z5745,(R (R (R u36 Z1844 36) u40 40) u44 44),(R (R (R u36 Z1844 36) u40 40) u44 44)⟩,⟨(R Z2694 u100 100),(R Z6983 u94 94),(R Z2694 u100 100),(R Z2694 u100 100)⟩,Z3536⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3831,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u24 (R u22 Z1080 22) 24),Z4856,(R u24 (R u22 Z1080 22) 24),(R u24 (R u22 Z1080 22) 24)⟩,⟨Z2170,(R Z6196 u82 82),Z2170,Z2170⟩,⟨Z2992,(R Z7254 u82 82),Z2992,Z2992⟩⟩,⟨⟨Z390,(R Z4052 u76 76),Z390,Z390⟩,⟨Z1287,Z5069,Z1287,Z1287⟩,⟨Z2361,Z6564,Z2361,Z2361⟩,⟨(R u127 Z3162 127),Z7643,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z657 79),Z4356,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1510,Z5450,Z1510,Z1510⟩,⟨(R u49 Z2544 49),Z6842,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨(R u127 Z3296 127),Z7764,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z4682,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u104 (R u102 Z1963 102) 104),Z5853,(R u104 (R u102 Z1963 102) 104),(R u104 (R u102 Z1963 102) 104)⟩,⟨(R u113 Z2744 113),(R (R Z7042 u82 82) u94 94),(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3591⟩⟩,⟨⟨⟨(R u36 Z159 36),Z3875,(R u36 Z159 36),(R u36 Z159 36)⟩,⟨(R u22 Z1096 22),(R Z4908 u76 76),(R u22 Z1096 22),(R u22 Z1096 22)⟩,⟨Z2188,Z6260,Z2188,Z2188⟩,⟨(R u63 Z3023 63),(R Z7296 u94 94),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4116 u76 76),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1369,Z5146,Z1369,Z1369⟩,⟨(R u102 Z2389 102),Z6668,(R u102 Z2389 102),(R u102 Z2389 102)⟩,⟨Z3198,(R Z7673 u44 44),Z3198,Z3198⟩⟩,⟨⟨Z708,Z4460,Z708,Z708⟩,⟨(R (R Z1653 u88 88) u94 94),Z5600,(R (R Z1653 u88 88) u94 94),(R (R Z1653 u88 88) u94 94)⟩,⟨(R u49 Z2595 49),Z6879,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3392,Z7794,Z3392,Z3392⟩⟩,⟨⟨Z950,Z4732,Z950,Z950⟩,⟨(R u104 Z2009 104),Z5960,(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u63 Z2823 63),(R Z7119 u94 94),(R u63 Z2823 63),(R u63 Z2823 63)⟩,Z3654⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3722,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z985,Z4781,Z985,Z985⟩,⟨Z2107,Z6068,Z2107,Z2107⟩,⟨(R u104 Z2897 104),(R (R Z7177 u82 82) u94 94),(R u104 Z2897 104),(R u104 Z2897 104)⟩⟩,⟨⟨(R u65 Z237 65),Z3980,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u24 Z1188 24),(R Z4987 u76 76),(R u24 Z1188 24),(R u24 Z1188 24)⟩,⟨Z2274,Z6444,Z2274,Z2274⟩,⟨Z3105,(R Z7429 u44 44),Z3105,Z3105⟩⟩,⟨⟨(R u15 Z525 15),Z4188,(R u15 Z525 15),(R u15 Z525 15)⟩,⟨(R u90 Z1421 90),Z5236,(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨(R Z2478 u40 40),Z6722,(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨(R u127 Z3249 127),(R (R Z7718 u44 44) u94 94),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z746 79),Z4536,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u36 Z1771 36),Z5706,(R u36 Z1771 36),(R u36 Z1771 36)⟩,⟨(R u36 Z2661 36),Z6934,(R u36 Z2661 36),(R u36 Z2661 36)⟩,⟨Z3467,Z7850,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3771,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u22 Z1031 22),Z4836,(R u22 Z1031 22),(R u22 Z1031 22)⟩,⟨Z2144,Z6148,Z2144,Z2144⟩,⟨(R u113 Z2953 113),(R Z7235 u82 82),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u15 Z318 15),Z4020,(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1235,(R Z5044 u76 76),Z1235,Z1235⟩,⟨Z2343,(R Z6520 u94 94),Z2343,Z2343⟩,⟨(R u63 Z3126 63),Z7485,(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨Z618,Z4248,Z618,Z618⟩,⟨Z1490,Z5267,Z1490,Z1490⟩,⟨(R u113 Z2531 113),(R Z6782 u94 94),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u63 Z3267 63),Z7739,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u15 Z766 15),Z4636,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R Z1892 u38 38),Z5749,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R Z2698 u100 100),(R Z6988 u94 94),(R Z2698 u100 100),(R Z2698 u100 100)⟩,Z3555⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3848,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u22 Z1084 22),Z4880,(R u22 Z1084 22),(R u22 Z1084 22)⟩,⟨Z2174,(R (R Z6216 u44 44) u82 82),Z2174,Z2174⟩,⟨Z3002,(R Z7263 u82 82),Z3002,Z3002⟩⟩,⟨⟨(R Z400 u88 88),(R Z4072 u76 76),(R Z400 u88 88),(R Z400 u88 88)⟩,⟨(R u90 Z1330 90),Z5091,(R u90 Z1330 90),(R u90 Z1330 90)⟩,⟨Z2377,(R Z6584 u44 44),Z2377,Z2377⟩,⟨Z3175,Z7648,Z3175,Z3175⟩⟩,⟨⟨Z669,Z4364,Z669,Z669⟩,⟨(R u22 Z1520 22),Z5459,(R u22 Z1520 22),(R u22 Z1520 22)⟩,⟨(R u49 Z2548 49),Z6848,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3317,Z7773,Z3317,Z3317⟩⟩,⟨⟨(R Z888 u26 26),Z4696,(R Z888 u26 26),(R Z888 u26 26)⟩,⟨(R u102 Z1969 102),Z5861,(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R Z2774 u38 38),Z7058,(R Z2774 u38 38),(R Z2774 u38 38)⟩,Z3613⟩⟩,⟨⟨⟨Z173,Z3880,Z173,Z173⟩,⟨Z1148,(R Z4918 u76 76),Z1148,Z1148⟩,⟨(R Z2210 u44 44),Z6280,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u127 Z3045 127),(R Z7338 u44 44),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u65 Z452 65),Z4132,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1390,Z5173,Z1390,Z1390⟩,⟨Z2393,(R Z6684 u44 44),Z2393,Z2393⟩,⟨Z3208,(R Z7679 u44 44),Z3208,Z3208⟩⟩,⟨⟨(R Z720 u94 94),Z4472,(R Z720 u94 94),(R Z720 u94 94)⟩,⟨(R Z1657 u88 88),Z5605,(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u49 Z2610 49),(R Z6890 u94 94),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3412,(R Z7811 u44 44),Z3412,Z3412⟩⟩,⟨⟨Z967,(R Z4740 u76 76),Z967,Z967⟩,⟨(R u104 (R u102 Z2059 102) 104),Z5984,(R u104 (R u102 Z2059 102) 104),(R u104 (R u102 Z2059 102) 104)⟩,⟨(R u127 Z2840 127),(R Z7124 u94 94),(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3668⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3688,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z974,Z4755,Z974,Z974⟩,⟨(R u104 (R u102 Z2070 102) 104),(R Z6012 u44 44),(R u104 (R u102 Z2070 102) 104),(R u104 (R u102 Z2070 102) 104)⟩,⟨(R u127 Z2850 127),Z7133,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R (R Z191 u76 76) u100 100),Z3885,(R (R Z191 u76 76) u100 100),(R (R Z191 u76 76) u100 100)⟩,⟨Z1174,(R Z4926 u76 76),Z1174,Z1174⟩,⟨Z2219,Z6316,Z2219,Z2219⟩,⟨Z3071,(R Z7357 u44 44),Z3071,Z3071⟩⟩,⟨⟨(R Z482 u26 26),Z4148,(R Z482 u26 26),(R Z482 u26 26)⟩,⟨Z1400,Z5190,Z1400,Z1400⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6696,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R Z3226 u94 94),(R Z7688 u94 94),(R Z3226 u94 94),(R Z3226 u94 94)⟩⟩,⟨⟨(R u15 Z727 15),Z4496,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5647,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2632 113),(R Z6907 u82 82),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3434,(R Z7833 u44 44),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3739,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1004,Z4802,Z1004,Z1004⟩,⟨Z2115,Z6092,Z2115,Z2115⟩,⟨(R u49 Z2914 49),(R (R Z7191 u82 82) u94 94),(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨(R u22 Z261 22),Z3990,(R u22 Z261 22),(R u22 Z261 22)⟩,⟨(R u24 (R u22 Z1193 22) 24),(R Z4999 u76 76),(R u24 (R u22 Z1193 22) 24),(R u24 (R u22 Z1193 22) 24)⟩,⟨(R (R Z2292 u76 76) u100 100),(R Z6474 u44 44),(R (R Z2292 u76 76) u100 100),(R (R Z2292 u76 76) u100 100)⟩,⟨Z3112,(R Z7442 u94 94),Z3112,Z3112⟩⟩,⟨⟨(R u79 Z556 79),Z4208,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1429,Z5246,Z1429,Z1429⟩,⟨(R u49 Z2509 49),Z6742,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3254 127),(R (R Z7724 u44 44) u94 94),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 Z753 79),Z4543,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R Z1815 u100 100),Z5735,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2669,Z6944,Z2669,Z2669⟩,Z3496⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3797,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1071 u86 86),Z4846,(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z2155,Z6168,Z2155,Z2155⟩,⟨Z2976,(R (R Z7242 u82 82) u94 94),Z2976,Z2976⟩⟩,⟨⟨(R u79 Z340 79),Z4034,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u90 Z1262 90),(R Z5052 u76 76),(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨Z2349,Z6536,Z2349,Z2349⟩,⟨(R u63 Z3138 63),(R Z7592 u44 44),(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨(R u15 Z633 15),Z4324,(R u15 Z633 15),(R u15 Z633 15)⟩,⟨(R Z1497 u94 94),Z5310,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u113 Z2536 113),(R Z6824 u44 44),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u63 Z3272 63),(R Z7754 u44 44),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u79 Z788 79),Z4656,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u104 (R u102 Z1952 102) 104),Z5831,(R u104 (R u102 Z1952 102) 104),(R u104 (R u102 Z1952 102) 104)⟩,⟨(R u49 Z2712 49),Z6999,(R u49 Z2712 49),(R u49 Z2712 49)⟩,Z3578⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3861,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u24 (R u22 Z1089 22) 24),Z4895,(R u24 (R u22 Z1089 22) 24),(R u24 (R u22 Z1089 22) 24)⟩,⟨Z2181,(R Z6227 u82 82),Z2181,Z2181⟩,⟨Z3008,(R (R Z7283 u44 44) u82 82),Z3008,Z3008⟩⟩,⟨⟨(R u1 Z423 1),(R Z4096 u76 76),(R u1 Z423 1),(R u1 Z423 1)⟩,⟨(R (R u90 (R Z1339 u82 82) 90) u94 94),Z5123,(R (R u90 (R Z1339 u82 82) 90) u94 94),(R (R u90 (R Z1339 u82 82) 90) u94 94)⟩,⟨(R u102 Z2382 102),(R Z6612 u44 44),(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨Z3186,(R Z7655 u44 44),Z3186,Z3186⟩⟩,⟨⟨Z691,Z4438,Z691,Z691⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5484,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2569 113),Z6860,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3324,(R Z7787 u44 44),Z3324,Z3324⟩⟩,⟨⟨Z935,Z4710,Z935,Z935⟩,⟨Z1990,Z5871,Z1990,Z1990⟩,⟨(R u102 Z2796 102),Z7078,(R u102 Z2796 102),(R u102 Z2796 102)⟩,Z3619⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3704,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z978,Z4769,Z978,Z978⟩,⟨(R u104 (R Z2081 u100 100) 104),Z6032,(R u104 (R Z2081 u100 100) 104),(R u104 (R Z2081 u100 100) 104)⟩,⟨Z2860,Z7144,Z2860,Z2860⟩⟩,⟨⟨(R u1 Z201 1),Z3922,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R Z1180 u88 88),(R Z4934 u76 76),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2236,Z6348,Z2236,Z2236⟩,⟨Z3086,Z7387,Z3086,Z3086⟩⟩,⟨⟨(R u90 Z504 90),Z4168,(R u90 Z504 90),(R u90 Z504 90)⟩,⟨Z1404,Z5211,Z1404,Z1404⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6705,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3232 63),(R Z7695 u94 94),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u15 Z735 15),Z4508,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5659,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2636 113),(R Z6913 u82 82),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3451,Z7841,Z3451,Z3451⟩⟩⟩,⟨⟨⟨Z35,Z3759,Z35,Z35⟩,⟨(R (R Z1017 u82 82) u88 88),Z4810,(R (R Z1017 u82 82) u88 88),(R (R Z1017 u82 82) u88 88)⟩,⟨Z2133,Z6108,Z2133,Z2133⟩,⟨(R u49 Z2926 49),(R Z7198 u82 82),(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R u102 Z286 102),Z4001,(R u102 Z286 102),(R u102 Z286 102)⟩,⟨(R u24 (R u22 Z1197 22) 24),(R Z5008 u76 76),(R u24 (R u22 Z1197 22) 24),(R u24 (R u22 Z1197 22) 24)⟩,⟨Z2303,Z6488,Z2303,Z2303⟩,⟨Z3117,(R Z7456 u44 44),Z3117,Z3117⟩⟩,⟨⟨Z568,Z4228,Z568,Z568⟩,⟨Z1438,Z5260,Z1438,Z1438⟩,⟨(R u49 Z2524 49),(R (R Z6753 u82 82) u94 94),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 Z3260 127),(R Z7730 u94 94),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u15 Z759 15),Z4550,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u36 Z1828 36),Z5741,(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨Z2686,(R Z6977 u44 44),Z2686,Z2686⟩,Z3503⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3828,(R Z87 u82 82),(R Z87 u82 82)⟩,⟨(R u24 (R u22 Z1077 22) 24),Z4853,(R u24 (R u22 Z1077 22) 24),(R u24 (R u22 Z1077 22) 24)⟩,⟨Z2164,(R Z6188 u82 82),Z2164,Z2164⟩,⟨(R Z2989 u26 26),(R (R Z7246 u82 82) u94 94),(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨Z353,Z4044,Z353,Z353⟩,⟨(R u90 Z1271 90),(R Z5056 u76 76),(R u90 Z1271 90),(R u90 Z1271 90)⟩,⟨Z2355,Z6553,Z2355,Z2355⟩,⟨(R u127 Z3152 127),Z7629,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u79 Z647 79),Z4344,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1504,Z5439,Z1504,Z1504⟩,⟨(R u113 Z2540 113),(R Z6835 u94 94),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u127 Z3293 127),(R Z7761 u44 44),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z4672,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u102 Z1957 102),Z5846,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u113 Z2732 113),(R Z7028 u44 44),(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3585⟩⟩,⟨⟨⟨Z141,Z3868,Z141,Z141⟩,⟨(R u22 Z1093 22),Z4901,(R u22 Z1093 22),(R u22 Z1093 22)⟩,⟨Z2185,Z6248,Z2185,Z2185⟩,⟨Z3012,(R Z7288 u82 82),Z3012,Z3012⟩⟩,⟨⟨(R u65 Z437 65),(R Z4108 u76 76),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1362,Z5137,Z1362,Z1362⟩,⟨Z2386,(R Z6656 u44 44),Z2386,Z2386⟩,⟨Z3195,(R Z7662 u44 44),Z3195,Z3195⟩⟩,⟨⟨Z696,Z4450,Z696,Z696⟩,⟨Z1606,Z5506,Z1606,Z1606⟩,⟨(R u113 Z2575 113),(R Z6875 u44 44),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3352,Z7791,Z3352,Z3352⟩⟩,⟨⟨Z941,Z4722,Z941,Z941⟩,⟨(R Z2001 u40 40),(R Z5934 u44 44),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u63 Z2815 63),(R Z7113 u44 44),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3639⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3718,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u24 Z982 24),Z4776,(R u24 Z982 24),(R u24 Z982 24)⟩,⟨Z2102,Z6056,Z2102,Z2102⟩,⟨Z2886,(R Z7166 u44 44),Z2886,Z2886⟩⟩,⟨⟨(R u65 Z226 65),Z3962,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u24 (R u22 Z1185 22) 24),(R Z4963 u76 76),(R u24 (R u22 Z1185 22) 24),(R u24 (R u22 Z1185 22) 24)⟩,⟨Z2241,Z6416,Z2241,Z2241⟩,⟨(R Z3096 u44 44),Z7422,(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R u15 Z517 15),Z4178,(R u15 Z517 15),(R u15 Z517 15)⟩,⟨Z1414,Z5219,Z1414,Z1414⟩,⟨(R (R Z2475 u40 40) u44 44),Z6716,(R (R Z2475 u40 40) u44 44),(R (R Z2475 u40 40) u44 44)⟩,⟨(R u63 Z3241 63),(R Z7703 u94 94),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u79 Z743 79),Z4528,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R Z1762 u100 100),Z5702,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u36 Z2657 36),(R Z6921 u94 94),(R u36 Z2657 36),(R u36 Z2657 36)⟩,⟨Z3460,(R Z7847 u44 44),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3763,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R Z1022 u82 82) u88 88),Z4827,(R (R Z1022 u82 82) u88 88),(R (R Z1022 u82 82) u88 88)⟩,⟨Z2141,Z6132,Z2141,Z2141⟩,⟨(R u113 Z2943 113),(R (R Z7227 u82 82) u94 94),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u15 Z308 15),Z4006,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u24 Z1201 24),(R Z5033 u76 76),(R u24 Z1201 24),(R u24 Z1201 24)⟩,⟨Z2318,(R Z6504 u94 94),Z2318,Z2318⟩,⟨Z3122,(R Z7480 u44 44),Z3122,Z3122⟩⟩,⟨⟨(R Z588 u44 44),Z4240,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1456,Z5264,Z1456,Z1456⟩,⟨(R u113 Z2528 113),Z6767,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3264,(R Z7736 u44 44),Z3264,Z3264⟩⟩,⟨⟨(R u15 Z763 15),Z4628,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1871,Z5746,Z1871,Z1871⟩,⟨Z2695,(R Z6984 u94 94),Z2695,Z2695⟩,Z3542⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3842,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u22 Z1081 22),Z4857,(R u22 Z1081 22),(R u22 Z1081 22)⟩,⟨Z2171,(R Z6200 u82 82),Z2171,Z2171⟩,⟨Z2997,(R Z7255 u82 82),Z2997,Z2997⟩⟩,⟨⟨(R u104 Z392 104),(R Z4056 u76 76),(R u104 Z392 104),(R u104 Z392 104)⟩,⟨(R u90 Z1317 90),Z5070,(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨Z2364,Z6568,Z2364,Z2364⟩,⟨(R u127 Z3163 127),Z7644,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z658 79),Z4358,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u22 Z1514 22),Z5456,(R u22 Z1514 22),(R u22 Z1514 22)⟩,⟨(R u49 Z2545 49),(R Z6843 u44 44),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨(R u127 Z3297 127),Z7765,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z4684,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u104 (R u102 Z1964 102) 104),Z5856,(R u104 (R u102 Z1964 102) 104),(R u104 (R u102 Z1964 102) 104)⟩,⟨(R u113 Z2745 113),(R Z7047 u82 82),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3593⟩⟩,⟨⟨⟨(R u36 Z160 36),Z3876,(R u36 Z160 36),(R u36 Z160 36)⟩,⟨(R u22 Z1101 22),(R Z4910 u76 76),(R u22 Z1101 22),(R u22 Z1101 22)⟩,⟨Z2189,Z6264,Z2189,Z2189⟩,⟨(R u63 Z3024 63),(R Z7302 u44 44),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4120 u76 76),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1376,Z5147,Z1376,Z1376⟩,⟨Z2390,Z6672,Z2390,Z2390⟩,⟨Z3200,Z7675,Z3200,Z3200⟩⟩,⟨⟨Z710,Z4464,Z710,Z710⟩,⟨(R (R Z1654 u88 88) u94 94),Z5602,(R (R Z1654 u88 88) u94 94),(R (R Z1654 u88 88) u94 94)⟩,⟨(R u49 Z2596 49),Z6880,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3393,Z7796,Z3393,Z3393⟩⟩,⟨⟨Z960,(R Z4734 u76 76),Z960,Z960⟩,⟨(R u104 Z2010 104),(R Z5964 u82 82),(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R u63 Z2826 63),(R Z7120 u94 94),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3661⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3724,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z986,Z4782,Z986,Z986⟩,⟨Z2108,Z6072,Z2108,Z2108⟩,⟨(R u104 Z2899 104),(R (R Z7183 u44 44) u82 82),(R u104 Z2899 104),(R u104 Z2899 104)⟩⟩,⟨⟨(R u65 Z239 65),Z3981,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u24 Z1189 24),(R Z4988 u76 76),(R u24 Z1189 24),(R u24 Z1189 24)⟩,⟨Z2280,Z6448,Z2280,Z2280⟩,⟨Z3106,Z7430,Z3106,Z3106⟩⟩,⟨⟨(R u15 Z531 15),Z4194,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u90 Z1422 90),Z5241,(R u90 Z1422 90),(R u90 Z1422 90)⟩,⟨(R (R Z2479 u40 40) u44 44),(R Z6726 u44 44),(R (R Z2479 u40 40) u44 44),(R (R Z2479 u40 40) u44 44)⟩,⟨(R u127 Z3250 127),(R Z7719 u94 94),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z747 79),Z4538,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u36 Z1772 36),Z5728,(R u36 Z1772 36),(R u36 Z1772 36)⟩,⟨(R u36 Z2664 36),(R Z6935 u94 94),(R u36 Z2664 36),(R u36 Z2664 36)⟩,⟨Z3488,Z7851,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3773,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u22 Z1032 22),Z4837,(R u22 Z1032 22),(R u22 Z1032 22)⟩,⟨Z2145,(R Z6152 u44 44),Z2145,Z2145⟩,⟨(R u113 Z2958 113),(R Z7236 u82 82),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u15 Z320 15),Z4024,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1247,(R Z5047 u76 76),Z1247,Z1247⟩,⟨Z2344,(R Z6524 u94 94),Z2344,Z2344⟩,⟨(R u63 Z3127 63),Z7486,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u15 Z619 15),Z4252,(R u15 Z619 15),(R u15 Z619 15)⟩,⟨Z1491,Z5303,Z1491,Z1491⟩,⟨(R u113 Z2532 113),Z6791,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u63 Z3268 63),Z7740,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u15 Z767 15),Z4640,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R Z1894 u38 38),Z5750,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R Z2699 u100 100),(R Z6989 u94 94),(R Z2699 u100 100),(R Z2699 u100 100)⟩,Z3561⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3849,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u22 Z1085 22),Z4882,(R u22 Z1085 22),(R u22 Z1085 22)⟩,⟨Z2175,(R Z6220 u82 82),Z2175,Z2175⟩,⟨Z3003,(R (R Z7267 u44 44) u82 82),Z3003,Z3003⟩⟩,⟨⟨Z406,(R Z4076 u76 76),Z406,Z406⟩,⟨(R (R u90 (R Z1335 u82 82) 90) u94 94),Z5098,(R (R u90 (R Z1335 u82 82) 90) u94 94),(R (R u90 (R Z1335 u82 82) 90) u94 94)⟩,⟨Z2378,Z6592,Z2378,Z2378⟩,⟨Z3177,Z7649,Z3177,Z3177⟩⟩,⟨⟨Z671,Z4366,Z671,Z671⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5460,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2549 49),Z6850,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3318,(R Z7782 u44 44),Z3318,Z3318⟩⟩,⟨⟨Z917,Z4700,Z917,Z917⟩,⟨(R u102 Z1970 102),Z5863,(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨(R u102 Z2782 102),Z7062,(R u102 Z2782 102),(R u102 Z2782 102)⟩,Z3614⟩⟩,⟨⟨⟨Z179,Z3881,Z179,Z179⟩,⟨Z1155,(R Z4919 u76 76),Z1155,Z1155⟩,⟨(R Z2211 u44 44),Z6284,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R u127 Z3049 127),(R (R Z7348 u44 44) u94 94),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z459,Z4138,Z459,Z459⟩,⟨Z1392,Z5178,Z1392,Z1392⟩,⟨(R u102 Z2394 102),(R Z6685 u44 44),(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨Z3214,(R Z7680 u44 44),Z3214,Z3214⟩⟩,⟨⟨(R Z721 u94 94),Z4482,(R Z721 u94 94),(R Z721 u94 94)⟩,⟨Z1659,Z5606,Z1659,Z1659⟩,⟨(R u113 Z2621 113),(R Z6901 u82 82),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3417,Z7812,Z3417,Z3417⟩⟩,⟨⟨Z969,(R Z4748 u76 76),Z969,Z969⟩,⟨(R u104 (R u102 Z2060 102) 104),Z5992,(R u104 (R u102 Z2060 102) 104),(R u104 (R u102 Z2060 102) 104)⟩,⟨(R u127 Z2841 127),(R Z7126 u94 94),(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3680⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3697,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u24 Z975 24),Z4757,(R u24 Z975 24),(R u24 Z975 24)⟩,⟨(R u104 (R u102 Z2071 102) 104),Z6020,(R u104 (R u102 Z2071 102) 104),(R u104 (R u102 Z2071 102) 104)⟩,⟨(R u127 Z2852 127),Z7134,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R (R Z192 u76 76) u100 100),Z3886,(R (R Z192 u76 76) u100 100),(R (R Z192 u76 76) u100 100)⟩,⟨(R Z1176 u88 88),(R Z4931 u76 76),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2223,(R Z6332 u44 44),Z2223,Z2223⟩,⟨Z3073,Z7358,Z3073,Z3073⟩⟩,⟨⟨(R Z483 u26 26),Z4158,(R Z483 u26 26),(R Z483 u26 26)⟩,⟨Z1401,Z5191,Z1401,Z1401⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6697,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R Z3227 u94 94),(R Z7689 u94 94),(R Z3227 u94 94),(R Z3227 u94 94)⟩⟩,⟨⟨(R u15 Z728 15),Z4500,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5649,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2633 113),(R Z6908 u82 82),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3436,(R Z7834 u44 44),Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3741,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1005,Z4806,Z1005,Z1005⟩,⟨Z2121,Z6096,Z2121,Z2121⟩,⟨(R u49 Z2917 49),(R Z7192 u82 82),(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨(R u22 Z264 22),Z3992,(R u22 Z264 22),(R u22 Z264 22)⟩,⟨(R u24 (R u22 Z1194 22) 24),(R Z5004 u76 76),(R u24 (R u22 Z1194 22) 24),(R u24 (R u22 Z1194 22) 24)⟩,⟨(R (R Z2293 u76 76) u100 100),(R Z6476 u44 44),(R (R Z2293 u76 76) u100 100),(R (R Z2293 u76 76) u100 100)⟩,⟨Z3113,(R Z7448 u44 44),Z3113,Z3113⟩⟩,⟨⟨(R u79 Z557 79),Z4212,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u90 Z1431 90),Z5254,(R u90 Z1431 90),(R u90 Z1431 90)⟩,⟨(R u49 Z2511 49),Z6744,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3255 127),(R (R Z7725 u44 44) u94 94),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u79 Z755 79),Z4544,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1817,Z5736,Z1817,Z1817⟩,⟨Z2680,(R Z6960 u94 94),Z2680,Z2680⟩,Z3498⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3814,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1072 u86 86),Z4848,(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z2156,(R Z6172 u82 82),Z2156,Z2156⟩,⟨Z2977,(R (R (R Z7243 u44 44) u82 82) u94 94),Z2977,Z2977⟩⟩,⟨⟨(R u79 Z341 79),Z4036,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R u90 Z1265 90),(R Z5053 u76 76),(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨Z2351,Z6540,Z2351,Z2351⟩,⟨(R u63 Z3139 63),(R Z7600 u44 44),(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨(R u15 Z634 15),Z4326,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1499,Z5311,Z1499,Z1499⟩,⟨(R u113 Z2537 113),Z6825,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u63 Z3274 63),Z7755,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u79 Z792 79),Z4660,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R u104 (R u102 Z1953 102) 104),Z5832,(R u104 (R u102 Z1953 102) 104),(R u104 (R u102 Z1953 102) 104)⟩,⟨(R u49 Z2719 49),(R Z7004 u44 44),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3579⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3863,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u24 (R u22 Z1090 22) 24),Z4897,(R u24 (R u22 Z1090 22) 24),(R u24 (R u22 Z1090 22) 24)⟩,⟨Z2182,(R Z6228 u82 82),Z2182,Z2182⟩,⟨(R u90 Z3009 90),(R (R Z7284 u44 44) u82 82),(R u90 Z3009 90),(R u90 Z3009 90)⟩⟩,⟨⟨(R u1 Z424 1),(R Z4098 u76 76),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R (R u90 (R Z1340 u82 82) 90) u94 94),Z5124,(R (R u90 (R Z1340 u82 82) 90) u94 94),(R (R u90 (R Z1340 u82 82) 90) u94 94)⟩,⟨(R u102 Z2383 102),Z6620,(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨Z3189,Z7656,Z3189,Z3189⟩⟩,⟨⟨Z693,Z4440,Z693,Z693⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5499,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2570 113),Z6870,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3325,(R Z7788 u44 44),Z3325,Z3325⟩⟩,⟨⟨Z938,Z4712,Z938,Z938⟩,⟨Z1993,Z5872,Z1993,Z1993⟩,⟨(R Z2801 u86 86),Z7081,(R Z2801 u86 86),(R Z2801 u86 86)⟩,Z3620⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3706,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z979,Z4771,Z979,Z979⟩,⟨Z2083,(R Z6036 u82 82),Z2083,Z2083⟩,⟨(R u24 Z2866 24),(R Z7147 u44 44),(R u24 Z2866 24),(R u24 Z2866 24)⟩⟩,⟨⟨(R u1 Z206 1),Z3930,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1181,(R Z4935 u76 76),Z1181,Z1181⟩,⟨Z2237,Z6404,Z2237,Z2237⟩,⟨(R Z3092 u44 44),Z7395,(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨(R Z507 u76 76),Z4169,(R Z507 u76 76),(R Z507 u76 76)⟩,⟨Z1411,Z5214,Z1411,Z1411⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6708,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 Z3233 63),(R Z7696 u94 94),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u15 Z737 15),Z4512,(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z1712,Z5660,Z1712,Z1712⟩,⟨Z2647,(R Z6914 u82 82),Z2647,Z2647⟩,⟨Z3452,(R Z7843 u44 44),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3760,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R Z1018 u82 82) u88 88),Z4811,(R (R Z1018 u82 82) u88 88),(R (R Z1018 u82 82) u88 88)⟩,⟨Z2134,Z6120,Z2134,Z2134⟩,⟨(R u49 Z2930 49),(R Z7199 u82 82),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u102 Z288 102),Z4002,(R u102 Z288 102),(R u102 Z288 102)⟩,⟨(R u24 (R u22 Z1198 22) 24),(R Z5009 u76 76),(R u24 (R u22 Z1198 22) 24),(R u24 (R u22 Z1198 22) 24)⟩,⟨Z2312,Z6492,Z2312,Z2312⟩,⟨Z3118,Z7459,Z3118,Z3118⟩⟩,⟨⟨Z577,Z4230,Z577,Z577⟩,⟨Z1447,Z5261,Z1447,Z1447⟩,⟨(R u113 Z2525 113),(R (R Z6759 u44 44) u82 82),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3261 127),(R Z7732 u94 94),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u15 Z760 15),Z4552,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u36 Z1834 36),Z5743,(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨Z2688,Z6979,Z2688,Z2688⟩,Z3505⟩⟩,⟨⟨⟨Z88,Z3829,Z88,Z88⟩,⟨(R u24 (R u22 Z1078 22) 24),Z4854,(R u24 (R u22 Z1078 22) 24),(R u24 (R u22 Z1078 22) 24)⟩,⟨Z2165,(R (R Z6190 u82 82) u94 94),Z2165,Z2165⟩,⟨(R Z2990 u26 26),(R (R Z7247 u82 82) u94 94),(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨(R Z375 u40 40),Z4046,(R Z375 u40 40),(R Z375 u40 40)⟩,⟨Z1273,Z5058,Z1273,Z1273⟩,⟨Z2358,Z6556,Z2358,Z2358⟩,⟨(R u127 Z3153 127),(R (R Z7638 u44 44) u94 94),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u79 Z648 79),Z4348,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u22 Z1508 22),Z5440,(R u22 Z1508 22),(R u22 Z1508 22)⟩,⟨Z2541,(R Z6837 u94 94),Z2541,Z2541⟩,⟨(R u127 Z3294 127),(R Z7762 u44 44),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z4676,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u104 (R u102 Z1961 102) 104),Z5847,(R u104 (R u102 Z1961 102) 104),(R u104 (R u102 Z1961 102) 104)⟩,⟨(R u113 Z2733 113),(R Z7029 u44 44),(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3586⟩⟩,⟨⟨⟨(R u36 Z150 36),Z3873,(R u36 Z150 36),(R u36 Z150 36)⟩,⟨(R u22 Z1094 22),Z4902,(R u22 Z1094 22),(R u22 Z1094 22)⟩,⟨Z2186,(R Z6252 u94 94),Z2186,Z2186⟩,⟨Z3018,(R Z7290 u82 82),Z3018,Z3018⟩⟩,⟨⟨(R u65 Z440 65),(R Z4110 u76 76),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1364,Z5144,Z1364,Z1364⟩,⟨Z2387,Z6660,Z2387,Z2387⟩,⟨Z3196,Z7663,Z3196,Z3196⟩⟩,⟨⟨Z697,Z4452,Z697,Z697⟩,⟨(R u24 Z1617 24),Z5507,(R u24 Z1617 24),(R u24 Z1617 24)⟩,⟨(R Z2593 u82 82),(R Z6876 u44 44),(R Z2593 u82 82),(R Z2593 u82 82)⟩,⟨Z3357,Z7792,Z3357,Z3357⟩⟩,⟨⟨Z948,Z4724,Z948,Z948⟩,⟨(R Z2002 u40 40),Z5942,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u63 Z2820 63),Z7114,(R u63 Z2820 63),(R u63 Z2820 63)⟩,Z3641⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3719,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u24 Z983 24),Z4778,(R u24 Z983 24),(R u24 Z983 24)⟩,⟨Z2104,(R Z6058 u94 94),Z2104,Z2104⟩,⟨(R u104 Z2891 104),Z7167,(R u104 Z2891 104),(R u104 Z2891 104)⟩⟩,⟨⟨(R u65 Z227 65),(R Z3976 u76 76),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u24 (R u22 Z1186 22) 24),(R Z4980 u76 76),(R u24 (R u22 Z1186 22) 24),(R u24 (R u22 Z1186 22) 24)⟩,⟨Z2269,(R Z6432 u44 44),Z2269,Z2269⟩,⟨(R Z3097 u44 44),(R Z7423 u94 94),(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨(R u15 Z518 15),Z4180,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R Z1415 u26 26),Z5220,(R Z1415 u26 26),(R Z1415 u26 26)⟩,⟨(R (R Z2476 u40 40) u44 44),(R Z6720 u94 94),(R (R Z2476 u40 40) u44 44),(R (R Z2476 u40 40) u44 44)⟩,⟨(R u63 Z3247 63),(R (R Z7707 u44 44) u94 94),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u79 Z744 79),Z4532,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1765,Z5704,Z1765,Z1765⟩,⟨Z2658,Z6929,Z2658,Z2658⟩,⟨Z3463,(R Z7848 u44 44),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3764,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1023,Z4834,Z1023,Z1023⟩,⟨Z2142,Z6136,Z2142,Z2142⟩,⟨(R u113 Z2946 113),(R Z7229 u82 82),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u15 Z309 15),Z4008,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u24 Z1202 24),(R Z5038 u76 76),(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨Z2319,(R Z6512 u94 94),Z2319,Z2319⟩,⟨Z3124,(R Z7481 u44 44),Z3124,Z3124⟩⟩,⟨⟨(R Z590 u44 44),Z4242,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨Z1470,Z5265,Z1470,Z1470⟩,⟨(R u113 Z2529 113),Z6776,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u63 Z3265 63),Z7737,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u15 Z764 15),Z4630,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1885,Z5747,Z1885,Z1885⟩,⟨(R Z2696 u100 100),(R Z6986 u94 94),(R Z2696 u100 100),(R Z2696 u100 100)⟩,Z3547⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3843,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u22 Z1082 22),Z4858,(R u22 Z1082 22),(R u22 Z1082 22)⟩,⟨Z2172,(R Z6204 u82 82),Z2172,Z2172⟩,⟨(R u90 Z2998 90),(R Z7256 u82 82),(R u90 Z2998 90),(R u90 Z2998 90)⟩⟩,⟨⟨(R u104 Z394 104),(R Z4062 u76 76),(R u104 Z394 104),(R u104 Z394 104)⟩,⟨(R u90 Z1318 90),Z5071,(R u90 Z1318 90),(R u90 Z1318 90)⟩,⟨Z2367,Z6572,Z2367,Z2367⟩,⟨(R u127 Z3165 127),Z7646,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z659 79),Z4360,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u22 Z1515 22),Z5457,(R u22 Z1515 22),(R u22 Z1515 22)⟩,⟨(R u49 Z2546 49),Z6844,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u127 Z3299 127),Z7768,(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R u22 Z876 22),Z4688,(R u22 Z876 22),(R u22 Z876 22)⟩,⟨(R u104 (R u102 Z1965 102) 104),Z5857,(R u104 (R u102 Z1965 102) 104),(R u104 (R u102 Z1965 102) 104)⟩,⟨Z2753,(R (R Z7048 u44 44) u82 82),Z2753,Z2753⟩,Z3595⟩⟩,⟨⟨⟨(R u36 Z161 36),Z3878,(R u36 Z161 36),(R u36 Z161 36)⟩,⟨Z1129,(R Z4916 u76 76),Z1129,Z1129⟩,⟨Z2203,Z6272,Z2203,Z2203⟩,⟨(R u63 Z3025 63),(R Z7332 u94 94),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u65 Z449 65),Z4124,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1388,Z5167,Z1388,Z1388⟩,⟨(R u102 Z2391 102),(R Z6676 u44 44),(R u102 Z2391 102),(R u102 Z2391 102)⟩,⟨Z3201,Z7677,Z3201,Z3201⟩⟩,⟨⟨(R Z718 u94 94),Z4468,(R Z718 u94 94),(R Z718 u94 94)⟩,⟨(R Z1655 u94 94),Z5603,(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R u49 Z2597 49),Z6881,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3394,Z7804,Z3394,Z3394⟩⟩,⟨⟨Z964,(R Z4736 u76 76),Z964,Z964⟩,⟨Z2029,Z5968,Z2029,Z2029⟩,⟨(R u127 Z2834 127),(R Z7122 u94 94),(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3665⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3733,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u24 Z987 24),Z4783,(R u24 Z987 24),(R u24 Z987 24)⟩,⟨Z2110,Z6080,Z2110,Z2110⟩,⟨(R u104 Z2902 104),(R Z7185 u82 82),(R u104 Z2902 104),(R u104 Z2902 104)⟩⟩,⟨⟨Z244,Z3982,Z244,Z244⟩,⟨(R u24 Z1190 24),(R Z4989 u76 76),(R u24 Z1190 24),(R u24 Z1190 24)⟩,⟨(R Z2289 u100 100),Z6456,(R Z2289 u100 100),(R Z2289 u100 100)⟩,⟨Z3108,(R Z7434 u94 94),Z3108,Z3108⟩⟩,⟨⟨(R u79 Z550 79),Z4196,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u90 Z1424 90),Z5243,(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R u104 Z2491 104),Z6728,(R u104 Z2491 104),(R u104 Z2491 104)⟩,⟨(R u127 Z3251 127),(R Z7721 u94 94),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u79 Z748 79),Z4540,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R Z1812 u100 100),Z5729,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨Z2665,Z6937,Z2665,Z2665⟩,Z3489⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3774,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1063,Z4838,Z1063,Z1063⟩,⟨Z2146,Z6156,Z2146,Z2146⟩,⟨Z2961,(R (R Z7238 u82 82) u94 94),Z2961,Z2961⟩⟩,⟨⟨(R u79 Z328 79),Z4026,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1248,(R Z5049 u76 76),Z1248,Z1248⟩,⟨Z2345,(R Z6526 u94 94),Z2345,Z2345⟩,⟨(R u63 Z3128 63),(R Z7567 u94 94),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u15 Z621 15),Z4318,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R Z1494 u94 94),Z5304,(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨(R u113 Z2533 113),Z6819,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u63 Z3269 63),Z7744,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u15 Z768 15),Z4644,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R Z1896 u38 38),Z5751,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨Z2700,(R Z6990 u94 94),Z2700,Z2700⟩,Z3572⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3854,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u22 Z1086 22),Z4886,(R u22 Z1086 22),(R u22 Z1086 22)⟩,⟨Z2176,(R Z6224 u82 82),Z2176,Z2176⟩,⟨(R u90 Z3004 90),(R Z7270 u82 82),(R u90 Z3004 90),(R u90 Z3004 90)⟩⟩,⟨⟨(R u1 Z411 1),(R Z4078 u76 76),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R (R u90 (R Z1336 u82 82) 90) u94 94),Z5099,(R (R u90 (R Z1336 u82 82) 90) u94 94),(R (R u90 (R Z1336 u82 82) 90) u94 94)⟩,⟨(R u102 Z2379 102),Z6596,(R u102 Z2379 102),(R u102 Z2379 102)⟩,⟨Z3183,Z7651,Z3183,Z3183⟩⟩,⟨⟨Z678,Z4368,Z678,Z678⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5461,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2550 49),(R Z6851 u44 44),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3319,Z7783,Z3319,Z3319⟩⟩,⟨⟨Z922,Z4701,Z922,Z922⟩,⟨(R u102 Z1975 102),Z5867,(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨(R u102 Z2787 102),Z7067,(R u102 Z2787 102),(R u102 Z2787 102)⟩,Z3615⟩⟩,⟨⟨⟨(R Z188 u76 76),Z3882,(R Z188 u76 76),(R Z188 u76 76)⟩,⟨Z1167,(R Z4920 u76 76),Z1167,Z1167⟩,⟨(R Z2212 u44 44),Z6288,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u127 Z3050 127),(R Z7351 u94 94),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z460,Z4140,Z460,Z460⟩,⟨Z1393,Z5182,Z1393,Z1393⟩,⟨Z2397,(R Z6688 u44 44),Z2397,Z2397⟩,⟨Z3217,(R Z7681 u44 44),Z3217,Z3217⟩⟩,⟨⟨(R Z722 u94 94),Z4484,(R Z722 u94 94),(R Z722 u94 94)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5607,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2622 113),(R Z6902 u82 82),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3418,Z7814,Z3418,Z3418⟩⟩,⟨⟨Z970,(R Z4749 u76 76),Z970,Z970⟩,⟨(R u104 Z2064 104),Z5996,(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨(R u127 Z2846 127),(R Z7127 u94 94),(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3683⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3701,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u24 Z976 24),Z4764,(R u24 Z976 24),(R u24 Z976 24)⟩,⟨(R u104 (R u102 Z2072 102) 104),Z6024,(R u104 (R u102 Z2072 102) 104),(R u104 (R u102 Z2072 102) 104)⟩,⟨Z2855,Z7139,Z2855,Z2855⟩⟩,⟨⟨(R (R Z193 u76 76) u100 100),Z3902,(R (R Z193 u76 76) u100 100),(R (R Z193 u76 76) u100 100)⟩,⟨(R Z1177 u88 88),(R Z4932 u76 76),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2224,Z6340,Z2224,Z2224⟩,⟨Z3075,Z7361,Z3075,Z3075⟩⟩,⟨⟨(R Z484 u26 26),Z4160,(R Z484 u26 26),(R Z484 u26 26)⟩,⟨Z1402,Z5209,Z1402,Z1402⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6700,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R Z3228 u94 94),(R (R Z7692 u44 44) u94 94),(R Z3228 u94 94),(R Z3228 u94 94)⟩⟩,⟨⟨(R u15 Z731 15),Z4502,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5650,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2634 113),(R Z6911 u82 82),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3437,(R Z7836 u44 44),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3756,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1006,Z4808,Z1006,Z1006⟩,⟨Z2130,Z6100,Z2130,Z2130⟩,⟨(R u49 Z2920 49),(R Z7193 u82 82),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z275,Z3998,Z275,Z275⟩,⟨(R u24 (R u22 Z1195 22) 24),(R Z5006 u76 76),(R u24 (R u22 Z1195 22) 24),(R u24 (R u22 Z1195 22) 24)⟩,⟨(R (R Z2294 u76 76) u100 100),Z6477,(R (R Z2294 u76 76) u100 100),(R (R Z2294 u76 76) u100 100)⟩,⟨Z3114,Z7451,Z3114,Z3114⟩⟩,⟨⟨(R Z562 u76 76),Z4222,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u90 Z1433 90),Z5255,(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨(R u49 Z2515 49),(R Z6748 u82 82),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3257 127),(R Z7727 u94 94),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z757 79),Z4546,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u36 Z1821 36),Z5739,(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨Z2682,(R Z6971 u94 94),Z2682,Z2682⟩,Z3500⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3823,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1074 u86 86),Z4851,(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R Z2159 u44 44),(R Z6176 u82 82),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨Z2986,(R (R Z7244 u82 82) u94 94),Z2986,Z2986⟩⟩,⟨⟨(R u79 Z343 79),Z4038,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u90 Z1267 90),(R Z5054 u76 76),(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨Z2352,Z6548,Z2352,Z2352⟩,⟨(R u63 Z3140 63),(R Z7623 u44 44),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z645 79),Z4328,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u22 Z1502 22),Z5312,(R u22 Z1502 22),(R u22 Z1502 22)⟩,⟨(R u113 Z2538 113),Z6826,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u127 Z3291 127),(R Z7759 u44 44),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u79 Z794 79),Z4664,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R u104 (R u102 Z1954 102) 104),Z5836,(R u104 (R u102 Z1954 102) 104),(R u104 (R u102 Z1954 102) 104)⟩,⟨(R u113 Z2727 113),Z7005,(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3581⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3864,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u24 (R u22 Z1091 22) 24),Z4898,(R u24 (R u22 Z1091 22) 24),(R u24 (R u22 Z1091 22) 24)⟩,⟨Z2183,(R Z6232 u82 82),Z2183,Z2183⟩,⟨(R u90 Z3010 90),(R (R Z7285 u44 44) u82 82),(R u90 Z3010 90),(R u90 Z3010 90)⟩⟩,⟨⟨(R u1 Z426 1),(R Z4100 u76 76),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1341,Z5135,Z1341,Z1341⟩,⟨Z2384,Z6624,Z2384,Z2384⟩,⟨Z3190,Z7657,Z3190,Z3190⟩⟩,⟨⟨Z694,Z4442,Z694,Z694⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5503,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2572 113),Z6871,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3326,(R Z7789 u44 44),Z3326,Z3326⟩⟩,⟨⟨Z939,Z4716,Z939,Z939⟩,⟨Z1996,Z5890,Z1996,Z1996⟩,⟨Z2806,Z7108,Z2806,Z2806⟩,Z3632⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3710,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z980,Z4772,Z980,Z980⟩,⟨Z2084,Z6040,Z2084,Z2084⟩,⟨(R u24 Z2872 24),(R Z7158 u44 44),(R u24 Z2872 24),(R u24 Z2872 24)⟩⟩,⟨⟨(R u1 Z212 1),Z3946,(R u1 Z212 1),(R u1 Z212 1)⟩,⟨(R u24 (R u22 Z1183 22) 24),(R Z4936 u76 76),(R u24 (R u22 Z1183 22) 24),(R u24 (R u22 Z1183 22) 24)⟩,⟨Z2238,(R Z6408 u94 94),Z2238,Z2238⟩,⟨(R Z3094 u44 44),Z7413,(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨Z512,Z4172,Z512,Z512⟩,⟨Z1412,Z5215,Z1412,Z1412⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6712,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 Z3237 63),(R (R Z7700 u44 44) u94 94),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u15 Z741 15),Z4524,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R Z1737 u38 38),Z5661,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u36 Z2653 36),(R Z6915 u82 82),(R u36 Z2653 36),(R u36 Z2653 36)⟩,⟨Z3456,(R Z7845 u44 44),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3761,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R Z1019 u82 82) u88 88),Z4812,(R (R Z1019 u82 82) u88 88),(R (R Z1019 u82 82) u88 88)⟩,⟨Z2135,Z6124,Z2135,Z2135⟩,⟨(R u49 Z2932 49),(R Z7200 u82 82),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R Z294 u86 86),Z4003,(R Z294 u86 86),(R Z294 u86 86)⟩,⟨(R u24 Z1199 24),(R Z5010 u76 76),(R u24 Z1199 24),(R u24 Z1199 24)⟩,⟨Z2313,(R Z6496 u94 94),Z2313,Z2313⟩,⟨Z3119,(R Z7474 u44 44),Z3119,Z3119⟩⟩,⟨⟨Z579,Z4232,Z579,Z579⟩,⟨Z1452,Z5262,Z1452,Z1452⟩,⟨(R u113 Z2526 113),(R Z6761 u82 82),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3262 127),Z7733,(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩,⟨⟨(R u15 Z761 15),Z4622,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R (R (R u36 Z1843 36) u40 40) u44 44),Z5744,(R (R (R u36 Z1843 36) u40 40) u44 44),(R (R (R u36 Z1843 36) u40 40) u44 44)⟩,⟨Z2691,(R Z6982 u94 94),Z2691,Z2691⟩,Z3528⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3830,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u24 (R u22 Z1079 22) 24),Z4855,(R u24 (R u22 Z1079 22) 24),(R u24 (R u22 Z1079 22) 24)⟩,⟨Z2166,(R (R Z6192 u82 82) u94 94),Z2166,Z2166⟩,⟨(R Z2991 u26 26),(R (R Z7252 u44 44) u82 82),(R Z2991 u26 26),(R Z2991 u26 26)⟩⟩,⟨⟨Z380,Z4048,Z380,Z380⟩,⟨Z1274,Z5062,Z1274,Z1274⟩,⟨Z2360,Z6560,Z2360,Z2360⟩,⟨(R u127 Z3154 127),(R Z7641 u94 94),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u79 Z656 79),Z4352,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u22 Z1509 22),Z5443,(R u22 Z1509 22),(R u22 Z1509 22)⟩,⟨(R u49 Z2543 49),Z6840,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u127 Z3295 127),Z7763,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z4680,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u104 (R u102 Z1962 102) 104),Z5848,(R u104 (R u102 Z1962 102) 104),(R u104 (R u102 Z1962 102) 104)⟩,⟨(R u113 Z2739 113),Z7034,(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3589⟩⟩,⟨⟨⟨Z158,Z3874,Z158,Z158⟩,⟨(R u22 Z1095 22),(R Z4904 u76 76),(R u22 Z1095 22),(R u22 Z1095 22)⟩,⟨Z2187,Z6256,Z2187,Z2187⟩,⟨(R u63 Z3019 63),(R Z7292 u82 82),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4112 u76 76),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1366,Z5145,Z1366,Z1366⟩,⟨(R u102 Z2388 102),Z6664,(R u102 Z2388 102),(R u102 Z2388 102)⟩,⟨Z3197,Z7664,Z3197,Z3197⟩⟩,⟨⟨Z702,Z4456,Z702,Z702⟩,⟨Z1629,Z5595,Z1629,Z1629⟩,⟨Z2594,Z6878,Z2594,Z2594⟩,⟨Z3359,Z7793,Z3359,Z3359⟩⟩,⟨⟨Z949,Z4728,Z949,Z949⟩,⟨(R u104 Z2004 104),Z5956,(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u63 Z2821 63),Z7117,(R u63 Z2821 63),(R u63 Z2821 63)⟩,Z3652⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3721,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z984,Z4780,Z984,Z984⟩,⟨Z2105,Z6064,Z2105,Z2105⟩,⟨Z2896,(R Z7173 u82 82),Z2896,Z2896⟩⟩,⟨⟨(R u65 Z232 65),Z3978,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u24 Z1187 24),(R Z4986 u76 76),(R u24 Z1187 24),(R u24 Z1187 24)⟩,⟨Z2271,Z6440,Z2271,Z2271⟩,⟨Z3099,Z7424,Z3099,Z3099⟩⟩,⟨⟨(R u15 Z519 15),Z4184,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R Z1416 u26 26),Z5221,(R Z1416 u26 26),(R Z1416 u26 26)⟩,⟨(R Z2477 u44 44),Z6721,(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨(R u127 Z3248 127),(R Z7708 u94 94),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 Z745 79),Z4534,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u36 Z1770 36),Z5705,(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R u36 Z2659 36),Z6930,(R u36 Z2659 36),(R u36 Z2659 36)⟩,⟨Z3465,Z7849,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3765,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u22 Z1025 22),Z4835,(R u22 Z1025 22),(R u22 Z1025 22)⟩,⟨Z2143,Z6140,Z2143,Z2143⟩,⟨(R u113 Z2947 113),(R (R Z7233 u44 44) u82 82),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u15 Z315 15),Z4018,(R u15 Z315 15),(R u15 Z315 15)⟩,⟨(R u24 Z1207 24),(R Z5041 u76 76),(R u24 Z1207 24),(R u24 Z1207 24)⟩,⟨Z2342,(R (R Z6516 u44 44) u94 94),Z2342,Z2342⟩,⟨(R u63 Z3125 63),Z7484,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R Z591 u44 44),Z4244,(R Z591 u44 44),(R Z591 u44 44)⟩,⟨Z1471,Z5266,Z1471,Z1471⟩,⟨(R u113 Z2530 113),Z6777,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u63 Z3266 63),Z7738,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u15 Z765 15),Z4632,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1886,Z5748,Z1886,Z1886⟩,⟨(R Z2697 u100 100),(R (R Z6987 u44 44) u94 94),(R Z2697 u100 100),(R Z2697 u100 100)⟩,Z3553⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3847,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u22 Z1083 22),Z4879,(R u22 Z1083 22),(R u22 Z1083 22)⟩,⟨Z2173,(R Z6212 u82 82),Z2173,Z2173⟩,⟨(R u90 Z3001 90),(R (R Z7260 u44 44) u82 82),(R u90 Z3001 90),(R u90 Z3001 90)⟩⟩,⟨⟨(R u104 Z397 104),(R Z4064 u76 76),(R u104 Z397 104),(R u104 Z397 104)⟩,⟨(R u90 Z1324 90),Z5089,(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨(R u102 Z2376 102),Z6580,(R u102 Z2376 102),(R u102 Z2376 102)⟩,⟨(R u127 Z3166 127),(R Z7647 u44 44),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z660 79),Z4362,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1516,Z5458,Z1516,Z1516⟩,⟨(R u49 Z2547 49),Z6845,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨(R u127 Z3300 127),Z7772,(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨(R u22 Z877 22),Z4692,(R u22 Z877 22),(R u22 Z877 22)⟩,⟨(R u104 (R u102 Z1966 102) 104),Z5860,(R u104 (R u102 Z1966 102) 104),(R u104 (R u102 Z1966 102) 104)⟩,⟨(R u22 Z2768 22),(R Z7051 u82 82),(R u22 Z2768 22),(R u22 Z2768 22)⟩,Z3596⟩⟩,⟨⟨⟨Z162,Z3879,Z162,Z162⟩,⟨(R u24 Z1130 24),(R Z4917 u76 76),(R u24 Z1130 24),(R u24 Z1130 24)⟩,⟨Z2204,(R Z6276 u44 44),Z2204,Z2204⟩,⟨(R u63 Z3037 63),Z7333,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u65 Z450 65),Z4130,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1389,Z5171,Z1389,Z1389⟩,⟨(R u102 Z2392 102),(R Z6680 u44 44),(R u102 Z2392 102),(R u102 Z2392 102)⟩,⟨Z3203,(R Z7678 u44 44),Z3203,Z3203⟩⟩,⟨⟨Z719,Z4470,Z719,Z719⟩,⟨(R (R Z1656 u88 88) u94 94),Z5604,(R (R Z1656 u88 88) u94 94),(R (R Z1656 u88 88) u94 94)⟩,⟨(R u49 Z2598 49),(R Z6884 u82 82),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3395,Z7807,Z3395,Z3395⟩⟩,⟨⟨Z966,(R Z4738 u76 76),Z966,Z966⟩,⟨(R u104 (R u102 Z2058 102) 104),Z5980,(R u104 (R u102 Z2058 102) 104),(R u104 (R u102 Z2058 102) 104)⟩,⟨(R u127 Z2837 127),(R (R Z7123 u44 44) u94 94),(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3666⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3735,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u24 Z988 24),Z4800,(R u24 Z988 24),(R u24 Z988 24)⟩,⟨Z2112,(R Z6084 u44 44),Z2112,Z2112⟩,⟨(R Z2907 u88 88),(R Z7186 u82 82),(R Z2907 u88 88),(R Z2907 u88 88)⟩⟩,⟨⟨Z247,Z3983,Z247,Z247⟩,⟨(R u24 Z1191 24),(R Z4990 u76 76),(R u24 Z1191 24),(R u24 Z1191 24)⟩,⟨(R (R Z2290 u76 76) u100 100),Z6460,(R (R Z2290 u76 76) u100 100),(R (R Z2290 u76 76) u100 100)⟩,⟨Z3109,(R Z7435 u94 94),Z3109,Z3109⟩⟩,⟨⟨(R u79 Z551 79),Z4202,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1425,Z5244,Z1425,Z1425⟩,⟨(R u104 Z2498 104),Z6729,(R u104 Z2498 104),(R u104 Z2498 104)⟩,⟨(R u127 Z3252 127),(R Z7722 u94 94),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u79 Z750 79),Z4541,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R Z1813 u100 100),Z5730,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u36 Z2666 36),(R Z6941 u44 44),(R u36 Z2666 36),(R u36 Z2666 36)⟩,Z3493⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3793,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1069,Z4841,Z1069,Z1069⟩,⟨Z2153,Z6160,Z2153,Z2153⟩,⟨Z2965,(R (R Z7239 u82 82) u94 94),Z2965,Z2965⟩⟩,⟨⟨(R u79 Z334 79),Z4028,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R Z1259 u26 26),(R Z5050 u76 76),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2347,(R Z6528 u94 94),Z2347,Z2347⟩,⟨(R u63 Z3136 63),(R Z7573 u44 44),(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R u15 Z622 15),Z4320,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R Z1495 u94 94),Z5307,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u113 Z2534 113),Z6820,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u63 Z3270 63),Z7746,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u79 Z786 79),Z4648,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1923,Z5752,Z1923,Z1923⟩,⟨(R u49 Z2706 49),(R Z6996 u44 44),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3574⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3858,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u24 (R u22 Z1087 22) 24),Z4888,(R u24 (R u22 Z1087 22) 24),(R u24 (R u22 Z1087 22) 24)⟩,⟨Z2177,(R Z6225 u82 82),Z2177,Z2177⟩,⟨(R u90 Z3006 90),(R (R Z7278 u44 44) u82 82),(R u90 Z3006 90),(R u90 Z3006 90)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4080 u76 76),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R (R u90 Z1337 90) u94 94),Z5116,(R (R u90 Z1337 90) u94 94),(R (R u90 Z1337 90) u94 94)⟩,⟨Z2380,Z6600,Z2380,Z2380⟩,⟨Z3184,Z7652,Z3184,Z3184⟩⟩,⟨⟨Z689,Z4424,Z689,Z689⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5462,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2551 49),Z6852,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3320,Z7784,Z3320,Z3320⟩⟩,⟨⟨Z925,Z4704,Z925,Z925⟩,⟨Z1977,Z5869,Z1977,Z1977⟩,⟨(R u102 Z2791 102),(R Z7071 u94 94),(R u102 Z2791 102),(R u102 Z2791 102)⟩,Z3616⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),Z3883,(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨Z1168,(R Z4922 u76 76),Z1168,Z1168⟩,⟨(R Z2214 u44 44),Z6292,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u127 Z3051 127),Z7354,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z463,Z4144,Z463,Z463⟩,⟨Z1394,Z5185,Z1394,Z1394⟩,⟨Z2401,Z6692,Z2401,Z2401⟩,⟨Z3224,Z7682,Z3224,Z3224⟩⟩,⟨⟨(R Z723 u94 94),Z4488,(R Z723 u94 94),(R Z723 u94 94)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5640,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2623 113),(R Z6905 u82 82),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3420,Z7816,Z3420,Z3420⟩⟩,⟨⟨(R u24 Z971 24),Z4751,(R u24 Z971 24),(R u24 Z971 24)⟩,⟨(R u104 Z2065 104),Z6000,(R u104 Z2065 104),(R u104 Z2065 104)⟩,⟨(R u127 Z2847 127),Z7131,(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3684⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28756 ok28756)
