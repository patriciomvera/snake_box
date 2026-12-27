import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1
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
private def s38363 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3309863) (lf 74772965195784) (lf 57349)) (node (lf 1319055) (lf 119857706909748) (lf 97862709379122) (lf 1319055)) (node (lf 8389107765) (lf 9150593950447406153752) (lf 8389107765) (lf 8389107765)) (node (lf 16711999657) (lf 9298276029010826690656) (lf 16711999657) (lf 16711999657))) (node (node (lf 9731907717) (lf 3277139) (lf 9002749779680795328532) (lf 9731907717)) (node (lf 8486285992611741450374) (lf 981902379597906006) (lf 9003074076237361938520) (lf 8486285992611741450374)) (node (lf 15772246155) (lf 927837192024866862) (lf 15772246155) (lf 15772246155)) (node (lf 1990771) (lf 1099000914557960212) (lf 1990771) (lf 1990771))) (node (node (lf 720655664502898824) (lf 878287698908119056) (lf 8707691955289546227748) (lf 720655664502898824)) (node (lf 3288719377) (lf 783705503489703952) (lf 3288719377) (lf 3288719377)) (node (lf 103367511432038389123694614) (lf 9297978763947629002798) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 17249018041) (lf 122607894986800) (lf 17249018041) (lf 17249018041))) (node (node (lf 119307280507029) (lf 864780749122306076) (lf 972870983906459690) (lf 119307280507029)) (node (lf 1515577) (lf 702645108243398680) (lf 1515577) (lf 1515577)) (node (lf 778319) (lf 8043744286519220420662) (lf 778319) (lf 778319)) (node (lf 8658067569) (lf 129757338239044) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 1597579) (lf 3424565) (lf 738667309266403340) (lf 1597579)) (node (lf 4362346525) (lf 981884785264377910) (lf 1098979471933276216) (lf 4362346525)) (node (lf 96718788228421268288241696) (lf 6862972507520915324956) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 16846266603) (lf 860288693024784392) (lf 16846266603) (lf 16846266603))) (node (node (lf 11476770955) (lf 3375457) (lf 9002812830075578630164) (lf 11476770955)) (node (lf 3154468875) (lf 1080987068958376032) (lf 3154468875) (lf 3154468875)) (node (lf 44535523106831) (lf 927841590071377974) (lf 44535523106831) (lf 44535523106831)) (node (lf 68727329415221) (lf 891817740586237988) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 14161240211) (lf 878307490117713936) (lf 7969903257133114802212) (lf 14161240211)) (node (lf 133603213631667) (lf 981863889644191760) (lf 133603213631667) (lf 133603213631667)) (node (lf 1777879) (lf 8265123225404600696878) (lf 1777879) (lf 1777879)) (node (lf 9298289549712696230074) (lf 134148203995184) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 1269787) (lf 107214062026798) (lf 101159096746032) (lf 1269787)) (node (lf 136902151184567) (lf 1080956279747117080) (lf 136902151184567) (lf 136902151184567)) (node (lf 1153045214564909216) (lf 8855446063959214129210) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 17248952513) (lf 1099000918718709842) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 10000343173) (lf 3375425) (lf 828739301008605196) (lf 10000343173)) (node (lf 15100813457) (lf 1008913531397734458) (lf 5369266236) (lf 15100813457)) (node (lf 178127595151426) (lf 1116978477548339228) (lf 178127595151426) (lf 178127595151426)) (node (lf 139104396091621) (lf 1004403881369075724) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 702640716170477700) (lf 3482023) (lf 6789167521225479897124) (lf 702640716170477700)) (node (lf 7315218469) (lf 6862873421732043227152) (lf 7315218469) (lf 7315218469)) (node (lf 1513271053890756624) (lf 1116998271979421760) (lf 1513271053890756624) (lf 1513271053890756624)) (node (lf 1135043461982863588) (lf 1098968476817285156) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 10268876933) (lf 107213659242520) (lf 828753594659766310) (lf 10268876933)) (node (lf 64324987412517) (lf 8264979093723850162192) (lf 64324987412517) (lf 64324987412517)) (node (lf 136904298930329) (lf 1116994970222805044) (lf 136904298930329) (lf 136904298930329)) (node (lf 1153060609606975724) (lf 1004411580903374904) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 33537050976269) (lf 131952670957680) (lf 129749620326448) (lf 33537050976269)) (node (lf 32439015923739) (lf 927825091356950552) (lf 32439015923739) (lf 32439015923739)) (node (lf 1925283) (lf 8855446067257749012544) (lf 1925283) (lf 1925283)) (node (lf 3457297) (lf 6272631650169745866760) (lf 3457297) (lf 3457297)))) (node (node (node (lf 11208417415) (lf 3260743) (lf 972854491232043020) (lf 11208417415)) (node (lf 1026913085091496068) (lf 1116998271643877440) (lf 1062968266563715132) (lf 1026913085091496068)) (node (lf 14430036103) (lf 7896134290838605381660) (lf 14430036103) (lf 14430036103)) (node (lf 16040943791) (lf 122605479002132) (lf 16040943791) (lf 16040943791))) (node (node (lf 1187857) (lf 3219847) (lf 909817289648767012) (lf 1187857)) (node (lf 1433647) (lf 8043483056850111528976) (lf 1433647) (lf 1433647)) (node (lf 16443400341) (lf 1117015864165466208) (lf 16443400341) (lf 16443400341)) (node (lf 9150697582724241866934) (lf 122606687322150) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 14429905047) (lf 1008895936929988632) (lf 9002983976757023670310) (lf 14429905047)) (node (lf 30239992635415) (lf 8043744265628499492880) (lf 30239992635415) (lf 30239992635415)) (node (lf 999919527894007962) (lf 1117012562409111604) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 2105591) (lf 122609103093820) (lf 2105591) (lf 2105591))) (node (node (lf 87971467526284) (lf 1008901984982138926) (lf 115454224498736) (lf 87971467526284)) (node (lf 4362575931) (lf 7896071238244798824472) (lf 4362575931) (lf 4362575931)) (node (lf 15906676901) (lf 9150593980134220103758) (lf 15906676901) (lf 15906676901)) (node (lf 3440925) (lf 74771354484744) (lf 3440925) (lf 3440925))))) (node (node (node (node (lf 155655) (lf 3457325) (lf 1098953083654373384) (lf 155655)) (node (lf 1269903) (lf 131952334995508) (lf 7969903264829696196658) (lf 1269903)) (node (lf 532543) (lf 783718704608559132) (lf 532543) (lf 532543)) (node (lf 2040037) (lf 14965833791) (lf 2040037) (lf 2040037))) (node (node (lf 92919001391241) (lf 3490135) (lf 801722100888240148) (lf 92919001391241)) (node (lf 92919941079177) (lf 1080981571400237142) (lf 92919941079177) (lf 92919941079177)) (node (lf 129207314768011) (lf 1135002774884286510) (lf 129207314768011) (lf 129207314768011)) (node (lf 7718199347) (lf 105014366699556) (lf 7718199347) (lf 7718199347))) (node (node (lf 87970662154376) (lf 107213659176976) (lf 909817289648865316) (lf 87970662154376)) (node (lf 62125695688721) (lf 7600842263873569800208) (lf 62125695688721) (lf 62125695688721)) (node (lf 9076798002144061571222) (lf 7600923345159537033262) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 8389615707) (lf 12818350128) (lf 8389615707) (lf 8389615707))) (node (node (lf 119307817394325) (lf 963877533110681628) (lf 972870983906525226) (lf 119307817394325)) (node (lf 35737953558553) (lf 8264843990133075312664) (lf 35737953558553) (lf 35737953558553)) (node (lf 1827023) (lf 9150593966940080570422) (lf 1827023) (lf 1827023)) (node (lf 8658034785) (lf 972886383981690950) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 1089541) (lf 3506487) (lf 7748371178268217606156) (lf 1089541)) (node (lf 6509830169) (lf 1080971125167358006) (lf 7969903268128231079992) (lf 6509830169)) (node (lf 140750441922744) (lf 8043564128240474112028) (lf 140750441922744) (lf 140750441922744)) (node (lf 16040943787) (lf 1004411577682149384) (lf 16040943787) (lf 16040943787))) (node (node (lf 11476885643) (lf 3490145) (lf 972858889278554132) (lf 11476885643)) (node (lf 129205167022219) (lf 1135030264486920288) (lf 129205167022219) (lf 129205167022219)) (node (lf 1071978770998051014) (lf 1116992774421282870) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 13724936103172250681444) (lf 105014366961700) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 29139004497941) (lf 981891930814890000) (lf 1062939679261327396) (lf 29139004497941)) (node (lf 1089973376620322978) (lf 1134986279256490000) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 123709622509721) (lf 9298167915131978907694) (lf 123709622509721) (lf 123709622509721)) (node (lf 68727329366109) (lf 122607492366386) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 6107389979) (lf 102265857007674) (lf 101160438923312) (lf 6107389979)) (node (lf 106115288604825) (lf 6715398552731947221016) (lf 106115288604825) (lf 106115288604825)) (node (lf 106994141370981130044981282) (lf 7896134310629814681664) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3219847) (lf 1098997069152944216) (lf 3219847) (lf 3219847)))) (node (node (node (lf 11074183301) (lf 3506497) (lf 76971183046668) (lf 11074183301)) (node (lf 319523) (lf 1135009371618508858) (lf 1062958370958917692) (lf 319523)) (node (lf 1459221259480481796) (lf 7084387479601361141788) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 1135039063399416036) (lf 1004418175020449804) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 5301723147) (lf 3277173) (lf 7453250307880231714852) (lf 5301723147)) (node (lf 4094042149) (lf 8043465042451602014224) (lf 4094042149) (lf 4094042149)) (node (lf 12470512453668770955282) (lf 1080977171541786702) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 8121147479) (lf 860285396503117862) (lf 8121147479) (lf 8121147479))) (node (node (lf 1677910035) (lf 107212584681496) (lf 909818389160394790) (lf 1677910035)) (node (lf 64325524332597) (lf 7600923328666862616592) (lf 64325524332597) (lf 64325524332597)) (node (lf 51133398278171) (lf 981890277923356724) (lf 51133398278171) (lf 51133398278171)) (node (lf 140754468897004) (lf 122607895183416) (lf 140754468897004) (lf 140754468897004))) (node (node (lf 85835946946058649289785356) (lf 138549740724348) (lf 5369266224) (lf 85835946946058649289785356)) (node (lf 94905178124558541550665754) (lf 1080947480969248792) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 8929278100447367282850) (lf 9298239982621621616704) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3195157) (lf 738665111048454152) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1122313) (lf 3195211) (lf 76971988615180) (lf 1122313)) (node (lf 10846928735012479320070) (lf 963883580894396494) (lf 972886377069330500) (lf 10846928735012479320070)) (node (lf 1630345) (lf 9298086840443081441308) (lf 1630345) (lf 1630345)) (node (lf 8855513644349823500462) (lf 1004403881905946644) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 26939175837705) (lf 3506557) (lf 1062939679261065252) (lf 26939175837705)) (node (lf 61026049810471) (lf 9297861653864642740240) (lf 61026049810471) (lf 61026049810471)) (node (lf 134154915823764) (lf 1135043456814514296) (lf 134154915823764) (lf 134154915823764)) (node (lf 113643749955258445950812216) (lf 1098969576328912934) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 48929945346057) (lf 1116982327987077144) (lf 93463857463338) (lf 48929945346057)) (node (lf 101717107957927) (lf 8265123208911926280208) (lf 101717107957927) (lf 101717107957927)) (node (lf 68725987057755) (lf 1117024657037197364) (lf 68725987057755) (lf 68725987057755)) (node (lf 2056439) (lf 14966030396) (lf 2056439) (lf 2056439))) (node (node (lf 778273) (lf 1116988376039227438) (lf 134148203872304) (lf 778273)) (node (lf 33539064504349) (lf 9298023787849274884120) (lf 33539064504349) (lf 33539064504349)) (node (lf 6912794663) (lf 8265123247394833252438) (lf 6912794663) (lf 6912794663)) (node (lf 3408159) (lf 972852292208689160) (lf 3408159) (lf 3408159))))) (node (node (node (node (lf 1204357) (lf 3309873) (lf 666609713886167052) (lf 1204357)) (node (lf 1564823) (lf 138549404860468) (lf 8707836078174203740210) (lf 1564823)) (node (lf 1581247) (lf 963862689703706652) (lf 1581247) (lf 1581247)) (node (lf 16712081577) (lf 860277697908342792) (lf 16712081577) (lf 16712081577))) (node (node (lf 6198790635083801870468) (lf 3359067) (lf 891794094777827348) (lf 6198790635083801870468)) (node (lf 11342766217) (lf 1008926174237950042) (lf 11342766217) (lf 11342766217)) (node (lf 1654924) (lf 113260972589108) (lf 1654924) (lf 1654924)) (node (lf 16443662515) (lf 1004400584444756004) (lf 16443662515) (lf 16443662515))) (node (node (lf 5570453523) (lf 107212047810576) (lf 90166127984676) (lf 5570453523)) (node (lf 62126769446929) (lf 8855220860888101011472) (lf 62126769446929) (lf 62126769446929)) (node (lf 66526963769431) (lf 8855301942174068244526) (lf 66526963769431) (lf 66526963769431)) (node (lf 16980599019) (lf 12818448432) (lf 16980599019) (lf 16980599019))) (node (node (lf 101715631349897) (lf 1008913529384468508) (lf 9002983978956046925866) (lf 101715631349897)) (node (lf 66524816023605) (lf 783718704340123672) (lf 66524816023605) (lf 66524816023605)) (node (lf 106390194929471084095537232) (lf 8043645209526441345082) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (node (lf 8657838145) (lf 1098987168514957382) (lf 8657838145) (lf 8657838145)))) (node (node (node (lf 4630585349) (lf 3277113) (lf 747674507984289804) (lf 4630585349)) (node (lf 10805813401) (lf 1135014320695902262) (lf 7969939296925250109496) (lf 10805813401)) (node (lf 1597507) (lf 9297942725255005323292) (lf 1597507) (lf 1597507)) (node (lf 1941613) (lf 122604674056200) (lf 1941613) (lf 1941613))) (node (node (lf 1946296333) (lf 3260771) (lf 9002920916466635718676) (lf 1946296333)) (node (lf 1053944578863022218) (lf 1135039060579942512) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 8781650092016033906830) (lf 1080966176425508922) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 13724936103172250566708) (lf 972882533879054372) (lf 13724936103172250566708) (lf 13724936103172250566708))) (node (node (lf 10182836929063844724740) (lf 1080971122617221136) (lf 972867685640241188) (lf 10182836929063844724740)) (node (lf 33538930286643) (lf 8043600150440423374864) (lf 33538930286643) (lf 33538930286643)) (node (lf 1843417) (lf 837769590141796404) (lf 1843417) (lf 1843417)) (node (lf 114852675792889672658419804) (lf 972882534818578482) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 14698127515) (lf 113262785265742) (lf 1062950674377408560) (lf 14698127515)) (node (lf 864792845495894168) (lf 8043564126041450856472) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 1876163) (lf 9150512907644345892928) (lf 1876163) (lf 1876163)) (node (lf 3178761) (lf 6051162634893771505672) (lf 3178761) (lf 3178761)))) (node (node (node (lf 2617368583) (lf 3195205) (lf 1098955282677366796) (lf 2617368583)) (node (lf 1400995) (lf 963875884313002048) (lf 1062960569982206012) (lf 1400995)) (node (lf 12027736550504854511682) (lf 8855274910680699322396) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 7584211023) (lf 860277698713649172) (lf 7584211023) (lf 7584211023))) (node (node (lf 9731956871) (lf 3375481) (lf 765702102780821540) (lf 9731956871)) (node (lf 7315365937) (lf 9297843639466133225488) (lf 7315365937) (lf 7315365937)) (node (lf 16309248211) (lf 1080981569588297814) (lf 16309248211) (lf 16309248211)) (node (lf 16712130791) (lf 105014501015590) (lf 16712130791) (lf 16712130791))) (node (node (lf 10268893331) (lf 878304192119652376) (lf 1062940778772693030) (lf 10268893331)) (node (lf 33538661720085) (lf 8855301925681393827856) (lf 33538661720085) (lf 33538661720085)) (node (lf 67626072694859) (lf 1135012667535654964) (lf 67626072694859) (lf 67626072694859)) (node (lf 1007735) (lf 122607895281720) (lf 1007735) (lf 1007735))) (node (node (lf 85837127663781805736230924) (lf 819750800632234030) (lf 134148203774000) (lf 85837127663781805736230924)) (node (lf 138001260109995) (lf 7600878297068635340824) (lf 138001260109995) (lf 138001260109995)) (node (lf 7315693605) (lf 8855401038958056620110) (lf 7315693605) (lf 7315693605)) (node (lf 3326229) (lf 7305658325498614562824) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1188963496839159814) (lf 3457359) (lf 9003074034455920082956) (lf 1188963496839159814)) (node (lf 100617059377319) (lf 1008919579315667022) (lf 1062968266563715140) (lf 100617059377319)) (node (lf 58829979607051) (lf 9150593952646429409308) (lf 58829979607051) (lf 58829979607051)) (node (lf 13577380161132323242032) (lf 1004411578487455764) (lf 13577380161132323242032) (lf 13577380161132323242032))) (node (node (lf 82208726765350394861289480) (lf 3408255) (lf 801730898994544676) (lf 82208726765350394861289480)) (node (lf 131403384971407) (lf 864783497096069136) (lf 131403384971407) (lf 131403384971407)) (node (lf 48934106587207) (lf 927837185984856110) (lf 48934106587207) (lf 48934106587207)) (node (lf 16712130805) (lf 860288695306485802) (lf 16712130805) (lf 16712130805))) (node (node (lf 48932092846089) (lf 92369916755996) (lf 1098971775351783466) (lf 48932092846089)) (node (lf 135802102669479) (lf 8855446040869469945872) (lf 135802102669479) (lf 135802102669479)) (node (lf 1567320846489067610) (lf 7896071254737473241142) (lf 1567320846489067610) (lf 1567320846489067610)) (node (lf 2023663) (lf 122608834625604) (lf 2023663) (lf 2023663))) (node (node (lf 188431) (lf 107214597963828) (lf 1062968266563715120) (lf 188431)) (node (lf 68723570860061) (lf 8855364980474223640600) (lf 68723570860061) (lf 68723570860061)) (node (lf 1892519) (lf 8855446079352376918102) (lf 1892519) (lf 1892519)) (node (lf 3522847) (lf 6789203534629336137736) (lf 3522847) (lf 3522847))))) (node (node (node (node (lf 1204359) (lf 3277107) (lf 738667307924226060) (lf 1204359)) (node (lf 8191210140627507527822) (lf 878307492667850806) (lf 101160438956088) (lf 8191210140627507527822)) (node (lf 1581121) (lf 1116985077034582044) (lf 1581121) (lf 1581121)) (node (lf 1925227) (lf 1004393985495842824) (lf 1925227) (lf 1925227))) (node (node (lf 2885804043) (lf 3539291) (lf 1062930883168043028) (lf 2885804043)) (node (lf 12416524425) (lf 1117012567442522202) (lf 12416524425) (lf 12416524425)) (node (lf 1933452) (lf 131952670539828) (lf 1933452) (lf 1933452)) (node (lf 16846315699) (lf 122606552842276) (lf 16846315699) (lf 16846315699))) (node (node (lf 14161191059) (lf 878304191582781456) (lf 1062939679261229092) (lf 14161191059)) (node (lf 92487031301390908245950482) (lf 837748699420852240) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 1549304248956297302) (lf 9298086850338686091310) (lf 1549304248956297302) (lf 1549304248956297302)) (node (lf 16846315707) (lf 14966030384) (lf 16846315707) (lf 16846315707))) (node (node (lf 7969822190145161576596) (lf 1116999920441557020) (lf 97861098684464) (lf 7969822190145161576596)) (node (lf 11511308769138242404404) (lf 927833892416241688) (lf 11511308769138242404404) (lf 11511308769138242404404)) (node (lf 140752589668568) (lf 8043708259921224646714) (lf 140752589668568) (lf 140752589668568)) (node (lf 17249050817) (lf 134155384815696) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 2483200005) (lf 3440955) (lf 765688907835981836) (lf 2483200005)) (node (lf 10805780625) (lf 963872585778118714) (lf 9002983986652628320312) (lf 10805780625)) (node (lf 680003) (lf 963856087936040988) (lf 680003) (lf 680003)) (node (lf 13429788193594314408036) (lf 1099000913752653832) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 86321394720901) (lf 3375473) (lf 747687702123823140) (lf 86321394720901)) (node (lf 3288686605) (lf 756688309945827344) (lf 3288686605) (lf 3288686605)) (node (lf 62128917192721) (lf 963875884648546368) (lf 62128917192721) (lf 62128917192721)) (node (lf 139104933028069) (lf 1062954526426628132) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 10268876947) (lf 1135014318145765392) (lf 9003074047650059616292) (lf 10268876947)) (node (lf 33538661834789) (lf 9297978747454954586128) (lf 33538661834789) (lf 33538661834789)) (node (lf 1777817) (lf 1116992771199516724) (lf 1777817) (lf 1777817)) (node (lf 114852675792886373586534460) (lf 105015708975160) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 14698111115) (lf 123156577386531) (lf 111055640952880) (lf 14698111115)) (node (lf 9150449853405433495704) (lf 9297942723055982067736) (lf 9150449853405433495704) (lf 9150449853405433495704)) (node (lf 1892547) (lf 9150548936441364922432) (lf 1892547) (lf 1892547)) (node (lf 3293449) (lf 666607514862911496) (lf 3293449) (lf 3293449)))) (node (node (node (lf 11208302727) (lf 3342661) (lf 76970377838604) (lf 11208302727)) (node (lf 6778429477) (lf 1008911880586788928) (lf 134148203872316) (lf 6778429477)) (node (lf 14430101703) (lf 8265006121918684200988) (lf 14430101703) (lf 14430101703)) (node (lf 16175194343) (lf 1004393986301149204) (lf 16175194343) (lf 16175194343))) (node (node (lf 13892706443) (lf 3473785) (lf 828752495148138532) (lf 13892706443)) (node (lf 7315169293) (lf 6715317483540607893520) (lf 7315169293) (lf 7315169293)) (node (lf 133605361344659) (lf 1080983768611553370) (lf 133605361344659) (lf 133605361344659)) (node (lf 16577880247) (lf 1004411579695415334) (lf 16577880247) (lf 16577880247))) (node (node (lf 12282159251) (lf 927848735823216664) (lf 91265639612454) (lf 12282159251)) (node (lf 93091568025198314593337364) (lf 8043708236831480463376) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 104576584825608357357895706) (lf 981902372551442484) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 974943) (lf 1099000916973879352) (lf 974943) (lf 974943))) (node (node (lf 720662262378037388) (lf 927837191689322542) (lf 1098987168514752560) (lf 720662262378037388)) (node (lf 1126004372998078618) (lf 7084387477402337886232) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1941733) (lf 8855419053356566134862) (lf 1941733) (lf 1941733)) (node (lf 3473689) (lf 765686707470549000) (lf 3473689) (lf 3473689)))) (node (node (node (lf 92919001325703) (lf 3244369) (lf 6789140490831622602772) (lf 92919001325703)) (node (lf 100617059360903) (lf 1117005970372755534) (lf 9002983996548232970314) (lf 100617059360903)) (node (lf 15772278987) (lf 9298275991627431346204) (lf 15772278987) (lf 15772278987)) (node (lf 13577380161132188794928) (lf 1004421474092253204) (lf 13577380161132188794928) (lf 13577380161132188794928))) (node (node (lf 82209907429036952849055752) (lf 3539327) (lf 828752495416639524) (lf 82209907429036952849055752)) (node (lf 1071961176664260750) (lf 1008898685172187152) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 65426781003799) (lf 1135002771930906670) (lf 65426781003799) (lf 65426781003799)) (node (lf 141303956283577) (lf 972882534281707562) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 84628054252200188107210760) (lf 89620667072540) (lf 93463052255274) (lf 84628054252200188107210760)) (node (lf 9076653869361651925158) (lf 9298239956233342550032) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1826911) (lf 9298023804341949300790) (lf 1826911) (lf 1826911)) (node (lf 1958079) (lf 122610042732612) (lf 1958079) (lf 1958079))) (node (node (lf 778255) (lf 107215269134388) (lf 1099008059235991600) (lf 778255)) (node (lf 4362575901) (lf 8265123213309972791320) (lf 4362575901) (lf 4362575901)) (node (lf 15503777959) (lf 9150666044325327929434) (lf 15503777959) (lf 15503777959)) (node (lf 3309861) (lf 828737103596027912) (lf 3309861) (lf 3309861)))))) (node (node (node (node (node (lf 90117) (lf 3326247) (lf 1062924286098374664) (lf 90117)) (node (lf 1564833) (lf 119859854393396) (lf 1062947375842558002) (lf 1564833)) (node (lf 68723570810909) (lf 9298167903037351002136) (lf 68723570810909) (lf 68723570810909)) (node (lf 1892521) (lf 9298276037806919712880) (lf 1892521) (lf 1892521))) (node (node (lf 92919001325701) (lf 3342675) (lf 747678905225494548) (lf 92919001325701)) (node (lf 8486322021408760414342) (lf 1008923975214694486) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 129207314800843) (lf 1008901985317683246) (lf 129207314800843) (lf 129207314800843)) (node (lf 7852679251) (lf 860278799299035172) (lf 7852679251) (lf 7852679251))) (node (node (lf 79724123619464) (lf 92368640696336) (lf 9002839860469435924516) (lf 79724123619464)) (node (lf 7583703087) (lf 6715398548333900709904) (lf 7583703087) (lf 7583703087)) (node (lf 119311441748167) (lf 7084387489496965791790) (lf 119311441748167) (lf 119311441748167)) (node (lf 16711884985) (lf 12818284592) (lf 16711884985) (lf 16711884985))) (node (node (lf 101715094462601) (lf 878307490923020316) (lf 93464662868010) (lf 101715094462601)) (node (lf 35737953558581) (lf 7084252369413516525592) (lf 35737953558581) (lf 35737953558581)) (node (lf 1843423) (lf 8855401025763917086774) (lf 1843423) (lf 1843423)) (node (lf 8658067553) (lf 134148203995204) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 1335443) (lf 3359031) (lf 7305649320498383061004) (lf 1335443)) (node (lf 6509830173) (lf 1008906383028650038) (lf 101160439021624) (lf 6509830173)) (node (lf 96718788228421268288176160) (lf 7084333436405832597532) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 15906726091) (lf 1004403881100640264) (lf 15906726091) (lf 15906726091))) (node (node (lf 13624254603) (lf 3408225) (lf 828743699323617300) (lf 13624254603)) (node (lf 7181033515) (lf 1117015863829921888) (lf 7181033515) (lf 7181033515)) (node (lf 100949364644900102929465358) (lf 963870387090407478) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 68727597867061) (lf 1004411579561197604) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 14161436819) (lf 927831143100301328) (lf 8707773020082839044132) (lf 14161436819)) (node (lf 133602945163411) (lf 1008885487811067920) (lf 133602945163411) (lf 133602945163411)) (node (lf 16711885015) (lf 8855419035764380090414) (lf 16711885015) (lf 16711885015)) (node (lf 2072701) (lf 134155384815664) (lf 2072701) (lf 2072701))) (node (node (lf 3959660571) (lf 11275624500) (lf 101159633616944) (lf 3959660571)) (node (lf 101717107875993) (lf 1116985076766146584) (lf 101717107875993) (lf 101717107875993)) (node (lf 843877) (lf 9150593969139103825978) (lf 843877) (lf 843877)) (node (lf 17248821441) (lf 118753631895640) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 11074084997) (lf 3408193) (lf 76969840869388) (lf 11074084997)) (node (lf 15101075617) (lf 1080966176089964602) (lf 118753161936956) (lf 15101075617)) (node (lf 178125514752004) (lf 1134992876326256668) (lf 178125514752004) (lf 178125514752004)) (node (lf 16175177957) (lf 105012756250636) (lf 16175177957) (lf 16175177957))) (node (node (lf 1171471) (lf 3506545) (lf 765702100633337892) (lf 1171471)) (node (lf 4093992973) (lf 7084234350616960499728) (lf 4093992973) (lf 4093992973)) (node (lf 1728595) (lf 1135012670488936512) (lf 1728595) (lf 1728595)) (node (lf 2023543) (lf 1099000915631702052) (lf 2023543) (lf 2023543))) (node (node (lf 10537312389) (lf 783715955561054232) (lf 91263492030502) (lf 10537312389)) (node (lf 64324987412501) (lf 8855274904083629555728) (lf 64324987412501) (lf 64324987412501)) (node (lf 16711884953) (lf 1135009369000722484) (lf 16711884953) (lf 16711884953)) (node (lf 140754468946164) (lf 1004413779926663224) (lf 140754468946164) (lf 140754468946164))) (node (node (lf 51129237020685) (lf 131954482937968) (lf 134148203708464) (lf 51129237020685)) (node (lf 67623924949035) (lf 963853888912785432) (lf 67623924949035) (lf 67623924949035)) (node (lf 1990851) (lf 9150593972437638709312) (lf 1990851) (lf 1990851)) (node (lf 3490065) (lf 738665108900970504) (lf 3490065) (lf 3490065)))) (node (node (node (lf 13355901063) (lf 3293511) (lf 76971988451340) (lf 13355901063)) (node (lf 125355399856260) (lf 1116999922857476160) (lf 1098997064119550012) (lf 125355399856260)) (node (lf 15503777927) (lf 8043708243428550230044) (lf 15503777927) (lf 15503777927)) (node (lf 16040911055) (lf 860285395295158292) (lf 16040911055) (lf 16040911055))) (node (node (lf 26939175854093) (lf 3375485) (lf 90165322580004) (lf 26939175854093)) (node (lf 26941189349415) (lf 8264843985735028801552) (lf 26941189349415) (lf 26941189349415)) (node (lf 16443449493) (lf 1135030262674980960) (lf 16443449493) (lf 16443449493)) (node (lf 2039929) (lf 1062954526560845862) (lf 2039929) (lf 2039929))) (node (node (lf 7896026202252887867526) (lf 1008913529116033048) (lf 828755793683021866) (lf 7896026202252887867526)) (node (lf 65424633258023) (lf 8265105194513416765456) (lf 65424633258023) (lf 65424633258023)) (node (lf 1126021967331868826) (lf 1080987063388209204) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 2105583) (lf 14965932092) (lf 2105583) (lf 2105583))) (node (node (lf 270363) (lf 1008913530592428078) (lf 118753162035248) (lf 270363)) (node (lf 35738222026781) (lf 8265006119719660945432) (lf 35738222026781) (lf 35738222026781)) (node (lf 16443547813) (lf 9298167932724164952142) (lf 16443547813) (lf 16443547813)) (node (lf 3490077) (lf 891787497708060680) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3359023) (lf 8707836055084459556872) (lf 77978150488493595035746308)) (node (lf 1564827) (lf 131954482479156) (lf 1098976173398556722) (lf 1564827)) (node (lf 516155) (lf 92369446141980) (lf 516155) (lf 516155)) (node (lf 16711983273) (lf 118760074371160) (lf 16711983273) (lf 16711983273))) (node (node (lf 10268844169) (lf 3211609) (lf 828743699055116308) (lf 10268844169)) (node (lf 11342766245) (lf 1117010366271782998) (lf 11342766245) (lf 11342766245)) (node (lf 8634058124478159274122) (lf 100066832859188) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16577896691) (lf 90166329212964) (lf 16577896691) (lf 16577896691))) (node (node (lf 1204243) (lf 783715955024183312) (lf 90165322678308) (lf 1204243)) (node (lf 4362477585) (lf 7895990169053459496976) (lf 4362477585) (lf 4362477585)) (node (lf 9076798002144061472918) (lf 7896071250339426730030) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 8389615675) (lf 6375899184) (lf 8389615675) (lf 8389615675))) (node (node (lf 101715094446217) (lf 981874339434151964) (lf 1062942977796210730) (lf 101715094446217)) (node (lf 66524816023607) (lf 8855139800492854706200) (lf 66524816023607) (lf 66524816023607)) (node (lf 1843297) (lf 9150666024534118629430) (lf 1843297) (lf 1843297)) (node (lf 8658034753) (lf 1004421477447696454) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 872488965) (lf 3522871) (lf 7969732107153134878732) (lf 872488965)) (node (lf 4362346513) (lf 1116992774085738550) (lf 8707773031077955321912) (lf 4362346513)) (node (lf 1153027620231119008) (lf 8264925057125391384604) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 16846250187) (lf 1004418174752014344) (lf 16846250187) (lf 16846250187))) (node (node (lf 13624369291) (lf 3514795) (lf 81370034962452) (lf 13624369291)) (node (lf 837765199679471754) (lf 1117024659922944112) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 999912930287337614) (lf 1135007172930797622) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 13724936103172250681396) (lf 122606553006116) (lf 13724936103172250681396) (lf 13724936103172250681396))) (node (node (lf 29138736029701) (lf 1008895936393117712) (lf 1098968476817162276) (lf 29138736029701)) (node (lf 1089971177395601554) (lf 7084369458605781860368) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 16711885015) (lf 9150666020136072118318) (lf 16711885015) (lf 16711885015)) (node (lf 68727329366077) (lf 122607492431922) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 10537361555) (lf 105564391891008) (lf 945857082320945200) (lf 10537361555)) (node (lf 136902151184553) (lf 7084333434206809341976) (lf 136902151184553) (lf 136902151184553)) (node (lf 1892581) (lf 8043708263219759530048) (lf 1892581) (lf 1892581)) (node (lf 3285391) (lf 1098997064119607384) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1105927) (lf 3522881) (lf 972854491231944716) (lf 1105927)) (node (lf 417827) (lf 1135014320964337722) (lf 1098987168514752572) (lf 417827)) (node (lf 1630279) (lf 7600896313666168111132) (lf 1630279) (lf 1630279)) (node (lf 1957999) (lf 972882532268441612) (lf 1957999) (lf 1957999))) (node (node (lf 5301723143) (lf 3309941) (lf 765702101975515172) (lf 5301723143)) (node (lf 3288637453) (lf 8264825971336519286800) (lf 3288637453) (lf 3288637453)) (node (lf 14698602707) (lf 1117005968560816206) (lf 14698602707) (lf 14698602707)) (node (lf 8121147447) (lf 1004400584578973734) (lf 8121147447) (lf 8121147447))) (node (node (lf 3691192343) (lf 819744752580083736) (lf 91264834207782) (lf 3691192343)) (node (lf 31339638464533) (lf 7896071233846752313360) (lf 31339638464533) (lf 31339638464533)) (node (lf 67626206978123) (lf 1008911876090232884) (lf 67626206978123) (lf 67626206978123)) (node (lf 1056887) (lf 1004418177973239864) (lf 1056887) (lf 1056887))) (node (node (lf 85837127537679366701088780) (lf 138551552704636) (lf 118753161936944) (lf 85837127537679366701088780)) (node (lf 94905178124558541550600218) (lf 1116976278525083672) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1876069) (lf 9298276011418640646208) (lf 1876069) (lf 1876069)) (node (lf 3227925) (lf 7969732104954111623176) (lf 3227925) (lf 3227925)))) (node (node (node (lf 9739988966106397196292) (lf 3244363) (lf 1062926485121794060) (lf 9739988966106397196292)) (node (lf 10847144912193109418018) (lf 963883583041880142) (lf 972888576092618820) (lf 10847144912193109418018)) (node (lf 1777801) (lf 8043744272225569259548) (lf 1777801) (lf 1777801)) (node (lf 1974385) (lf 122605479100436) (lf 1974385) (lf 1974385))) (node (node (lf 44531361882121) (lf 3539325) (lf 1098968476816900132) (lf 44531361882121)) (node (lf 91277957943850287122169870) (lf 783718703803252752) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 16376283284) (lf 819750793317351470) (lf 16376283284) (lf 16376283284)) (node (lf 13872496543863466033208) (lf 1099000915765919782) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 31337759285257) (lf 1116999920173121560) (lf 972870983906361386) (lf 31337759285257)) (node (lf 101717107957911) (lf 8855419019271705673744) (lf 101717107957911) (lf 101717107957911)) (node (lf 53332555816989) (lf 1135039055815114804) (lf 53332555816989) (lf 53332555816989)) (node (lf 2056431) (lf 129755190755388) (lf 2056431) (lf 2056431))) (node (node (lf 221207) (lf 1116999921649516590) (lf 972892974139195440) (lf 221207)) (node (lf 68723570860085) (lf 7896134288639582126104) (lf 68723570860085) (lf 68723570860085)) (node (lf 1958119) (lf 8855419057754612645974) (lf 1958119) (lf 1958119)) (node (lf 3440927) (lf 74772965097480) (lf 3440927) (lf 3440927))))) (node (node (node (node (lf 1335429) (lf 3326257) (lf 666609716033650700) (lf 1335429)) (node (lf 1826967) (lf 138551552344116) (lf 101159633649720) (lf 1826967)) (node (lf 1564859) (lf 981877088213221404) (lf 1564859) (lf 1564859)) (node (lf 1974441) (lf 738665112055087112) (lf 1974441) (lf 1974441))) (node (node (lf 1138699) (lf 3391835) (lf 81369229557780) (lf 1138699)) (node (lf 101716168319113) (lf 1008926176385433690) (lf 101716168319113) (lf 101716168319113)) (node (lf 15839346828) (lf 117659019165748) (lf 15839346828) (lf 15839346828)) (node (lf 16577880275) (lf 860288694903832612) (lf 16577880275) (lf 16577880275))) (node (node (lf 10134659219) (lf 819744752043212816) (lf 1062939679261163556) (lf 10134659219)) (node (lf 11216124835161333678096) (lf 9150368766067990708240) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 53332287348761) (lf 9150449847353957941294) (lf 53332287348761) (lf 53332287348761)) (node (lf 16980599003) (lf 6375997488) (lf 16980599003) (lf 16980599003))) (node (node (lf 119309428007049) (lf 1080953531236483100) (lf 9003074050948594499626) (lf 119309428007049)) (node (lf 66524279119897) (lf 92369177706520) (lf 66524279119897) (lf 66524279119897)) (node (lf 106390194929471084095537184) (lf 8265006138411358617658) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 17249050873) (lf 1099000917913403462) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 1409392645) (lf 3326265) (lf 765688905688498188) (lf 1409392645)) (node (lf 10805813393) (lf 864793393975787578) (lf 8707809059874974351416) (lf 10805813393)) (node (lf 565315) (lf 837755296490618908) (lf 565315) (lf 565315)) (node (lf 8389501035) (lf 1062924286098661384) (lf 8389501035) (lf 8389501035))) (node (node (lf 86321394720907) (lf 3309923) (lf 8707836061681529323540) (lf 86321394720907)) (node (lf 8633913991695749628042) (lf 1135043456478969976) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 62128917192783) (lf 1116994973444538426) (lf 62128917192783) (lf 62128917192783)) (node (lf 139104933028083) (lf 1004421475165995044) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 10182836931262867980292) (lf 1116982327450206224) (lf 8707836070477622345764) (lf 10182836931262867980292)) (node (lf 31339638579237) (lf 8264961079325340647440) (lf 31339638579237) (lf 31339638579237)) (node (lf 16711950553) (lf 864791188308672564) (lf 16711950553) (lf 16711950553)) (node (lf 114852675792889672658419772) (lf 1004421476105519154) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 12550627475) (lf 117659019796566) (lf 1098979471933243440) (lf 12550627475)) (node (lf 1116998273120780456) (lf 8264925054926368129048) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 1876131) (lf 8043744292016778559552) (lf 1876131) (lf 1876131)) (node (lf 3211529) (lf 630578717843881992) (lf 3211529) (lf 3211529)))) (node (node (node (lf 4765048839) (lf 3227973) (lf 801717703512834060) (lf 4765048839)) (node (lf 1466531) (lf 963877535526600768) (lf 1098989367538040892) (lf 1466531)) (node (lf 12027664488512300269574) (lf 9297996768450533867548) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 7584210991) (lf 738671709124853780) (lf 7584210991) (lf 7584210991))) (node (node (lf 11745239183) (lf 3408249) (lf 8707628904894762926116) (lf 11745239183)) (node (lf 7315267597) (lf 756690508969115664) (lf 7315267597) (lf 7315267597)) (node (lf 14698569875) (lf 1117010366607327318) (lf 14698569875) (lf 14698569875)) (node (lf 16712130775) (lf 122606687060006) (lf 16712130775) (lf 16712130775))) (node (node (lf 10268893319) (lf 864780748853870616) (lf 1098969576328527910) (lf 10268893319)) (node (lf 64325524299813) (lf 9150449830861283524624) (lf 64325524299813) (lf 64325524299813)) (node (lf 104576584825608357357961290) (lf 1008919572671742004) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 1007727) (lf 1062972119954849848) (lf 1007727) (lf 1007727))) (node (node (lf 86322065875085) (lf 837765199141748782) (lf 108857020432432) (lf 86322065875085)) (node (lf 138001260109979) (lf 8264961083723387158552) (lf 138001260109979) (lf 138001260109979)) (node (lf 7852564549) (lf 9150548944137946316878) (lf 7852564549) (lf 7852564549)) (node (lf 3375385) (lf 7453232278088559411208) (lf 3375385) (lf 3375385)))) (node (node (node (lf 1188963496839159812) (lf 3490127) (lf 6272631656766815633428) (lf 1188963496839159812)) (node (lf 96218610196615) (lf 1080977171206242382) (lf 1098997064119550020) (lf 96218610196615)) (node (lf 12175328513094792527882) (lf 9298167905236374257692) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 13577312605488510795824) (lf 122605479264276) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 82209907429028706310520840) (lf 3441023) (lf 7969795170742057713700) (lf 82209907429028706310520840)) (node (lf 131403384938639) (lf 927833891879370768) (lf 131403384938639) (lf 131403384938639)) (node (lf 65426915254355) (lf 1008901980485484590) (lf 65426915254355) (lf 65426915254355)) (node (lf 136905775554745) (lf 1004403883382341674) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 84626873552489231146975240) (lf 107213659275292) (lf 801734196187250730) (lf 84626873552489231146975240)) (node (lf 100617327796375) (lf 9150593946049359642640) (lf 100617327796375) (lf 100617327796375)) (node (lf 1567305453124927516) (lf 8265006136212335362102) (lf 1567305453124927516) (lf 1567305453124927516)) (node (lf 2023647) (lf 122609103093828) (lf 2023647) (lf 2023647))) (node (node (lf 516119) (lf 102265520603188) (lf 1098997064119550000) (lf 516119)) (node (lf 4362575925) (lf 9150512885654113337368) (lf 4362575925) (lf 4362575925)) (node (lf 16040911047) (lf 9150666042126304673878) (lf 16040911047) (lf 16040911047)) (node (lf 3178789) (lf 7969795155348894924808) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 1597575) (lf 3309875) (lf 6567779557548658819084) (lf 1597575)) (node (lf 1318945) (lf 927841589735833654) (lf 945857082320977976) (lf 1318945)) (node (lf 35738222010417) (lf 1134999475544096796) (lf 35738222010417) (lf 35738222010417)) (node (lf 7315742795) (lf 105012487651336) (lf 7315742795) (lf 7315742795))) (node (node (lf 5033517067) (lf 3244381) (lf 1098959680723877908) (lf 5033517067)) (node (lf 828755251310133384) (lf 1135026963804553306) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 1695823) (lf 136350717116468) (lf 1695823) (lf 1695823)) (node (lf 16309182643) (lf 105014366863396) (lf 16309182643) (lf 16309182643))) (node (node (lf 12013723795) (lf 864770297587589136) (lf 1098968476817063972) (lf 12013723795)) (node (lf 92487031319405306755432466) (lf 864770297587728400) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 1549291054346977304) (lf 8265105211006091182126) (lf 1549291054346977304) (lf 1549291054346977304)) (node (lf 16846250203) (lf 129755190755376) (lf 16846250203) (lf 16846250203))) (node (node (lf 7969822186296669536392) (lf 1134996726765027356) (lf 97861903990832) (lf 7969822186296669536392)) (node (lf 94300641436780481776877592) (lf 963862689435271192) (lf 94300641436780481776877592) (lf 94300641436780481776877592)) (node (lf 123709958062240) (lf 8265069188806141919290) (lf 123709958062240) (lf 123709958062240)) (node (lf 17249018081) (lf 972892981051457618) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 4630683653) (lf 3506491) (lf 7969759128750899150860) (lf 4630683653)) (node (lf 12953329817) (lf 963877535123947578) (lf 1062950674377703480) (lf 12953329817)) (node (lf 1630403) (lf 981870486713958428) (lf 1630403) (lf 1630403)) (node (lf 139104396091627) (lf 860277698176778252) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 9731940485) (lf 3408241) (lf 7969741127546529169444) (lf 9731940485)) (node (lf 7315267627) (lf 6420151563962208682000) (lf 7315267627) (lf 7315267627)) (node (lf 1513271053890756686) (lf 981890283158061120) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 16980582645) (lf 1062939679261450276) (lf 16980582645) (lf 16980582645))) (node (node (lf 10537312403) (lf 734172511369134104) (lf 765703199339659302) (lf 10537312403)) (node (lf 33538661834773) (lf 7084387473004291375120) (lf 33538661834773) (lf 33538661834773)) (node (lf 16711884953) (lf 864793387331960884) (lf 16711884953) (lf 16711884953)) (node (lf 139105067245805) (lf 122607895019576) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 14698373275) (lf 123156577935456) (lf 5369200688) (lf 14698373275)) (node (lf 1116998273120665752) (lf 819738698689445912) (lf 1116998273120665752) (lf 1116998273120665752)) (node (lf 1892515) (lf 8265123235300205346880) (lf 1892515) (lf 1892515)) (node (lf 3326217) (lf 6789068426640514777096) (lf 3326217) (lf 3326217)))) (node (node (node (lf 13355786375) (lf 3162439) (lf 891789696731414540) (lf 13355786375)) (node (lf 10773348927598900822020) (lf 1008913531800387648) (lf 972892974139195452) (lf 10773348927598900822020)) (node (lf 15503843527) (lf 8855301932278463594524) (lf 15503843527) (lf 15503843527)) (node (lf 16175194319) (lf 1004396185324437524) (lf 16175194319) (lf 16175194319))) (node (node (lf 11745222791) (lf 3506553) (lf 90163980402724) (lf 11745222791)) (node (lf 7315365901) (lf 6862891436130552741904) (lf 7315365901) (lf 7315365901)) (node (lf 8929206034056095482002) (lf 1117012565630582874) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16577781975) (lf 1004418176765280294) (lf 16577781975) (lf 16577781975))) (node (node (lf 14429642899) (lf 963859940656201752) (lf 1062940778772791334) (lf 14429642899)) (node (lf 93091568025198314593222676) (lf 8265069165716397735952) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 138003407855819) (lf 1008923970718318644) (lf 138003407855819) (lf 138003407855819)) (node (lf 909407) (lf 12818350140) (lf 909407) (lf 909407))) (node (node (lf 87971467575444) (lf 963877534318641198) (lf 972888576092618800) (lf 87971467575444)) (node (lf 1126004372998013082) (lf 8264979098121896673304) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 2007269) (lf 9150566958536455831630) (lf 2007269) (lf 2007269)) (node (lf 3490073) (lf 801715503818473480) (lf 3490073) (lf 3490073)))) (node (node (node (lf 10268778631) (lf 3342673) (lf 738671706776043540) (lf 10268778631)) (node (lf 127005875364007) (lf 1135020366734786638) (lf 129749620588624) (lf 127005875364007)) (node (lf 13893197963) (lf 95668786331694) (lf 13893197963) (lf 13893197963)) (node (lf 16175194349) (lf 122605479362580) (lf 16175194349) (lf 16175194349))) (node (node (lf 79724190736521) (lf 734170311808974864) (lf 828752496758816804) (lf 79724190736521)) (node (lf 1071961176664227982) (lf 1080956279210246160) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 103366625961301253300994070) (lf 7084369475098456277038) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 16712114393) (lf 1004421475568648234) (lf 16712114393) (lf 16712114393))) (node (node (lf 84628054252200188107194376) (lf 107212853116956) (lf 891806189405831210) (lf 84628054252200188107194376)) (node (lf 9076653869361651925142) (lf 9298275985030361579536) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 794719) (lf 8265069186607118663734) (lf 794719) (lf 794719)) (node (lf 9445859000902036996286) (lf 14966030404) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 86441664369572614215221262) (lf 113260637044788) (lf 828760191998033970) (lf 86441664369572614215221262)) (node (lf 8389140541) (lf 8855419023669752184856) (lf 8389140541) (lf 8389140541)) (node (lf 1974503) (lf 9298239996915272777818) (lf 1974503) (lf 1974503)) (node (lf 3326245) (lf 8707691939896383438856) (lf 3326245) (lf 3326245)))))) (node (node (node (node (node (lf 155653) (lf 3375405) (lf 74772159954952) (lf 155653)) (node (lf 1826977) (lf 123156241842228) (lf 1098976173398392882) (lf 1826977)) (node (lf 8389107741) (lf 9150666008041444212760) (lf 8389107741) (lf 8389107741)) (node (lf 1974501) (lf 122607895044152) (lf 1974501) (lf 1974501))) (node (node (lf 10268778629) (lf 3359063) (lf 747678906030800916) (lf 10268778629)) (node (lf 8486322024707295297670) (lf 1008923977362178134) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 120410416439435) (lf 1080959579355742254) (lf 120410416439435) (lf 120410416439435)) (node (lf 7852679219) (lf 1004393987374891044) (lf 7852679219) (lf 7852679219))) (node (node (lf 87970662170764) (lf 92369916657680) (lf 90164517371940) (lf 87970662170764)) (node (lf 35737416622097) (lf 6862972500923845558288) (lf 35737416622097) (lf 35737416622097)) (node (lf 9076798002144061571270) (lf 8264979110216524578862) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 9445854497302812229816) (lf 6375833648) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 88520954912905) (lf 927831143905607708) (lf 1062942977796046890) (lf 88520954912905)) (node (lf 31339772813337) (lf 7895909108658213191704) (lf 31339772813337) (lf 31339772813337)) (node (lf 1827035) (lf 8855419040162426601526) (lf 1827035) (lf 1827035)) (node (lf 8658067521) (lf 134155384815684) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 1597587) (lf 3408183) (lf 7453223273088327909388) (lf 1597587)) (node (lf 2214797329) (lf 1008913531129298998) (lf 972878680487919672) (lf 2214797329)) (node (lf 96718788228421268019740704) (lf 7600842270470639566876) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 15906726059) (lf 105012487815176) (lf 15906726059) (lf 15906726059))) (node (node (lf 11476787339) (lf 3440993) (lf 8707691946493453205524) (lf 11476787339)) (node (lf 102816082649227) (lf 1117015865977405536) (lf 102816082649227) (lf 102816082649227)) (node (lf 100949364644900102929432590) (lf 1008906383364194358) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 66528306044981) (lf 909832139095752740) (lf 66528306044981) (lf 66528306044981))) (node (node (lf 7748434236364146507923) (lf 927848735286345744) (lf 9002920925262728740900) (lf 7748434236364146507923)) (node (lf 133603213598867) (lf 1080943082922737680) (lf 133603213598867) (lf 133603213598867)) (node (lf 14564384921) (lf 8855446057362144362542) (lf 14564384921) (lf 14564384921)) (node (lf 68727732084845) (lf 860288695843356722) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 6107144219) (lf 13087604788) (lf 891813885987192880) (lf 6107144219)) (node (lf 136901614297257) (lf 1134999475275661336) (lf 136901614297257) (lf 136901614297257)) (node (lf 942181) (lf 9298167921729048674362) (lf 942181) (lf 942181)) (node (lf 3162371) (lf 1062968272133914712) (lf 3162371) (lf 3162371)))) (node (node (node (lf 10000375941) (lf 3440961) (lf 76970377740300) (lf 10000375941)) (node (lf 8265006124671490523280) (lf 1116994973108994106) (lf 129749620391996) (lf 8265006124671490523280)) (node (lf 1459221259480481796) (lf 7084369465202851627036) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 16980517101) (lf 122604942295052) (lf 16980517101) (lf 16980517101))) (node (node (lf 3154255887) (lf 3539313) (lf 765702101170208804) (lf 3154255887)) (node (lf 7315365931) (lf 7600743184681767469072) (lf 7315365931) (lf 7315365931)) (node (lf 50033618214931) (lf 963883581229940814) (lf 50033618214931) (lf 50033618214931)) (node (lf 8121147507) (lf 860280998456541222) (lf 8121147507) (lf 8121147507))) (node (node (lf 702645114753925252) (lf 878297595049787416) (lf 91264028901414) (lf 702645114753925252)) (node (lf 33538930286629) (lf 9150422809263519252496) (lf 33538930286629) (lf 33538930286629)) (node (lf 1794139) (lf 927847081589604404) (lf 1794139) (lf 1794139)) (node (lf 140754468946156) (lf 105015709139000) (lf 140754468946156) (lf 140754468946156))) (node (node (lf 51131384569877) (lf 136350717468792) (lf 108856349327408) (lf 51131384569877)) (node (lf 67623924949019) (lf 981868287690702872) (lf 67623924949019) (lf 67623924949019)) (node (lf 1990819) (lf 9298167925027583557696) (lf 1990819) (lf 1990819)) (node (lf 3522833) (lf 6789140484234552836104) (lf 3522833) (lf 3522833)))) (node (node (node (lf 13356032135) (lf 3342663) (lf 1062926485121630220) (lf 13356032135)) (node (lf 1368103) (lf 1135012670153392192) (lf 129749620588604) (lf 1368103)) (node (lf 8486466157489704943750) (lf 8265069172313467502620) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16040911023) (lf 1004400583371014164) (lf 16040911023) (lf 16040911023))) (node (node (lf 44531361898509) (lf 3391869) (lf 972867685371478052) (lf 44531361898509)) (node (lf 26941189316623) (lf 8855139796094808195088) (lf 26941189316623) (lf 26941189316623)) (node (lf 16376332498) (lf 1117024660258488432) (lf 16376332498) (lf 16376332498)) (node (lf 66528305946681) (lf 1062972118746890278) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 1253401) (lf 1080953530968047640) (lf 93462515286058) (lf 1253401)) (node (lf 93696104730989123407855638) (lf 8855401004873196158992) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1126021967331803290) (lf 1117015860944044084) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 2105567) (lf 118760074313788) (lf 2105567) (lf 2105567))) (node (node (lf 270359) (lf 1080959579020197934) (lf 6174670896) (lf 270359)) (node (lf 68723839311931) (lf 8855301930079440338968) (lf 68723839311931) (lf 68723839311931)) (node (lf 7449927719) (lf 9150666037728258162766) (lf 7449927719) (lf 7449927719)) (node (lf 3522845) (lf 909801896485978120) (lf 3522845) (lf 3522845))))) (node (node (node (node (lf 1106053) (lf 3408175) (lf 9002983960264349253640) (lf 1106053)) (node (lf 1826971) (lf 136350381572148) (lf 7969939293626715226162) (lf 1826971)) (node (lf 516151) (lf 864783497901375516) (lf 516151) (lf 516151)) (node (lf 1876137) (lf 860268901815189512) (lf 1876137) (lf 1876137))) (node (node (lf 11342585993) (lf 3277145) (lf 81367887380500) (lf 11342585993)) (node (lf 101716168335497) (lf 1117010368419266646) (lf 101716168335497) (lf 101716168335497)) (node (lf 15906463885) (lf 102265856147508) (lf 15906463885) (lf 15906463885)) (node (lf 16846332147) (lf 122606552743972) (lf 16846332147) (lf 16846332147))) (node (node (lf 3422724115) (lf 878297594512916496) (lf 945846087204700196) (lf 3422724115)) (node (lf 7583834161) (lf 8043564121643404345360) (lf 7583834161) (lf 7583834161)) (node (lf 9076798001593970114710) (lf 8043645202929371578414) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8255135803) (lf 14965833776) (lf 8255135803) (lf 8255135803))) (node (node (lf 119307280490633) (lf 981891931620196380) (lf 7969939289228668715050) (lf 119307280490633)) (node (lf 66524279136281) (lf 9150287705672744402968) (lf 66524279136281) (lf 66524279136281)) (node (lf 53332555800657) (lf 9298239977124063477814) (lf 53332555800657) (lf 53332555800657)) (node (lf 8657969249) (lf 108858027245638) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 1409359877) (lf 3178809) (lf 8707601870102859120652) (lf 1409359877)) (node (lf 6509830161) (lf 1116999922186387510) (lf 1062950674377605176) (lf 6509830161)) (node (lf 140750441922720) (lf 8855220867485170778140) (lf 140750441922720) (lf 140750441922720)) (node (lf 16846250155) (lf 972882532000006152) (lf 16846250155) (lf 16846250155))) (node (node (lf 13624500363) (lf 3539297) (lf 1062930883168141332) (lf 13624500363)) (node (lf 1053944579064422562) (lf 1117024662070427760) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 1071978770998050958) (lf 864793394311331898) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 13724918087124272316468) (lf 945860936114782244) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 10182728842672787832836) (lf 1008913528579162128) (lf 7969939285930133831716) (lf 10182728842672787832836)) (node (lf 1089973376418857106) (lf 7600878292670588829712) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 14564384921) (lf 9298239972726016966702) (lf 14564384921) (lf 14564384921)) (node (lf 68727329235005) (lf 1004411580500721714) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 10537361547) (lf 107215269986368) (lf 972878680487821360) (lf 10537361547)) (node (lf 136902151184537) (lf 7600842268271616311320) (lf 136902151184537) (lf 136902151184537)) (node (lf 1925349) (lf 8265069192104676802624) (lf 1925349) (lf 1925349)) (node (lf 3326211) (lf 1099000919121363032) (lf 3326211) (lf 3326211)))) (node (node (node (lf 2617319431) (lf 3547567) (lf 76971988353036) (lf 2617319431)) (node (lf 1351843) (lf 927847087293972544) (lf 972888576092618812) (lf 1351843)) (node (lf 56630687948871) (lf 8043618171436002656284) (lf 56630687948871) (lf 56630687948871)) (node (lf 7584211051) (lf 1004421473555382284) (lf 7584211051) (lf 7584211051))) (node (node (lf 5301985295) (lf 3342709) (lf 7748398213060121411620) (lf 5301985295)) (node (lf 7315267621) (lf 8855121781696298680336) (lf 7315267621) (lf 7315267621)) (node (lf 16309215443) (lf 1135020367070330958) (lf 16309215443) (lf 16309215443)) (node (lf 7986667575) (lf 860288695038050342) (lf 7986667575) (lf 7986667575))) (node (node (lf 5838675991) (lf 878301993096364056) (lf 972868784883105830) (lf 5838675991)) (node (lf 64325255864357) (lf 8043645186436697161744) (lf 64325255864357) (lf 64325255864357)) (node (lf 51133398212635) (lf 1080969471201902644) (lf 51133398212635) (lf 51133398212635)) (node (lf 1056879) (lf 972882535221231672) (lf 1056879) (lf 1056879))) (node (node (lf 85837127663781805736280084) (lf 95668450787374) (lf 6174572592) (lf 85837127663781805736280084)) (node (lf 94905178124557991190806554) (lf 1134990677303001112) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 7852630117) (lf 8043744299713359953998) (lf 7852630117) (lf 7852630117)) (node (lf 3277077) (lf 8707601867903835865096) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1188959098322862084) (lf 3359055) (lf 1098955282677628940) (lf 1188959098322862084)) (node (lf 10847144907794593103878) (lf 981897979403911246) (lf 972892974139195460) (lf 10847144907794593103878)) (node (lf 14497136776) (lf 8855419025868775440412) (lf 14497136776) (lf 14497136776)) (node (lf 62129722499121) (lf 105013293121556) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 44533509398541) (lf 3359103) (lf 6789203550022498926628) (lf 44533509398541)) (node (lf 96218744414351) (lf 92368640835600) (lf 96218744414351) (lf 96218744414351)) (node (lf 16376332436) (lf 837765192095268910) (lf 16376332436) (lf 16376332436)) (node (lf 13872528070710259286072) (lf 105014769352746) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 48929945329673) (lf 1134996726496591896) (lf 93464662769706) (lf 48929945329673)) (node (lf 135802102669491) (lf 9150566924451595370512) (lf 135802102669491) (lf 135802102669491)) (node (lf 68725718605853) (lf 1135043453861691444) (lf 68725718605853) (lf 68725718605853)) (node (lf 2056415) (lf 129749620613180) (lf 2056415) (lf 2056415))) (node (node (lf 221199) (lf 1135002774548742190) (lf 1062964968028782640) (lf 221199)) (node (lf 4094124061) (lf 8043708241229526974488) (lf 4094124061) (lf 4094124061)) (node (lf 2023655) (lf 9150566962934502342742) (lf 2023655) (lf 2023655)) (node (lf 3473695) (lf 1062924286098276360) (lf 3473695) (lf 3473695))))) (node (node (node (node (lf 1597573) (lf 3162419) (lf 6125057699778824273932) (lf 1597573)) (node (lf 1564815) (lf 837769597188259894) (lf 891813885987225656) (lf 1564815)) (node (lf 1564855) (lf 1008898685977493532) (lf 1564855) (lf 1564855)) (node (lf 2039977) (lf 1004392885984198664) (lf 2039977) (lf 2039977))) (node (node (lf 2885787659) (lf 3440987) (lf 972858889278455828) (lf 2885787659)) (node (lf 12416524453) (lf 1080983768276009050) (lf 12416524453) (lf 12416524453)) (node (lf 15839346828) (lf 119858042454068) (lf 15839346828) (lf 15839346828)) (node (lf 16577880243) (lf 1004403882979688484) (lf 16577880243) (lf 16577880243))) (node (node (lf 10403094675) (lf 878301992559493136) (lf 1098968476816998436) (lf 10403094675)) (node (lf 1466419) (lf 9297942718657935556624) (lf 1466419) (lf 1466419)) (node (lf 66526426882073) (lf 9298023799943902789678) (lf 66526426882073) (lf 66526426882073)) (node (lf 16980598971) (lf 14965932080) (lf 16980598971) (lf 16980598971))) (node (node (lf 6789122479188201341064) (lf 1080971123422527516) (lf 828760191729549360) (lf 6789122479188201341064)) (node (lf 66524816023577) (lf 819747501359153176) (lf 66524816023577) (lf 66524816023577)) (node (lf 106390194929471084095471648) (lf 8855301948771138011194) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 17249050865) (lf 972888583004946506) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 2483134469) (lf 3359035) (lf 6789167508031340363788) (lf 2483134469)) (node (lf 12953329821) (lf 878307492936286266) (lf 972878680756518968) (lf 12953329821)) (node (lf 581699) (lf 864776894657495068) (lf 581699) (lf 581699)) (node (lf 7584194661) (lf 1098983321566609416) (lf 7584194661) (lf 7584194661))) (node (node (lf 9731940491) (lf 3244397) (lf 6272640672762163413028) (lf 9731940491)) (node (lf 3288686629) (lf 1135043458626453624) (lf 3288686629) (lf 3288686629)) (node (lf 53331750412305) (lf 1135009371954053178) (lf 53331750412305) (lf 53331750412305)) (node (lf 16712114419) (lf 105014367060004) (lf 16712114419) (lf 16712114419))) (node (node (lf 10182836931263069331460) (lf 1116999919636250640) (lf 9002983975657512042532) (lf 10182836931263069331460)) (node (lf 31339638579221) (lf 8855256889685120040976) (lf 31339638579221) (lf 31339638579221)) (node (lf 15101272217) (lf 1008906378532012084) (lf 15101272217) (lf 15101272217)) (node (lf 114852675792889672658288700) (lf 1098983324385181746) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 14698111123) (lf 117660831776854) (lf 4563894320) (lf 14698111123)) (node (lf 1116998273120780440) (lf 8855220865286147522584) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 1925351) (lf 8265105220901695832128) (lf 1925351) (lf 1925351)) (node (lf 3227913) (lf 630578718649188360) (lf 3227913) (lf 3227913)))) (node (node (node (lf 9597689991) (lf 3260741) (lf 828739301277106188) (lf 9597689991)) (node (lf 1351717) (lf 981890282822516800) (lf 6174670908) (lf 1351717)) (node (lf 12027736546106338197510) (lf 7600923335263932383260) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 7449731119) (lf 1004392886789505044) (lf 7449731119) (lf 7449731119))) (node (node (lf 13892722831) (lf 3424633) (lf 9002776810074652622884) (lf 13892722831)) (node (lf 4093943821) (lf 6420169578360718196752) (lf 4093943821) (lf 4093943821)) (node (lf 16309182611) (lf 1135024765116842070) (lf 16309182611) (lf 16309182611)) (node (lf 16712130743) (lf 105014501081126) (lf 16712130743) (lf 16712130743))) (node (node (lf 12282175639) (lf 878307490654584856) (lf 7969795171841569341478) (lf 12282175639)) (node (lf 64325524299797) (lf 9298023783451228373008) (lf 64325524299797) (lf 64325524299797)) (node (lf 104575551798932480008470554) (lf 1080977167783411764) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 1007711) (lf 1098983324787834936) (lf 1007711) (lf 1007711))) (node (node (lf 88521223348365) (lf 864786796906020910) (lf 972886377069330480) (lf 88521223348365)) (node (lf 855786745484361882) (lf 8855256894083166552088) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 7852564517) (lf 9298122896727891165262) (lf 7852564517) (lf 7852564517)) (node (lf 3408153) (lf 8707610875103090622472) (lf 3408153) (lf 3408153)))) (node (node (node (lf 92918464454791) (lf 3539279) (lf 738671705970737172) (lf 92918464454791)) (node (lf 127005338443943) (lf 1080977173353726030) (lf 1099008059235991620) (lf 127005338443943)) (node (lf 12175328519691862294538) (lf 9150666010240467468316) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 111225898279995991998988336) (lf 1004418175557320724) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 82209907429036952849072140) (lf 3473791) (lf 8707664933691781955620) (lf 82209907429036952849072140)) (node (lf 855780147877691534) (lf 963862688898400272) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 48934106587159) (lf 1080959575597154350) (lf 48934106587159) (lf 48934106587159)) (node (lf 16712130745) (lf 105014769516586) (lf 16712130745) (lf 16712130745))) (node (node (lf 84628054252200188107210772) (lf 783715955829489692) (lf 801734197529428010) (lf 84628054252200188107210772)) (node (lf 135801968418983) (lf 9298167898639304491024) (lf 135801968418983) (lf 135801968418983)) (node (lf 1567320846287716380) (lf 8855301946572114755638) (lf 1567320846287716380) (lf 1567320846287716380)) (node (lf 2023615) (lf 14965932100) (lf 2023615) (lf 2023615))) (node (node (lf 778263) (lf 107214866432052) (lf 129749620588592) (lf 778263)) (node (lf 35738221977629) (lf 8043744270026546003992) (lf 35738221977629) (lf 35738221977629)) (node (lf 16040911015) (lf 8855446081551400173658) (lf 16040911015) (lf 16040911015)) (node (lf 3195173) (lf 8707664918298619166728) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 1204363) (lf 3326259) (lf 6789140486433576091660) (lf 1204363)) (node (lf 2214830105) (lf 963870386754863158) (lf 101161244262456) (lf 2214830105)) (node (lf 96716463925156082222497824) (lf 783712100559470620) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 7181262891) (lf 860285394489851912) (lf 7181262891) (lf 7181262891))) (node (node (lf 9597722763) (lf 3277149) (lf 6789203541226405904404) (lf 9597722763)) (node (lf 1400875) (lf 1135026965952036954) (lf 1400875) (lf 1400875)) (node (lf 44535523139655) (lf 138549740404788) (lf 44535523139655) (lf 44535523139655)) (node (lf 9224480056519836713138) (lf 90166329376804) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 14161207443) (lf 864780748316999696) (lf 7969885242734605287460) (lf 14161207443)) (node (lf 92487031319406406267060242) (lf 927820693310439440) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 1549304248956297240) (lf 8855401021365870575662) (lf 1549304248956297240) (lf 1549304248956297240)) (node (lf 16846250171) (lf 129749620613168) (lf 16846250171) (lf 16846250171))) (node (node (lf 7969822190145161576584) (lf 1135014318951071772) (lf 972875381952888880) (lf 7969822190145161576584)) (node (lf 106115288719529) (lf 981877087944785944) (lf 106115288719529) (lf 106115288719529)) (node (lf 1153045214564909216) (lf 8043744288718243676218) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 17249018049) (lf 1004421478253002834) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 4630814725) (lf 3522875) (lf 8707628891700623392780) (lf 4630814725)) (node (lf 15100813465) (lf 981886984287633466) (lf 1098979471933538360) (lf 15100813465)) (node (lf 1663171) (lf 1008892084880834588) (lf 1663171) (lf 1663171)) (node (lf 16175177963) (lf 105012756086796) (lf 16175177963) (lf 16175177963))) (node (node (lf 10537279629) (lf 3441009) (lf 8707610890496253411364) (lf 10537279629)) (node (lf 4093992997) (lf 684626311687372816) (lf 4093992997) (lf 4093992997)) (node (lf 1513262256791076880) (lf 1008911880922333248) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 16712114405) (lf 1062972118612672548) (lf 16712114405) (lf 16712114405))) (node (node (lf 86321931657349) (lf 878287699444989976) (lf 765703200144965670) (lf 86321931657349)) (node (lf 64325524299827) (lf 7600896307069098344464) (lf 64325524299827) (lf 64325524299827)) (node (lf 16711950553) (lf 1008908577555300404) (lf 16711950553) (lf 16711950553)) (node (lf 141304224719085) (lf 105015709040696) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 1286173) (lf 123156577386563) (lf 118753161871408) (lf 1286173)) (node (lf 1531963) (lf 837753097467363352) (lf 1531963) (lf 1531963)) (node (lf 1990891) (lf 8855419045659984740416) (lf 1990891) (lf 1990891)) (node (lf 3375377) (lf 7969660047360073564168) (lf 3375377) (lf 3375377)))) (node (node (node (lf 11208351879) (lf 3211591) (lf 909804095509331980) (lf 11208351879)) (node (lf 125355601207458) (lf 1080969474624847936) (lf 1062964968028782652) (lf 125355601207458)) (node (lf 13893165191) (lf 9150449837458353291292) (lf 13893165191) (lf 13893165191)) (node (lf 16175194287) (lf 105013292957716) (lf 16175194287) (lf 16175194287))) (node (node (lf 13892706439) (lf 3539321) (lf 90164517273636) (lf 13892706439)) (node (lf 11068532865974057385996) (lf 7084252365015470014480) (lf 11068532865974057385996) (lf 11068532865974057385996)) (node (lf 16443449555) (lf 1135026964140097626) (lf 16443449555) (lf 16443449555)) (node (lf 16577781943) (lf 1004421475300212774) (lf 16577781943) (lf 16577781943))) (node (node (lf 12282159239) (lf 963877532842246168) (lf 972868784883269670) (lf 12282159239)) (node (lf 1499191) (lf 9150512881256066826256) (lf 1499191) (lf 1499191)) (node (lf 120410684874907) (lf 1117010363385823284) (lf 120410684874907) (lf 120410684874907)) (node (lf 115457138689183988937637950) (lf 14965833788) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 87971467575436) (lf 981880387217866798) (lf 1062960569982206000) (lf 87971467575436)) (node (lf 9224227823600260169882) (lf 9297996766251510611992) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1876133) (lf 9298140911126400680014) (lf 1876133) (lf 1876133)) (node (lf 3375389) (lf 828737101985349640) (lf 3375389) (lf 3375389)))) (node (node (node (lf 11342520455) (lf 3162451) (lf 7453223277486374420500) (lf 11342520455)) (node (lf 6715398561535624495238) (lf 1135020368882270286) (lf 1099008059235991632) (lf 6715398561535624495238)) (node (lf 15772377291) (lf 819750800967778350) (lf 15772377291) (lf 15772377291)) (node (lf 17248952557) (lf 1062972117538930708) (lf 17248952557) (lf 17248952557))) (node (node (lf 88520417976457) (lf 878285499884830736) (lf 7969822192339821985828) (lf 88520417976457)) (node (lf 8781505959233624260750) (lf 1116985076229275664) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 103367511432038939215151126) (lf 8855256906177794457646) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16712114361) (lf 105015306240048) (lf 16712114361) (lf 16712114361))) (node (node (lf 84122774184073) (lf 819744752848519196) (lf 909820588183748650) (lf 84122774184073)) (node (lf 9076653869361651826838) (lf 756690509505986584) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 778331) (lf 8855364996966898057270) (lf 778331) (lf 778331)) (node (lf 2105473) (lf 129755190755396) (lf 2105473) (lf 2105473))) (node (node (lf 1319067) (lf 113262784528436) (lf 9002839868166017318962) (lf 1319067)) (node (lf 68723839311901) (lf 9298140881439586730008) (lf 68723839311901) (lf 68723839311901)) (node (lf 16175128745) (lf 9150666047623862812768) (lf 16175128745) (lf 16175128745)) (node (lf 3162407) (lf 9002839845076273135624) (lf 3162407) (lf 3162407)))))) (node (node (node (node (node (lf 286725) (lf 3440941) (lf 74772965359624) (lf 286725)) (node (lf 1269911) (lf 123158389325876) (lf 972875381953036338) (lf 1269911)) (node (lf 1564735) (lf 9298239960631389061144) (lf 1564735) (lf 1564735)) (node (lf 16175112361) (lf 105015709261880) (lf 16175112361) (lf 16175112361))) (node (node (lf 11342520453) (lf 3424599) (lf 765693304540315668) (lf 11342520453)) (node (lf 101716168335525) (lf 1080981569252753494) (lf 101716168335525) (lf 101716168335525)) (node (lf 129206509461643) (lf 1116988376374771758) (lf 129206509461643) (lf 129206509461643)) (node (lf 8255332403) (lf 860280998322323492) (lf 8255332403) (lf 8255332403))) (node (node (lf 87970662170760) (lf 92368640958480) (lf 891802890870947876) (lf 87970662170760)) (node (lf 62126769446959) (lf 7084333429808762830864) (lf 62126769446959) (lf 62126769446959)) (node (lf 8191327264458147414166) (lf 8855274920576303972398) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 2056315) (lf 14965768240) (lf 2056315) (lf 2056315))) (node (node (lf 101715631349909) (lf 927848736091652124) (lf 1098971775351881770) (lf 101715631349909)) (node (lf 66524279136309) (lf 8043483061248158040088) (lf 66524279136309) (lf 66524279136309)) (node (lf 1827031) (lf 8855446061760190873654) (lf 1827031) (lf 1827031)) (node (lf 8658034801) (lf 1004418178912763974) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 7158066364012550996100) (lf 3424567) (lf 738667310071709708) (lf 7158066364012550996100)) (node (lf 4362346521) (lf 1080963977066709046) (lf 1062950674377506872) (lf 4362346521)) (node (lf 106115624272032) (lf 7895990175650529263644) (lf 106115624272032) (lf 106115624272032)) (node (lf 16040943819) (lf 122604673859592) (lf 16040943819) (lf 16040943819))) (node (node (lf 13624270987) (lf 3473761) (lf 9002839851673342902292) (lf 13624270987)) (node (lf 129205167055019) (lf 1135030262339436640) (lf 129205167055019) (lf 129205167055019)) (node (lf 113813078204559) (lf 1080963977402253366) (lf 113813078204559) (lf 113813078204559)) (node (lf 68727329300533) (lf 1004413778584485924) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 1220629) (lf 963877532305375248) (lf 972867685371740196) (lf 1220629)) (node (lf 837769598262853778) (lf 1116971880478572560) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 15101272279) (lf 9150593962542034059310) (lf 15101272279) (lf 15101272279)) (node (lf 70926889558125) (lf 1004403883919212594) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 6107127827) (lf 100066833752118) (lf 909828284765110320) (lf 6107127827)) (node (lf 136901614297241) (lf 783709901536215064) (lf 136901614297241) (lf 136901614297241)) (node (lf 942183) (lf 9150666026733141884986) (lf 942183) (lf 942183)) (node (lf 3187075) (lf 1062972122102333528) (lf 3187075) (lf 3187075)))) (node (node (node (lf 11074117765) (lf 3473729) (lf 891789696731316236) (lf 11074117765)) (node (lf 303139) (lf 1116999922454822970) (lf 108857825738812) (lf 303139)) (node (lf 1459221259480481796) (lf 8855256896282189807644) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 16980484325) (lf 1004411577950584844) (lf 16980484325) (lf 16980484325))) (node (node (lf 5301739535) (lf 3178869) (lf 7305676355290286866468) (lf 5301739535)) (node (lf 7315218445) (lf 7895891089861657165840) (lf 7315218445) (lf 7315218445)) (node (lf 12470512451469747699730) (lf 1008919577503727694) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 8121147495) (lf 105014500917286) (lf 8121147495) (lf 8121147495))) (node (node (lf 1237015) (lf 89620398637080) (lf 891803990382477350) (lf 1237015)) (node (lf 33538930286613) (lf 9297996761853464100880) (lf 33538930286613) (lf 33538930286613)) (node (lf 51133398278219) (lf 963875879145439284) (lf 51133398278219) (lf 51133398278219)) (node (lf 139105000128748) (lf 101161445752888) (lf 139105000128748) (lf 139105000128748))) (node (node (lf 51131384569869) (lf 136352529449080) (lf 111055641018416) (lf 51131384569869)) (node (lf 67623924883483) (lf 1008889885857579032) (lf 67623924883483) (lf 67623924883483)) (node (lf 1597603) (lf 9150666030031676768320) (lf 1597603) (lf 1597603)) (node (lf 3178773) (lf 738665109706276872) (lf 3178773) (lf 3178773)))) (node (node (node (lf 7305658333200028598407) (lf 3162443) (lf 1098955282677465100) (lf 7305658333200028598407)) (node (lf 56628540137479) (lf 1135014321366990912) (lf 1099008059235991612) (lf 56628540137479)) (node (lf 1777863) (lf 8855364982673246896156) (lf 1777863) (lf 1777863)) (node (lf 16040714415) (lf 860288693830090772) (lf 16040714415) (lf 16040714415))) (node (node (lf 26939175854089) (lf 3416479) (lf 90166127886372) (lf 26939175854089)) (node (lf 25841409253391) (lf 9150287701274697891856) (lf 25841409253391) (lf 25841409253391)) (node (lf 14497235092) (lf 1135039058768003184) (lf 14497235092) (lf 14497235092)) (node (lf 13872528070710259515448) (lf 1098983323579875366) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 48929945346069) (lf 1080971123154092056) (lf 93463052156970) (lf 48929945346069)) (node (lf 93696104730989123407757334) (lf 9150548910053085855760) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 9224371956382669815962) (lf 1135030259721961524) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2105535) (lf 122610042732604) (lf 2105535) (lf 2105535))) (node (node (lf 270351) (lf 1080971124630487086) (lf 129749620490288) (lf 270351)) (node (lf 4094124085) (lf 9150449835259330035736) (lf 4094124085) (lf 4094124085)) (node (lf 7986798631) (lf 9298239990318203011150) (lf 7986798631) (lf 7986798631)) (node (lf 3359007) (lf 74772159791112) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 1138821) (lf 3457327) (lf 6051198665889813790732) (lf 1138821)) (node (lf 1237135) (lf 136352529055796) (lf 972875382221635634) (lf 1237135)) (node (lf 516143) (lf 927833892684677148) (lf 516143) (lf 516143)) (node (lf 2040049) (lf 1004384089891045384) (lf 2040049) (lf 2040049))) (node (node (lf 11342651529) (lf 3293529) (lf 81368424251412) (lf 11342651529)) (node (lf 12416524455) (lf 1135024766928781398) (lf 12416524455) (lf 12416524455)) (node (lf 1933514) (lf 105564391079988) (lf 1933514) (lf 1933514)) (node (lf 16443662547) (lf 860285396368900132) (lf 16443662547) (lf 16443662547))) (node (node (lf 5570207763) (lf 89619861766160) (lf 972867685371576356) (lf 5570207763)) (node (lf 7583703057) (lf 8264925050528321617936) (lf 7583703057) (lf 7583703057)) (node (lf 1777753) (lf 8265006131814288850990) (lf 1777753) (lf 1777753)) (node (lf 16980599027) (lf 111063492804656) (lf 16980599027) (lf 16980599027))) (node (node (lf 119309428007061) (lf 1008895937198424092) (lf 8707836073776157229098) (lf 119309428007061)) (node (lf 35737953542169) (lf 9297861658262689251352) (lf 35737953542169) (lf 35737953542169)) (node (lf 53332555735073) (lf 7600923351756606799930) (lf 53332555735073) (lf 53332555735073)) (node (lf 8657969217) (lf 122608834805830) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 2483101701) (lf 3211577) (lf 9002749775282748817420) (lf 2483101701)) (node (lf 6510092321) (lf 1135007172595253302) (lf 1098979471933440056) (lf 6510092321)) (node (lf 1153027620231119008) (lf 9150368772665060474908) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 15772246187) (lf 74773166784520) (lf 15772246187) (lf 15772246187))) (node (node (lf 1155085) (lf 3162467) (lf 1098959680723976212) (lf 1155085)) (node (lf 1053937981793255562) (lf 1135039058432458864) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 1071978770998018190) (lf 1008908582387449914) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 13724936101522781798452) (lf 1004418176631062564) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 10182836931263069331474) (lf 1080953530431176720) (lf 8707809048879858073636) (lf 10182836931263069331474)) (node (lf 8929061901273685835922) (lf 7896026197850478526480) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 136903762043033) (lf 9298276001523035996206) (lf 136903762043033) (lf 136903762043033)) (node (lf 68726792364093) (lf 1004418177570586674) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 12550643867) (lf 113260973285454) (lf 101161244229680) (lf 12550643867)) (node (lf 136901614182553) (lf 7895990173451506008088) (lf 136901614182553) (lf 136901614182553)) (node (lf 1990885) (lf 8855365002464456196160) (lf 1990885) (lf 1990885)) (node (lf 3350935) (lf 1099008059235991647) (lf 3350935) (lf 3350935)))) (node (node (node (lf 4764803079) (lf 3178821) (lf 1062926485121531916) (lf 4764803079)) (node (lf 1368227) (lf 927848738507571264) (lf 111056849027132) (lf 1368227)) (node (lf 47834057990151) (lf 8264979100320919928860) (lf 47834057990151) (lf 47834057990151)) (node (lf 7584211047) (lf 1098955282677751820) (lf 7584211047) (lf 7584211047))) (node (node (lf 9731956875) (lf 3252619) (lf 7969759141945038684196) (lf 9731956875)) (node (lf 4094042125) (lf 9150269686876188377104) (lf 4094042125) (lf 4094042125)) (node (lf 14430134419) (lf 1008923975550238806) (lf 14430134419) (lf 14430134419)) (node (lf 16712130803) (lf 1004403883113906214) (lf 16712130803) (lf 16712130803))) (node (node (lf 5838921751) (lf 837759151089598488) (lf 91265639514150) (lf 5838921751)) (node (lf 64325255864341) (lf 8265006115321614434320) (lf 64325255864341) (lf 64325255864341)) (node (lf 67626206978075) (lf 1116998268757737524) (lf 67626206978075) (lf 67626206978075)) (node (lf 1056863) (lf 1004421476508172344) (lf 1056863) (lf 1056863))) (node (node (lf 85837127663781805736280076) (lf 107214061076526) (lf 129749620391984) (lf 85837127663781805736280076)) (node (lf 102816351084699) (lf 7084369463003828371480) (lf 102816351084699) (lf 102816351084699)) (node (lf 7315693637) (lf 8265105228598277226574) (lf 7315693637) (lf 7315693637)) (node (lf 3293461) (lf 747672309497905160) (lf 3293461) (lf 3293461)))) (node (node (node (lf 1188963496369373188) (lf 3440975) (lf 8707836057283482812428) (lf 1188963496369373188)) (node (lf 10847144912192639614982) (lf 1008919577168183374) (lf 118753430536260) (lf 10847144912192639614982)) (node (lf 1663051) (lf 8855446047466539712540) (lf 1663051) (lf 1663051)) (node (lf 13577380161132323242064) (lf 122605479165972) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 44533509398537) (lf 3383707) (lf 801730897652367396) (lf 44533509398537)) (node (lf 131403384971431) (lf 837761899331797008) (lf 131403384971431) (lf 131403384971431)) (node (lf 1761367) (lf 864786790262145070) (lf 1761367) (lf 1761367)) (node (lf 13872528070710125068344) (lf 122606955397162) (lf 13872528070710125068344) (lf 13872528070710125068344))) (node (node (lf 48932092846101) (lf 1135014318682636312) (lf 1062942977795948586) (lf 48932092846101)) (node (lf 101717107859607) (lf 9298140877041540218896) (lf 101717107859607) (lf 101717107859607)) (node (lf 68725987057693) (lf 7600923349557583544374) (lf 68725987057693) (lf 68725987057693)) (node (lf 2056383) (lf 134155384815676) (lf 2056383) (lf 2056383))) (node (node (lf 778267) (lf 100066497314868) (lf 118753430536240) (lf 778267)) (node (lf 8389107771) (lf 8265069170114444247064) (lf 8389107771) (lf 8389107771)) (node (lf 1892551) (lf 9298140915524447191126) (lf 1892551) (lf 1892551)) (node (lf 3490079) (lf 1098953083654111240) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 1138823) (lf 3195187) (lf 6272631652368769122316) (lf 1138823)) (node (lf 1826959) (lf 864791194952532022) (lf 909828284765143096) (lf 1826959)) (node (lf 1564847) (lf 1080956280015552540) (lf 1564847) (lf 1564847)) (node (lf 1117024664420122792) (lf 860278797419986952) (lf 1117024664420122792) (lf 1117024664420122792))) (node (node (lf 5033271307) (lf 3490139) (lf 81370034864148) (lf 5033271307)) (node (lf 11342749833) (lf 1080983770423492698) (lf 11342749833) (lf 11342749833)) (node (lf 15839346828) (lf 123156577386548) (lf 15839346828) (lf 15839346828)) (node (lf 16846315731) (lf 105014366797860) (lf 16846315731) (lf 16846315731))) (node (node (lf 12013707411) (lf 837759150552727568) (lf 972867685371641892) (lf 12013707411)) (node (lf 32439284441139) (lf 819734300642934800) (lf 32439284441139) (lf 32439284441139)) (node (lf 66526963769369) (lf 8855364992568851546158) (lf 66526963769369) (lf 66526963769369)) (node (lf 16846315739) (lf 6376095792) (lf 16846315739) (lf 16846315739))) (node (node (lf 7969714099905612644488) (lf 1116982328255512604) (lf 97860561813552) (lf 7969714099905612644488)) (node (lf 11511056563710617616408) (lf 864783497632940056) (lf 11511056563710617616408) (lf 11511056563710617616408)) (node (lf 106390194929471083827036192) (lf 9298023806540972556346) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (node (lf 17249050849) (lf 1004421477716131914) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 4630618117) (lf 3391803) (lf 765688906493804556) (lf 4630618117)) (node (lf 15100813469) (lf 927843788759089210) (lf 8707836081472738623544) (lf 15100813469)) (node (lf 614467) (lf 927827290380206108) (lf 614467) (lf 614467)) (node (lf 8389533805) (lf 1098953083654496264) (lf 8389533805) (lf 8389533805))) (node (node (lf 10537246859) (lf 3285391) (lf 747687701318516772) (lf 10537246859)) (node (lf 4094042155) (lf 5756068777307456864272) (lf 4094042155) (lf 4094042155)) (node (lf 62127843434513) (lf 927847087629516864) (lf 62127843434513) (lf 62127843434513)) (node (lf 16980549875) (lf 122606553104420) (lf 16980549875) (lf 16980549875))) (node (node (lf 86321931657363) (lf 1134996725959720976) (lf 1062939679261425700) (lf 86321931657363)) (node (lf 64325255864371) (lf 9150404794865009737744) (lf 64325255864371) (lf 64325255864371)) (node (lf 2040025) (lf 1080963973643681844) (lf 2040025) (lf 2040025)) (node (lf 114852675792889672121417788) (lf 1099000916571226162) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 12550627467) (lf 119859855032410) (lf 108856349261872) (lf 12550627467)) (node (lf 1116994424628641944) (lf 9150368770466037219352) (lf 1116994424628641944) (lf 1116994424628641944)) (node (lf 1990887) (lf 8855401031261475225664) (lf 1990887) (lf 1990887)) (node (lf 3260681) (lf 630578720796672008) (lf 3260681) (lf 3260681)))) (node (node (node (lf 10134560903) (lf 3293509) (lf 8707691942095406694412) (lf 10134560903)) (node (lf 3557072901) (lf 981891934036115520) (lf 129749620490300) (lf 3557072901)) (node (lf 12027736550504384708614) (lf 8043645193033766928412) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16175194347) (lf 860278798225293332) (lf 16175194347) (lf 16175194347))) (node (node (lf 11745222795) (lf 3449251) (lf 801730896981262372) (lf 11745222795)) (node (lf 7315365925) (lf 702640710196887568) (lf 7315365925) (lf 7315365925)) (node (lf 133605361377491) (lf 1008926174573494362) (lf 133605361377491) (lf 133605361377491)) (node (lf 16577880279) (lf 122606687125542) (lf 16577880279) (lf 16577880279))) (node (node (lf 14429659287) (lf 927831143637172248) (lf 828753594928267302) (lf 14429659287)) (node (lf 64324987297813) (lf 7896134284241535614992) (lf 64324987297813) (lf 64324987297813)) (node (lf 104576584825608357357961242) (lf 1117005965339246644) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 974959) (lf 1098979471933562936) (lf 974959) (lf 974959))) (node (node (lf 720662262378037388) (lf 878307492130979886) (lf 1062958370958917680) (lf 720662262378037388)) (node (lf 1126004372998078634) (lf 9150404799263056248856) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 6778560549) (lf 8265123242996786741326) (lf 6778560549) (lf 6778560549)) (node (lf 3424537) (lf 765686706665242632) (lf 3424537) (lf 3424537)))) (node (node (node (lf 9731907719) (lf 3211601) (lf 6567779561946705330196) (lf 9731907719)) (node (lf 100616656707719) (lf 1117005968225271886) (lf 9002983994349209714758) (lf 100616656707719)) (node (lf 14698537163) (lf 9298239962830412316700) (lf 14698537163) (lf 14698537163)) (node (lf 13577380161132323012656) (lf 972882532805312532) (lf 13577380161132323012656) (lf 13577380161132323012656))) (node (node (lf 82209907429036952849072136) (lf 3506559) (lf 9002812838871671652388) (lf 82209907429036952849072136)) (node (lf 1071961176664260774) (lf 981877087407915024) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 65426915254295) (lf 1116988373152989230) (lf 65426915254295) (lf 65426915254295)) (node (lf 17249018101) (lf 122606955561002) (lf 17249018101) (lf 17249018101))) (node (node (lf 84628054252196339615170568) (lf 878297595318222876) (lf 828755793951522858) (lf 84628054252196339615170568)) (node (lf 7010591510958326464662) (lf 9150666003643397701648) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1567320846489067548) (lf 9150449851752004452406) (lf 1567320846489067548) (lf 1567320846489067548)) (node (lf 1958111) (lf 122609640030276) (lf 1958111) (lf 1958111))) (node (node (lf 516111) (lf 105564055535668) (lf 134148203970608) (lf 516111)) (node (lf 68723839311925) (lf 8855401009271242670104) (lf 68723839311925) (lf 68723839311925)) (node (lf 16577781927) (lf 9150593986731289870426) (lf 16577781927) (lf 16577781927)) (node (lf 3260709) (lf 828737102253850632) (lf 3260709) (lf 3260709))))) (node (node (node (node (lf 1335435) (lf 3391797) (lf 738667308729532428) (lf 1335435)) (node (lf 2214830097) (lf 963877534855512118) (lf 1062950674377441336) (lf 2214830097)) (node (lf 96718788228421268288241712) (lf 6715398554930970476572) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 16040960235) (lf 1004400582565707784) (lf 16040960235) (lf 16040960235))) (node (node (lf 10403029131) (lf 3318163) (lf 801722101559345172) (lf 10403029131)) (node (lf 3959808043) (lf 1080987066810892384) (lf 3959808043) (lf 3959808043)) (node (lf 44535523139599) (lf 864791195288076342) (lf 44535523139599) (lf 44535523139599)) (node (lf 2007157) (lf 122606552907812) (lf 2007157) (lf 2007157))) (node (node (lf 12013756563) (lf 864770297789153296) (lf 8707755005684329529380) (lf 12013756563)) (node (lf 102816619585683) (lf 963849490866274320) (lf 102816619585683) (lf 102816619585683)) (node (lf 15101272279) (lf 9150548926545760272430) (lf 15101272279) (lf 15101272279)) (node (lf 16846119099) (lf 134153237332016) (lf 16846119099) (lf 16846119099))) (node (node (lf 7969822190145161560200) (lf 95668787241006) (lf 1098976173398310960) (lf 7969822190145161560200)) (node (lf 106115288719513) (lf 1008898685709058072) (lf 106115288719513) (lf 106115288719513)) (node (lf 140752589668512) (lf 9298140900131284402234) (lf 140752589668512) (lf 140752589668512)) (node (lf 17248952545) (lf 1062972121699680338) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 9463472261) (lf 3350935) (lf 801717702841729036) (lf 9463472261)) (node (lf 12953329809) (lf 1008908582051905594) (lf 9003074058645175894072) (lf 12953329809)) (node (lf 1728707) (lf 1080949679992504348) (lf 1728707) (lf 1728707)) (node (lf 16980484331) (lf 1004400582834143244) (lf 16980484331) (lf 16980484331))) (node (node (lf 10537246853) (lf 3457393) (lf 765702099828031524) (lf 10537246853)) (node (lf 2885984269) (lf 6715299469142098378768) (lf 2885984269) (lf 2885984269)) (node (lf 1513271052884099088) (lf 1080969474960392256) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 16980549861) (lf 1098983323445657636) (lf 16980549861) (lf 16980549861))) (node (node (lf 10537345173) (lf 92369916723224) (lf 7969759143044550311974) (lf 10537345173)) (node (lf 29140480991253) (lf 8043618164838932889616) (lf 29140480991253) (lf 29140480991253)) (node (lf 15101272217) (lf 1080966172666970164) (lf 15101272217) (lf 15101272217)) (node (lf 1153060609606975724) (lf 122607895085112) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 51129237069837) (lf 123158389915744) (lf 6174507056) (lf 51129237069837)) (node (lf 33539064487979) (lf 864774695634239512) (lf 33539064487979) (lf 33539064487979)) (node (lf 1925315) (lf 9298140903429819285568) (lf 1925315) (lf 1925315)) (node (lf 3408145) (lf 8707529810309797806088) (lf 3408145) (lf 3408145)))) (node (node (node (lf 13355835527) (lf 3227975) (lf 76971183144972) (lf 13355835527)) (node (lf 1026913085091496068) (lf 1080971125838446656) (lf 118753430536252) (lf 1026913085091496068)) (node (lf 15503909063) (lf 9298023790048298139676) (lf 15503909063) (lf 15503909063)) (node (lf 16040943823) (lf 81370236190740) (lf 16040943823) (lf 16040943823))) (node (node (lf 13892968591) (lf 3187075) (lf 891802890870849572) (lf 13892968591)) (node (lf 11068532865973654683660) (lf 7600761199080276983824) (lf 11068532865973654683660) (lf 11068532865973654683660)) (node (lf 14564352149) (lf 1080987067146436704) (lf 14564352149) (lf 14564352149)) (node (lf 16577650871) (lf 105014501277734) (lf 16577650871) (lf 16577650871))) (node (node (lf 14429642887) (lf 981891931351760920) (lf 7969939287029645459494) (lf 14429642887)) (node (lf 31339772796967) (lf 9298086833846011674640) (lf 31339772796967) (lf 31339772796967)) (node (lf 1126021967331868874) (lf 1008926169741606964) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 2105595) (lf 122608834625596) (lf 2105595) (lf 2105595))) (node (node (lf 86321998758028) (lf 981891932828155950) (lf 1098989367538040880) (lf 86321998758028)) (node (lf 35738222026805) (lf 7600923333064909127704) (lf 35738222026805) (lf 35738222026805)) (node (lf 16443613413) (lf 8855446074954330406990) (lf 16443613413) (lf 16443613413)) (node (lf 3391773) (lf 74770817613832) (lf 3391773) (lf 3391773)))) (node (node (node (lf 92918464454789) (lf 3227987) (lf 8707601874500905631764) (lf 92918464454789)) (node (lf 8486322024707362447522) (lf 981902377450422358) (lf 9002984000946279481426) (lf 8486322024707362447522)) (node (lf 14698504331) (lf 864786797241565230) (lf 14698504331) (lf 14698504331)) (node (lf 140753663541484) (lf 1098959680724262932) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 720655664502898824) (lf 734172510832263184) (lf 828752497564123172) (lf 720655664502898824)) (node (lf 4362477615) (lf 1134999474738790416) (lf 4362477615) (lf 4362477615)) (node (lf 103367511432038939215052822) (lf 9150404811357684154414) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 136905641107641) (lf 105015708942384) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 101715094462613) (lf 837759151358033948) (lf 93463857561642) (lf 101715094462613)) (node (lf 9076653868811560468630) (lf 6420169582758764707864) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 778327) (lf 9150512902146787754038) (lf 778327) (lf 778327)) (node (lf 8658067577) (lf 129749620613188) (lf 8658067577) (lf 8658067577))) (node (node (lf 1319063) (lf 117660831105076) (lf 97861904072754) (lf 1319063)) (node (lf 4094074909) (lf 8855446045267516456984) (lf 4094074909) (lf 4094074909)) (node (lf 2040039) (lf 9298240000213807661152) (lf 2040039) (lf 2040039)) (node (lf 3211559) (lf 74771354583048) (lf 3211559) (lf 3211559)))))))
set_option maxRecDepth 524288 in
private def p38363 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x10540aa8376a7a3229446ac8d711a94f3e9e78b9707162e529e7c395071a327a9e6c5f10c2d4f2e02c804101214f26084884ea78f1d843b4873e888f10cc01d813126ee111a9dbd3b717454f1621f84e8a787161c36d845f0a154f062bd87910b264efe98c92b2a77b10f431785c8a77716e400d828287b3104c1ec53b983fa081c0ca459d8a7e08f42ce53b799820e2465453b5a75208c410381daa767005400d8090a7634eac9d653af803202429d6c05905054eae2fb85f50ef50c661258318a75308c40ca53a78612344a9d2c2d105b640629d1c71507b110ae3cc842a8f73227c3dc53a1847206729cfd1d923be12748f452cd849e17c413f480ba59a202a9cec23327310f6e20983daa737104c38a83daa73306bc0ee53978c5e02b415853958efe1a8c39a42fb882e0bea9c9c411046a109a131c24d0bc6098a9c7d38f272240dc15d9064a7234a1c15b903ca71f40cc82182c5209d4e3617b938b8cca19842e445a18f3e168269cd08b1fba05b48d64bd797ae4e2c9c68d33072a34e29c6c389071a353a9c5cbd717962eec1c58bbea71301240a253878f021cd29c2c1570a11111601b8444a70707f41038196a6f709349bd53818d1e139a42bc89f10ad4dfe0fe820703394df62f186c08f9f227c3e7537b808e098a9bcc43303864bcc983937790b21f4641f87d0a57717e495d53758bb217c4996537388221e8c121842aa6e315ac5ce536f8f321d129b6c8a726d7230445f8676a6d31e8c9b3c24308594d96329840f06120314175536381a604129b0c7990859108e3c18409045e0fec211535f8ca618dc33a535d8f0a10829adc57b0f1a12e42ca5359847e10b29abc433088b173c222535582121f1a9a9d32d0f261dea9a8c43b0b12161c232532984824ca29a7c7a324e94d3637a87010ef5042646f881482070424100810284c309340248260a4eb160c12185a0a2370354080419f833e17542e89274833f44642e6911a8337066c0ff819ea697048c26d4365881a0d92035c031088a01ac9a4c7b310a14d1e2ee825ea62b102498a5345806211129a1c02725860c8c1bd53418bba4cfe023825ea67b009c0d58218a67723bc405533984060854080533791464cd647387dea667055c0ce53318a2e4b6a997c78d0af619442528677259a21b2996c7110e1e1722995c23f2653034c08353278c4e19a212fc24d04bd0a061278280a577093c95d442f88221e741d0842ea64b104421753238bb61aec30b53218bb61bf430b531f887608fc083805f01aa119298ec1a50ab112b62c480df09594c6e38b84d10ac54c6642488a9915622a298bc23f020d4c561178424a62701140898026a623055411d839f03394c3e38681a907914c36209871d0cae1dea985c58508261c7c3bd53098d36048c19541e181a608fc07f41df83be07f40f053078686043409944578bd2014c22b530580da1fd63fa87b391c21eca981c65d0cfd4c0638a877aa5ff1e5439f52fd8f4e213a220c43308814bee39486aea5f3045c01344498866112297bc23103314bd606081d303aa086245ac8cf11691eae3d588c90d5d219e36f816106f5061643388df109d05f60c2817d04314bce2e9803b08914bc633e867b0ef54bbe36f81610a114bb611181fb0b261f9c47788a0a5d704cc3fb87cd916e1f32974c1fb1126239c3f452e78de21bdc3bd52e58dda4b8e3ed88ab11b54b8632d867ea5bf08040ff82fb0ee20df296ec65d05f54b6e206814b0d960d9c376882311de234296cc7130ac54b5e2ee825ca5ab028406052d38b061682968c5f1051e0dbc03082828e9304540c38144822b044c10c817f0289001e003800525a1044e08a8113043112b633384ac85f3105c17c47478e8e1d7c3a452a384a64a8a968c6850631200e2c484ac8f5f1ebc40152cf9002218e44f8862a59b23bc45c485b91be219a3d3c7a710b51ea63d4886890671ebc41948818a8e13c46e6485d8f56220240cc7ab10311ea63d4885ca59721ac467887e8fff1ffc4708816a59323843ff42f5882e0bd23fec8df0ff94b1e1268262a58b229c3e0c8c10f81057e0ad815f004d4b0e0ae8159004d4b060a98151004d10b6208842ca57f1c4c0d88562a57b176433f52bb80ca0a0a95cc58508ee12b295bc235085907de0fb81ed0e160f2c39b92b5906a23bc47152b38812108a958c11706554abe03a807f004d4ab69568391070632a2956ccc1070e327a5ebcbd7255a0e4c1c38bcea55b2f5c6bb838517cd2f5e1c88383071e2f5a955d2a920660b648b752a9859a0b2c15a903ca54f406487482c7217d4a9689990e505a640aa951c1170d220caa950c1ff040e077294fc23102aa067294dc24f003616e4142523d840208240ee50ffa47a0d4c87f529786d20ed2949c24f0b6e0c841425067a52e4a6c9495053a0a6407c1a09066a5374a6c88a833324094a5e94b834906620d1487b5295a52a0d241a290eaa53b1d9c3af81af07b14a6e19b834d21dd4a3e9478a5f12420c244eb528fa51e279c1828930a5274a5c9495299822e009c2e1832ca52f4a5c19e835321d94a5e881833923f94a5686c835323654a4e87c91fb06824882948c38f072225aa947c30706222432946c7670eca4a2e02e806104314a2618383111625110e2198442a50f0b6c16882c520654a1616282d105ae42fa941c22f0841) (ReplayFast.packedGroup 6 0x142a339c6790e9a19caa41c22308e55206110947f8f1e4acaa3ec0d5020951ee3188496a8f31f0c42454778b0e132c95f547581a60be2a39c809108d51c63c892b2a8df010c12f546d8c8e1afc39f546ba6b651a699b81cea8cf1914970546581a65122a31c7912566518698c8472a8bf031c251545da8aa19daa2dc1a3039d4fde9fb8440a8b31c4c2b248c590962312a2bc2410b3d5156a268596a8a71f6c424545183da0f2aa27c473289b22a4461544b90da1ef2a24c65d05f1511e33382f8a88b03dc3e2c7c50ced510e42e8854a8831c242ab489f9ac211bc44f543f841e0672a1ec59328771cdca1cc8c9114550de96280f6a723196c95c9391100550d60249346a86704e40cc543183623582a17c235264950b602a8057043150ae09d8026a85317bca13c5d90c2d509611d9324a84707ec459542181ea19d43e2c7c51189507e32d84aea8270304a05c01701214fe62e993f8a7df17649e653b78a72502a9d8c0b7004d4e9622c850aa7233584237938d8e12227a9bcc0c701ed4dd60219346a6bf43742e990eaa6bb1e0c9a2c56f0b254d0e96a80c101ae0bd2998c8bf0ce94cbe32e82f6a63b048c34d832c85e7105c17952f5808a4bd2983c41526854bb62bd92eca5f7105c9c652df849e4ec2035c43300d54b6e12793eea5330b3c9c852838f024d7a47cc38d25b523de2e692fa91eb0e3499848f389664cba477c2532531239e11a941291cb0b5c9d248e1a79e4eda46fc24f26e9235e204935c919f10cc9a248c180764de2455c7a10cfd227e2be931c912f080c96f459580764c1a212c40908490bae20782ea88e715ec2ca4451886a11421b3c40d06cd09be124826e84d70924135426d849209b2134c24904d110de21b847284b7091c12d431d84960c7218dc24b06352136204928288431024210441f8812107a20ec4090839131e01d8442887310e42634453886a114a22ac43508a915562be85548ab315f42ac44a38b02128a2a9c57d0aa51fae42687ea90972134425483d909a20f2415c84d10551f1642687c483f722ac0fd47e391561f8a439c8ab10e520fe45588968f8722ac3e147db91561f6a005c83f0015204e41f88128ff720fc3fd47bb907e1eea40ec83f1039223e44f888e917f230445f4871918221c2407c8c1101d202646088089043235c410488791ae221a464c8e711c9224e4738892906f239c41b481f91ce207a457c8ef115d1eb647787ac912323bc448488591de2212436c8ef10d920d64778834904723bc41148b7916e232244ec8b71139223645b888c906322dc418489b919e226a43cc8cf10f121ae467886a91172384445487791c221da417c8e1105d1fc646f87f08f4b237c3d2487d91be21f23aec8f50eb923c647c875c91db23c43ae48b391ee1d72458c8f30eb922be476875c8b5322c42d447f1915e16a23f7c8b30b5107ee3f781fa8fdb1fb40fd47eb8fe207ea3f3c7eb03f51eb63f381fa80171eb400547a58f4a002a3efc2230af6165445188e70fbe068c0e688e50e161cd445088ef106a0d0c1e443cd88160f321e4c40b07910f2e20583ca8aaf15f42ab44fd8afe13f2280c57f0a0113ee2bf84fa89ff15fc27f44a58b02129223ac43708e9132621c84c88b2715ec2c945918af616429f1c22f27c54f5e20993d6a5b3161496c45a18b061682215c41108554eb612793aca70b161c9c253bd84a24ef29d1c4132745507605e939ca6b708b49ad53158f224c52a0dc23f26c54d2e34d934aa5e710cc979530f88164c3a96bc24d25ad115e21a8456a637161498d52dd882e4b7217bc41705ed0bf620b82fc84bb093412e44b18b1212c2155c25105550abe12882ae855b0944156455f8b0a157a245c43d09154ac612992b08957162425544a98b1212a2257c589095d0de620a837886fb10541be437f882a0dfa1eec41307b90f5e20983d687ab104c1ea4283849e0a0a13fc24f04fd0a16127828485630944158432784a60c9a195c2530655136e21f84da84fb093c13e450d8b0e1432285c5870a1514262c3850886ef10541bb437b882a0dea95bc413256d0cbe129832e8653094c194432d84a60cb2159c2510565119621d84648a0b161c28245078b0e141a214c4110851109e2088426a573196c95c45678b0a159a2b1c5850ac515862c285608acb16142b2459b8b06166a2ccc5830b31167e2c1859ea7d710ec9f553e5874e4f929efc52d27bd4eee2f0933ea72f09449cb45c78b8e4eeaa0cc5e304c1505e11a9360a5df161c977530984a64c22433c41510cd4b4612792d08b3b160c2ce54158bb61b02a09c0bd26c55046083805d0501503e0ba940d914a1f5e46b87d6a81704fc0cb5409842e1dea3f4c7e903f5501e9bb8448a80b176c30b94038b6e1b0240ac81511be231c356488991562222413c8d7104d500638f8d60a7ff14e40cd53fd8472041a9fdc1af03ad4fe6356844927ef215c46553f5821a111a9f9c23508594fc611d842ca7df01749f48280a7db18ec32085c885e71dec1798218a7d701942fc8464a7d3036c06b8026a7cf16e400d8280a7cb105436a815506f54f8e2bd87910b25425e84b91bf038241329f0c41701a64b729efc15727854f760d181cca7b7088c45681cd0fcb21343f253c1845e4f029ecc30b061a2bea9ebc71507ad165e2bd8596a7ab196432b85c8a7a7)) (q (ReplayFast.packedGroup 6 0x2bc9c6856d1ac2500623b85310b3616640fe875f0ac94e361fe8221271a073ca9481a52a0650046a0539184c612dc6ab8c41272215b4a31cd6108ee12429c8cc410512353c1fe80b120c5495662082892ab6353a27ac83f034a1c240fd84f50aad0a261448c412a625574aaf8d6c9e2311742554d5d941e28342b5951f1ac212340da84ab08ba009a5e5c29f23050a266208b2705122f2c6b64289851235a43d08cf7941e283432285fb0c0a4cb43a24bcb851235a410f826319ee0804121823b1aca2f2c25a87830ade355c32d9391095e224422c88a11aba144c2c94cf7851255146b4428984c612e4a98426384c649541198f1128c6353c64d82ff061a33dc6b480d325ba041c138828d051202245eb9219059243eaa31cf1104c649541199567084e10b46b487630606326c67b80d3273b55849954f15845e518a788c26324aa08cc5078a0d1e2a3c448dd95071a9e0fec1f08d6d1a8206bc38a83d927364e7405980b92aea0abc0698107043250b408d8026aa0f46ec13192550466557cab3842d1ada35a43af83ef0c6e35048f381af07b6189405e88e7055e033c082525584c6310492a957f2abe353c1fc82ff061a33dc64d8d6901a64b74a838271051e08e4abc55818bc60972abfd2551882098caaf91bb07f2353a92ad2551ad954860c983baa4ab31041319521080a49542b78d6526d2515c6a7879f061a35a2a90cc412a4235942b791e4aafb17749bd557b8bc24b1aabccbd72431548662091bb07fa5482ab5c893114554ce95981cf0d2b1f8c42442a7818e03d2131cb27141e28341538d4f06163c5478891bb07f20fec1f08c411ada35040d7871527364e8cab580a12aea0abc131865d0f2a4c0c3bd86950bda4fb2131c2a71a9e2c9c6b4830b23760fe462083e11a8206bc1fd8d6d273655ac0509575055e02bca808d650f2254cc05f82630c6212342568d572aef1944063942084c746ec8f3874705ae098c87155758b5a18949bd9573a3ce0b5c871556b861646ec1fc8c4107f635b482482db05aa479c87186472a5f54e40ef42a7964e4da46b2956b046a505caa3842d1ada35a43af830f2a5e18dc8dd8cf723ce0fbc6a081af07b60a9c32485df23d21cb48f2556b964e55ac6b487a1085a10a40fe82012ae60c0464d8cf7051e4b72ab9cc41164e02c48dd9049080a0fb46b68d410c8a4e6c98195718cfe028432b82aeaadf1adc9ea556d8bba0a54130556b98822c9c058830f209246ec20283ed1ada35043cc842d03fa4e6c96a8045212607148f25569840210b2442c8851142165aab3c7a126b1546e0d1951aaacb06ac0d68026aac706cc10c5561851a0beaa8dc3f12a35540e0d081a52a05557e11f9360aabb15bc20291beaab715bc1fe91beaab306c40ee47ed8f821fb2aabc1af273555560d5953b8276076aa06c597281a05eaa97c78d045a54ec2cb935b0c6e54bc057952aaa77194c06288a1114e4cec3e088bf26ca54ec07a55538ec21da43a25551853e4592aa7c28b2831553636b877aaa971c641ec95498d2a1deaaa3c2352a8b1e842165543aa7e1d1aaa0c235273154fe0248262aa7b02bca3d553b858e19d2a9cc049258d54de42495359152165aa99c22b045a353ca98d3691ac954be950850f286215a40fe82311ac22f2c2898d5d2a5b132c2b187690a1150c62b4943103b954ae0628653284154a60d183e3039d549e1fe8785256554962b7878308e5548e3cc93f0aa434da46a7551f8ad61d143898d60a9b31014a6c551d8346546e38583caaa331894156550781a6541c0835517817a52e281cc2cb207154563cf948aaa271e14a88d2b32a1f1cdca86c8c91085542e41f8556aa1304f409b8026aa0f0a4496e54678f2a519aa82d2b908ee037406c856109a6009aa81c5651ac154063cb948aa9ff08dca4954fd8e2653ee0d8948ea9f302f4a5c8c9aa8ab515433a54f78b2e50340bc54f58ebe1d8c2b28563272e134c9f482f8a9e702fc0a181d8a8771e34a1d935aa97f06940d18d611a821c4ca5f54f188de128aa77c79728ad53b617a82fb0cc20ac29b3c79726cd53ae87194e98bae539e01e94e58882096c3fd8858a9c7022411c94d1041e0652a70c23d25a5537e210945302f15376961837ca9b71e5ca4254d98ade51aaa6ad4d51ad1535e38f8566a9ab184c64d54d384760ea4992546b844612e418780b126b651ac45381ed0f8203d2a68c089299f08e407f54cd89720c44a3154cb82aa0deaa2fc65128bd53268139039056a4122a63c305018a5316959947901e9530e38c81b3064a0f72a60c8c50ce952fe23b81bb0ac91fa699a87e8a97b1cdca5dc7e511d552e60468102a96f06a438683caa96b1adc39f45538a1e11bc23b8d610e12154c39a84c329671a7c2724559835215629c6c46f08ee4e346b054b182aa0df2a57c08b27f952b622d85c8a957016414054a9891a200aa53c469020d5296a1d8472a9471e7ca2b54a18be20a02a4fd479256552763cf9366a937178412e549983621592a4bc2090201525612094938a62166aa48c1a50ada1c242ac548f88ee1592a35c22328d55236118813f03b1514605e823328f94a0e23b84ac91731c2c9418653053e22e499d883528a20baa0fbc70b0e6e07dc471933b05d5522e11b859ea91311dca43c1bb0e3e1592a42c5310b3119e622c84af0ee2) (q (ReplayFast.packedGroup 6 0x4dbc1ce870f04c60ca4adf4b5da8a22d726f2c2af0cbe4e323a6c74d16bb54043099517100b20146fe8b77096a3792402c805097212dc6f0480596e612cc5ae474d8c265404a0b94512b6a53f43a695c52b8656e418188052b9e2d4c5b98b6d2b7a2d12402d5c51009570eae295011b8e37f45bb8df9045a0c2cae155c58cce037c25755c3aa0237f469594711b4e2016aab923d101202b4255474daa0253f431880af091a02dc25688092aae20146e3874d16ed2016adc95cf06062d4c4028b44ab6b570ca8086130c7e53f4a0b86312b8a571c15695cf1b8e0c2cada874cab9f12e46e18da31bee0f840d495aeab9b2a8c25c8aaaab6b02bc32395b4ab970afc74455b5ab9a572a3a6c30b045656d425c8d2b1b4e03143a655cb84c64b1cae555cd817e077c02482632b970fccae4d0db20860afc8b252f9840248f40ed80bf25f1571eaab8809015a02dc24855c5a82e2d4c5bb92892b89540e0a79502a96f0f8414f94b6ab8b571405b847b09215716589941716a62024aab8b4507c25542ae1c43b29f2199c06f84ad141a06bc9d182fb091a11ec12881df022e09cc0a18026ab83561c83355bf9a56369c6c5829f07ce0c5c8b955bd845e51c614f83e10e1a06a4a3883cb106e210aaddc0a1101156e669384b9162556de0468106ab6b370c6fe8d27100a368a404c625055d201632983e1053e0b7440288092676211c17581e728fd56ce11794708ab31c342ac474d853e0f8416e880510124cec42382eb0e9a4acaad8c1af274535b61c18b36879b4d946b683ccab5f368c693951f8e1a547a800c1a30e1a15ac1e59001039d52b63898477291e51b42af848f0412134431f94ad095556b62d685e1001e122c24b55ab818e087c25a95a9aa4a4b1696280f4aaef1e341169576ab4f053c36681fb10520d92ad2c1390282009a3f6c7ed01e9568e116857b01ee1ef43e087ad114e059c2cb47e1807e0302073c4cb0a11038e0d1840b043e039c0e480e301d21f9c3eb817281cf1f843ee87d70f5a039c0b955a18bbe1b02acfc04d04dd567626984e6aa97199caa5559b85ea083c1bf5599839a07ac0b95597825208740e655958e121cdaac9d001039956461a08feeab1f128cac6c871114d562e0d5813b03b14c3e18b930eab130c5c1e45587822e0c9aac2c1610a1554a625c9528ab07164cabfd4390e6955e641588f0aaeb136c27541f7853e07daa52c783294955869f482fa88ff11fc26587690ac5557621f843d0ac1556e18b9196aa97037c17d5529896e53e46f0551f853e4d946b683caa7631a442754153840e054c0a8948d29e64ec2a81c6cd06c911fe26585610a1211fc0af54f9895a4e5c50654d588fe06e42b25433a86606740cd8141258150ce03c8083258250cc01354bf80320512a1dc477287552f63c0821f0c6e02c4a1054a9836a0862a53c7e30399511e292850aa8771d7c3b194318aca4cc61048802964f0e7499287610ec62c9a831d4bb039d40063f1883a9adb20dc4064d6983461c2ca5e81ce9acb18dc18784b90f064d6ca1d88a70ea64cc26b0c8bf0ce1357602292d49aaf02c40e74d4f808a03023efc56f0fbd33de1048564988311bc2b24b2784e20bec107837c941f132c9774a0d81be511a2a9c7530e6d098e13194d48513415416590f884c70a24131830d1a9d098e2a98b2704c608fc9b4842d1aca1d8c2598d5701aa529c2574553941e35745068c410aa635a43d08cf7080a35b26aec5531ad2551c5074a0d8aa635a45068c41141e154c6b48d5d0402098c14480ed0f424da46b2856f096a418c6ab92e10cb652a26aed545141f353c18582888aa70c3c144c553051235b22a9d5031a810a261448d410aa60fecaa38d4e8aa7154ca7c82888aa735042a98a0daa0635b22a9cb270512283410082350aa6353a506c26305123504a8a8d65164e12d46ab8a0f141a357405f80b72002353c2a9820901ba50ac0ed455384c60a246a095151aca08b4a3888431192212441f88a90f0612d46ab865b2572200c6b085690aa64f8a800c2892a8e35026aecd4104c60a24a8a8d65096a355c32d8a0f141a077c91e81dd2862418c25781ab035a03ac22e8027008240026a0cd691a8235745935463817a446a6aecd5d1aae0a241198a0f141a02f488d925583be077402080772ac93576144823304c612cca498d649a830a2413184b929fe359264dc4132a95227e020942d004d1556a168090892b50e42c9428985123594a4a8c9a851349546b68c410512353c1108495015e0fe4a3888490fc615546b487950c8a1d14a8f87152a5235022aac2891a9e310464d849507f202d405d80af24aa35b43c8822104c612cc6ab80d5297e54cc2b58d6108ee523c40187631ab912561448d4f18820fe492a8d6d18820a246a7822128e2212441f85551ad21e543228745092a547c3838713113d155662082630966355c2aa856b28c5155613184b31aae0a246a78c41044251c442487e3107e4f04287849108de11dc6b081a5039a155409384c309cd54c61048106aa0f0fe4a99538d8c5e200a64dd38d164e283c50695071ad21e5432287450e8e176c99685fd1935541e13184b929b63592a47c713291d540e3ca8cf6a71b35b459392551aca4e346b493918f3e52129c6d2551aca31041448d4f0442549c42487e3107e098c25b8d572722) (ReplayFast.packedGroup 6 0x592e2098415082e0ca419385b700320a12159c0a1056550861879420ac93104c20b96478c5e02b41595645911222cab21c61d086d0a1e1438260ac8300bc0168e50aa6b54d4414563f8a2e37a2b1ec85d10c158ee2ea96398682096a5b1c5150a2e2d8a5b3cb67159e144c5b95637882a10441d856358b0203340fd5633957e0e2c5614ed1882a105c766c5f900ca0a12764c5b5002e0a12763c17100dd3b1604d861d08e93a0e209841502461a6c1974e579b8e0e346ba4e178826105cb124c7d8826105ca8c47f79d8e3b1472b8ed11d921fdc7418c7d052a0a5c7668e170422080c2088381083605ac0ca8bbe9dcf35341828cf49d93104c20a835506763b9c76496218d220ca2771c5e126f53b5634286ae9d8b3b5420a84132b0e3b243fb8e830092105c96385ad0bc20ab47718ec50c623b9c3b784130ece3b443a0833d0e560efc6a14ed58fee54fc74147f78fee3b24b108ed4ac331054208818f0dfe0ed276aced52c3231f414c8e17005e175ca72563190ae1122b17cc3518660f94621562581420aaab0cd61918fa08441019625011e0652b12cc7d2c320954b12818d053558a63728262ac4b31f41088203011e0672b11c689022210e2b0ccecd18fa105420896178c2a2f5a3fbc413082a104419483272b0e1a440858e571dce0d5c01c85d504b61fe43fb87cf116e04c4b1881650dc60ed45eb8ecc9dbf22dc3fb4c7d9dbe105420b8411193e31f417f8ec69dbf588cb128e831dbe585c2ea9618ac2f10542088edf076258a40c58e572c5e5894741803902ca585c09887cd0fee096ab18c413082a0ca434086910d5a3b9ab17c413082a042c08683271d9158a620a8413040658a42088edf076208440cb95871d92588c70b86fd1dce1a14b128e830baa00bc371961704b658b63fb962b916e1ab2b14cedf0e06588a76fd6232c2e1d9c3ba84111d9a589c76f85430e093b7e76696292c2e1044b138767040658ac76f92d3192d3b7eb119617027e1aec6058c9d0ade3b7ab15c5432c4558a6b0b84111d9a589cb1182110406150c0cc562797260e246475625ac4650d4b12841508220ec410882030e061774a378196ac4b585ca1a8e570422080c76685dd04be010c70b819502d62e4ab11d617082a104413183b31d9a587e1c58c8eac2f585c764961f1d06588619c8ed0ac3f585c76484150822587c7738343066e395c76682610c120ecab0fd6171d9208441018415082250642f18e5704be0cd40218ecd07620ecc37f8196ac3b010cb0dc5e304bd585e20984152c2d586637e8ee6ac2f0ca419395870b5e1a440088e5704be3b9c1ab8e82ac2b105420b805904f9576628a95d8ac270fdc46b561188161c2c45754c58f1e08ac18894c4ac1f094412782f6aa931a64aa4560d8e161cdab05c6b70d7e4e2ab04c2410b41581e1008802ac0b055c0cb557f8ad21c243c182232a4a100cabf558f845a031cac78596ac0702f411981dcac0308ec21355ff805e17541a687f580de1fd412d55fd809a00c403795fba692110a972c6c9029a1e2411492e502e957e60dd871f0ac557de3c986bb0e09560e3c19582abeb033c0688026abe71e6caf255f18f2e167aaf7d479084957b62918a0eabd7068c38583c8abd31b741bf55e78f0615a423955e5846e4b4aaf1c24125a54a363b1928d05f50a9e11684b5054d578611f95df8756574aaeec405053e5472aedc56f039d57660a686c909f9575e41b88ecabab2e9431b8ba08e7350e439c55d38f3a4c926b4c3f11ad15746ae1882b1159573e26e850ca62702841289312ab9b1b2c1c686e6ab8f02349955469844606942b594690b2540061119000a9fb0e34a7e55c3871a052c3658366ab7f56fc82082cd203956fe16c82d321b14a9682b82cb2201366638587091b3141be952906f05b20b34825506fa3e20b2c83755bd8c6e1ce2adcc1610a1953de11494f6ab6b15a45c755af8e125292a94c6c90dd153f60a5942a8243048408e8218970b14445c25471899614129ccc1dd273206b4158542b8f1208a428b94f6a76f089c1fb8785071e10829c6c413035e086297cc1af07b5368e0d88b6d88fa15925aec75f0e321c7495e85c8968b376c25a8b6c901b08c40a993b689f7082422584a709f6130c2b0474da9e6562c01343cd8f1a18dc38485690e6d0bae9c683cd09722d743a695010c262014175880d29fa2db41318b45282e2d4a5a2cb4507ce1e34186822f256651c44208b13106a199c256930f272e2cdc6a0c27105f9203649a893310190f3617595010c262d74402874d154a2a8c1e6880d8e2a06bc9d187450e8e1a443b184af1006116c23c95b4879b54045ae938d16e654a4a80861316ba2014a7e8df71b4606a49c68b73061e3504ad742eba71a54043098b5d100a53f410080d901ba037cadc83030ca60bacae684b9154a37dc40695cf1b4610ac14f870d03520e741e68d89062e098a406c20910190bae10480c3126624d45b682eb168a203697c93a285d70a7c38681a905d6203441b83cb1a830f9c6a0538daa02184c5ae880515562ab49c682090402036406e923d03b602fca15538d8c2654045ae880516ee1d3424c94fd1bf22ab455580b7017e4e3425695c508f2117422d8027035653e49d18747064a56d635f85c8a71b54046fe822d1a56379418095571b4e51c46e382350856)))) (q (q (ReplayFast.packedGroup 6 0x5a3608b832cad170da495154438886510c6cf56898bc65a1e02192c6acd72174b35568580a617a422a551d8a2e374a44cc5850b1212742a38c62912b10b41dd4687a7a21bb2028c6850fa2174c21983430b2a043435786ad043a0694343831b063215b42ab83f10296225444c8827107a1facae180512a3958fe2c185870b0a1454b1f5683829a08a42898783281e164a001c61b10fe2174435885508ea000c9ab56818b9e1102b3fc8d50fcd1eae3d58854acfb174c223567b8f9a04c2b3cc53909c959de2de84daaceb1c8c36056738b0a1624b38c0ad0c5e122ab37c1172cdb1a4419647cd8f9a59ae42a8442acd3005c06040c98192032c3d25667916e1aa2b32d50d0e65598e2f1937a97fb161c2c2934a970f2e1cb318bf90ade2ff2b31c56b0ada300ab2ec5d3069e111ab2dd3770259595e28d888b911621429b5d36b0849575e38695d7261d592e3c7841ea6d74dac4235649845e1e44384856907ee584cb20d50d0e6958c625b8dceac33046426d55ff8a2a356a9a5c43f269557ee2f0946eab731784a9c55b58c92188c24855338f2e5792a88c71f03760f6aa72c5d3118e232c0848857000e1122a4bc7850e125442343c6870e160c6a9d8c23b075a4c929aad3d10dd12e1e5c395b517114c063ca93009eab0e8c1be4f45821a1a141a1813126aa0c6a79ec1fd292d3cd65b18b669e4b0ef41584ec980a609b275fc5f11d513ad6389855e9d5b025c30d84369d530da41414ea58e2a1d0274dc36906553a3e36f95b89d0f510c2244e63832e0a640cc4e518bae38ee01e825a9c4310843ffc76f0dd1169e08487f284d7169c3f9825b0b4a168c18c87ff04d5169e3fe81090b4d3846a9387ad1081369611095329b3f044434484c89b2358d44594ced9c2e3bd2626c16d00dd206e2eb803d08911dbe42588dc856738947478e3b0566394474b833b0fea104c20b8e171d0e0efc67642b39c4a3a6c71d881b1d2e3a4c747876f0ece10542088e21189a0fac1df831707be3a1c6bc82b30e89313674b833d1d7e58643b784130ece080c105841109c23ab42b18eb525a6398c09f8da51b3e1d147088d9107ea31326d2c41308220fdc2018c489b3f367c6d2856b18a5398e20a84110dfa0ed2710c4131d2e38947478e3b1c2e3a1c1df87f5082e33b67108cec9c6b1e2c2124e11891a3ad42a38ea48133138439f405184920264028800a9a63042418c481b9d1e1fd41af8e3b1036173c75c8ea905663a1c69883bf1d2d34c620984151a61206e7478e111ca23aa440d816507021d9c20a87750822398c75f8ec91d5a137c71a4ec98d0a05943fa835f082a104408883190212231cb2b86ac9cc71fd41af84e11d5a04447314ea986623a5a40dce5107021d9c3ba881b02223ab42708ebf09be3ac438296289cdb11249a4806e903739443fa835f1cda206c7318ebe90371fd41af8685103539b63fa835f0002398c75f8007102e4b244178e8904d20bfc1cb4e6389c23ab4344831927921102708ce8f066a04343fa835f1c22398c2234e678f5e2162731c16f08d63ac2708c7f5024e0e041328211040610547088195053605ac5ca45a784d6169c18c481b863258c440d4e259d06104c20a958727620ca2710c2e31d113876026965e9c1b104c20a96209677104c20a95868567104c20b862505651fde180830b1a211ea63d484368feb1fdc20a8417259a0a2c2f88291051e0a140258b3b0fea38447498e512c8205acb31966500de1edc3e681308feb2cec3fb8415082e4b341478e0d0fea175c7848ec90fed3836b258e0d1cce0cfc7924e0d8696398a3fac4150fee105c966828b05222cec70687f504b5383601c96411c191fd659d87f7082a105c96682910ff2215c3fa8e0d0072112471247f58ff2215c46787f716761fd420a8417259a0a3c7a28f3c8feb105420b85f1050a012c3fa8e6c967710543fb8417259a0a3c148828b16763aa42ea8e1d1c4a3884b33834d29c93876754802f167617543fb8f35069a096c3fc8857119e387279acea9082a1fdc20b92cd051e596c77f4ed182e257fa754cb3b0fee105420b85f1050a012c9668291051638447448e9b0ba6599c22488590f7601b40778ea89c6b1c145eb4b3b96761fdc20a8417259a0a2c74d8e1d9d923c2259dc7f7082a105c966828f05220a2cb338b3b0bae3b447108e352546387419994e49da32cec2eb84150fee105c966828b0522599c2f8828500960a3c22488590f761fec037825b2c963b44b2e84e302e20ccc7984ed19eaa0ccc79a4b3b882a1fdc20b92cd05162cec75f4ea1abf601b259dc4150fee105c966828b25463a3c74b84150fee105c9668291051638447688ea1051e3a4c74484130ef208541018411083612bc754810701de2cec5a483bf093a3a1cb248ea4accf00f40188e109d930ad47648ef49cc70cccb258e62accb0cd4b258e8eacc704340878e8f1d063ab2b30c34d04b5597e0188449269201b2b2ec415082e4b341478eff05163a4cb2dc2b51d923bc27a2c415082e4b3414782911c420a2c749803d0bae3bfc2f882850096399c7a287f904b60cfcb258f249e8b1ee403680ef1e8959663dd806eacaf1b8c5eb4ec98826105420b82ad1d920aaab2ac14d2a52594e9718174ac4f589c6455651809e01ba3fac03902d61fd2b27c5bd0d815936027816b00dd) (q (ReplayFast.packedGroup 6 0x3262bd9d7b304c634dc1c68bc8af675ecc1c9838717a95ece6c5838518095ec657d8af3160f12cc57c47f78fee0c341878303160d5eb6bd697b12f015eb618683032f595ec6bd782ff072234aabd7cbe50726371abd6d74117560e4c67757ab996e12cc65e57a997420e5465f579980c20a0a816d79920595d56baa8104a9bf089ca6f578d96ee0c2c6e35749af1a0c3c1818aeaae635d241869730af4f133c01357a1af420c341818c7eaf4b1c8c35757a383760f72bd0ccbf05fe3212bcfc06505011bfe37f83baaf3b4d24039436f80c20dba179c76b0eee1d8c3b892d105e55e6e89982bb219d40b686982b920595d7e06b975eaf330b4c15d9016af2f0c2cbcacdaf096a3702bc9d1290576432abc8c14d0296360a9aac6a326aa165abc7c30b1b8236bc6e3822d018e12d43c484a52b1a165abc6cafb06023212bc5cb25060233d2bc4c37f076d5e1e6a6978586162c92bc1cdc105fe3492bc0cd4d05fe33d2bbec2292ef91fde3fb8b5105fe2c42bbec5170d96052c3c4977cae935d2457d577f89961392bbec597114a5dde3eb882711aa5ddabbdcb17157a2c8cbbcc2630d961e3428b82290d0d5ddeb8d817506861ba2bbac5172d795dce18b971aaee357c457f576f8efe1a8c374576d8d96052ca11576ba5a20862bb4c05900ae0dfabb3c7890452145c2cb5669801a59a2b40c0530bd209b440088572d015d96400886308ad0dbe1b78282aa6f08bca9b576381de597abb0c0d527f95d7e05082f4aebb130c442575b8252503ea078596aeb305d40f581c8aeaf044c0a240ff841e03fabaac0d50cd15d4e9f19319109954de3c8953710995d4611f9324ae8f013cb2f4c77ae8e31da343c6870b2d5d3e138837c9eab09c47aa57478bb60b44ba3574d8d961bb2ba5c6cb2af15d1e2ee876b0ec61d0488a860d0ec65d1c673872922215d261858cbeae8f0c34187863715fe4d646615745a7a2165ab9cc233017a03fa63bc5db0c1a31da9ecc0d305e931de3b587630e825d142ee8c772e761d8c9ec97388cdf229c45f866eae8b177488957439b92371c3518d4cae830c341818d12ae7f33941868cc0ae7b339c1fd8cbe98ef31dc20083fb080a30fc9f98d4c98ef35ac1ff83f318ee4fcc6e4573bae760b44167902cae77407c1699112ae730c341879737085a08fc57f840515a55cde661840518195cd608696d2ae6702a415753d9817a4f649f98cbf2e630c3c57856558a2a5952ad3c57f2b4d5036114940c96bb1dac5ae552b861254aa983c5c3260d5a862e696a0ab5f15a4ad7558f896a563aadec7812b7955de25b9576abb7088caed415383fe054a45cc3ef1171531e11594c68fbf0fac3ef52dfac2a4b7ab97c30112095c162f5970492bb088c4ae56eb845a5baab6dc56b2db522162888884ad7f00e4b5f530188264c02b96c037089158d62079634a51b036c94654cd845a533247ac78911e95cae3d09324ae070574b81548187f252027aac1551ea957ae1f895eaaa4f0884a93552584465492222c433088921363c8884cae5314ccaf9572781aa507a95fc585257d5c960fe8209020945fe16482b522fd26ae17f89aaae47174c2245721a9da0aaab8fc47b01b212aaac2c6df2b095c762f585ed0ef55c6e3658364ae33177414d57178142027417c571588e65634252571389965c460d88562ae1f08dc2cd570d8ee21dac34e93d4ae131c5cb84570b840e07fc0ec57098362135e26b8562ae0f189c24557058c3e17642e4405f80be0862b81c27706f95c0611980d104315bfe08692eaadfb0a5c9ba56fbaa920cb2b7cc58901aa0862b7bc22702e95bd6127843b0bf24cb24aec56b0b25256e4ad895d0b915bce110822b044e2adab6bc5112dad2a8e2a38d9f0aea226c43f4a8b9516144c55156f1ade215ac62d84b318a95bc66d584b31b795bbe18b8358addb197c2e456eb8612031425c92c526b5541e11187912a0d5ba631b87810ce952061869480adcf031c25b865109495b9605082b0adc71d8c3b5873ea9531614a5453b18f3a4ec2a31c23328c55b6e0d296daadc32d5c2598b64adbf088c0e656dd845a12d4af356db8446073ab6cc38b07123002b6bc7892a515b56456884b26295b4e3428318910b1e2411488852bb15b461ab83431d215b3e2788dd0ad9b13c4b1156cb821a0cfc22356c9873e0662b63c68f09b55b163488e9aad871a4436052eb80724bac12d56c1981e12cc60a56bf8696096ab5ec78928d15aee75b81c51d315ae6b5c8e9106a23ca2b5cc33f06763a62b5bc01d00220302b26c02d2c995a4eb39876d0eca08342c285890e8a0f6c311832d003a122ab0cc5870b125a4a792c5870b12586276fc10904961fc418d86191e491f2676f825a8f671ecc3e456b5807204c2b59c8b50c715ac62c385891c524fac70c56af851a4eb2affc0a1055d2f0e5e195ff178d2f0e288851717855ab62c285890146122ab55c7a708ad5aa62a38f42ad4f0e3cb52c17528a7514c2104dfb9bf631dab51c1712bf91f963f288f0ad431ca43544dfb9bf615ac6ff569f83160512b4ec11702895a6e24e9684ad33062c04856978c4a0ac2b4ac61d0fe15a4e74293eb1d455a461178791084a4c649f144c5898a113c3d256199dae4fac7b8454d8a9a152ca114f8f8b0e1614b0c4ee19dc24fac7c7568f8c4a19226cfc5471b3d) (ReplayFast.packedGroup 6 0x1dac3b198beb1931e0c094856f2fa5631e1078106b18b184c1db5255817a495408158c3841e0412c5fc6450e7d4c9e3b584cb1d1e157c2f98477264d1ffe1ca93b70d461ffa9e8c22930864f44c5f58c189fa605ac5fc5170f125d32c5ec1fd085962ee322936eb17312d4bbe58b78efe62daa71d37b2a72538ac5bc223313162d63b587630e89578e29e95e2b16714dc27654b58ed61d8ca5a58b188b21412c57c0d5315b02f408258ab89a211dc2af58158a2e08a40a58787302962a627284ed0206133cc53c0450289629630f8648b147130cc50c69f3005627e127825306f1627631495feb1371dac3b18742b133100cc4c57d3843a164c45288a30fae4cd4be98174b13315bc3519855b0aa164ac4bc5eb0c2d564eaf583f10346564ac4ac39d2ea1624e22c985eb1230e34bbe958eaddb198cb76588fb02e12921b3c8db11a221cc41184a5302e0d9ac41c16131063a3ac46c78f2bad622e2689710a67b4b0499e5329811a4ca2c44c51f31095a9611396a489fb235427e869f2a51621e3b19484b10b09c40b092ef31071a6c1bf575b829608a41c2975aad4b04a41fa96a491f30234069810703fa040c05a88f8afaf09c41bf93d906425b9247cc6cb02960e5447c986f04ca2344a7688232fae0d92c40c4cd0a1161fe2e48157087e10ec28658638a5a618ac3ec43f08761412c3dc6b50b9161e621f84e6b0ef05841bf987330eb4bbc2338e8eb0e7094c21f869b0b916056094981502e92c9e1ce8b2704e2225ac38c44b30bd61be1c5974c89fb1b340a7876b0ee2221c41384fcb0d3617c266846930d21422c36d843114a235428b986b8d921bb2c34c1ff020d619e128824f27b15e4e2909792b0cb08a4c2188a5110e1f5c28b86c9029a13fca158175089e00b4036550382be142a27ec4fd2a06130c18a869cb0c713349c2474b8b2e1bbe45288d52e991bae377874b0dd5618632e866502f6185ac2fc521099a1412bc9c4cd25dd462e8c59792a9a357fc15780a529a1511e0ab9446b0bb321c1808afcb0b7022c081585982ae615e29280e6b0ab229445188d511921ba43a89394af370294157518f99120bfc661518b859a462a680d18f2f3533e66948d2f19f25df468058538e12069439a94bb0399462e8c582b522516136c268c82b0a30fec1ca88d6892b1254b06584f91aa2324c11c6a330452e465c882ff172d613617f8cbcb097321c17f8cc0a8230e4c1ca8c8ea31f0ad4166918ea55352aca08502da55240b2c24d73b2bfe434ac23cabb05fe2b0ab29d6530dd161161c0839d0dd21b2c55f582f87261e2428b982eb087145c3c48596b083610457582ff15e16106185830118fd60fe0b0837e82f718140bd583d95da0c0463d583b99120c0457f583981165d82c1bc30f15711ce62b7952508061ce2c1ad75f29d955e6365840d0ec6192c95b94171b4237fc18b870b0efe55e4b8d5833896a3322c18c5170f125df4623982f87fe60babf3c64b2fcd60be114859711464cd4094940f281a07ac07481c8abaf1034aeb53dba7b611cabf3c5172fcd563e181830f16013106be5876b0c962bec66f8ce51992305c1ff80b10f12145ca34958f18823362c16c30f15e560ae1878af8b05308a41128af8b04f1e2467258258a26334abb9d825060233f4bb98d06b04b2cd45a1977382965dcac11c7330ea21ba25b5cb6b0602348ac10d821203a0ad481a582185960ae4860581f96e20c04692581d8f1a53da589c303061e2c4ac0dc303061e2c0ac0cc30f06062c3ac0bd7651d9160563ed981391b65d32c08cacd06162f92c07c1fd0ac56036290850ab0170e541c48d8ab0130b24167902ab00f15bc1fe9752b00b12ccbf3c2292fcd600e09384eab003052ca7b57ff840e0dfabfec14b2e35516e11183ed28b55fee59a830b1ae95fe61f99536a8c31e44a30884cafef371c5f28dc10f125fcabfac6c909fd5fce1149534afe31e342cb57ef8f1a1642a9ad5c30a2e54d20bdc5d902f55fb61ff8c5aafd75fac181830d17555fae5f282ff17695fa605d92c2afcf1e343378596afcb034c9fe5453844e04a41fa945302ed5f8e08f8218afc312cca7e57df87ea5d4a971c5170f1205e497186e8afbb1ff476457db82c20df20bdc60d02f53b262f48ec8afb307fc28557d7862a0f6263bc22107fa235a449c893108505ee24c817b2faa31dabe8c1a520c6565263bc17b0fca31dcbe882cd05925f5c66f8c170ed61d8c3a292650ade339abebc30d197a30343b587630e8a49942b78cc2af570c34bd557d58ec64d62be8c0bd02f51f963b194568e9315ec3f295da82f731dc3a497d082ef05ec0f28176ab33087c2b795252f9e229445180e90fae4cd4acc57d383d60732be5d7cb19315f4616482cd059641923a4d7310ec610a43a48c76af9f15bca92933703a15f3646886e68e935cc43b1842d27e607f40ff82010e92176cbe797cd19315f3ebe697ca8e931de43bb92f5008a00743a457cd85920b34933835721595f2e1878aecaf930c3c56947df8f061f7abe3cdfd180a37ce2898df29aab355459284b51ac55d56bdd830f2f654d8e9b19754af8b2cac1c38b1aaf875e34be0c30d061e2d4abdfc1b3255d5ef6695830116ed5eeebdd97bd157a0e1c55f57bd871a0e4c58b57bb966e098c1c28aceaf732bf41878ce4af6f2e84bdacce50726))) (q (ReplayFast.packedGroup 6 0x79632e86670ec64c9459381fd046a3102095c0c90dda162c32e86670ec61dc4187812b2f825ee44029325164e07fc5678b370b16098c0f2850f31022d9a095c30f061a03243b1812b08522b0a095c12b061e0c34333844d16922cac259838d27a11136095865d2eaa04ac48386ec82570c3c186812b306e2c9c561412b861e0c3437686670c9604ac2268393163504ae32e8b272f960e4c22740c98dda162c2bd865d0cce1d8c1c08903019204acbc6880516ee362c602814b04c64fcc63a83ff0252038cacc8da71c0613fe21681fd27461a44c4d412b920604ac1da44718f12162c32e866705c2192c185822d2f2e2f94bfb98430a2e2294c60978e82571e24064890307021bb432e82e1083211c45668b35164a0c4c11485170d96052c40887b910e22d9443a98d92dae4b8c09588db00da222402784fe90eb1a7c351989b16f121c629084cd09ca139c34f812731b1153e0a586cb2eed11c63c480c912060e04376857b0cba199c3258771045a11c45ea8bf1081a1b2c25a80c71236143c2888bf730be13342258509094a5c540a3820710ea21c43f5875d2636153c5fd491b818e12d43c4864b0ee2638445288a109fa21b45fb9871094911c611683810b16197433384711aaa12d40778d7d0d96052c971869f0d46626c6f344718a2e08b43c483810cba199c32587713086229446a974d045a610c450886d114a23546be8d37018e60c425294170896363435196d730be360a064c90307021bb42c5865d0cce1d8c3b8830f01925f044028acf166e5dec0f2850f14ea2d9a0f2c78d2eb64fcc57340c98f1a0c3c186890307021bb433382e10c9607945618b2b12362d2448f82290a2e052cbf084b3308654d4a07804d114a2284016882709fa21b4036971b302e12943d8810d019107963c6830f120611c41c086ed0cce1d8c3b88907158a12cc0f2850f0a222b1c53ac4cd0a1207fc21641e5957e0e043b181e5158e13f44528597043610b20f2cabf0d96199c5628abd07020b8432584ef03ca611434f86a331362b420f2c8db1152165c0f381e506cd241e3c6830f0cba199c3b18517120e29d425996e1165a2c740a6974d302a234456f8823256e5c6c18b8b3c94eb145c114878d061e162cbbd98432efa229459788d530d5241e28b878d061e15ec33387630c96241c2598b2d163a1034365974d302a234456f88af282e4adcb848d9916bd241e2c5977b2fce5df43188637296a2ce2481c4710cba2c9cbe184710dda2c9c13883810cba199c325844d302223e632e97870f1208a428b88f916a20fcc42688450fae221c46a979316ca0534aec9529314605d247cc51704521e242c5865d0cce192c3b8830b2f1e5e5c2259843114a2354c418db7029a2214a9498a3281d11363c48681061a0c3c561891b16922c6c48f82290a2e12ccc2188a51142221c46a886d2f2611345a5447188e20eda377c86d311d11c632e8381089e2e84333865d0702113c66497cb2f721bb4bc98afb0a2e1e24b98983331c260bc66888a5182e1b2446a94170dd21a8cc75444f8cba5f2cbdc87890dda1a04333864b061e60b4c1b8903120e12cc114851730862294450888711aa21b4bc98af5089b1b240a6888530ca13fca94942b281e043c3d8844d089e1a94016887d01921fc43d284c908e2128a376c65d02f61d8cc7a8a7530ce02349c586ed30da23e4ba886ef31de0c341c58a28b1df25541c68a188ddf1d8cc7a8a7530da23e4ba88789011a1bb40bd986727161974333876b0ddd61b60bd98f514ea619c9c5808d0cba4cacc3648f9870263d453a808d0dda05ecc33938b0cba199c3b587892b8e1bbe3778a5f1452259c28b88f88ddf1e241868a4f12aa286425982290a2e1bbcc2146ed82f629d4c33938b002a19741388b2731de61b437692c705351bb6593865d0cce0e04376586d94c60c3455646ed8f1261b452f896714162a2428b83f30d921bb43b7884cb0db1e241868a4f12aa294c259822930d929d632e866702f61d8cc7d98ff271663f453a9901061e28a41c68966b20324541c688fc94eb19743338a74b1fb2ab4187893494eb63f4514893112ce29d4c5c8a0ab1fb0c3c48a892511fa63f448858ff84a2093c17a82013202640c992838131fd640ec81892f06162972c81c30d061e2472c80caab061e24cac7fd8ff14e624bc5048a2731722592c7fc30f121e248c48988fb31fb12ccbbe58fb8cba1dc4593959b271663e6c7c8a5f061624c2c7cc30d061e2482c7ac65d02f663d4c33938b2faa63de4e1830d135963d60bd865d31ee63d432e97310ec6094412782f504020edc99258f78cba1dc4acd98f5a71663ce484830f1385566e128824f04a6566ac78d7c9182d63be3b8816131da3a3c21d938b049e094c1bf58ed8cc219943b8843f30e64e2c127837eb1d7339c1878afeb0ef041c081820f0176142426795f4a55308e429c808b25524ff410780d127420eccc3b846508d963a611d98e78ec610b2c72c22107ea1082c71c24f049a0a6ac70c22d096a165abefc3912fbd637e0d287acb1bb16dc2de8668b1b70734a5dd4bb272963660a586cb2ca5635e1c78262b1ab02f4b0181ad03564abc79e58d3817a191424c58d1a67e097c02181028e834bc43a058cfb17e4f52c66c37b06f20574140573386420f5cb9983d8b19706dc15758bf8d6e) (q (ReplayFast.packedGroup 6 0xab20f2c17b0cd6629406480e306060c340f28d0f1a2a19acbd0808d06060c3431b851704521e1c08180af017a308c202856f2d7a35a46868d03291249ec2598d0884870234c3b41e5afaa038e33587f71626038c9b4981881c70c3c18180e3121624340bd81e509662c24b7686b73135079633587f72e921d8cc48981b02570e7421440e38a2e08a41878303162a038c09583932b1d04ae3c3830f06061dac0f28ad529f62c34ac785690256164a0f2c7873132563a071c303061e2c5433587f70ec6192c58480e309660e044819325046a2b52071c303061e2c5428b82290f0e2c2425997f10256563a064c65d0192038c0f2824317ca2ffc1858acd26522e82121c1e501c60324186830f172e2f8c9948ac283cb090c43a94ef10ea090c0f280c930ce197455084fe90eb079407180c90cba621c37647b9911221223a5c01701b653b2376cdc106162dc2121d88703ca038c064865d02f637f45508a9f1bfe37043bf938b07f610241858395044e2dc466f84211082034c32e86671bbe16043bf86610c961dc404681070f7207f46c386cb115e1c2498d8df483cb079412194ef0486619c18680e30192296c0f284ffac16626a121c30f061a038c0648763290a2d3a0f2c30d01c603243b181e50486515c65e823301a656da121c0e3061a0c3c0f280c904862d3a0f2c30d01c603240bd876303ca619ca2b865d314a1dc46e18c5914b632f46e28787080a4e2c31b8c59043a37146e18d4b072604a435190ad2caa487c9338db5076a138cc4241e582f61974c52830f061a038c06487712f825cc4c7c9903169e2d5456e8787271618dc2028add043a2d5458d839302521a8c90f9655076a62245a540e38ec6079407180c928ae571c5cf41e58cba079407180c926d22ffa0f2c0e301920c3c9b48aca81c7032432e80e303ca4da46fe41e58ec60794a2b80c901c63384ae381e5861e038c064936916e5038e06481e501c6090c32e86671bbe16041b38d87164e337a1b3c7631ac608d49928381029655e2071c76326b2038c0f280c926d219746b140e383ca03243768b2706ce4d9c1c9865d0cce05ec3b18aa118de2a7c6ef8b711b0e4e2c09483ff0b02052c07184ff1b410d9e37681e501924da432e8b270726199c170864b18de377c6ff8b711b0e0874094877f0d46031c365814b2caa573446d83670fb603bc0b946ed83ca032432e936919bd0a2626895f883cb5f5418780c903ca0a249b4892a83cb0794238c76327e5079632e81e5164e5d5406493690f0e0c3c3b1877116662c8c571821d025211c42878a7516c511c6c6c869f0d46626c5ba4289861e03240bd938b26d224b2121c76329150796064865d30561d8ca4593732f960e041218787061e5f2410e812903ca2bd4b2a86a32ee107963b1852724e9032632e87710dda032406981e5051230143c4874b17ca2e840468107020607f40ff8233015e11c45c583f928d24c6c5fd428983ca032406986ed0cba19843b8874b0512371cb9f808d10ea602c083810303fa08cc0578c7507f2213442487e32db64c6c6fc4897859a135e15d90c285131d2c0f280c90dda19740bd876b0eee1d8c26b808d00ee0204a3797a90776225c96f93d901a617142e186610ef21dac3bb877111ea0a2407e80b52dca009c19281210d6e1a72144c28905920b3c80e48f581a617142e1876b11ea53b4013832503660f6244bc5c50ee24c1c05a80d3020a6084177889691eb19740bd98a5016a2046adf92a489af145c3c4874b03ca032406986ed0cba19840bd876b0ee220443dc810702065ecc1da81fd046602bc9bd829b04ca23d46ba8d37188e0fccb5296bd2f22135c6c248118e96079406480d30dda171432e87710776326465f8811194e041c0818897017602d413c930683cb032418681e511f22e8cae38be691f30c343a581e50ee2198437680c90cba5cfc3338db110ea35dc259808d01a623e4b9c8c5c91f3098c3c6830d0ee25d6c287851330d236e23a5d7d5019107960f288f917ae1d2a481c6370f1a19bca92474b8dda0324069830d03ca240c47c866717be12cc5cb808d179e241c186878d0ee2088c3a5850f0a2261a45f04907ae722e0a481c1e50f1a0c3406480d30dda162c32e86670452145c47c890309665eac6b7808d071a5d3408388db03fa08cc454859326365bc2481c8f903ca2f5c064830d03ca23e448180d30dda023411498430a2e1e349e88d33025635e4adb82331a6608a46228129281e05346b886b70a4262a2095c8a31192229446a84010255240e1149843114a235428b878d193e4f3cba648f983ca03243b197512b8e0eda0f2c30d01921bb4330877103ca5f5443a8b9683cb032437686610ee2079443ac08d0f73034c083810303fe5f5a0f2c1e50a2e1e3418680c90dda17142e1858b0cce5eac64783930f723034438c23324a91ee61148129281e0534bc98cb883cb03243b1817b312a1974c4b412b8c6e608a064c65d0ec6032409581e508525e320f2c12b019219743b181e5159a0c2c2148be488e3143c288988117ed07960f2812b0dda19743dc97fb071a11c45a8978710230e3428b82290f12153c1f9884510991ee6064844c889f2cd41c6812910ea6362226c7630851079609580c90dda19740f28acd06162e845938be483cb162c32e81e52e6209c4bc3839311f1) (ReplayFast.packedGroup 6 0x1b2c2878511158e0a2426685091592051c0d287091b211f9e2b795dd0fce20ec16987e328b5234e06486ef10ea2aec1878bb511a652745d948d382f6250c4a28abb061e2ed49ea8875317e2ee4469954716fd234e32d8bad096a031c4a1894527aa1dac32584050162549445088a310da4cd425196db2bb611bc5d881a109a2159a43ad84706020c2c5d54807b1be1f4a3f3c4052bba1d0695a960c8ddf0324071854f05be5ef4309985c8a9f610430987f6889f05ec4f489eb319d0d9e0bd887485bf621c095c2432abe04ac32d86570486079418080c905be2d6c2c080cd16460c0457c941715c60ffc094840f0ed61d8c214842d073a07f4599836709fe2d0414f8317210e561c8b943679666052c1c9821d07b64e8c15780ad062a4c242b397fd16d220a40d281fa85bf04ac12181e501920d9ca0b830115ae1d8c2148381089e145c3c482290cb60c042a78b1d16322c5c0d1814b05bd153e3b1842d03fa196c32b840f0ed60f6c9d18b1d162e0abc0569309019a052c2b389031641113e3b18429073a60f21b3c0c903ca090c09583670cae505c180817b0ef21dac3bb87630ee210b40fe844f09fe153c56c88ff12022b6c18b93d5053e0f9c8b986910e85153e1c983010ed61d8c1ff81bf12262454ab78742889f0f6c9d182af003a0cac348874086cf196432b830102f61dac3b18429073a241448485c90d6e1d0a095c24303ca0c0407180c92abe04aa172c0d52b6d0b7eb1a9812837f08a43c485170a9e22942c9880702961b2c2bd840f0252234c0ba869f0fa65b8c41186312b865ff417182e506821f9c0df82de8257607c28b8789282e2b9410e97490ec65e2c095844e8487090c0f286ef2ace0d9a4ecc7090ada0694c6d48d382520874374965311b6234c0f587e3103e0724165835a91eb0234290987686cf0c043098af884871bbc07180c90ec6607c66f823f2ea262541c08d871ac6090c1b38581315e377a121c0e31bfe1a8c3bf8aa1153e0324c0f877118de087409498d92caa143c1218df08ddf1bbc0f280e30192276432b865b0cb2559c47a49df8d461e24c2a48f58f1215ec180817b0ed61d8c32589df08520e0453a839d11ea2ba449b893916522d1c59c85c907ce1b2caeb988b16dd23d63c482290af60c0420788f515ae2c6458b8b1d121e244438586cb029603342e488b303f6622c0d48b2091eb145c3c482290af60c0420784010d4623d4c2a85170f1208a42bd856915c21b2c2a788b10e16245c48c8ad5167d2b86489891516622b56c4585c891eb2b6c56c870b0d9623d253ac51704520c04c1d983d08021a8c569890512122bbc2e4870b3116560c2b48af693bf145c3c482290af60c0420787630c964adc47f8ae915ae2b4c4808adf0b920e4c06688f915b21b2c0a5854f11621f9c38481a126362b824ecc7890af61d8c9ac8301081e1d8c325978b15ca2de4ba48393046a4adc9928b43073a1c2cbb9974b16691bbe0f2876326b21bba481c56b034a4bb241cc56f0f125af416995948ddf0c0407180c90ec61bbc48185170f1208a4180817b10722ca4c1e890f122215bc9ea8593114a228446a88352bba2c6447c974d162d23e63b18771073a0c8499281ff06f520e628b878904521d8c1ff812931325f4c49b89390ad64f545b798bd26351bbe28b878904522de4bc583933131079606486ef01c634940f2817b13c6196432b89e111f11bbe0f2941701921bbc0718c2d02f625dc32c865712ea23e2377c1e501c6032441c86ef0726247e1c68cea8ddf247c06480e303ca20e4aaf86ee91f362fc2e446ef8cb2196c32b85170f1205ec32588f9160227344e78cf119d612d4c7085c9018e5fcc45288a109fa1bba47cc65b0a2e1e243b583ff02525f4c2b58889317e4f544ec88f91215247e06480e303ca20e428b8789045233d4bd98cfd02526364483c69f313520e6aaf8838911310fc21e855f13bd20e6444883892070e0421448f9896a60ba444c76b317520e628b87632e922c4467a839d01620ffcc1793252d7a12d40fe8b6b291e345a226d517186107963b1935903ca0e0422641e581c603240bd87630c9622240f2890310724fcc61548398cb620e447c8b149073145c3c482290ed61d8c483890d12162c0456a8b0327aa10042a792b7311620e4582930f1619241e32d876327e6241a48dc14b0d9608a4351977d01de4b8a483cc1f184a62e460e49039a4a30b46968cfd0af608a43c48517256e10343658d070e165e2c47ac54f11610796444817b03ca23d43098c8291eb145c47a8b15316e2c0247ac65b11ea23e668c84b519f123d628b87890cb6087432598b70ade33ac4e689cf19e2164c9ea84b5018e229427e97f3302e5c52444c8890ec64fcc3b1812b181122260bd821d03ca22244f089e31a5233cc9ea877f0d4604a4b2a97931a35222610e85170ec604ac3c4983d313232220f2cd251a5a145cc5b978a81c7032407181e529de0324444866b2f5a03244448303061a23d461180e304660c3418189d713aa495247ac0c911120c0c1868d0f1a2623d467d981519dd23d61868303019222246898d0f19de0c3418187870a2e19ac1ff81292fa615ac686932725ca342a444c1e50192557c07141e58192038c3b181e526b25d020f2c0c90ec6038ca2b81e490eb464c15a82b922724dec83844ff8c52))))) (q (q (q (ReplayFast.packedGroup 6 0x26604c986101321d8c06481e527e261020f2c17b01320794c4b42df8c520aba0f2c0c9013205ec32b86590cba60e43b898e92551026606487630b3a05ec30987630192534c04c99030fee63e49c587711eaa0794185830d16ee2cd459286ed05be1444c318b6485bf0e2c18688970dd907960bd86130ec60324a69809932061fdcc7c938b0ee23d5433382df061e5f045a48b2b169e2c6c1b3851103c90d9e1c386cb081a12cc2c08789061e1dac325836709fa21bc45288b12fe25fbc0f3822309462b74237854b29322d321b3c30f0ee2079216fc17b0c261d8c06494d30132640c3fb98f927161dc47aa8dc71b825fecbc38b5106ce144416f4367870e1e243338daf31c2229427e82de813303243b1859d01920224bf2809905fe0c3406480890472184c3b194d30ee25e0c4f289e706ce0c3417f86131a5603240448cfd19ea279c4f28239020e083c06880cf120e143cad28196920f0e2c44bc3f3109a211446a879130dd0b7e3b88a5f1b6e618c9c5409981920b7c04c46efa5020d3489942df81125f9204cc099019202243b194d31a1e5d843b180c929a6184c68485eb0cd2187c0bd80c90dde184c3b194d31a2212cc16f4367874605541bd8195022e041c08180452be9026606482e10ec6534c30983032f0602641b346ef8c5253421b3c0c901125d8430983030ec60324a698dc905c25e04200974302f6629404482390dde241c53a85bd0c52143c360960506ce54e444b40998606184c3b180c929a60b8404c978290e314b499940998192184c044887101325d8448340998192022411c876b0ec61dc430f8525270a0264b024a758192022411c817b0c52187c29296052a723402483c2e10ee219a42f9944690e3032404497610ddf1d8c06494d30c260c0c6e38db70a220b840bd85eb0cd218a430f85391a02538c14a8d0083cb618c5a540e3859a4612064c0e3019207943b186ef26b25faa0f2c6ef01c603243099567172106fe1048562825707f4a9840e3957e04ac0f282ff01c61bbc0df941714be297443842df80fe462a0dfcabf0256079417f80e301920b7c53a8dc72f025eb462d8dc1043a04a41ff87890a2e06fcbe98d750ad636f49938db7120e595216fc2df157f04ac0f282ff01c61bbc064876314ea297452f97812f5a21c46e48dc718b6515c6e08517316d29d6bea86ee9357139c276868f0d8123d621f84e4825704ac37780c90c26559cc2548d389ca04640a24889b0e613a2121c43f2f4d04ae121812b03ca0bfc0bd8613135626b4c67483982c261cc1bf47e78726323a227d17f22160adc865407fa58e4dec03f810285bf53bc377412b84864d9c095424383ca0bfc377824305be113c5338a6510e2317a227c6ef02f6079417f824305be113c37787e5817a5c94b01444f8ed61d8c606898113064f54a2b8c59186a145c1148983130210041c989df0ad21f9c62b444d84120f72121c6ef0ec6515c0bd80c903ca0bfc121844d043a1bbc3b5844f1b8a296452d984d27aa352c09489d90fce36ea227c6ef02f603240f282ff089a1dac3c48517089e1f945338a65231e4f546a881292fa615ac6df87e7a636535444447e58a2e1e2410e82ff02f61dac3f3856f3192164c45188c910721f9446993d51a920a2469d48d384a2094c52a97a31465113e28b821d03ca0bfc1c9838d1aa21dc417f8381089e1e240bd80c9089a195c3b587e70ade164c45188c910721f949ea8bd72e6634ea3f2c43f087a157c52b444fb13e285a226c3ff080a35420f2c6ef089a0324071844f185a279c4f28d2b0ec6515c0f298d52f41113e22680e30192113c696821d13ce279469586ef0ed653bc0f28d251a225e843c48517072a0fe42109753108a15ac4438d2329aa1f9496c888983fa08240da92af020d1f9626184cb2bb23472227c44f0fca1bba227c0e30192113469581e51a4a344428b8395300d11360648889089e2224377844d019205ec69789e913d608fc4699255185d234e4f589e927aa1d8cba8823f0ee24da4693856f13d227ac1c0826302525a0c68f88f52f260eda444c2df089b0324444844d0dde032446998d30c263022469c44d0dde53bc06488d30c266132469c21d0c8a1dac3b187890a2e234c1ca83f90842211446a873f11f31a7c37548d382f627544eb98ce889b032422688898c26612a41dc1ff31851136377876328ae1bbc41d80c911a62224226918e91a71bbc0648c2b2a2e6132444c83b0dde03240bd876b0452145c469839507f66144ba988410ad2222453a93d511f20a244388c2894eb25d4a8b899e91f31dacba985691112171443885c50ed65d4c2b488890af61dfc325877118123084614961126361b240fe88f5184d234e4ea89d710e2308a41dc6ef01921d8c41d9457043a343c694839507f261444228841104220d40bd89e113c64f5410e8cf302521a8c4ec835b1a420ad4144951b1a0920ee064883b0c26463a41dc5170f1208740bd84050ade164c45188ad266a2324425883930a234344ea89d727aa0a2427f8d032306516c163960c8ddf05ec37788d306020c0c47d88fd159a4f54c5f88d30dde0c041818acd019221d45689547156e20eca4e8aca90771bbc4698301159e1dfc1818acd0cb62b142c0817b11f623f49ea8ab9081e032443a864b0ee2088c3f38ac111f22af455f97bb316e) (ReplayFast.packedGroup 6 0x1b4c8ffc459274a083c25751fd862231028c9c14d0a2a5fd28bfc79d2ea145be2ff916e80e71e34039516f8c124cb2843c7930e7d41c622c95c480e708b425c859680e31b4c285400180e60004038489ba5e6226c2ba4aeb871e514a182caeb190a2bec1828cbe96cb188c2454b2596ca2c92575d07106220c1c575507198fe0c24578413d827a04dc20b93e9043206b4a84503dac1e009c9f4805905f540b66608afd0622339217ec24f05f93d5621e84969e6b13b4b6384e69dcf05540ca4e57887a16fc2d88649091d37e63b7841e9beb527c07c4df39be635341878b1a9be70c34bc24df1846e14fc2cd4ddf8b5616d43244dc9896e53126e3c21f080a02c4be84dbf87ee1e14b2093b69b7b18843244dbb8bf618149964db58ed61d7c33f4da782aa0eea303c5fd0c0e4cb26d1c23d1b4315046ccc79b25a504d63c794c1083d04be09a8005025d36562ec85b50c424d3430b4d938386071c8464d918f1a1e0c6e44d8d99c615b460a4d8b805a112245cc303117134568168d1498b718c462d4b71844a2dc26c3c6d731012c363c38b0c9b0b0e34bfe4d838dae617a6bec0312e4535e63cd95e29aef1c4ca4c4d718dbe5f6a2fcc5f92f3d35b638d8da29a7f5574a7a454d8afa153227ac57d09e9131621a84c49a671444972447faaba11fa697d55d2a09314662897f095171e242c9496192c22a2c4b449619a5e258428a8a829a5f145c288895a979f34b45e74d15a54e345495582bf209d34b669682db058a0b5c80b4d2d989e407c1609036989f0b64627483990724bba667c183043119a66708ccf0a2a2e7a2f5c5eb0cd134ae22c95849a5314546f04d27a72e1242691c2070ac5226e44d88529a435aac4274d1f8bea09fa688cd11188130c66188dc29a3b1e34a2786749a3734645d185111735346628b9824985f30bc620466f8f1a19bc2394d1785aa40f268ad2a705824aaa627c2c705b6430a613cc27189d34464628c249a1f51fc617c8c5185d343604d9642936724fc4d985131375342e9af85d50bae4742683d16b058247c221bc6830d5d06160c2843699030bfc6404d059fda3f0c1608fd69a07479c160916897a30e2c5e842df85de0b7a67ec02f260a096a67dd2c1033933e646780312f392cce1298b3299eb174cb2f4cf1809e01348a34ceb8bae5d1a62dc5cf033d313e6278c5898a7316c6294c89a2ce0b0486e4c5ba50a45bc15e90e898af459416391c097ef0b0c943916e90df2fdc4374c53a2ca470416090da98a31e349b64c4f87da364a570c38d1add21be570886e979f41948c282bf22252ce6b6c8bcf072a2f4a59acb391669311e0d2856b2dbd31162eb8e1c98831e3c2124c319b6a14545f14b3996720e54c774c2f8f1e19d2616d44d0ce530ae3c69454985308bc3c88597263256ca613c3f907c2313a612c78f0ce1308e3c78671118a51fa610c0b52fd1307e9eb98cb274530762b284da97f710ec2364bf795c2089c1108b88979f5b646c44b35966a25aa5dcd86330fd2ed63c4935497671e2428897452dad20f620586cb070e0c5c478882b107a0f26b8d81eb07912ec63b7976e96ab2d542018b1a975f0c5c47688372bd52eb6029826e97171dfc28b93448e831d04a8d4b7f87d20fac62f49d9880627620e8c12903a12dde351877f04560e44b09876f2a512dce293859896e3089c10e8adc96df08bc2cb4b6b87b65a32599cb33004d1a1e3c486c90a221a1a5a9cb6b16de2d4c1c98ac296df0e3c1c88ace96d7098c58d839515792c5e58b97c516a52c5e5b5839107162c5a5b5cd6d04c52d9ebec92d2966f2cdcb198b2b872a0e345954b3796a62b3c1c48b3695d32ba41fb83fd15ad2ba657483f516512c965928b0096cb3b9c188830919dd2c96592830716352d2e10e81292eb12c2e5b28b4b16152d8e5b38b6296cb2d9418483051b6d2d9e5b5831116cd2d9668583111a392d8e5b18b7096972d2c1838b6496d737041828d2496b72d6c5b58dc7060a34aa5b5d289274d2d6e5ad8b7696cf0c246874b63961e0c1c5a74b5ba5122d4a5a6c77131265bb25a3c1651e692d0608c84e4967f4c74b3784e680cf11740334b3d8d1e4df259cd8ef0716253259aca63071228b224ac56f09292cce3bc877702365f8a598c1b72f7d2cbe120947c965b0dec146837e96431e2c2104ac9a4160ce48954ac1a21647fc1a092588d2b5f1c27e8ac917fd13f628b85151be10d9e34a84fd06ce2b04564c51117ed13f634a84fd1be62b2234ac69506ce2b042888be1060e2eba1b3c5170a2a0d9a34ac4fd1592144c34a45f38be6119258cc69106552c5606a84aa87c70f8c6a68d9507d2316a586c7890f163702582c5cf1c392c0e5ea838b17c92bdec058e5695df133c2844ae1845e088c1148b8295b75ebc6a640ff83fe03fa564cac918092b6619d91fc95ab4884851834323f52b265f38307176d2b065ff8be3060e2eca55fd703260d29d6c3e950293cf279c9488263072a25224f3c9f914c60e4c4aa490793f2298c3518a66912f0f7c1fa83f718a522260ff98c690df2f8c10e8c588ddb1a4444446959a3e0c1c6dc436786ce346a0e8c3f531ca1a540e846598b9e597a2a5c22107ea639434a81c887c7152c61f83e31a7d152e1fa83df18a113f66fe8dc3060e349a1b3cdf1060e36d20f2c7790eee032604f809d0431)) (q (ReplayFast.packedGroup 6 0x1d643a78bf510d21b9c46e884b276e35625abc1f900861a3c3b187610a192a0e25380430d1e07e43b187610afa15fc2bd8de90a1b116428644a780861a3c0fc87630ebe11dc25484a71005143628684ae83f32a0c22c8a831b0607e45418b730afa15ec6e98b5715222a4c02196ed095e083c23c85c90db6573c9824dd38bb6010a5abc1f90af615f45b98a9115262a0c0218b571ba639fc254868f2dd9374e22c8a8296af2d5c0214b73950611dc22c8cf696af177c2474a8383f215ec2bf8a83150a15f46f4804316ae4a4423b848f0bbe5bb4998848296af15f42bd857f1bd211dc2be857b0afe37a422d8cf689071c5c2e484830ac907e65b98599280207e2434c57d0afe36cc1ca8bf48edf11dc247475b8d1a1a3cb8844d383761c7c1ec41d1871e0742242c425031b1dbc373405b887a3a2a021c18d00b61664021805b10d206343b080e703fe166a0e6c7630ec247fa021c05b10d216042bf8043039a1e6ca008dd2839b06342cc805a8087063402d934f00861d6c2c081ef03d21d3c2bf84851b523b0498785992e1e166c6ea8beb0f3e318412083951ba20ff45ab84210622212461187e30e52073409384ec890b016ca00886880b7016c0c684e480b73a74434818d00b615e42bf857b087e3ba423684cb1506134c26896ed095212bc242855d0402085444f84ec9dd310fc74e886900b615fc2bd845908b62a0c38b84d12dda17242419430836b06d40134ebb998e18546f04e9d8b0215ec2bf8dcf10d20634bbf44898996360ca3885070ed21b6c103815f0b9212242b34deb88fa157a253c209094e159a434c18d10d213925b0d50f084121a60c6857d0afe21a474e8b611d8237ba5b0c18d10d24d3c2bf857d1d3a36cc021875b03d252143cf8deb29fe31ac1fe8ebb0e52166c611824106222d8275dc57f1d3a15f4434818d290a1e7c6f5934f1b66166c1208b6106223c5a74ec18d10d23a7422c85810afa3aec6ee8ec18f2e166275dc581008606344348e9d08b215f4a49823d17da09045ac94ff18c64d3c6d5875b03de07a41fe94850f361e7c2768ddb1bb2049c1ca83111642308c4248729294d3a76a4981ff0a161d84a424dcd8b0215f42bf81ff04024f0c6e6845b0cc612ba434c57b0afa2a442c08dd70afe37a421f818d00b621a45a684af041e4c149d287710dae12a4745c4790b9139fe25484ab0ee21436107850c99ef12a4255876b19ed397e05e84909ca706eca6b418d8a4214c40c6805b0b0215f42bf857b150a37a46e78a831ca61dacb7684d108ce159c10484aa9ca715fc2bd85310b02373c0c68e4f88ce12a238bc7170e36172271bc5d50e5a0d4c21b418d9c6e11dc2bf85210b02063271bc52103f138ce06a84ae9c5f17b436b85c89c271e5433f48d9837a4b5243dc5810afe15ec6e98dcf10f31e6c2cc48698b0215f42bf857b1bd211646eb467190ee21a202dc05b0bb23dfc2ee8e9d059a3c2a2b8c45908d912ee43b84bc83f315f42bf857b0a6237a20c6c57b0a62373a02dc04300b617642ee818d03f1114e1ab94e883f3172c4678e331c2600f49ab418d90aa22740c68e330ae238ba0c6c855113a172c0c6857110f203bc78b418d90f63c840778f1c80b7010c0fc85cb0b0215fc0c6804b00b6110442788550f4e227422985711f1906360fc88d90b9612ec020867102ca06342208855113a22342bf857b0a3615c47d146718c1a024225dc1f90bba16042bd86711ca64bcc4288877097619b4745467183f23ba433694e906ae397a0fcc0690eb607a40fc874f10f63c8477485d9061e19c446187c301e20b547b648d981c2172c43c487b8bb2177475d48798b0215ec25e92a7088115c62be857b0ae1217e05180268ae31ca42b847b5813a028c401445180da1eec43d40439f061ed473f85810afe15eca1584511f56131c427885510a21e9c44688770a36146425d84bd02ca05b471b92b301c23d5c3ad87590e9e0a64373809111b200fc02188bf1c9e3b0407682d90ce11146a158f570f6a39fc01d85810afe15ec9d3881b26ae11247608faf0b46119c23582951f2238dc9dd84511c9e217c0758878a74f16042bf884f0f4e119c23593a6a8571ed473f944728563eaaa23c57f0af6131c0b79656a8571ed473f85810afe119c2358f911c6e013c22988650f7659323dac7b51f054f4608c8026a74f38dc7c8804f08a53c862c0857b1e414ace2c0857f0096016c2298f909e43206c95384bc8f6b3c843da8ec10b0215ec40d8ee910a221dc18784bc9dd316042bd92b28f6b5bf471b804900624e9c3da806d009a3ba414593468f6b16042bd87b510f321e425e53a781de3c8218cc68906314df63cc8428a6cf15bc1fe94cca6bf1e342395359897212dc6a95355845e518227fc4ff2c8e200a172c23f05c94d1635986b92dd94ca620a86d50ef54a261859288a64f581c2cd530f847a166a945d28b05094c1636d850aa5db197496e92b5a56a0bda972d54906514b8ebb592dc8d2f1a5c349877aa5bf1b5c3bd86970a194ad606b82b0a567206c95384baa55f0a5496b52ab8be20a0a954c4c1254f21e442952a58d1a1a2c3bd4d57843e10146ab52918e2e62aa944c22b250f0fec95952858276050c9f44f4f8a7657da7a6cf4f1e9a0862368c6d10d9e172293dc7530e6549d632884b70ce949561d394b0a417) (q (ReplayFast.packedGroup 6 0x1b4c2844e7b85f64b740bd98a49c5b18947164e7784020bea725c5171741390e342831a9c634aa42204e2dad2e0ab405282fa890f121c4014e21ae2e40f25f8c4b517e117ce32d85f29c1b034c17d4e0b81aa196c401452f82ae1b4c29785089c0f1894b7244078e1a101a29ac535261d37d60aa97989bdf501c0974bf7a71e4a645fb48e591ca0b24b9d48e591ca43a416a904e9bdb1b7cc1f4de1a33e0cfc84d4b7f8f2e4b4a44bc1712ca121a60268ec68e4f21a49f5472585064b3402e82f88c370d041a98357213d179e2f3833f06a248122f3d0af067242822f2c27105f515461078201010a05040cb44ff8daa4952262c22b07f202c46fa40f3a8f203ca23ac3a92c0111162b697d0880f088c2b5935f2ad6155a163c2ab01b213fa133c267011e022c5764267957a02345c9425fa7021b020d3c1a70f450706b17889716fe31220d3c25f034e3cc47068e8309d1069e0d38fa51eca31f477c83bf04be39dc13380af0826080c1058f6503ae070212fc1a71f4a56e412f4267834e3e9412f8ee31c95097e7588f65034e3e9420b825f1c9656ec15e8ef884bf0b5475841a784ce069c7d4825f2cc63ac212fc25f05823be2133c25f058e3be212fc4170826591c70b947a834f173c2198413082e378477c96471f2a186c70b8e4b006e111404b884f10b2215442d87d1116e11d475681a71cee097c1aa8f6484bf21f430d87f50492382c203825f1e623a0c7cd8683021e10e421b8551098a1fc435681310d92464c39385e52c89097e08482490d0a04343f887a504ce5b4a0d3c7f50492382c20382d91d62012459d8f310d0a1fc42f485e70bca3e242348e2d009a002c08881a704be1ab4357877f0e4a1ca4a8588b284bf177410882150406082c19b825f052a3d326f0c2c11d6237849bd82c7858e392a6f0c5ad0bba3ac4209841705820ab477c4ddd909221cc25b8651018e53c406384b71092211c3e188bf01ea54f493a4ddb8b0e55326ecc0d31bab08ccc564dd3851e4bb26e8c4cb2bf1373618884b71a1d372631b8d1c9b67458c8ca83bf234136a657b8c0483cf177c96340f980824f42079c0f303ce03e26cec40d02961faa6c9c20707b1361e3c281a50ada36926c0c0c71b9135ee1dd837c9acb14f49a74d598602031407a4ced8f4210a2635c71526dd318e1a190ea98c3377ca134c2d880235925fac4b9185a4d6a5f6c3eb07912dce3b587770ec65c749904b6d8612194c3c6807309724db218cc11106312d5e300860b0b912a0e2488b65093129fe2da85ad0c2d29a624e818491a316e42d8861690f716ec2d9861685fb094417e4869a5de4aea42fd5850bf235c2403c6d506f51f26047819a83830cec0e08c328f471e8c7be8f0905a60aec6768e428f473c247ad8c7d056e3bd2135c01d001e0512134c26b0fe600243fe82688eb3089c1158aca8eab364c80881c520851af601b84428a333dec28c8eb72dfa38c4018844310b21eec28c8eb72dfa38c42ee825d2a7239ec35e85191d6e0a54037816b1ea11d3e2ee95388d7b161c2c4804d009e3b820c2c1851035166e2ea87c9086d14667b482c91e3114063c2830d0c6e49ec09a44898f0a0e4446b8845309e210a242cba1182e04a464c43c9870e0c5c365870b0efe1a8cbe68823106a0f22230c073263247f20fcc1ff264907a6403817483731af4c3d41738a3214740a685008087010c2988172808706e42c081f90afa05cc9a78dab00861a7c3aa81e90e9e166c987970f0b3209045f68c630f361e7c3cb8b591bb637646ee8311072a0ff423084248373010c2ed81732e1e07e42c0857f0372166c0ff823d090a4f0c6304485a78605cc760934f03f2010c34f87550b0207a43a7857f1b5237545f583fd0b3221ec3cf83950eb23742230c4852cc906e60b9804303721a34347980f0b3506e60b981f90b0215fc0dc8461099629a2230c173037210fc2cd81fd0e2e2db42e441b98b3607f42b1875f0b3105ce0fc80430b0215fc2bd8dcf1ba605cc230845f08d2119c2c0857d0af6375c5388a6f0e2e15fc6e781b917de12246c38207263506e62658a7114de158c0dc95a5270512262bd858114de29c42e4857f1b9e15f46eb84cb30ea35ec38b869f0e9e1e8c2448de12b9a23444118d8510be06ec6cd83171aa5217e5388a6f0e2e158a244c4cb0af21b4c37e80e71c0e081c97386270acd06d60dc81b483eb00fc42f41738af607e42c0857f1b9e14842bd81f90b02374c5388a6f0afe373c2be8dd708da05cc042848882e707e42c0857d0af6375c23680690afe373cac28d7b00861a7c0f481f50e9e2fbc3d188690da63784ae688db0fb605cc265812709cd21a62c0857b0afe373c2be94711bad1e8e1c68eba894f418c39a41f9894e50ec0fc4759890a599459046e7847e109a253c1f90afa15fc2bd84a71bd214840e644a78a621b9c02185db0afe15f453f8a8103f2129c3b194931b9a3a2c993448580861a7c3ac81e90e9e19b424246e783f2149c0e6450d8482166a253c1f90ec61d84021869f0d221a3c2538a830f361e5c3d186e70a1e14343b087590afa07a43a7857f1bde36cc6f68b731c4215fc2be8db307022fd443446e783f22a0c3d187970f36129c5ab930f0dcd2fd61c594cb1b012dce2be857f07fa0f94635929d1b391b9e2bf857d1bda36cc6f780430d3e) (ReplayFast.packedGroup 6 0x10f458a84a91242183c3258a5f251e12e433b44f9834a499c52982230af6159c4eb840f0b26240c450814d029e22444aa8a190aae1b5492a84f927ce22bc308865314bd24c62b389d7087610f406280cd12422c5452747df920e296c21d843d087e394c2af955d0ed608242588a4f146a0fc42b7843b087a27e43ef9247093a493a483c1bd0f3614cc2ce93308acf159c4988a291ba627e451485671262374c533898320c6293c2e185b1087610f420191ff14b649642598a5f0c1e241c3609253093a492a92cc567126228a46e98983087e10f492c8e5314ae069453391ff14b61e0c20182230ada4f6cabf812702521a7c48389550a764f128ffc5672946159c4988a291ba610f44c18a670806418c52785b10b7e10ec8ff52599262159c5148dd31306299c2019063149e16c401085bf087610f4158946523ff297c324863723db4924928849d24ad374e11f84271ba6034cbea939c9ba75f5406982fb047e009400d85b9002a0a0c8f681451ba547b61cf84269edb4aa4993899c9ba716e406997d505f6006c1418f6d0b62170c360843f09d528a62b3955f24b224c44c18a2914b615ac11189b720c6293c593c6310c8a297c337c651096619ba514d4ef0acd26de21e848e926337642b349258c36179a48cc5170a2629e49338a6a8fd3052c20687e92b2d14a621d843f0a52141a48ac43b087e052c0a68a251d1e2a12390c295268d159e2b38721136e24544988925126a2464a0b8eb5120224a4a4e892d0f121e84aa293f1040223f496e851704ca57444ae4931922a249449a8919293a24b43d089392a8e55149f889010436080447e8b8b25ba229413288272b85249649283ab1211249648c8925003616e4b95820125ba184414149258f423e4248cc91927621e749f9936c9233418c49289310ca2160449a878711a22c9c48a89191452103436588af269e228449684b32ece11d447e4a29945214c44964a29926a1e1c2c08915081a19443658919115e228425997670a7223f248cc5c3004a10f421f87070abe24a43868709123224e419592b2936f2c9c48447218ace47fca0b87209237246c552878d1559246e3c3878915411c862d885bf27261c844db864920c63ea43908b27046a577c9c985c3136e0ea4012832b085a4a749d29369070216c401085bf002a4b1c1588c53061e2a845058a29155a246c4b349b78b7e1e8495b8dd28e434e4c7d484170b86006c01085bf0b7226dc32e87a1256e0ac439092ed05f20a0c1b89408936f3ea42d885bf0c9210f421f89c3139626dcc79863723ba47b42a391f4a7a3170c2d8843f0d8213929ddc2352ba54e9e11a842aa74b2ac45258a7d153a2ad44b78a310ca21e1c20581a90b02031c38682252ed94c9e9938aa8a6db14dc998c025002a10fc850474187e21d02993c56b15394c663288c2aa5671e64c5e93a2a5534aa42b6856f15254aa64c88569131949d60ab8506a4cf14ac83bc6d330f926b621d843f0d961b2450c8e8f14a5159e4d6892120c6293c21e926714b612d4247822d0c621914533878320ee228c464856713063ea452b856924e9159e2b78566a0ef5494af39076a5333ea452b5275ab2a10044fc4567845a1e0c23988a3266a10f421f84051aae371c7ad81a114ae1c1c2b35267aa2a47fe0108015087a030424850a1828a139a4d6ca5f12420c3c52f9063149e248485091ff135a185452d878d045a194425b8a6324ce14b4529851128b914b621d843f02ae14b4283526794c6296c3c68651096e25549b69766a3ff01a42988bfaa143297c850878d0f0e1e0452d8a6314ce14f476050a1a0c6293c52f8651124212dc063926714ce428452d91ff2889499e4908a5f135a499c8318a4f0ca212dc063843d24ea296c8ff80f70f86230c33a927b8c62123a93ac4b7018e08b407b87c1114e01cc287808f11ea255435d976714c5499e8318a4f096e3f9a92cceb514ad47fe10f8225130637c44aa5193847a57c2895c6bb11e93ad621e843f1d69418e3339062a1ef28d43848e5314ad428606384b7045a03dc3e088a72dba549483bca571f52260a831c43b087a037c2585061840e07fc0ed4faf852e50627d5c65b09513ea60d8955c9f4b248418089d69f4710f42484f9baa2a395a7cad29d27e53e461d08428885f0e8436a837b03fe10ba7c6d809221d3e26118938c9f0748bc895834524b13dfe856911306ae499a7becf7d06a6179a7becf7d21020cf483b4f7d86760d5487b4f7b8bbe3c627b6c23f085d3da695384be880f068c2034f65844615ac9ed4f5b8ade088ca524f578156122a64fc38f070a327a7a8c5df0c913cc630f86210ef520e641c97a09cef39dc2164839ae620264706445f88be1b7c41c4f21869a0d149314f1d85da558cb4b4f19a716172431282f89e2f0c8c34e4f0baaca08cc10c810501664b0a784c6d52bed3be630f862528e91d063c1856f0e813bd688782cb20c13ba628b98069dc316b4b274ebb999212d466f4eb782464bba758c4cf09cd3a761c88c9897ab2f5474e8389070a3532756c34b29d1121e06c84868d731acc35c85c89d4b5c5c3f04241848204125eccbe907d62f6273fc4cf1cfd3a765e4838317c933fe1c28cfe9aeb08c409e81989a37133c27446699a3619a269bc7991d492f5669b8bd5071e35d2745c2932c393a0e36a837e9cff)))) (q (q (ReplayFast.packedGroup 6 0x95e15a82bf2095006e106877a8017000c005801b04b21b8c12b93d084b3002c5fd8025002a5a7cc3c425797f610fca9984e707021a7c21d843f024e062c50389490f1208a4c6c965513e23a3c4ff401b8016000c3718bfb0b8600942d88015087e1b0439184e7031605140de8257135a10f421f912104ce44b2005c9ad0016006c1988333221d006e0058259087a49ac937843f24da10ec9348003003616e46cf888309ce1ebc40e8931063245741ae838b0ace0a1212cc9ad004216fc21e843f04b24484896913102221a242a384c9110621fc40e886b06363b141de82b1219d096621f85a704b20b241cc89828b4f497c16491ee873347ac134c03d0bae0e6212cc03d0bae10f421f85a6801726b487e92250bae00f4134400384b2092c4d68bfb004210c42dc843b087a10fc2e38003105a002c88b9121225a447489a81110ba62054356835d118e5abc85d85e90fe23b7c30e90ce801710fc2e3882d000609641258bfb004216fc21885b9087610f4005926924d649b493981110baa1ab4463810906320c6c1ae83bd2d5e0ac48ae91890bd25a52005c5d7007a10fc416800304b2092c5fd80210b7e10c42dc843b087a1fcc934926b24da49cc08886ad118e2334084831906360d741de96af0562457400591888fe710fc4168449109e216408487f2905b1a24342927e8fe7000c12c824b17f600842df84310b7210ec21e843f27f249e493f927702220c6418d835d077a5abc15891612322002e029809b0015000e12c8003135a10fc87e9225246248e401e868927f1171e2e38259000626b487e94e92449171e12c86fd04c509a621e843f244a48c4914839924690966134825784ae0ce412c843d087e490c2d3d25b249a497c1ccce871b3d09a64d6843d087e4484896910f07fe1004133caa32261000e4d680210b7e10f421f82670666445c890912d02221a2489888b31b3e220c43f8003103a21ac8998ec5219e20241588567077a0e0c18e426784ce20bc4d68bfb087e43948f585d71c761fcc084831906ba0d7c2e3914c84cf26b401085bf087e099c134856707320abc4168109063244b415a918c84d3099c4178bfb08320bfc13485a70522271c30798f684d326b421d843f04d244b4527911c84d3175c01e82691c75169e4d6843f2176457c2eb83190b4e38ea133c35d06be296c133856694b726b401085bf25360abc85d82b5227d099e1c4830b04ce2fea417cbfb105e0d741af915d0b8f0a442e3482f887e49b421d926917f60c6440b92c9105e13e41cc915d08320a444e3860f31ee472a40ac5d30d0a205418c4a578daa0de2527ca4f0631294e3fe84f8949f205c96484f8946b0cb48ce4a298ba617349384a19835e0f524fcd3f70d59275e2b389a0936f02345fd49ad8b6200549634983887a476a4aacaa51e122892498c0530bd209bc1ae835f2546481a486c0c7121a27f483189ce92434ec407a490d818a0334488852913f9241e1d3832a91db10f421f920f241a151c90448b3887a10fc8908547225922463ce8428906f0a2c14147df8f3653823dec7bd061e0c0c48647bd861a159a398c7690ebe1c122c8c5471d8913e62f48bac89ef3b24733881a898b28c47478a8e83c70c2c26240f589f2296c07a81e314ce10f42948a4f09ee19dc4c182230b2119de75a8021017a2a0a27bc1e314ce008407a85291d6a295c27c8a5b0ad613dc5414591964e123a2abc08b0a722fea294c43b087a2c5227cc0f503c653bc53340f5804200547d180c101ea296c0f1950114cd03d60f18a671d6a295c7d180af0ace13e49478a5f13ae248406280210b7e08b42c896eb01ea15ac3de898326764d94157829f2aae28d227cc1e314ce086e32289b683c7078c2ab84f914b6086c4c185692531078e0f1863109f2296c21e8591124214a42494591897212d452f87eb149d155e0f1863109f2296c3c1856713ae3d540578529124203141168473114e1f047d280f48a53086c27bc0bd1305078e27c8a5b0f06086c4c187df0ace275c207867709ee3ea452b85690a5226b4531926714a620dc39888e9115220fc239859103c613ce2798556906f159c4eb840f0fbe13e452d867709ee086c4c18fa914ae15a429489ad14c6499c529843f0d3e13ac093813f12aa27e4114968306925292294c7830af610fc45988af1152238c2c887310a1e52ca27bc52914be13e452d821b130610f43f58a4f096a13da3f5c43b087a3eaa0fbc3ef03ed14a627c8a5b0436260c7d48a570ad214a410d8983087a397a294c56713ae194c3358921251e08b425c8d1c89f3086c4c187231f3513de72f892084371f7c2b389d7081e13dc53189ad0efe19dc27c8a5b043614a447688372bb914a62be858114ae5004527421b8a52086c27c949314b514a63ef843f087a28d47298a57034a13dc531877f135a159c4eb840f0cee15f447884f914b624c43f5852914a6053429a89548a53051c21d843f1d1e14a450c814b12a91f7e21e843f0e1643da27cc67709ee298c3bf89ad0ace275c207843d087e15ec111856f09f2164c45088a91166584487b46778ace275c21d843d0c9619542548a4e89f3144428b8a530a5a255227bc9310ace275c207890714b615ec3c182230ade499c52987df14ae069438484f909ea230c33b8a4f0caa22cc27984f725d2155a33bc5670876) (q (ReplayFast.packedGroup 6 0xe4c0c6843f08425a9c422812711aa10c437441758292505c0a683930d92009400a8145073212240ba821d0a6226420bac393029a00540128145031a10fc0ba87db11b623e42754489831a10fc3c482292ca610c634f84ea873300540128145029204a4298899104521e24094843107322402218c4190ace25dc218821b132910c629489870caa063421e8303096649eca2a439982520e6444284b9096a20944ca43998832159c0948977018a103c0a683930afe063421f84eb1d6a1a7c4c696d711b622a40fd8549151505260a48a13156a20b44b783990b8616c4360818d087e22cc07a878b044e0fccc0196a687976084471435ba2c6436416091b0863b1fac55641498b8616c4360882d116603d44f3814904c625241139851108a21243eb88a9063a281c0c6843f11ea13ac28f8127048e27fa18ec18d27c615a4c038a031f5225ea0a4c82d116603d44f388b10b62005496385c30d8206340a4896b276e211442487d711520d6c4cc831d1f522a9454c856927c50d6e0128015087e06f4474431d831a10fc47a84eb0a3e049c5468247829a5bda0a4c785031a0524123976f11ba212c20f884d25120c344b1873512cd091e2e185b10b7e16e421d843f0d921b2c4ad8e8f129905263518785031a10c421f93b7044e1ffc422884109121d4436286c70d961f5c41088350c66316c27581272dee0d6c1ac81eb0292091c16085a90796206418e48b38b8616c4360843f002a20b401288b311d3051427548e3a2c6436415f90409167551c72b48b1804216fc1fd856701ea0abc20083ef080a27d44bd92f90ebe4ada416c5c30b621b0421f96788bcb034c2f248298ade4f02412c7eb130d1f7ea7492708fbb15fc2be8a808e6b528c47e470d818e031441644f38f3e19fa262c3f127b90e6621d843f029a052c2624267831a26b412c418d804a005421f850f031a099c2738127028a143c0c6907727a2143c0c6826720ee10ec21f8e8f0b86009419584e52b621a7c1cc8381274e2f5a1ccc3990a1e10ec21f818d0a0e07fcc3e876125a6099c3b8843d041e12c448c87690abe051c36190771d1e13cc4b58a2d1532098c523822903520c5c1b28829104a58d440f89eb2dde0f7c2b344f38732143c21d843f031a141c0ff987d0ec24b4c1338771087a083c25889190b021da42af81470d863a3c28b8789129a257c4a48951081a1c3418b971b104a209c40f88b12dde19541ef84c98ace25121ccc50f087610fc0c6850703fe61f43b092d3028e099c83b8e8f004a00544b18aa5144a0e3427284e70d3e049c95183991552051450395b114820c5cb8d8825103e5bbc1ef842ba82e03d21ccc43f0a1e063483b84e50b8616c4b3a418d8e6a143c1cc818d0fbe132439a850f073206343ef87dd1552281c43f8959132224c42bf85c3004a10f421f882f0f0210ac729855f14820cb438393e5144a1b345d7442b8e6a143c1cc818d0fbe1f745548781105e25644c88a07080610fc272869f10fe24c42bf8f6d15260694384938711d2238c41f84f3115d063639a8399031a26d4503418d925224c445986c90e6a25641cc850f0b8616c421f84e5136a1a7c36089910c26246c21580f504420fd41c8818d164110ae11d83a9085524a639a8399136a26fa459c735073226d4552473592620e6428785110e6a10ec4e3808f08d91cd64ac87350c2a25ca39ac3990e6a22cc9d880f507ea1f7450947358e6a10fc28784e50d3e139c09389290ad60694b6f933511461f7411189390c1e2ac249cd35f26b612cc49c852914f924a62b582230f06614a3eec50f22551cd61cc87dd0e6a1e4449047dd8a1e23d239ac6bb0d3e0e64287843f09ce049c3ee87350ade18544e547dd84460e64287843d153a280c3ee97cf2a7a1ce23eec43b08da183c0458a97097224a239ac1270d3e10f421f8e532aba157cb3781a10e0e4f94b6f87dd0fc620d447487351426292cac48a30926325641cc850f087a10fc4c484e509ce1a7c09389ff136a2a1411189310d762a3c2b787830806614c5408e53147659bcac993e5062e287a498c95913120e644da8a85044610fc28784e713fe049c27285c30b622a3436087891d6a2a040d2856b12620ffc9ed4931887611b43f8808b0fd624c24dac43f0a1e13942e185b1047a36845bf86c092b325641cc49838ca237324acc50f087e04fc27343998a1e0e644ac8a85130654ccaf993d09307143c99849598a1e4cc42878959136a54cc9e8495993e23ea4287843d087e1394b94869f0d76258c5498a071552260c9db870907ee210c464927b0e650e661cc851312b218544a04399887e143c272869f0b8616c42df85b912b6145c54693310d763ea454789ff150215a41cc89f181ea1fce11a87f28fe310ec3f849cf81ea57844a049b592c6145455249598a22144c4b5491994e224644ac49838f221e145544931924e12d4535488b8a3a222c22148b387fa248243fc409081e159c4f1486b8c2a26fa417c6510ca620b6538906313c520766bc85a6902b023c4da47f38f3a10b23f8c46d011e23422e3c56713b513d620484f51092549a2d3c43b08da18549d944c98c1e2a821ccc5c30b6216fc2dc895b15022a3c3848dbe866310242078567139d099e21d843f24e9095e12b90e484b3340468390e483c726440f1892c84af095c81d82cb22d5) (ReplayFast.packedGroup 6 0x6344d6831d0cd616c42df86490042159c18681e3a1ca47c416b91bc804306344d680210b7e0abc12c413581ee002c1d789a481ef002c07b8921026a22b4425831d03d21e3c18683f3083d04d600580f70a7616c42df831d0cd6078c3248eb5087604d40f5800b01ee368c54986e3031a170c012800311da0cac1ae83a712a9078e07b800b1b4610ec09a81eb037a03dc18e80210b7e07c45fd826700d20abc2b3878f0aae078a0f8c00b0a8603da0f5c31d031a088cbf8413581ee0c74335800b0b6216fc09a864903d618dc29d80f703d2002c371818d0b8600940019237120e48420f5c13501ee10ec0f4800b031a26746f88aa92ff2248209ac0f7087607a4005818d03d604d44bb85672ff2368c4c8413583d6002c3c980f708760c740f4818d087a35dc0f9843101ea0c34bfc83f3105e07c409a87150c621d12218c3ad274d07c600580f70b86009419693e5087e14bc3ee831d105e278c5428a93148228942b386cd07ce62320f5c0f708760c740f4800b031a00842df843d05c2194c18182af03d603d43c797f907e604d420f8631108220d40f88d772aae07cc54994b7148107ce2a0953283e3002c4c8854104cd07ae07b93b1001503de1cc852d08760c740f4818d17f601a40f580f70f1e0fcc21894de81ef07ac07b8bfb00d2002c83b852d0876159c07a95e127ce26fc18e81e9001606343c6980129ee051c0a68a1f0742072a0f5c0f7031a14b421d81e90016258cbfc89ce81ef14b421d831d03d206340bc80f711fa258cbfc8b6d099105e63de831c81ef06345fd8069001641dc18e81e901ee07c40f581f3029a2454493878d2b46503207bc31d03d2063407b981d125903de18e81e9031a08940bc87d90fae1f0445280f72fe21c32296c00b0a7a207221dc00b073214b440e852d07322fec00585a7011a26fc1cc843b17f614b400585a7011a10f458a831d096626c2296c31d0016155c30a852d09722422296c00b1b4621aa244c22d097254aa18ec31d0912270a215c791085510c60f4818d2ff224520f4c31d001614b40f4879b0a7a2fec2ce93b283d314b4005860f001606340f4854317f601a448489bf138663cc116878d16da10c44d09063136114b62ab81e983d22502294d5e101e91226307800a8863031c25a943731c10e6629b800a86b3216c686431d8c2a002a10dc409034a38420f4c00b03d20e3c30a89a483d30e04005889101e9072e36a837c82ef1e0c2c94175806239b20a4c7690e85033618582a680e712e41878674802b1e0c1fd93e328725652005c149001600540a4858b00e6086c48d40738016033449a818d02ea6384039831d14f105d6005817714f2002c0ba856713d6033449a818d16da0c720bbc8a70f82002c0ba856713d6072c4b580cd126a08940a4818d096a2db46ac8aad015e19147aa417582ea002c0a48177002b00545524177819a002c0bb8a79126a07a425c831c82ef002c066893502ee2a9425a81e98832072c0c689e72a6d0336005818d07322a940f480cd13d6159c21883592a6d10c60058399154a03344f581750acd0d660e5835902910e66a778148819b07a400581cb12d608a40c680cd01ea1e445b7817505fe4efa0f4c00b029210ec21e8b1514f212cc10d8aac819b002c0e5896b0452103c2948a79019a271c0a487990016072c4b58eb5153215f40c69895145a505c1ac82630296266409481e882eb002c1f982628017002c0ba852d0a7220545fd4175873205d2215d6d516dd1086114940e82eb10ec21f81751d1e1484c3e85070ec21dc40ff820f031a2fec46882990522023499282fb251e2cd48d6417582ee05d400585c30b6216fc2dc895b04520e64544818d087a123c318842114d612cc3288c2b061a0c0c2e34421831a10ec21e9063162a276c5b689268733086c0a44177829200562989193004a005421f9533214105d60058149150a05d44df8521136d05d62968963087610fc7478a25071a052c75a8a93031a24b411281750fa605e4034852117f505d6496870d0afa21fc41187ad02ee5c6c0d483152b622902005c00b0a7205d43f587f082eb002c29c817502923ad4010843f09ce04fc198cd4f1505072e0a4853904361fc20bac5570017002c0ba894882ef264443f892d034a1c343d64175829a05d400581491d6a06340128015066205144bd8177140624440e58a070f1224344814177801605d400a8025028a25ec10e81770396281c0a4868706b30e044f387992ea1072e2778149004a3ad42988f3482ef05240bb94db140d05de21d843d0732244458a89fd09660d620bac00b029225240e581752a02281c0bb8911073312e41acc21b141505de21d843d162a19da0bac14902ea54045034175829a063421f878904522eccc50940e80170524005817502ee258c0e5839906b210aa1ccc43d043612444b380bd097223f21acc18d2ff1072e1c093a713cd05de0ba9501029105d60058149004a005421f8145127a139c275869f02ea14c44b141759d6a257c0c6878912ba15ac45297df11aa03d4b6b8799070e25044a6989511fa02c43c4895d11464cd4111856b034a5af41a381ca801706340ba8bfb00d20e4c3648149004a005421f84e509ce1a7c0058127028a05dca9987d50fb6207c46d83590dd20fcc48d954701e905d60ba80f50d9205341f982270f16))) (q (ReplayFast.packedGroup 6 0x28bc25183a909fe2844557954713360ffc1e344a389461714129824d0b661b048338a1083f3094c127839d03f113fe4b6822509462acc3c380e30ca603141c684ff26d22a9c25c82c489ff1e1c0718653081e094c128802507ae0f5454d84a58e0e06842be976c89470eac448444d846a55621f5c0e3049a16cc2e082512e5e0fac3248c5287d70f1c1f589c8886325fc058891687d7094c128840507de26a450c897087bb094c128890f07d6100c48b8a1911fd0f1e00f80132a8e0f1606083a687870f0c1f383ff12fd0f0e4f983ed12f10efe1df89f307de28421dfc40107ce29221ccc253049e37b42e285b30b8216ec9e98a5712c10bf6100932485eb1e3432887c5054d0b16bb388a5104e22b4450857b081a5df43658d851b3a27cc1e288ae81c7038c1cc82c530ce14cc2a184b50a7a24ba162c39901c60b14129824f04a2619cb07932f05ea24143b8864b0ec61dac49782090402566c1ee891305fa4c94a6995df070223ec499977d121d0bf648b824d04a22474117830d07c245a487182c11a1d0b16071824f04a20b141e182fd2c1e4cbc17a8763040210b452e8a33061e0efa1e1c0e304a6093c128960f265e0bd43b8876b0412566c1ee83c3138226a44d3844d13450f0e0718399058a0f0cb0787712b36094412782f5041e08043b1932f078e289c50b878d264a534caef8381129628ac4f79767114221b4b73844b0862128cc068a1c89475d9c45288d50a2e5b5c0a68343084110c61298430878f038c1cc82c52c1e1dc4acd84a3094a0f1c30a83b4878f038cb07824f04a24cbc162839909462974129876b05ea08241ee8a330f1a12944fb831722ea0e04206820f0186192c3b8822d0af60ebc53086cb107a575c1e38a552b4e615c52844a5849e093414d808f00d2254ca7e861514c1128e129960f0ed6094412782f504120f741008763265e4c94a6995df0702128c5049779128d128e12984a31556113452244a384a65df44b2894f089b0c5c218c30f23350f0eb0787712b36094412782f504021d8c2188a4d135e286c99294d32bbe0e044ab8a772efa27ea162c399045a15ec0718431049e09443c882c5089a0c4425195b30a82583c17a87710c96030cacd83c31435128e0718399058a113418883bf84a609448cd83bf22d111361de84190a8614f44e084ff018e08b4126824f04a2583c17a87710c961dac104820f2b36289c226838107120a6c0478964889b1e44204884d26aa54dc424850f10e61294251844b08de142c2b28a87152a1b340a7854c858b038c1cc82c504a6093c128960f265e0bd43b5844d1485150e218824f04a24cbc53942c58f2208b4218825306220b1478a95b30a8228dc0128a6d0ad615a44c295b114f515061888ddc858b10c417e8a37049a09442a09577058a0b5c8654541849a094416182d521950e661cc80e3086229bc29e8a9f0ca21604129824f04a2619cb0782f5125614cc3b887630ed6030c10482012b360f745118a3f078610b452c43c3881a094c127825106221e3c115919b22d2452c1e083c306c20d8ca11453d849e0944997453b8f0a4a22299c39901c610c429d8533125514ee1cc80e3086212e425b8a6e8a6712cc491452f984a2314b25452d87c20fe44bf452994ca0fbc51944ff94ba0f8452142fd84a609441ea83d704121dac17e44c98a661662218c0df0cce0bf21ccc0e32c1e093c12882f504021d8c2cf40e38862093412883a70732314c26482b501c513261268251087f135c88943a7849a09441d383ad087b407c15c90c2875b0ad41659036874f093412895c8873310c41cc89d504a609342d985c104a202bc1d689e50c921e3c1868c1f237645948cb90db13a60f0421e8975139a0e9c19f854a887b02f4a80890b09722782218c39913aa0fcc4e643ad875a25d41cc89d5049a0944a8a80bd091a2784485830b2376459486d91b9236a12d404d861d03090eb6126801f04a2004c0de80c10c8a528c4f689e10ade46fc88882b523050e9e1cc89d5049e0e3c1c88383128627a427f89d087330e9c4e883ad0732274c129824d04a2273418b90ef22e60ad48cb43a7874e094c12781f986f20ddc3b081f887d31e0431b8732875b0e644e989cd07d20fac4f6941712e90e9e1ce899e8733094c1288a1912ea17142d989cd27ae0f541eb89ed03fa0824106875f08064c941cc83a708761b0421883ad0252250a21dc253049a179c88a443184a6094450c93d707aa07f4104820d07ae1d7c99283a713da25d44e68403004a27742b690aa874f104400997570752267a1ccc975139a100c1298023049a004c35189e9075a250c0a281290c3641ea0ddc127073100960dd80248733143c276431d8a2e277a133cafd15ea144457c42478be20a449d641f38d0a539435641f1800645ba0f5c3d907aa18b4aff41e9845e12cc328800a831b148c03841798a26091a09acbc90c6e2f3207bc03b2cb6112207ac755212d009612982510e3e0f72010c16b02de3fa2005c78f26d5000e1cc831d0016000c010830d0a5205e2010c18d17f607a414c91ac8007002c371818d00062fec0f485c3004a07c48d6919d0042241c9d9402183e200840f580f5031a03dca0e91bd07f225ea07ac18d03d246b45fd80f5026a557c9d941f1863a0c0c18689d683d7002c371818d0006170c0128a348043) (q (ReplayFast.packedGroup 6 0x2afa151c40331910a863c1873883531944c0241a18db24c1a0c2c21d1715019e06e806680e7340c87140258b9e18e2009c2e700260094a0b8072818b06a4a8f4073818a01cc071825105d25542062c07304a6094401293d701c6093417389170602068452180c514660f1c62983a722ca08ac318848d05460a844c191b5030a46e20d0c0e304a6094401293d705ce245c180824d03410b9e00980bd00e60e9a0fcc0d5100506863228c52829f40cc15e901880e7004c012941700e503160129417002501ce03983e100e6094c128802527ae0fcc4f9407384a6094401293d714660f9c4fb401f8f1a1222009c013004a53bc1d7825304a200949eb83c28027007c009825304a200949eb80e3053e28fc1298251004a4f5c071829f05420a8c1e18251049a314c129802527ae0e9c1e3848d0c8a46e48da8a43237612cc0c2401f80260adc15a83c68027094c128802527ae01cc009814f1465004e1298251004a4f5c071801f00260684060891708620c048194073804a01ccaaf8251049a03141f690c3004a038c0fc82ff06060b3452e8645230907e612880c507da45920d0d55f00490316039825304a200949eb83c301c603144c9830304a24592062c25304a200949eb80e32ace03144c0407384a20094071824d003e004c0608d2d0342263c47f8073132607e4322824d04a2345c86941f9804a09341288645179d01ce329878d26ca202c03941a187da0e9a0a7c25304a200949eb80e3018b0bfc2969164804b007c0098317029e0f14a4a814f0342009417380c501c60c241b0829f03f10d864bf856f147d0c264c0856f14b107e618b80e304a20bfc8b2414f862e07e4071814f053e094418b80c522ca0ba607182ff060224720a7c0e3018a009451982ff05ce1e140d083170b66170417486492a2a28fc21183bf108a21240d888870f86580c48b83a701c6094c12780af091a531c15385610aca163451b84cb0ed21dac95c84a91472083c27d837f029e2852174c0e3018a009451982ff049a094462941a181c6031401281a114660bfc18b91be83430c5c07182511795009618b82e701c6094c1268251004a0f5418481af05d20bfc0d08a2112fa08842b68d87189e525a0d0c3c904a609441eb875f07aa06bc01282e70342515c1d2856f06c50686129825107aa06bc1b080af01c60ba417f82e70f0a06841eb8707062e09346d2838b0c62314a1c5c7852a261cdc117822711d6263c49d884b1b46107c1c589968793094c12883d5035e0c5c1d7c01f00260f121d2c98b0ad2263a1b1c56d15210ba61b0825304a20f540d780af018a2604173802514aa15b41848a1703fa06841eb875f0e0e0c5c071840f049e167c900918322b229641b182e90f061d221b0c3a7062f0b9c062825304a20fec202852914322602173c0c504a6094453282e707c20fe45248a1913350b9e4e480e30b8a094c12685b304a228441738a49053e45cc8618317068228bc8c383a50d810b9e07180c514ca0bfc128916506c20e040628a6501c60bfc129825107aa06bc4cd8221083a21044248025153615f41848a2f03420f5c383840f049e0b9c1d78ab30f161b2c45782e922850b9e0628a651336088450880e3081e008c127801312da05140a5812903f60b9c842436181c6031453282ff04a609441e4829f149200941ea8309035e2a6c0d08a2f133615f41108a1107060d84424841c879303145328253049e094489e917322ee0d7c51783a527a62acc1ca896c86c3038c2078253049e09441c191fb22ae45dc1b082e703f50f1e071824d049e094486d90c305c642e21d2c253049e0e9452b43c1836252321dfca490ad228f2162d2c508e507be2338e32818b0b142d985c1018a559c32481ee858b0b14062956713810c26129824f04a20f5c1ea87692ffd0b162d985c1018a559c324823f0b8a094c12895e108ea10b43af86c107ae0efc16281f903de0f7450442c58b66170406295670c9207bc55741f9817a0e9a0f7c0e3049a09441818c52818b038c12985b30b8209441f581f9094603140f78a27058a286450a86490c6e0fbc14f9184858b128c06283eb03f207bc4be824d0b66007c2e08251002619240608405179d07be0fc9547078e25f2062c3eb03de33b425182c5018a2822162c1ef0b8a094c12685b320ce224436040c58f02038c3299373121e2814062822d097210a43ce8263058a11d44a342c5871a129416241ef89460fac071840f0b8a16cc1d483ab0d8213fc32987810792243c1318947018a1b2c112843b094a27cc385830903de1d74478880f10564d941e08d848613038c32980c5044a0c242078f052ed91296071840f04a6094401283d707aa1294500443b894610ec20289788877094c128843a87930fac1d483ab0b661714360825300460934128801307923df40a2843b94320efa1e4c3eb09460ea41d585b30b8a1b0427f80e307920c24129825107ba286421d86a3238510ee129955b14890f761298023049a004c0a2843b0d46186c4cb8969025241ea1e4c2530046094400983dd12660f243518917087628640a244ff8a6613fc285892e8a672824aa38979078f10141e3450b81c60314129825109fe2594555822517da290c0128a1907aa2a544c981a10afa15b420187e889ff094c011824d0026551c0a28f7d078d128e1f581f9126e) (ReplayFast.packedGroup 6 0x1286102820d03b6160c2bc85850b1238247378ed71eee3d747b88f7506a207141318c37187a2e0461d87dd0dd612842c785492cfd15d672a8e9f1d5e5aec087813380761f340994023831e1bf42ba85db04be1dcc10984e717fa0dfc2c385851e6a008c347876d0eca08143a2863f09fe180c21683b28aeb063c37e88d10eda083427085c51142011447d848d112223c47bc888110fe206cb37881d10aa1c8c44e857511b20f6a478c8d1031e1bf427085c511f62284246889111e223e423648f1831e1bf43bb82170eca08142f79351002e353c09f886b0c260bec21687f72b763bbc15e8f069123160c2c28eb311223aac478858d2c7e2da45fc818b1c2a03bc74648ff889611b247ec4f108ad23ee450818f0dfa1db43b2848f2d5a1d1477048f98532062c43548f589e23482450c5c5112b21b42c28589150611b4007801705325a62436c5850b1217bc9a88017150521ae2c185870cd1171610b8205020a063c2e2848f2d5a16d43bb82170eca081433f810705324c822e2c18f0dfa176c3b282050b8a1b0431f801309fe180c2f7846d011622522e2c6fd0bb6085c10987730b7a1adc348864906fe52bcc62418f842e0814435818f020a041c05a846b00ee139442085c501f1063e468818f1e463a3447a83531e0d063e0c782170eee0bec3b28205085a1fda0c7c86b040a184c4369545031d21b6309860f10d6228422582130ee613942368bfd03165e22435c4ed10da1dcc10984eb17fa0dfc46887030eee085c17d886b0a726312435c21709da11ac102810709d6130c43588f52f16160c2c4935906062c0247acd0b1d1a539c78648f18b0616142c48b451bed21b646884eb098621ac7cc8f751d561754a73486b8b0a161c435934b10da39d2450c8d111423e4c7518f710baa539c1a98f5e914323442f7846926a2119c02584e517fa23ac4788e9f1c4e3dd479585d50682228467e48f191a2174c47685ef1d5611a470a935100965d8c74648ed8ba6110442c87fb11da539c1a98f2891db00f4b1d48eb89ca2ff47618f851e6e175ca7383391edd23a6017859a91c717541a094e691bf1a0c3428eaf17fa3a42468c29511a1079e5418499001e079a46ac53909d923462c2858904ba4d1c9a095ac918b180c27f48b382da05bc71148b1818e194431b9420915f59cc24688a59cb60b0473e48a181de3c32386c07b004d1b2611785110d921c3244fcf2f09e23cb20c7c18f11271c0c1dd48919d4e151c757488189c2138c7cb85471f3921fe7598f791e663e741348f9690e70534210486d9f420d5c757486b90d63a0472a83411cc921aeb688f37067e3b0a420c4ed1f1e139241ecce30d46338241ac6bb278d20be31e864309fd20b631f86470cbd20ae0078017015202440c88cce904b00fc2aa482388221e8434b48219042183c4118bf30a222faa411c5132a3920866e78bef0c1e34a240fc0d901ba167a3d5c5d30e521eac9ab481d8bb61bf4b614819987a15b46af4815816256a2407cda706fd20361ab909c901747441a091988fff46cc86c834123291d462b687508fe33f0cac88fda8fd7426c844834120e91fa699a8d568fbb05340a587388fb71764324405f80c6017a3ecc6090bfe13fa3eac56d1b8d1f4e3c694828f8b1adc26884e48f831c4c35d879307d617fc272946d0c7e134427f47bd8cea07623d6c0ad0c5e0aba3c7c1af03b51d7688a834321dd1d6606e80268eab50ec2b34751834a51044498c768e9b12dc58347498a3e4b4c0ff80e68e7f02d40804739aeca13e239bc5f1049e121a39ac02d189913569678ec8824b135434881248e2f06c46978477017e1242386c3911762584a001c0031ae91c1e0018f188ddb000c78546e980063dea35cc0030d711b46001956081f3000c07c46cd80062d5a0dcc003037107d600181f48907000c24146c780061c5a362c0031c5d06d600181b48d0f000c81e467780064a1233ac0032ac9181e00186068cbf000c368413d800604f232ac00329b918e600193448c67000c6dd461b800633ea2e4c0031665171e0018c208b87000c59845c180062d322dfc0032dd916ee001970c8b73000cb8245b38006582a2d8c0032be916a6001880c8b4f000ca84459f800656922cec0030e99160600193128aff000c9c5457b80062d720a9c00302a5159e00194ac8ac3000c44f4557800650ca2a8c00325b5153600193ec8a97000c9ea454380064bea2a0c00311bd14ce00193528a5b000c996452980064b0a285c0032581057e001815e804f000c01344ff8006172227dcb132f79132626482b52071132686582b9204d129600184172e2e4cf43f044a39786098a24ac5852c323acc7538eab1d5e12744404489800602047108104890f000c973862d037111ce63190d688c317142d985c10b76258221dc5cf00d510c643b84be849b0934128825688470ee447083ca8417158c541401b8416006a20fc253049e3a0a184c22306110ba62d782e8883b0ff46c3440f8ef22dca1f5c7130e7d0f761178460879314ac90542e78b8a0b9a0d0c5c503410f1e3cd84c8878b148c73f43c38f3a3e421dfc5390aa10ebe3d09302874f08bc3ac43a5845647f21c5c7911b210d8e32f84868087010c789436180863d1a18bc00305c2038c9f440518afa0142184c78309290ba62db86ec83a3089c0e842e78db2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x115c7c98ed90dca174c1af81f2824b001410685870b0a3cd4273810b00322ff40128f711ce23cb419a84391f1500962c385890af1001610680230426161c10287730b0a00145fe837b004a066479a810b003204942408e6f1e5605bc19a8bbb06be3b5c12384571c4e3a7c24ad6b50f665932240c1250b0e16140128f35021613b40028bfd041a1204732816f0076131c21c834b10b23a443e89663025a070c71f4481824a161c2c280251e6a006410980230ee600145fe837b041a120419a83331caa115cb7e8e592d46383a240c1250b0e16140128f350032042c0118205042606643b9800517fa0dec10694e90872395422b8e5906be2eec0b896fd1c1d115e2f88836887305bc097c03b2cf504962c38585004a3cd408584ed000a2ff41068f791e6639e419a813303863934b31812f1d6500960028bfd041a13847c78681004a3de47998fad066e174c2208855116e1abc3948fa72b7253a47594025800a3e3c34084e117fa083409288ff2dfa009437285d30882215445b86ad066e0d3474840259e6e3b0c01294e8824b00143b980230eca13843828bfd041a3cac7c283372c51009619b83331d85001610680250046139c2728005050e04947598edd1ef2093c2f8881b109e216c21c96731df6115cb5682bf1c99115eb398efb0c460b047d344399d661394273887f1f2e22043488ec509fe3bec3128fa705ae3d9a092c4e709ca08340028023050e10e41098773024a0decb378117089611b42f8824f0eee085c02c82910082009c14082a505f1049627384e5041a0014011828708724a8c12381251d5e3a7c7488e152d9a00c4b35412588ae3ddc0928f2e88af115c7958e272d9a05c4027802f2cb2220a22bc03d1036213c42c887d0f765b3444b8e1e8873008c109877306fa3b6c7428ed72546206c765884f10fa5b32143c2130eca08143b994192a9e185414b837d033a4c945eb400589ca139c225802304261dcc132837d2546001422b828711fa227c7bb835f09f2200442b844110361af42e78eaf1c923b8c7cf428789ce13940118773042609941be92a31ef23ccc1af82870882294c42742879ef2139427385d72a7e3aca002c4e509ce1e9c42780051ef2110440d86bd0b9e3acc7268ee31f4d00163d3884f10c221740118773042609941be92a308960a1c44f8f2b1e5e110422185a5000a10e2143c8650f5e0d7c27c420d8046085c1098205041a3d342c784811e4e1aa47678495050e3d2a24ac0230d523b3c2c784951e7e13847c78f590b7a174c220884f0f4e3d24b4d8f432ce65ab47798e4105723c02354c0230902084c3b9837b0b1e112c123846c8903163c22584950046083410b8213040a3d3401285870ee61614129934b022e13947a592a30d2213c41be85f109fe008c1068217042608147a685830b0e16142368f4900b201042c680271bd21204b54458f892a008c10985870ee616142c48f4127d60df42c78f270c334d2c95184e48b1f008c79f8f4110da11a47118f490bde4d4402586191e8600c4221884f10fa12546cf8f4b09c23d642e9858e8c33008c2468f530b9e163ebb18f00892b008c2c385850b123cd400c84951e8215e62f78464892b008c79f820d042e084c1028f4d1cd2131c42c87bb109e1e9c2738bfd0ee60dec2c385851e6a007401d87770eca160c2c48495048e3d245418ecf0b1a5a6c17d8f011e8659cc2468ef31ea619fc171866d1a491256011820d042e084c1028f4d11665944711428789e223f4b1e962284bf008c10b8213040a08347a68eb3254604be7bc8f33024b175c19994e6804b176c1434023804a09542bc85870b12008c9f5824f0eee085c24a85f10bb61bf414793cd08da0164a558ea9024a0eec1d7870705f21a3cb39886b10fd049601184950be20a3c2c3858927d615e42ed86fd279a11b49d6835d00b23aa43358025049e084c106858502ca062c0458f3504be042c00e81250e46191454184ff091e1f8430c9673037a04bc2c785d701ee22922c7cf2b067e39ba097c8af025e04cc2c787cb1f021694b59458f825e04cc3e38d311e55125610b8205092a04142c745c5808205122c7c57909da225424ac0230b0e16249f5857909da0a3c24a813f017a4f2c23644958046161c2c493eb0af213b42728119314e062c23642878b5e2102012c02511a23a7a012c025092a008c2bc84ed108216bc1438ec30ba6110442a88b70b7a1a0414793cd0dc61aa4b5087230c923af224ac0230af200942768841092a04642c3858927d6183c14785b708da062c02093cb29560eec4738144804b1254011824f0be22344270868f0bb61bf41478e5509fe1b049e684c70c3218f4391866b10a63af445a8024892b15e42c3858900464fac13284e509ce17c446885db0dfa0a3c9e6849508da59cc0c593cb28ca52aa2bcc0230a6e0a3c29c83bb0eca081421645778b0e16142c48017003259dc24545498b6a52aa250c5691825063e01d8dee8047008c233818f09ba138c4688205041a076c2508e551d5e3a8c75596bb0aea5ae444c881d0d225a4c75344a1804614e42358467031e1374271850f0dfa1a7c46883810942206c42787a729d215dc1ff85488aef39ac7698f631ebe5ae4b4d881d0d225a4c7b045499036215444e884f0f4e175c1a884011cb239c47078e730aee014cb4284b52cbd) (ReplayFast.packedGroup 6 0x16549bb97228f8f01043e3482b8e2a1d0a412c5f1048e19f42bd84ff0db21252411c0df283d20660548218902f17642a08dbc8fbb4ab4645961f04c50016002882280bf001402f4555800a15523e8c00510491cde00287368f9f00144154487800a121a3e5c00525c9129600284a48f8f0014bab47b3800a3c723d7c0051e611dee0028f888007001400146ed800a1bb23bbc00525bd1dce00296fa827b001409e476d800a4b8a064c00501911a5e00286968ecb001495246ad800a4a2a354c0051b291a26002932882fb00140be4685800a5c02341c0052e39186600293008b370014aa4458f800a4e322c0c0050b01048600281208ac300142b04589800a326a2c3c0052859161600292f48b0700149d54577800a4d32299c0050a6515d600292e68a33001497844f9800a4c3208ac0050229044e0028112892b00143bd4219800a0862240c65f0e0911462568de4886f12740278451097d10d60028629090d0c6e002824f0e761cf431f93ab09fd0a1e2db869306fe2cb4a5542818dca4fe2137d2fd2d35098602c82912941097e1fe9354849712e466342178d120c6a109c1a51ec908362d786168047174c01142058c7a19fa0f3c05902630a3c75f412595962b1c2888ace812f0034a5f4051801a0a02002c0050a3100966a48d4b0ad23542011c34327e90016002846b000a014427180251f0a008c79f8097069a1d3c74f4097812e0094713800500a2138c7c284df1eee008c79f82130eca08143b9812511d23a7c0f9837d264a14dc5eb4125804a001402884e31f0a1cb47ae4097804a389c002805109c63e1426f8f7700463cfc2c18585027e079c74f802f069a166c40c856f0ad230ea012c00508d60494002805109c600943a78ec2804b04c4092800500a2137c2e9802503e63abc70a88cf10aa22dc21b872d1d3100960988125000a014426f80251c323b6c74280310d061eacadc8ee4804b174c0988125012e00940f388df1c2a00c446795fd27f2213c1c68a5283cf1774a9c805082630494028813103ce1d3c70a41e7812e0d242e98125000a014426f80250062233c427885910aa1ff43dd88b72ca20e141c984f903ce3a640f9c5dd051609820f3cedb1d0a1a0cadc96a11dc904c60928097000a014427180251d8638e42ee826100620a2c2218eeb109e17a4afe87fd070a567a092c097000a014427185d729ce0d341a28f6e812f0014011809708d6388a04bc0510046025c3a78e94812f001402884e300463d642e988cf10aa22dc011800500a2137c7a584e31eb238dc79d4051800a11ac0284093a5e6213c084810d012d0146049821300461dcc09284eb17fa0dec01282170eca08140ca81e700a239a47408e0f1cca1a1419b93f90dc639cc99281071cc203bc59b405197fa130c01185830b0a16240988e051eb23c9c2e992f30d0a23041a1810d02664fd4427885910aa1eac7208109116e3d4c2468f490d5e01447a1849d0ade375a098cbfd02620d3c19a8f3682632ff42c185870b0a04c4085810d09b6387c79b868102d6174c9798def10aa06f445b97a5170d04c610681f30f8e213c09892f302d638e2106ce1f1e6e05acb3e41f3821207cc04bc685012e5cd20f9ce3902d659ea04bc5d325e659f442a838d2c55024e10980230ee604942758bfd06f6009421a85850b123cfc7378f851e560d3c125810d0d0a07cc1068e27009e05ac7a28131077a1f1c3e787a51196024c47b8f8116ca3dcc04b809b1c8a381c77b420d821a008c79f834f004a091c76b85e900a60d7cb698817259209ba0f9ce6f03ce00e4b7e8e9e83cf079c01d80311c1d079e737802d1c4d04960f381f3024a3a7a0f9c1e71cde001426e8f77021e008c79f8025069611ac713816b0929079e092802303ce07cc1068e69068a39aa106c34b06a23cea0f9ce951caa0d1c74c41e7800a1374a748574824b16142c4966303cd0096002846700463d047b881251d4607cc27184dd1ce23e1c01d810f004a083442c87d1025a070cb318e46841b001423384c71ce10096233816b004907ce0028467024a3a8c7b880231e823e4c2e9874f09d639c45fe92f3069e3cb44278855021a1a1408488b72cfa5cd41c686ac824b00142338f7100463d042eb803d089221643fd96bf29ce39c41a684e31f2500962358e28800b008c10985870ee616241068005024a07cc9f58469004a0df402584810aee138414386190d521db401e881b109e042412f8e2b1c3e163cb58425f9d8e097a3b6cf791c4e05c4017806e8d531ec43dd810910b2206c7928f2b1eee163e1af8333063115de0f9802510da11a4002820d09ca15dc247858f1dc618667598e9f2c325a8c70a458f83e6009409280230ee6084c2c3858927d60df4240804b08d2083412a88eb11da3de47688e268903161c2c2861883e70494002820d0046084c2c387730b0a3e2c7b881f3009612049a584e5050e4a8c751837d007a206c02c88591c521eec7634481800a3dc47c58125041a008c796858f29d23a8c1438f930dca174c34289f883e70494002820d004607cc2408f2d0b1f0cdc1998f93050e3a8a240c1f3000a049410680230b0e16149a584e5050e3a8c1a28f5e83e700147b88125041a008c2c3858503e63cb49a584e5050e53a475141f3800a3dc47c58125041a008c1098773062a0deca748ea3050e)) (q (ReplayFast.packedGroup 6 0x441c307876108ce17e4c2593a106fa4f3a43ac2a90f5a01d42fe910906b21b9c04697a108d2382c883910b093a170a2fec3590dce0aa403a88f10e7221d430994b92b760b3480180e1111217f4233924919d649122fed0030dce4e842fe926090eb01d415483590dce1ce416687ad11e25e8470581031112170cadd925124ae1274307924908ce4e8447c473985960b343d6808d2f4211a470585c30c3256ec8f64619a0ba416c24e905e8b87320465b4359855201d4478890306b2170c7e3860d0c2618543fb960127264df4b47973b222657fc05085bd1a9e41ec0b586c1026a18461a791148b870d6448182a9010e183430987f727264df496a968f2e750d6648182a900ea23c416682cb0c1a184c3fb939326fa5a3c83280a11a9e42b47569244811357fc05085b501120aaa17fd4e920b10aa617f82a9011a184c2e180751f8e038486182b9203e0aec889910b11120c0c2339107009e1234884849d220a00c403683590f610c0e03a8fc70dce23c4308910e8553170c03a90c30572407c15d911305fe23c430986150fee026427d93732c024e4c213842926fa07f4100875f091a200c88591110aca44148848b87071a0aa47e380ef006205c48878467220e127421b830316110aa6130846b08d242e488782a9220d170e03a82b505fe23c430986150b8602347ec88890e72119c8bc85d70c311ce67ec86e7274217f48c0461981c25d1c8bd45c3859a0ad48c283ad0fee13ec9b996012726109c214937d03fa1d7c24691830aca45e45c3839329d10bfe2e180752186240c37397a10572407c47880130c1e17ecc25841b02560bfc63f829f195a16862bd83da88375e84307984b01fa022c23585a11722106c88745c380ea23c415a82cd075a461422789030dce5e84307984b0962222417f85c308ce5c9c8bd848d196e12748be45c39fb2240c37393a1230205c45c842ff85fe0e4463d44b1af42183cc2580fd011611ac2d08b912302106e28b984c80eb170c30a85c309621b9c15b82c900ea0b3c80b82d121a623c420d86130132023486588890c32119c8638e33091a432424e8d09060636ba30ccfc1219e18469d085fd82e25faa2e1c4b10dce5e8416482b705a201d486988f108361f9432297368963240c30984b08a9b19d40ed44b1859e0adc1648075202e0b4486988f10fee4dccb009393084e10a49be81fd04021d7c3b1879d091a13ec865880321a215948648b87071a12c47e0817102d603bc867907308ce137c86390cd093a151c5ac44b188d2098423590c7216a433c154c5150e7101d60098075101231f431280a5055a0aa437384b10a9a17f430885c28bfb1c54320865f0a31153615484b10dce01d431282ad101202a405280990632026400985c30f2a18642c485ed0a99170e8c784051baa23ea258c2a90dce01d4add94b92f410aa648182a90c22240c15480750c4a0ab440480a901320c6600985fd0bb219f4180c58909fd0aa603a86250fee4df43ed407591ca627403a8901120501d647280a1055657fc2da989d11e20b2416887ad0836185418080e10dce01d414d8fcd05520034022828520fe0d741a3816b06310aa616882c92246239420d808901a209dc03284b1223e041c11c9129093a36c46b7838d17bd02260098027050a06cc18f81ea80eb028415595ff002600fc04480750b860aa40f5430191ca0284aff82ab0c2a0b441648eb911e2004c48283010fc200fc0d781eb10ea08c403e82a985522f5a43ac2ab035e004c2c38027022e076a180c90511ca028415595ff0b6a0b441648eb911e2004c14d8fcd0602241c43a816b20fe353c02281d303d60f4415486ac920f241c060850b035e4ea41e885a6920f00340228ee705090c0647280a105a20b2475c841b03fe08042c2907f068e2c6c1808cee920b239405082d1059223c4b0093931a9e1f8483f8fcd068e05ac55e8301174d240ec208ced2e912406478841b0dce1f94bd08e132e6d23c647882c9056e0b4416790c1220256ec80e48ffb0123bd247ec675043123ee60682ff181123e6c259411172123de2ee98d091e343e415a82cd059645dc90f95bb20a92286394872f2385129e0d28709094d11ce450847291db0d2c1a790ea91d71b1c44048e98696438a473c0130182237e28592f691b3098c48f8ba685530c7c154802691a3438c82482d5237522d6185830f1a99157e363855e91671d843b8867e915f2bdc5818da8914b36c41c48d7e91430d5c6f0489fa1ce45b416091f4912f5bf440483ca9023204444b489984124b7244bd5bf2361224668a8891272d1dd60af850689031dd43b38704815706e424040a78156029c0be42058cae081244ad31b091501ce8c580728993532405784c921c60afc8b44891abf259c2441c59b06552206315848a90ff4c74a43934a90db0d441a9909a90d743641a3907490cb0d14199919690bb05ac67c485387c230a2420c6d51e9d1d76492875d20f520c63628a748f6f132c6f543d180c2017410c439789662b2a18cc001072e20c43db427d80ae01dc02a858483cf444c13e833f03ce480a13ec10f007611244278109088e059413e835d06d20c64901428d8bae5b2a13ed113024e5abc2fa85b700b20a3413e8f6b10823dfc19f83b70df2480c3e585831d360f4400894750121210692294e9222520de1a197348b2b) (q (ReplayFast.packedGroup 6 0x105c00982ed05de17c438385a1051e09c413994e90bfa0eb42e18045004d17f639e87648b87419c98484ea8b435cc4a13857726f9135e213937d040239ea1d6d067022e048c27543a185960b2482f9059062618942ec864905960b2403a841705c2175c40d884f10b21ff43dd83a11f6a03bcb2f8001009e013482d903108ce17bcb7a82ef11fe05c482a828f0aee509a1d0c2cb059211a482d83591d9240c21acc5f1048e0a44b98942707424df2189c2b505920eb403a841705c20d64335865d0c26183ca329449265e5c5c104820100ba113caa291790bae206c42c881308763f64077831315fa33e41ca8165077645da21dc0130fc21f4420dc5a703b50d662ec80750026106c77c947506b24f6220dc2c9056a45e422782b505920eb4246917d0bae206c42787a708363f6407787392cbe33e42f8804b009e45ec233918102e245dc1478ea92e62509c21792ba88370ad4164846922f65a6c89e8247052217c4b9883c3284d0d6604c8303b14a17d4171c6b931350aa600985a080eb0c0c03a841b05520b8cab38613020604ac26b843b056e0b4486991290f5a028415591231c1607ac2e1849d223e0d64481443b85520b8cab386130c1e026426b867f0f3e613420d812b0206612c070830300ea3f1c889910b0576430c3d680a10556382c0f585c31202119c1ac9105221e42e428b804d0875135e154841b05c6040c3099567120a0aa417195670c26106c47d810285c70aa4070841b060601d4483823f2abe10b438082e32e76135c15b82d11f9a434caff8a7f051e42f4770804d227233d488c44d786060b8cb9d8075120e0aa411f842d0e02106c7e391130576430caff8a7f051e42e402684d71f8d0b8e03a8907055208fc21687012abe038420d83030bb23184171968f051e0adc7e090b5009a17f2483c41b060601d4bd0828f1216241c181890b22260aa4bd0841b1f8e01d414790b9009a135e07084d692170c0c15497a1297256ec20d82e3056e3f040708075218a5e8414795bb216a013447842e386060aa4a5c95bb00ea0a3c070841b1f8e42e486182e309f744141d5c04d006209b603687b10f761ff442c826d0b46233a154c54f0756183c3d080990cfe0eac30780990a9e1e842fd86130822106c1818013055210f4322882f091a166c34b876509f6113c15b8fc121a24354077872d15fd13ee8619111221243bc88685912596367a154d54503fa189415483011c590eae20d830300ea5d2414783ab09f6241e16889039f9a42f40269119225203bc478c0311d4113ee1d5974900ea0a3c20d83031f8e42e4889804d221603bc26bc65922090eaeba4861509f6026403a854f08ea180c306828f26d2104420d830300260eac21e844f09ae0adc85a8fc1009a03bc2fe87990a5a18fc3a1876509fd17f63248ee10b6a33d486a44d79f8e42e486180ef05c62c445878abb0966145c584910f091a393a20dc30300ea0a6420d82b705a20b3c15985fd09ae08fcaaf9567085a1c0453f8c613091135e181841b059e0acc2fe808b05a201d414c846908d623c44838b9101f6183cb04984b309a145c8998903224d106e03a829906063a5c2fe841b047e557cab3842d0e02318453f973b222657fc26b441b86063a5c2fe80750532106c47845fd80ea0a6418198412e9217f4aa2973b087a08043e7880892130adc16890d2920f1fdc04697a0920b191405e918f07f65cda47dc3030c8a02f48c788fb294644442b7984c920756ec18197a1283e12342e18901056e431c24e90c89203442424e9106887b10f415b82cf202d23c6046846906065e84b9385c311e20adc1679017204e408c3d688f9893a4092478c3032216407c88382b9093a430c3d6910890eb06440c180c88b6b441415b90c4875718941568809003a5d241d5968e860716d403a828f05320c0c47882cd05921ce4add92572006456c01780ef10e91ce615a82c9089e3f6407787388b6b01d418188f1082223e4add989d2bfe16d42d6862d0aee22ac30b48f980ea0c0c47882cd056a0b248c2844f11f208fcab3955f085a377c380942691f30ad416682c9230a4da4ba485fd2a8e3f6432280ef15fe460c57c856f15a523c616582cd05920eb483288090c4a176400e80a9055a0c04b4783ab2abe5d221d5c3ab073a026447843018bb2004c2fd87a10cf60c02478c4110f32220c95945fd807e5d24aa295470476504a258c23f02090c0e16682c900ea0c0c25885fd051e184c3fb80e10e7256ec801915b005e21d6026806d0f76216440d92448e730ad416487391fb117f603a830309620b3416498412f4203843078099309617f43d695bb24a2382c80192570cfe170c3cf849d309a4924233924524c2175c28b8cf88bfb19ac07082cd056a0b248c2844f1fb200bc2fe8739a27a31148bc45fd81c217e48bd848d086e45f2258c2b505920a64c20873909610c0e16582cd05920eb483288090c4a02a415685fd0206610418187f68bfb0b241d682990e7261021acc3691d990c0e33d8318855317c400988090c4a176400b80a9055a13fc949871907b1022601f8059011101d62fe807505520d6447888750c2652e4add91131f8e1eb488480e122162224336830308ce441c8828031086d23c643a82a90f5a01d42fe910906b21b9c47897a11c16442c08188890b8656ecc4e849d0cfe) (ReplayFast.packedGroup 6 0x1d4009910b0626444c15d90c301420d6432e867f0c261a1c234846b0ec21e7c0858019220a571453a85cf087a4f843f08091037a05942d3843a887b11ac8878469014200fc32e8687082e004c1768247094a14a407e808b29522084b38890086b3079c1ac90b90626444c03a82e108d24414b409106887703dc83d4359820a079c18991130576430c050910b0cda00fc03a84170026016417682ef004e11a42358247094a5714883910f2b0a14a407e94a9024259c488689012d9d0c66050862f272e57e4245431383ce442c0828075082e0b8400985d908d2441c246910904da42e4120865d05963be4a3288251c0d0b2eb8b829100b2105c00984a50412080421d426d89aa5a6a120c5d9020a00fc03a80130be2205c02c824705220c6412080d31df251d43838649016a1ce40d0424180b25cc404896012a460e7c6ef8282820b079cb9d85d904da01d406981050472040c2588241087a189420b8013011a11a423595c51f1a0c4c167902720460b2c32e93e1048e2094ac2939711f22082165c5d901a61894009864905960bec41c87630ed6199435c8742862757142ec80d30c4a105c009910b220a0c4c32e93e1048e2094ac2939712022082189d1070bb2189400986490e460b2c85c82fb1072014c2f486650afe1b8c35c83130d02445443085d32ccd0b2e20b82ef0be2135c9e642c9ae6e0fe41fd8c1a84db079c16582cf2042079c16582cf204e5cec2ec843d0c4a01d420b801305923ec4077803104da197433e85fb09fe1a043b286970b3640bc814901b0ba6044419e9723109e215408488b71c860fbc357426d8062079c16582cf00ea0b841ac9015009a09b21acc1e72e76176421e86250c920b2c1678075082e004c17682ef0be2205c26b83ad0b4240bc138828f0ba633e480e937d16565f0a164c1e72e76176416582cf087a189403a8417002611a423590232b8a0b2432e867d0c2617ec166882509fe4eb417680590562166c36c800f0f9e532c04842c983ce0b2c167902b204e5cec2ec843d0c4a01d4324835908aa213c263900f0082405417080131d92605c40084f110c640a4b4d8119204a1b44164857e88ab079c16582cf202a01d417097dc875b105c1d6444395fe0fec57843ad8bbe1ba42fe86488597079c80f910b01da0b2c85c807505c20eb427d8fc6875b079c03a82cb2172407c1708469220e4414764880110ae1af2166c5d90026197496e867d0c324bb2165c1e705963f1c16681e72216407c01580e92e7610f431285d9002617c427f8075220e5714027806d0f621eec3d388590626168cb9691048627441c22a82c912010b360f3910b203e0b2c7e3802b01d2119c882910f059a126c88882ff8b1a12f49538442859b079c233910f2e7610f431285d9002617c427f807505de105c9f582cd102e19241d685a109ae17f414797c3222a1b9487c42cd88ce19f430986970e4d0b2e148846903ce5cec21e86250bb2004c2f884ff03ce407c88580ed00ea571421e973b0592240457942c9815a2d941449396856b1e849f841e780ea0b2416682ff0626079c922915b01c20b842eb84f71c3a400a0f3c07506260b3416482b505fe46141659065248a079c80192570bae0bbc06980e10af6126c257846724c2206c93288510b1a12ea2bdc0e10af65d1c924457b8142119c930806501c2004c05d8cf9004e05c40b6921f215a0a3c08c872683cf175c17780d30142105c01f805901fa1a1c2c08121215a079c92e4313859a0b2415a82ff230a0b2c83280750626495c922915b05c2175c27b9003009a5d8a27bc46909ee4922189c01301420bb417784a52006105c92b924501de175c05094e92cbe33e4189804f07424924856846702da4982252c03f052201643f084a50121079ea7481e70696487a252c23109490e86050858503aa01842c043138182353c00890ad1efe0d2c19f921f2d8a480a17fc07500260c4c31283a10cba0bfc70385d90cfa15ec96e8619841216242fd84fe8af719f42ec80a11c0e19743128417002617c4412857b09fe14642c486d9025606bc060800d0c260a0a218d22106ae428a18cc2ed0142381c3128417002600fc02c802703660f64192811b09fe1ecc13a80fd01821dec048430b90a2127421842ff80ea0e8432e83130c4a0b2c164801305fe4f8497692dd2a960a9410482012a8a176433e83190b1213fc2f685ef26162d9430c8af3061632da17fc07507421974189862505960b2420b80130bb219f42f884ff0eca166c82982fe91f7045c44142ff85960b2417f45c38026170a1d0c0750742034c00985c307420c4c3128075082e004c17785d90be2192426b8617011a52e4139812b1c0e02849d188138176191c013832509fd1ff60508e0705de034c20b8013007e03f424481b30f6614a408d97992746377a39cc0990dfa626a2e1ce7b05f6191c04c857f0d66626a26bc65f0a65103e285877a875b1924b7a84ff0f32376a1d0c3130c4a0b2403a841700260e8470385d90c920eb4920840f0c4a1764324871500ea105c17785f106b216847ff8615051e09c4077937d162e484a1d6c3130742381c31285d90c9201d420b8013075a103e20786150c06026427f82fb0bfa08249d19873064a0c5c02284ea881f5cc426b87991cee103c41543ad86260e8470386250bb2192438a80a100ea)))) (q (q (ReplayFast.packedGroup 6 0xa41acc28b25ad0c36adc81de85a31784b4742cf95d20d6215cc2b905a20b3c82b42b789ae1922136c26d056e0b3c81a42e385c60c34c08430382e205ac85942e395860c3c5f242d382d642a2166c2650fea166c1ba87af09fd0ae682a82d3243d09b682a82b922ed09062f098d1011a079e771810283430a0c33a85290431041600c868680eb173c7b488ce809f082410081da805300a4136802900ea0b340274029809e068403a82e30be21814082865d2e2e19ac12081e71b6a00a47e39113220a442c077803126ae214443b84bf0982126c1d0890108ce443c2c69110805300a40d081e705a244a41208fcd01de013c03a865d0cfe1e541d78613020a02f42214029809e01d432e81a10cfe1e541d78db505c6184c2f88605020a5c5c335824103ce0c0c060802905923f1c8899105221603bc9ab885110ee12fc24d848f074318bc24583190aba0e82181c04f00ea19740d0867f0ec236d417185f10c0a0414b8b866b0482079c00980e10176222409583031f8e444c882910b00624d5c4288877097e126c1d0890100ca119c9f58aef004d0e863179397063261cc1ec430380ea0684027865d0cfe1e541d7861305910b8e0f38909087d05ee00980d302f61c1a15dc5212ae90686082804f00ea1974b8b8241082e004c2f886130c1e19f441786970eca05ec27580451a9e07540e9954707a20a0c2d383bb034105ee32e946502561624703404f809e05ec136c24103ce01d4170826d05a23f1c88290b9009a1964077910a84db44647e690bd075603bc894417b809e09040f3807505c205ec7e391052172442c07783aa82f7041403a804f02f618c40f3841700260adc17186251c0e170c104820105e209b40ed82bb0c061764b4782ff89fe4e8c2fe987309d50aeeb9898f11cee10143cc98ea84db170c0bd975f002619dc6a7417b81a6170a027c07504da034ca578241265603840f3817b05760c0c0278fc7222644142e7885d21f20a3c44983ad221d013e12080e103ce0b447e69119009e0eb4899404f83ce0b4407082411f9a119c88f804f11e10aee0bd807504da090408280b5017603840f3801305fe3f1c8859113220a00c49ab82bb0cda213c42890c310fa21dc25f849b074211b403293eb004e13bc08c8117221a588c87743a18936119c48084df06310bfe1688fcd223200c417f83a108da01949f5802709de046408b912f21ea59acb1143a185a2119c88f804f2cbe174c271913882f709b403a824101a604140958ef902f60be470380b5082e004c2ec85f1102e5a3c26b93cd07b209cc4094313851e4f3207bc16d1b1603dc42c80090f761cd2181c1e720fe0b4483d426d848209b40f3831305a23f3403a8417020a0adc86982ed06064b541d0907f005a44a40779119075a44cc233911f009e3a8217fd12909365714233913705fe44ca189c30304da04140f391130576430c96a81e704823f1c03a8417020a09b488982bb21860bb41d0907b0142442c07791050b9e217487c828f25a25cc411a93f30b1e1e7453f82b0860709b4120810503ce01d40068045017e0c0c15b82d12252434c7e6907f223203bc2f88313061a0eb48998467223e013cb2f85d3078657142e5913906321a3c9de43c3a25212b4891849d15e62b7c5a4828f080a4df45af43ad82da131c9a4800086b32d5456e431395ca0fe420283ed16a22de45a1937d02624aca181cfc72216441483d911301de173c467885d109e43e408485f1051e04c4141932121de0d7441b911484db041403a841702f65c5c13682ed06b203041d0831306050d660828045060609b4189c62500ea0bb40bd8417002617642f888172d1e0eb42d0874304e21e6427593091efa37ca181c1e720f6079c88582411f8e03bc03a817b220a09b431282ed082e004c2ec85f1102e5a3c1d685a1222a0a3c2e9885d21f109b6082807502f65c5c22782f9041208041368359018109b603a810502f60be41008a0d03ce16d4120804504da0adc7e080ef008a41cc05f90d1038a2b9456f84b329262b8a136c48d1f8e430c83d91112212131c427885510b622346868591120244349f584ef0a06443c0b6858d0a3505ee009817b0132187c1814241820a079c03a8013007e0c4c16882410cba5c5c343801904da4cbc9f092dd25aa0824100861308360242166c63d059909b632e9717007e1a1c20b801304da034ca3280fd0116528c09084692b8a0c6416591290cfe447c891846b0ec212748998a7510410b2e32e9717007e1a1c20b80130f6614a4123426d8cba0b2a120c105007e01d400982412ebe09b40698077306a009c0d9843c84db041403a82412ebe552c18982d1056e079c17082e3078644a485e843b08d21834301911f04da448c317939709160a2614493bc887b004cc1a82fb0ed605ec1ec83250afd10ee08280752ebe1f84b98941731d61004be543c380ea079c0828313056e0b44120975f007e0b8c3f08e070b8606bc1008359aa760c5a171c01321a60bdc0bd80990c3e1994171424186260b44082803f03ce01d420b801300b20d6406980fd011a022c23495c5048202843fe80272252447c090831922461274664830d173232dc235824726d244ccac283c31a32331a171c2e331490d6608280750026090405082ed05de1292120c31305a20adc0f3824121a50c4e082803f03ce) (q (ReplayFast.packedGroup 6 0x12748ee88590f76175c01e93e122a21eb4029806d08c101ae035861300ea17e4234812b1b6a519495d86050bf6090c9cb93bd06420f62121c06b0c2601d42fc89150cba5c5c0328467049e17ec70584650e4e02ec121407580ea184c48a826fa68206860148c5280eb5c9c30285fb051201ac48a80a105be19fc3ca80750c264d0401490e3115609943fa824f0bf619ac07084371f8603f407d8261020a248c13781a1038101d603a806b0c265194a50804b04c224549a080e1120a19644814075ae4e18142fd8075051359c4144939680eb0384335802905ae2464035826f09e646dc8dc8075236913ce7f28fe3123e3f82137c91501420b7cb938029048e022c23584f32b0a46f48db8921237101ae2e88613122a4d04137806b01c200a448d90b68ba301ac30989152682241403589190b9e118648a8613268200a433580e1120611ac12c889f0b1a38c2185c259120235ecac284610a5109be0358613122a4d04482806b0c2624549a080e1123a00a448a806b05822464335881b0c264d047eb80e110a221dc260802908d645ac2c6889e80d709bc48c8251122a385c05093e12c4a62743d689230c264d04014830b0ba24374233891527c2627445586132682173c46788590f7600c4309802901c242dc872804d10d201ac86c8165077517469f087ad0c264d04014866b01c210de86e90df00ea4382185c6130f5109be48c826f0616119c16b80290cd6038421b8b05236910de2e880e1229a4514467885110ee13042c6914e86174f843d680290cd60384017830b160a471421b91c6861745148a38075229109be48a891927c262741288e17014258943d6892304de119c014866b01c23f847f4881b10a221dc260858d1fd509be9f087ad005219ac070830b1fc23f947f1803d04de4d5a185cfcf1fa23f4c01e830b26ad248e70588ab122a184c014803f01fa03ec234808b08d601dc45984f314ea009c0d982190a520ee447091ad234e4694490c49d1041246648a8613268224623d4d34100523f0a30ec61d013612743d4969a923f12747b4881a923b0b04014913b12372c14482c0291209246601488ffa1c646ec16b91e6838323fc0e04917882a13fc1d6859b319901d624e8074922b040cb7e82d89227468486c82d7236124461b884f8921f2e4c5cb83911745243664e8ba5072633a2485c5252c09242682091b105b64682483cbf70052315c9c749059126473a481c0291a091b862f686e0920323841dc835a91ff0fe420283ed1b2d23e6846835723850b2e01490db22863f7c62291b481130b2c04448f180523bb415e8e8891cf00a486c82bd22c5239601490e3057a45a246cc3f307fe100462f48d1805223420a7c02911b2053c16a82c3217d053e014814e90b731f442d48d98052572245ac0292342410416a90d88c8318ec320852d05ed0b6601488e521b6410c16c91c0912700a4644487d8c3a29a2431d0e529d2472a430d0d929d2468a1adc02906b521765f68bd290b700a477695cb1c79095e0148256907300ec83a483786f6205c3b08771257920961128ae2902f0eb41bd4813875a532a400c61325ad1ff620880050eca13aa3e7c20f25a20bea3d9c8e7007e066a28dc51b076d1ec61d6837e8e730a6cb8c937a8e6b0e146c4471f871a0e4c69a443b8eca10ea38ec2352e55164646c8591072633fa2c8c591176d1996332829a8a0f02a415844cf899e141a38ccb970a2632e237cc71d0e321f62379c5d90b411ba634193208dbb183c1dd46db808a066a368c04b2cbd1b2e3c4877f1bfd1a1e2e985d718b644e2336c5db0eca1b02068c0d10b3d19962f886ac8c571d9434b84e88c3313b42728119314d17a6177829a8b3b033c2ce45cba986009a2e1cdfb0ade15a463645b58ee21d8c3824325864a009a2d1ceb710cd13e62098495092713e424945a18f5e19222c8c387175115ee38f97a28acb177cb47455d8bbe3b84324451bab0a19a204cc0991a29140e323863f075911ee23d8802863b08a418e44fba63a13aa27bc23303b113c63d6848e8977221459142f7875a125202ec41705ee0be402e84ba89df01741414105802e041226ad10321da0d0c83c41a181720682266c7930d1112f617080e3082e125417d83ad0bee0a0a25dc5830505129631084938e3213fa082c00d020911d66ed86db09fd11565e3838d1a69113e3658387176900562b48014888716f415842b99ae60ae46e1443fa9f24faa21ec69d024213340b1443b8d2e13aa181c3031f7e05bc80543eb8f260faa20dd3bd091d0f0eae29670875b1b7436c84fe824b2d1c09241b5836a15921d5c62b09290e8635f84fe86eb1bcc37c849485ff38b417b42e38c4a13fa169c67703b10b46054969685730e345f142ab880a2fa2136c17105a508561018215020d02663d6849280ff06040c48218805300a496b809900fe00a42ee952e813355f4014407f86ea00a403f84750bba0a5430986150dce109c214809903fa07fc10087610ebe0bec1be937b258e003c00882ab2eaa09b2155d721055e0f642de832a80ff0dd401485dd2dfa0a5430986030c2a026403f854f082e0aac17d82f7041208041079539032a0b8c16882b885c70b8cbe18b53072622d2168d5390132004c31282d105fe38b203fc0290bba01fa155c047268507ae05081eb0555030604f80c086eb) (ReplayFast.packedGroup 6 0x240e1ca98d68fcf1f9c66046598a26324a1c4cbd5071212cc32c48f991f2436a480c40507f235421cbcacd072e2b1247bd09306ae47a2455c20d09da3b04ad0489f8e7e53fc2e24897800a092a3f5c4150daa1eba184c3090fd522563c9874285ef105417b48219742208465f487d88d238ca43bc5b109611a763b8876b0d3a16fa439d2fd2d0908362db820c87132e646508389196d1a562d78648824b46a48d68db30d2a049425c84b71b35214e6338ae5096a31ba125d7b11d765ec43a6824a906f16fc257482f8afe0bea411d0450066423a410c39519c91ede86d94e923691ece8e4919b23d215f4849476d8afa435a39fc011275d1cce01490e520960b548de45c38b16170a38dc02f2c711c1e014889e84fb005c13e431b8c8e0c6a049c34301251b2e289887285eb12cc17a421b8442086a354c0130e0d04f6118813c8ce300a4a83462b802634ba30fc2990e65181e1f986708b2b00a4429457d80761652143c69b050d1536067873e849b00a4126453d8a7a181a174c5bd05d1150e01496e88a37004c2a142dd80520b72280c7870d9513d6111935c89931c6c3db44bd8f3220aa22fc013105d0f1625b945e82b7056c1e24087810e01f421bc013004d108e2b684f4843715f410d430f861e52f2140c3fb0a01095e11396a6837f105c3b6418380a64d8a0afc45f2b09025630f86a8800b060c029800f0026176433d860f0bf6001404a803f0fc20244aa3805700b20b241dc4095800a014c23485fb0c1e11ac0c1867b0cfa57ec0078013105e08141dd934f012a0abc28d8256812b10442358422800b014c234860f08d6060c33d867d001e004c002803f0fc21234048815f19da57941028059020a57fc2a786690f65001602984690bf611ac0c1867b0bb219f4afd800f00260254208934f264a07f40ff8201283e20bc1028681000a1ddc3b2859b106e091c96e82af037e095c4108029112e132421b939f0a9a00f41a68280837f23ac105409580a611a42fd860f08d6060c33d85d90cfa57ec0078013105e08140df84bd055e153c48b88e1012912f620b8423820a0244020862a837f57ec33e85d90cf6014c00985fb105e208c307800f16ca23ac0df82af084506fe20b8105097a1a5c0df482388d217ec3078013283e208cbcd8423922e108a3d9d1d522d6478c8ed861d2299153686f90b710ee438204ad0d92082468c8d291a922c6469c04a887c8617219c13d987283cb0d441a990a683231eb468a400f801e502a0c1c05300260c2c042807b09321ecc0c58191030607942a687e08f67225424c846b061601ec04296fd00a633b4c208c530026028496a85a70f65225624c830b00f6021402980130cba5c5c75282310b4e15320f1c02903c50c2eb7e846908d6183c4598053093200fc048801700aa01643f092dd2a2a551c278830a9107437c87090b721c621de30e90be83cb079406487670cfd21763d0942490b70294054817c8f3f1e7ca7047338e065482119d76904651c9e393873307ee0ff461e485186f6627c2944817902e093c1bb480b872a30323d4ccbd19c20e545cf47339a96100c62c472798e637141fa8d668cab627c32a47198d2e142236dcbc718022f6c42e8c0285732ce415c44d789ae1ae4240466b8d721c122e5c11f0431160e6528ce3192e33845f68cae88eb1e145b042a985524e12239c4e702423cd21f8c47509290c26093847285bf0fc418442cb8f2a1d12164c4150cfa18f441783ad0b360dfa154c76908e909fe30284fe8173225427f40b3816602e4013417b8e261252044c26504fe1fd42c140758f0a1ccca8693b680a7184c47b80530c8a014c044812b0cfa176416495670bf605ecadd82a905be014c16485d9011219f42fd817b2b76184c014866b01c245948dd80750bf20b2a044c08928ca09841648053007e559c009802900ee17ec234848d0dae02f405a882f0b96070236bd1652376450c8db861d23710b7e05e81c081130b2407e80532b7602249f04075891a46dc03a91b88593040c16f86db00a6053c31295670c261b5c16446dbae4a20ec01491bb00a6190c0a7862510b6004cc2d867d0cf617ec235846909fe58248de9727236e16243bb8821272e12748dc46d79bb25e6c6ea46d191b230d41fd8c428d0b0fb461a42bd9e723bc415e8e928ce30f841fc8c328b3b0f6c0d9888307ad08ce20a8529004e086408f837e82031e0ca1e40ff817a08cc99c80ff1e7a0404342859c89ef02f479e84f68cb32e7c65e83891949186e38c8cbc8ba333545d2851319c513ce2e380fe82bf057c53a93050dae20ba267c15b099d09a68d191a7235e46548d5826921b113a640590dc898333f486e44bf88260862230d163235245048d3861d234910de014904521ba0afc8b342df8c8a014a031c06302ae119212ec113024213a2028c25d268e16ac02840538c1e014a144c6db0c3501ae1a694e880a7184c48a9341005201ac874805308ce01ac01491cf23e2479c33580e11036214443b84c1048716348fa4075893a12fc3388d0c80a700a403591d72e4e00a40358613122a4d0487491e70c0a17ec33580e1239e206c4288877097e12748ee805300ea51949de831909a259c203ac02900d6184c48a934121d2175c070826129421b447f64053805201ac8f380e10cd6184c48a934121d2206c4288877097e))) (q (ReplayFast.packedGroup 6 0x5ce01489b9137a32f466f8ce307e6089c6208637108a210c688888711921d5c3a986510c9e193432983e9198e320c35386a12b8a1fbc225888f09ca130c0b943579f8a3ff41a083571fe223ec7dd44358b7e07e21ccc43506b50a060149315108623241fd82810b1a56f2185c609073235c442f88670b464bbc185966d0cc21be42ba47f38c7e20d2038d2bb2f3201c23e8d42f16f91f1e01483f3278111d631b8d110ea611d2339c0290c6e19ca3cdc65318551d7605896da8e7f40341a6834f1f9650d47de46efaf6a18dc377943506051a5601491ac8c3f0cdc86b458f8b1e0e14aea458f994e18dc655458780522e945d08b9f17322e5c31b822f0ca2308a2b9cced0fcd047e08f83da8aab3c848878349226910c621890f889130d3486d43b982360cb2179c02912250ade94a91a084fb16fc254425d98e22b9c25c8c748467338425c8afc831b31042128b0d1bf90496ae28a82824316f434a405580aa2f8a07ec61f01fa2dd425b8de281fb12cc25c8b5e81f714acac240b38bb217fc15b409189664c62040cf7d0eb901de39e873b05ed01665f0851117cd015e22d805a80ab2b0c25a8bde80830e5c25c8bf0800b04842ff846908d6010400281ff040603f40c68013001e1cfc3f085551e6a62cc6b681b8800b04840209341000a11a423580af1b32015437b86fd0d764c9402c801300ad016620b82110f46069c15997a1031a53a40408f0280af04842ff805503721bdc35d86f10c1200142d083ab091d0156090804108d6015403b8057016613b202bc411082a0ec42404055824201642358041007e004c00780910fc21e6c02b80550b1e62cc272931d04fa08cc240405988d6010401f824f2c2a016413080fb012209740138489013e0bcc2da412188d6010409080fd001e1f8400283b92e1e08d401f809100b2155439f8029040221ec1068a7f08d213b427385db105e20dc41895ff09b654441dd832d0fce0492090c0050772048207dc20901f61f421dcc411082e1054bd083b8824301042b980fb00ee001443d846b007e02d401381130242139a2b9c041000a21ec53f803f001e1cfc04887e10052161c208841507730ee42b9458788d211ac01f827d0b0e13b40d885db10623cd2059c0fb01fa02ca2b1c6c70ac51e6e00780410fe61f82376d3a32d1d189e2d59402871b098c645838d1725187e5bc8dff096a379a30ed09306aa47a22e5c91720e902ce08987c7002602ca08dc11b0b9515f68ec915322e218748ef4573882a238477f4555807e074c0ea8554897f42348da91c30afa465a258d73125ba6102119c3b10dea08ca1c4c7692e250d0e38a8682867f2e541c18b9685bf323416f8c968647177c3d7873b0c91093628982a116f9082e58c8691038f047c08d84bf0651064647690d921160d5c8d94183870a32a207cd08b23660d0c8ca40cf86a20cfc8cb40818ba20fdc30d4041a6ea2344235818300821244040801308d2033c3ce85ff264a08042578627037216d2067c041030602049ba84692b8a12440c88005041a11a400985b9095e08042134081830610440208491000a0c8cb92917f2ea208fc258875f0b0e033c43d8a7f0102122c2d8959d01f2082a0c1c0290712060c0e380d5107619e40408b2f008212442b99347049a11e42ff81b9136641ba2b9c38900821f9c8d896fd2b7d0e260c181c700821244002862308d2004c71985b90ec6198c2ec80ab041909362da887c838f00a424c81830ae635e441d80410922188c0e384690bb217fc0388389037226cc1264389800a20ec02084e530e6201c1c441c7a35a071c8d14573808212443f391ad2346071c8d893752b7d071e82095fb21b2206c42a889d079659c42a291af0b1a15cc0e391a08307126419180410922188c0099375093600140c184692b8a09842ad87e70bfe06e49ba849b000a060c23495c504c2156c3f385ff0bb212443118013090216d415b455ba34643648d2914110e6206a191c3230931136686c908b067e4652191c005112e227c2cc879b115505ee3cc817a830711a4ae2830480831244191804109b21e7411f84b1019e104441d97252df214dc37e86f50bfe0eac0c1848b0aee156c27243ab8c4e0eaa020c32309b2359426c85370646136444b86fd08d2010427644d9876e0c8c2088491000a21ec235846914fe1364b92883b0102506c11f84b110ee0984b7c80cf0916567408b95e9284e126226cc32308d60edcac284910e7e136402084771e69136639f800f064600142358a7f0922122c26c844d0b891366106841109da1264a0a847da6421e6439d868280831cfc02085c50122015423884ae86470ec41dd847d1076107c04080770c1211a436a832288fb11a41d8861f07761bf42488005002611f4ae284790fb2003c009888109d911f61e3824a864711f471995c52e3e16fc130802706460dfa23ec49107760ec441d841f010201dc37e8701082a11f400e80cf0dda1714c59447d8bfe182436a8027104623ac23e87d909b23c5a440c0410a520a1c272482391025c1c344403ba12247641aa91b6806f208c01d803720210b7e64e82df1815247e2568914923b14c448a48ed91da41d41a6909a9237438c48cd4e92391245e1aa90ea922b35549ac8b1d09662c8a487c33d06a643c2482cc97192212cc64c48e991d2424a3f3c90f0fce) (q (ReplayFast.packedGroup 6 0x1f9c038839302b61e649d38c1907fe04a402497510d7e27143c6823315fa084c5b68cdb190e1c4c2d98a7f05ed01261c987e7274e30641ff873f0aaa4d1c024826c82b7243463094050ddd03ee34a8071802a05cc334820d00e21f9c0c18d2b10be35c413d93cd2656092c0d3815b284e176c07d92d7121a318431b927d069a44a20d3cce107262e7a0c1c18317460e1c5ca41838726060a0b9c263192e145c5c94071a5ae0054334802900e205cc99185ed0be217bc6b8850509c24c2426c4173802a01c4334817310be35c413d94270e8d05ce00a80710cd21d1c96b94270bda17bc282930920cd056e7258ce481f7219c2d18d37065901d60ff93c280e33184a02807500e2339467484010c6e487a038c51717422e94351807080eb337c41e8ce300e318dc91f4015a5ae182430785ff005201c40d3807501f6325c4d18b93193208a400a86f102b614cc3258639120a31420add2d70c12183c00a86f70de232640d38029193a16840b9401599322e4c39885b502b6589c64784cd0d12327431b801503523254a1d8c9082b71cc44d1879d0e0a197c0ad863f210d056e4d1879d0e0a197c3678c991726327431b81a91922056c0dcc7df2265056e64c89a30c4610d42568aed16da31ea07dc07500e2069c2ff860f0c124b5c07d81e90daa627c12686f703721acc29986b90b72056a0dcc1a7005216841408b9f17422e5c5d283f30f8e30a42b784b903722df2140c029071e32fc0b98cc2849b01d403880ca83d3327c19f41b981fe2ae207dc07500e2032c35d807100ea032c378879d034e00a430786090b4203ec5d08ba502e718dc8f840fb834e1bc4304860f0f3a16842ff92d701f6627c0b9848704b105ce378989f034e1824307879d0b424b5c21786910fb2056e314825881f7163c899830306664a8c90840cba5ae155203ac69500e3183c96b807500e2032c64b8b932c4e144c0b88c931a5624147e494e92009032e01485ff0c1e182406586f701f624fc5cf8ba1172e0fccad98847117e02ac35d86b5174a05cc33940fb993e0e3c20a830b0c35032e014860f0e6216d40658b9f17422e5c1c183f32b662e5442184cd0d1223245d28587079a50ec5ce40cb8c1e327c0b8838f0c3632fc65e8d2b196e12cc802900900d63f22038c0750bfe183c30484110f3a032c64b89a317263264289817119261b4c055815b0e0a57dc2de87af061632740388c8b065618dc7fa835f1fa9032e3ce860901961aec38286d313661fcc32f40cb8f3a104403a85ff0c1e182496b80cb0d3e1bc42d080fb173e2e845d2824d037212cc2b88b98837318dc15087d081f7183c0b881b90a2607a418580fb19a107a62c783031f9a4a8c1998ff481f705c407d85d0837305c43078cdf19c603ee20086372005032e3ce87310b6a1c1434486cf0da626cc2e8865f0802032c5cf8ba102e619cc46188bb11522324a9283cd16fa35b45ce40cb870a32942898ca280eb183c30492d701961a7c37886f700ea325c64c86bb193a18dc1408c8f0822168488094e9244d01d606586bb062a01d4065869f0c1e03ec5d08b9705022e9207dc31500ea032c34f85ff0c1e144c07d89c1197e339c66881b92c92132466c40fb80ea0c54065869f00520d5c15e8cc303d233344e482290c12170407d42bd8dee1bc4307860925ae0bf4b4782bd0b410d5e30d82810ba1093631b893f0d3e2e6c35a81b902e650bc126431581961aec20880cb0dee1bc42ff860f0c124b5c2d0835713820c521abc41101961bc4304860f0dee168403a85ff25ae0bf44e48315873206e217ec63724761634916407581961a7c3078b9f19be0bf465e80750d76338a03ac22707e600a431b80750ea6344217ec0cb0d7610443078cdf173e032c37b86f10bfe18242d08ce30c6e3fec0b690a5247626ec27081b924660eac2af922b0a8e335a065c60f0c12032c3ce87050d9e1b4c4d9865f05fa2e7c5d08173062a1fcc5d24173897212cc55c817317310c5633988c3115254943e842fd81961e7438286d305fa196464b42fd8c12032c3ce87050da626cc32f87f325ae12042da873101961e74344835702d2182438286d31366197c367860f0ba20bf42898cd1062a12e42598af502e6331218ac673118622a4a92942f18210bf6065879d0e0a1b4c2e886091366197c36187310b6a1a2430792d719be329417e8673117a209c1b2831520cd0bf630782fd22fe092a17ec79d08f20bf4401417388f210d2065c4810b6a17fc3078609019624fc5c98b9f17422e5c3c883f3045e0fa45d281730a65032e2da80290c1e032c64b8c99191e144c0f48c9307923242065c5b50bfe182406587930e0a1b4c4d981738fe6135a065c0290bfe183c96b86e3002605cc114851301960e2c65f973d19ce334498a8071109222a43f1844b0936579cbbf8cd88937092c07f8485182e5dfc6238cd88897126c22c855a871716d439880fb0c36330c2008637079232dc259866f2b5e15bc65d9713181903ee307838b00520fcc0f483e90ba20f2466640cb8052183c0658cbf19ce334498a8d2b25de57b442484c319b222a43a895e7182e03fc12540cb8c1e0e2c01485530c3634ac07d8cb7089612cc47992231ff248bc06380cb19e9154e01483f303d20fa42e88d2b19990fa60149315108e22fc42188c90c6e19cc688858d0aa5) (ReplayFast.packedGroup 6 0x10ac6b1850519e505263b081488abf12cc56f455b901e0eca264c4c915811556a14846c8aa71a0ca13453bab0e4ac434c92f887a708641e983b88a6714a41bf43e5977a2f341f28bbe8a0b194c617430b86160ca4c6e87ca86170f6c2ce820931ba0c2a26bd309010113264878ac88943214c57184b718c9071e0e3832a8937169c9d4448984c62f041ca8d44890f33bc68983931755005630780148903104420b98411dfd005e00b969688f352c43ee4461845a2052225c53904790cd619a834f066e427a19ad0af066a481200ac61325ae005221ac5fb08bd0d961d694b0802b0a6c00a885d08c21f7421a864506ca00a48d044358536005442e84610fba204400a8479053608f40c48053002610d42254479a7fe0052230d4b10db217b422f88b2814b029440c444b9a9e028c247443f817e02dc2854435827e054c0ca4181830210be0648d4e87d3045c3b942ab85560fa45c142ab87f20aaa00ad391002910362a5867e87d30fec5c740158c1e005215ed1c323821ca48df4093a126466c04991e8802b184c00a41b7a02203ac8494015836e00543f385fb0cfa176433d8013264a07fc1648182836f184c3028499002a4cfc0d087e70f420ebcab84015857a19ec33e86130bf6005422f846700a633b41f481b7265e610482091a10586458a0dbce2d0b1208240db92dd10110fa66768053091a0fa4997984108c10fa671695bb1132162215ec61305790f36607840519990b4e10082d286cb0d9466183f319390f262a2889a871b30542028ce287170e341e4838b17c50f261c9838f1b850e86aa181de873316bc963433d867a0d5484e438d84c6352c1ca8bc687170e4460043858276074c02f802686cb10041fd8c8e86c7087c5654361845a088c55b435fa44653a487d43578ade128215bd0f929d2484a133c6b7074107a69e184ff0d8a1c620c1c183071905c60f49626804334e40b88020847b08f443c8266851302c4821423d84ce0adc11e819b002650d4144879f16fe318218ac8e723410c2e08d832a85fb00a448442b7856e3b0413342bd80520bcc8d091b126820b6c82042b7856e318433e859904cd0ade133937325ae0aa63f382f28513068416c82a103360bf405082390511099e00a82a127fa005413382b7057a0c54154819b06160d5a18ac2bd056e099c00a819b05520c541abc01306ae50d40a743578bb21894b47865f0f261c1419186830d710c5600a82a127fa0adc00a826727625cc4125819b05420bf4a1a830391ca46ea15ec015033650d415e8d15002a0a849fe801504ce0c0c185c19b00260c2c0098d4f0bfe18241b187b50ec602aa181c01505424ff4181430b846202dc1444303856e092c00a82bd033650d403942bd802a066c150831506050ade30782668553080c108819c84cf005415094af002a066c133830b027e0af4a1a814f284e4f7c2ec989705420d5a133c30b057a00540cd943505425124133885f029e4a7c1af426780a60adc15e801505425124c20830b03360aa409f826706bf0a84029867b06af12344019669067f15e423642a9802a0c2c33d867d0bb2055c99993c30406004c22f863d05510c2e15e8015033650d40d042bd802a0a849bf8251057a083418a830b18c24fbca1385b91c5a0bec2f6880929624e8c00e832a862b0944150819b299e4e8402280a10a150c2e00a819b05420c0a15ec251002a17ec30282bd082a055418586250cfa19ec27f859b102d0c2e00a819b0542014c181c2fd286a0b6215ec029002a014c0cd82a105fa0af415b82678fba46b47ee9041235203ac13342fd84a201140508e170a16161215ec053002a066c99982030462357424c86050bf60944312867d0cf613fc154c69705510adeb00801485430804a1f4281a52a0adc24491c2804346b4010909484f712bc06e94a084db1a0c27f424d875a0df2109d4e91f8506e62f88724835300a48e791b505b641120b8c17102de3ee20d3d8cd259904be086812e830b176c30b41738c5218b42ba415b8bf211b20a5c43f0bf1040635885a50d5501c631b87810fa901260149286802b01c402480150ae61a52038c049002a01c430285fb0fce1e84009866902e6060c42f86df25de219c32e84f9263901c60388049002a00a4029866915722e7c2b88b99096a46a207dc353243101c602480150ae61a5402485fb0c0a004c00a80710fce1e843348173030635c442f816125de219cbc998ed059a0eba038c04900e200540298669002605cc07d851702021e5431986450e89040641e805315f20d84302802908da116466380c70202219cb6191b28203338c3bf805315f260a46528583081a052cae68dd111b6237466b81fb1096069429d8c150e3a32f207dcafd19c212d42b88cca80e300a48d44049802a01c407d97b70092325c080937d0fcd04065c997b7121a18dc08095810aba06e2080c2630196302c31b80290202056c630928082b71cb40d48bf51922518c576410198c24982065c63704521e24014856f030a101408088a70ea63582024c01501f6069c3f3807100922e8c0ad93a716fa0ffc065958104260d2c8874213a1522df427086bf049a084c7e5912d2262445c879856b0062510a109c33304250936b3795f926e2497a109cff3240e57f49e6915482b7243420086370d46498c2ae92608093005407d81a70306))))) (q (q (q (ReplayFast.packedGroup 6 0x4cc3a1931d023a14b49e695e880ab03ec11a801303be562c0a1844d00aa06b4541845d08e21aca08fc0fb26e6007408f812526fa32745768c99192e53646054125a93600a4140411fa72603ee00e949b07761f9cb9891a1050214c4056d0d911ce0b54820848d2b76247c8d4401d8a62007202ac67503b9007600e805504d6353c26f80ad00aa00741358d4f0381036e1ff860707ce3122056d697101257e40924055823e505c00e80ad03aa02dc24681d3008a56e4318801300aa0ed420a84bb2b7609dc1318b0d074d015608f80ad091a00740e99459016e01140a4989b0c8e56e4093850f0c62004c06d8c7d2b76381c37684ad0e2a045c3a184df0a420e141bb8677010e1df402597030b0a2f5c0a38055122a0d7a02ac0fb0e520bac02a92212426486c87c8ff7242a485c352803d1cda12742a382571b5501561f98055056e121c6d684b7169d0ade2cc8d331b6d036e009955701b60adc256891506be2f5c294974e856f00a4167831481b7419c34295c111de036c6a040ad8026007415b84df028604ec05642b7803a0706adc814e815b02b4248411f803a070408f8121003a56e43188013085601140e980b703aa10ec15b82630a020e9c20881d5016e12340e9804500260ddc1c283d10bb209f448a802911ca1b5a1d3c2630702004c1da8029082a14a425d8219024e004c290813b074e036448a443b83aa074c0228c7d2b7612ec1ce92b1087512ee1da85290cee086215bc01d085602dc246811f024256e413b8411073a4ac426480b7091a011400983850bb209f415b4277876a075420a81d3008a004c294821906ee0e1433b82770fee220c32f86d706a615f20d6c1ad03b910ee7ca969688530fcc1f384011b2d0dde0a1813b004d047e00e811f038310acb5b98a6823f047c00e842b008a074c24680b7024256e4009813b004e09742ec86e9122a07041af425d8c4a1f6a0e0c01303824e4c5eb41c18a5209dcb8183770ed22daa056d397015a1eb4afc8b65004e1174ae2411f803a56e48338117023e629c215411f803a050c09095b920ce4ac408b8013085602dc043802704ee0a6a049c32b023e0ca200ec1c10c8e024c3cc87430e1e12f429084eb026610ec008801d2d6e4b1cb4b814e838304840e080930a4213ac261842904c610ec12e89150c9e00a407a848d2d6e136c2338cf684bb0974014909323ca07148dd443b846a0632214c39d09ae17849bd95b4856f03f42c380290802470a0e0c0930a4213ac0e0937d0852109c090875f03fa0adc215c4910793188c3ed42b7891a5adc60e425d987230f44428b8083834e9c11a8121031b076c0d581b109b504ce208989b0c5a1e6421d409381260ed41c0850f0026148427584c304ba00a40c689150e7e0adc771848d1a1621fc25686b12b7604cc3db8029038218743084133837a02fc05b8027021604cc36142b783be1c620c6c263031a12ec2158225178d097627585210052168c12e8ee3091a169212ec1df01ea09742c191bf097e46d48e1908d26961a8c1e440938a1e18c429084eb0e0a163401487271dc6123443f8093122a12b416795bb11ce0ada049d1a901264722393c7570e3303d432747058c6206f40ef8ee3091a079443f8029097e1ecc48a84ad059e56ec473458d80521c122c1c58307e65fb425c8adc8b070ffc1f98c58890f0fcc6e040ed81de03b47db42cf964a098c1c58b53090e1c641168653097230aa0e0c1c1059e1c9ca88858d0b051d5e437870501ea098c392818c8e634e5c0a746898c4a307ca8c46858fee0a0230ed3d70c4a307a1b0d0eb23860b54828422984520d82308c6070d0a34ea178c2f12f35063613184eb09da130c28785210856352c5e38d5b031a1ee4aec442b88562efc4428d4685bb51cc16e45058b6e1b64c664431862e15fc17c43a797861a2421883a7045a352a243c48704c510c62828cef0c3a352a0f2c1e50e6210c4308907a88630d241a3908083cb10c40f2910306aa41e23a8c0850e1903ee07d8f8306920d3488540fb9f0603ec87d473f80fa09dc0ae80668e5343fc90e44a5894a0f6a382c7290e091cc61a58345069a42ba19ac33515a91ca6394909b068e470a394c349069e4232243c487072a2e9a392cc35072a2e0238ccd4d072a2f22382d1a123660d5484546f988b6198c25446ef882a0db43d746d58daa412a374c0d90dbf16fc40146d582da3eca367cfeb01d641322e1c5c3076510ee21d84da8d97161c48a46c3a5d64372359c0d9095d1ac683a94e9211d11ee01380d908f519ce3398b508d570804969408d811a1a9e04580048d43139433084da8d132c8c55e86cb163d04962338124870b07541c246738b322d3a337c73b0e7a1ba2330cb4109d9197e8dd91e906a6438a32cc3ad06425ffc9d1464f987a2b5c25c8c3e89772c7c25d8abc8c9b1484507464b99d233842b78c188c67479483480e9200d18b6208814902f5046627684e502324e2230ec79b1a99174629c83ba86770cec06790d68b870eb42ad45a590fe0c222d1c61d2375167677087b107690f4e0e083d287ef0c5c17c43d3a2863f7cafe91b480370dac1b683d3003608621efcbd907be0fdc5ee4599896612e45a444d789ae13aa2c7c4b71b590e5e1cb8bef096e2ffa2c6c4b90b85161e07e86a31009160e25c96911a99036606c87588a0b) (q (ReplayFast.packedGroup 6 0xec3d683ff08020d4c24e8c6887531d1c070824900520e9e8e091b522862c147ef4355842633c416784c083d707ac0d7962484f309e46a5435386a644941aa907c86a70d4c1a890b0873302846f243718b8e0dfa1b5cddf2d1e08e20adc15b1b96101462e436986d2071a054c36b015208621b7c36f18960f8462a436f87da0fe46c743638e5a22848fc4033a3ea1cac8fb402b805600cc7dc42d185b20b440a7411982323062198c327065200441cc419f8d0e067a191c24901020c8a197c48d3136200a191d3d70c2108e600984a481a3004c2968894815302a41e784430771022e04585390026616c11c888927fa08540cb80c901a10c3635d8746860314940ab8198859315ac338427987f230f2115c7690ebe0c8a06dc0db0c2106fe9e98549102d056e1fd83f918f104368e794e921d1030610e8362812f043402f82c90c26183c00980c1012e1b740c3817f027e2cec2178498812f0ad430983af02b61e8459d86050bf60edc1b681bf0cae057c002809708d906fe27c83e8812f1e849f980970cfd043606082c900be184c307801304561b74272818b08da04e40a0818702fe184c1d985fb116604342ad87630bf209e42a883f70b3e02a40df422b8592017c309860f075e056c3d08613056a001433f83b7045611b2164c6130182137c29b85390026017c1dd87a10cfe18142dd805f07761e8408b93f3050f629c24c424991b20c32060c0c109d9056e130815a821b18142fd88b3076619fc98186570a9661cc143815b0ab50306060805f0a6e14e430983bb0f424b846da88b32c6e125424c848f01465c1a060c01300be181429b85390c260eec3d08db5116658dc24a854b09a213aa04dc10d23a1017e02f82990135017e04d861500bd02b64788f0281270ce4844405f8492017c2ae86b70492017c180855c80bf0924197809309da026c306860308da004c05685a9030e050409c863f074e09dcc4d805f0f8a050c06084868127092404d828f0c1a0b241d183a902425a3c28d87f71b7a004c04983d702ca16a41e9432f849214e400e43098612064a186c9010da10c0604d80130c7e09da167ccf12cbd0b2612480ad0135099633997950972163a124c6130135033e84680cf21b5052e0a591cc8427084c7f041938326437484796ff2331064ea74847b21d5052ea7490e68137052c04d86fd0e060992086d4e921d5026e0a580130dfa1bd4380809b03e21d0a04dc60f0bb21f6c09085a12d1e188c3f58411082e104c3fa87a30a9e09242198f1f1c363bb4787804d1afa00c404d884f10b21e943fd810b065e3bf4086830d1cba56e4744414b8592064c0a5873d0e76154c23e841507650b3631f826683270b340028193031613b2166c14b0aaa14e40a5801c859331840a5c67b029508ae3b88ded06fe05742f9414b8296004c1648ee104550b262fd82cf0766548c1db414b82960b34132c4ed03d3062c002414b859a11b433d85fb0bb2099400982b507660554164867b0cfa17ec2ec81e91222052a166c53904cb004c2ec85fb0cfa19ec1db826503d205841644265876e0eec33d85fb0bb255140ff82c90776551410081fd0cfa4fcc1db867b0bf61764009837109fe0bdc18086c70296507c166826b066107a62ec826506de0dc43fa84ff03d2119c3bb437184ca1fd431287af06e206e2243cf57092111f6208847d18c111eea74876d20e911c6b798b8286cb2f445ef41f783ee0d92232d00920da03a48f44461a1c646ec1a890928457177c37e94150cfa19ec346866d05ee10441d940f1845657bc078445d97122e145c6445b8e4a098a226c0e92025025e04b85f281db18cc07686ce83ef07dc409443d90b6167a21dc45b106d10ae0f2968d20cd0b3e20a82ce835b06b445241498f020522211c5370f810f9e0148460863b0e4c18e43a78d8a2ee21b0c7970e850d7e009882e861b175438d42f180261c5a06ec0dd1e2105ee208817a80931e1402442eb8c520bc2171c25105c50b7e107843c8593004c16442d5802634fa167c7950c810b363d087fc856f15b425341f784a60b320a4c4b71161047e110842280eb00a40fb401d823e104400e801309ca198415b863f0c8e1e640a4989b02f610b434b807509b50ade0568c60823f00740568005077608f208cccdb0ad63382056c01d015a04640568ee3061902b6056801d0c3202b400e8013023e104415b411f816e004c08f83b5082a0ade05b80bf09da19841c2808708d9047e00984ed0cc20ddc043846d00ca0a6a056c4910c46007400980ad082213942ec82770fb604cc08f40ad815a0ed414784910026188c2ec82770fb6196439840ad8922188c00e80ad1d821f6a13bc5d91189095e3338143828611ea08fc7990d2d02b6014828104c61edc05687330dca047a03ac07509fd07060f292b120cd06b61ca8ae0828711743594133b1366292092c853094212e4429855f0941017ec4d852d0e861d9c02f847b08c9047e0148360823b377c09086a881f70ae459b84b9115d0156235829a803b03ec9b4811d00aa5adcc53801d091a03eca4d850f0c621484275887f0266020409084db290e0b7a08ec01d023e03ec2088095282e1f6a02ac055003a047c07d841100261484248811d04d63184323989b02921e640bd874315061c3c02b9569095d04761db801309d6318432384bd0f32) (ReplayFast.packedGroup 6 0x182c0554417815a08c447e44158a721f2212fc56f04bd104e29186d301cd1046056868286cb1cf47f68fdf05ae0b6c7e196631f650626056818880af015c36f42c3815a176437b86f10c021ebc35c85a0810357143d6808084f7196cae2827a850b0a2c9e6421f80524232108c0450931080e0588c16835b55f406984f10341065e0d6836517e5065610f8b7108e102b601480ad0826105c7818eed2a32385c78d82db1c7902b614280ad00523c0c72e81971dfe0d1c10884130406105cb7e8e1b032a05ac24140ad853a02b2142c029050a3c0c1618e3c832f0a540cb43b181162f5a0cbc21104061054208956d2dfa0ec41d98703032d069e2f881a6894305acb2e40eba09e03ac8f340e981d203bc835449d80a6022c5d0446588ca03ac0779050890f3f7c0b691bc87874e5c3d684d30785003e353800e89072ef414f8ba68903468414090db10ca0d2cb37908c88fb13fc29687af0e8911ee0b58000806300c4434405b8026016a22fc08d0ae1110e1428580859f147c16740c184460302219c08d0a990ea602983a888635b0c2ce42df84220b7a059c60f01650e1602283848197145c065442f802610c2214c285085d01de2ef807683f311dc0fc441f8d76421a156c2ad05621f3c05243e58c1a23121f0c533076d0f7e28f934a843f087410f822115850ea612e83a900950f567038d26875302342b2873d0e760ea42ef862504a231f434184ff0d7208342fe86910d1252e4b3185e88753177cb47955f0e7a1cec37e85df011618941288c7d0cde1a0c14784ff29721a4434580b501760dd629983b486df034c1af4363853e0fb48004333868a53a203ac78100e90c8e11887bc857b4c6c24142578052426a0e0c333075106061ef83e4815b00a4056415d841e0dec2774097812e051602296b7050a06040a2409789c604fc04b87470c8a070204bc28503aa074c00980b706ee0f44aaa856109c6057404b801482bb04fc271815d038314dc00e415da9fe0754aaa84e309be143c3a7848f0a6e057418c81a082bb0a140ea81d3002602dc1bb83d10ac204fc02280670286095c0ae8763005262740e0853b06de1a7430683231a9e4fcc1dd4033857a0d8c019436faf765ecc2c8836f16da1b6c38f873486df098c5b68454809b450c7ef804d1fbe47048da81758b9e05d21b3ca0d011e21c42bc432590163062191d1a1236646c46d9872b19690bae1b3808b16c62c2c2888b5a85670a640024285815e38943d182852afa0acc0148f1f11c63bf2142d53f0052385c05642778ef21d8c3b8867b0de50856069836e83af5b9428381d683cf10a40f38214848f08c400981db03be4e0c04f81ab007e1c3210acd5107c2350a0f3c3ef07f634ea0e0c1af0a760f52040c4a905d612aa025c08d020607043b1848d03f202d43cc87970116023400980ff10de1e4c2ec863100a604ac02593ef0c2e15540148e0d0bde143c404939b01021b5a025c08d03821d8c009863f0ebe180c13b803b03ce02ec05a82e70256004c14d8323009656ecb4b8273064a0f62025c0e128ea0a14025802906e90706219808d0c7e107c00980ff074e091c2368537042a110c387871504ee4d0404583b72ea2070401486110f6d110e029855300761ce210ac08d0429091e1d380bb011a004c07f808b08ce091a20fc63f0bb2023404580530206222405e8443083e093422f85552abe174222fc5370c31107e20f887a888700ecc71824c886715043a143759a16084c67e965f21b9091e46984ec840b557c1dd401b8b36006a03ac6530c6e01d20fbc61300a6017c10285fb0cfa19ec2ec801303ed081610285fb00a619f433d814b047a0014123863d08be2174258984104121624976420580a6017c10285fb0c1e0dd433e867b047a5bf42348005048e217422f86970fba43648d291a3235a45048d588f5103508162fd867d0cf61764009814b03ef08f4002820503ed0fde100820f033106e6955801703710dd63078613082a104402983b3082210543ee8480805f175401796608313177c6de98a506ea15720c0c189011606020dfc155037d0ea6014919e831f05b40c7400f90ea003a149c29300750e9647c886d0b950e7604580bd073903ce18880f307490cf619e8ad9214d016e32d84590952360c30285fb00b5073e37c845f091d071e0f680e5039d006e00d81c684db1e542ed873b0c7619ec2fe826c839b0ea40e643e3a35e422c82091a3232a23048d940d9899e0efc06c43d78c2a0f4e002823c839b149c22c81cd0d5612ba1d4c4590ec61dc42938b66874f022ca5c839d800a040a0f0c00503c10dbe0458005020d0d561aa878d304d0d5666f878719c10d4e04a87da868716d4c4b43298f2620b431f866a8647022c0f290672c065a720f4c29903d10b3e265874925a61da4c074239892a0db43e5419389fe0d0cb72414b80a6017a01dc103051e00ec022808b017a5a74c5386612ada038423380291a160d543f882cf09d102061f18c2701220dba01dc03b29721764147829500a602f4099812b1c1a56ec301823906460e74aaf8121065202040148d0b03261edc0a581c50d610c8e27d80810646067e01487b6807752e4009828f0176180c01d819f262e16c42368d1b263d067e05e83a8807702f414a828f08ce0ea4aaf82e52656067c05e80e10052068447f83a706aa))) (q (ReplayFast.packedGroup 6 0x7dc32e800321b246c41609163102208f400980a92e2e020a001c65d0c2608f408281b704d2094c3d0876103ee014c009826d0be237d400182d901520682136c60f08f109a630983d284a707dc981423984120b4a0fdc73d0925077e014908a83bb08d43c741d3974a0e5466141cb8c1e0e0438e86130fcd070e0fb814b04f506fe29c8192836f5bf411e419384760554b64418da82a176c3ca826d081903ae01491f9058245c2074c0e901d503be0db80ef0899034e0c88860815302843f0401b8bb6006c34882530e22557c04586bb07ca0eea00dc08b2abe02a43c98691252e0dbc00d84f102f902a63a2801b803607f434882530e7a1cec1d483db0b7208e200dc0530d22034c054873d0e760ea400d830b06da1bbc2f5849281531a44069817d0f5a02a40d68496815302a4105417d83424dec48340d386de034c1b4401b84a616fc06a801a81c72e345c18391170101e60e1909280ef2454402839104c9017617080e30afd013ea0b805d00ee024c002804f02fa08f2027d41700ba01dc04986ff009e01e415486bb00b904f621f8198812704fc29c8246809f1f9402f8093027a08c402e85df00f201dca0b813f0d6e1aec180955520c2013c9da818d091a1dec1dc803f1c0e00a42178269037e1f72049c093027905f635d83ba827b01dc02e801301ae01dc00284d1047a1bec02e40d78e761cf413684c0811341d484c82d7043d01e603b958100b901de02e80d700ee54fc168407780ba035c2ef87e5002601e40ef92a1029e189409e869125460b8c03b83ad0bea022209ec0d700ba1cec39e80132b621a2409e85b3092504f631285df0ee21a2c13a82e280f3017406b87e5282e54040be8079027a00a400986450606017c18a82c301f504f602e813d01ae1f94022817d2aae59bc0098503016e017c428413d827a017406b87e50026140c05b80bf00be1954173831a827b04f402e80d700f205f4aab80290fca004ca0b95010606064c0e586392c4201fc48a41cb81f6017c18a41938c7e177c39d873d002612fc24983f1105a1b8209ec64501ad01e609e83a3027e01e209ec17d2aae004c0e581d3032609cc09e8079a76a41840278078827b10fc09e41d3839608c404793b503a613220e5c4d101ad064ec1a874b041e04f4027417d80ba035c2ef873d0026381c31295b10d22064a02ccc3100b2144c28b8db88087010c3f64137808607ea06bc05d0d6e1afc06b96630741035e00981a1118a0346317848e819f0f4414d403d805255ca01cc0391072437201cc03d0072423a049c13f03bd01fe067833b012641d202ec7470c8a034406b874702fa13ec06887e501ae505c3fb807f1a16017203fc74701ae03440be813706fa01fca0b81dd1dc60cc40e5961707c50b462f0937b03bd077606b87e5282e19143fb413781a2035c3a3813702fb555cadd81de826f03443a385e106fa3b8cabd970b002213ac98e886706f6205c36c86231aee136a068c7470fca04dc03f813f01a104de309807e81af04dc06b8746826f04dc1188013035e555c152882b03b64a342d340d782fa626c06b41cb84620764b85820900f24ee206bc13706fa01fc00982ff05f209cc10780d7011e126a0bec137046218947039398826f01fc09b817d0a7a4bfa0bec645026f01fc3f2874701a3185400e40a5a126472404ec45321c501fec4d837d00521d1c05294350fca004ca80828102e201fc91e8045013a19140be9697062a0c0c0688915026e050a0bec0452b62555c08b83172b7505c60e981af05a101fe1be80a50fca05c411e809706fa02940b8823d31361d1ca1a941700fe22d20b8c17d000901fe03f81dd03fe05c43f381cb0a8213321bec7e500be1d1a197c71507d1022602f837c80bb06f41844017811217dc141801700b902963a384a7014a0346a0b87e70fca183c06840a58e8e526c118832f0149129e3a3949b094e08c426a80a5ae16053c9fd8625014a0ac226ac32f094d0c560148314865f1d1ca4d8029074a1f9400995010c8a10fc027832f0ef624541ea8302894f1d1ca4d8029074a1f94a0b950103be1914027832f3136245418191a91c0e0eec38a84a681a3176400e85ff01a113463f2805e834f19742828d1f002905760ae82f9034d12c62ed84b109fd0b3e009838481cf0b3c3b0875f01cd010e01480428107021403d85a711bd01e6009808300f2105a13dc46704f6133e2358014820f06b4083435facc6040a1a0c0291b9109d613a835e825313542f38341101902b6094821e801f02b400742ad815a0ab223ec0ad08f9029e05680a6814b02b40524353815a0d4a136c0ad04d9064e0568192847302b411c40a9815a02a200dc0ad003513260568664887b02b421e44c1815a154a1c2c0ad07090c2e056830a87d302b41f443b9815a0ee20b9c0ad02e5046e056811a845702b411543ab815a0eaa059c0ad016511ce056847287e302b41f8407f815a01fa25fc0ad0bf90f4605683d0819302b406444bb815a1a5a258c0ad0ec912be05686ac812b02b404a417d815a05f2256c0ad0b3512ae0568560894f02b42bb44a5815a15d224ac0ad0a3104560568114822702b40894493815a125210cc0ad0431120e04693ca8593069416440e781ce132c69142ef815a0bbc39b41e1811602f40f0435fa56a0d7a18dc0ad063511c63b484928157) (q (ReplayFast.packedGroup 6 0x1261ff8262803f03c406f8ce500a62bf408984b51996007c660822f0b16012442480c300b60bc4454866919b615a40bb411381be33940298afd03e6007c660822f0052013c674804907f6212478a8c290f8615a42878cdb047a0bc40fd40df8052162c3f282330005007e2c5801f04162bf411984b519ca02fe66587a10381007e00f811f19c9007e07882350c6e007c64381e115fa08b408980bf291a06bc0a340bf845a18dc4e280af017e02dc21f81491996037c2078219028f32cc0d883ef2b5e336a089c01f190e078457e822d046a27140a380af017e0524665866701be050c08981ab03b5051e5d1801f190e078457e878d046a162c4e2821b0ad2550466d8239036208640ec94f3028e049c16a942f07020edc21081610cd1086e6168262803f18dc45c8cb3035e007cb018afc803f007c05795408017002c660420b80a633942599451199507ee0349379199507ce0298afd023e030c1dd411f80a62bf43d08029023e000a0e6d39119c103c60278ce8818700a44e28153046204fc29c85a9033201a4042807b056a0e0420b83231982030c057879101e1047e25a81c1199503960298afd083a0ff478a93c1096a0394665811f00b6334a0e3cce100a62bf40b38ce907fa3c549e084b51996196c23b92b90952082422c8669077e18aa0b3c6450e260b2a0a6c16719d230640e385350299071ea4a8166829b339481680031982549c42487e317460ff4110949515fa12dc66581cd2802334c66d814d0ada071c10d416799ca33a46608c1907fa3384325936715fa022c0b38c87060e4f0478a81f18a1e19a4259845f1995059e6728c19198233a4670936715fa022c32583fd00524f0478a8669096641c46654137915213d4a92883f0fc6087462381a52922059c24f813683d31014111856f0c6e0d043a98f5a820f041c08141c38b7e38ca0e0c61303864b820cbc34b031f0d1410f418d95b6240c5e483911809058e5c6838f18b904b63ff81c10c3e43aa094c1f1083d043e2fd827e82030af479a40a5847e4caca5c888902565d4439c876106f612ba04ec2b9032e12cc457407987126162035c23703b501469a09663052500f638594bb098900c60148002804709546be400d903e0fda001c06b212601e48f1800d000605940b78005053246a2001c06b2392008c00191a911d253aa001c02321c60034009800323d201ac8e490930dfa0a64146919b103a46ec06b803c80475bf4006c07923c601ac8498fe702da4724006820b000647a4ac0800d80f2478c03590931fce05b48e4800323d2438cafe828d2296466c00691a911d253a2006c691049e176c37e828f031a4f32001c06b014a5bf48e4807923c63f9c6be88590f76000c8a58031255e46a2001c07923c63f9c6be8855111a22dc42c88330bba01ac849816d0046466c2e9828b267e4d1c0288103001a04c422b91a90336000c1ae86e5069e2af45e4839b020214749b3818e80d702748f4810f1fce01ac03c91e3239235f442c87bb2ada46a401881f2821f5bf4035409daa7e01ae87191c9013a07a4a74806b013a438c8e48fe723760ce48cd81172d1620748a5804f2bfa0594c5388d0813b46a4871891b068a46ea035c06b00f21392017c5d5069a1b94b16802e80d723fc03584e10252012c02f406ba392438c8d4806b09c247a203cc09d2126137c03c409d88d63f9c04e816b23524abc8718127021e23dc48d410f89ba01e204ec07909ba11ac7f3802d23d2027442c87bb08ce058a04ed723239101e62358fe723c202748f484e3212647248f2802d021e09a42f181fb235205ac13687cd212604b499f807884db11ac7f3809d23d2138c84981fb235205ac13491c904170a2c10541fb813a47a4134829503f509a604e91e909c609a204ec09d04da1a7c32f90e31ca2472204ec69f013a1d3c849426d8ff2215c2358fe71afa47220f9c1f3229507ee2f1933f03f5058e0b18fe684d3438c230891884ab21643dd8030841757f48a541fb9d16040c02f8498813b47a423591c903f64abc04e41fba39247840878fe7094246a20b1d65123a5055639d81fa814f029c2cf412980be02340298129031200ea094c05306a5046e09283f904c9034e1a4834704ad0106020839680c30184400815480c34b440308129051606da030c06125a2082c2ec80d30df60a1408d40d386b2058c968802901a5082e23583590416119c040888900c24b44014891d2351082e968835a82c707cc0aad2d10253018408dc02910c1018612a92d102520a2c10381ff0522046c0aa84c902a2018412783270a72155c152836708d9046e03081ff041e095408d837302c64b44094828b040e0a44195861304d2185444482e902360cac34c8327041600741ed8443102109a623381ff041e046c6c1832a84ab04a412a828b25a222d212ac12905160184968820f03fe0954221831484ab04a414592d104e504a696b92d1025200a486c412984aa17c4030828306e64b441368269025109b62f8825500c20a0c1b992d104da09ce01484d884d317c46fa8483286a0184141837325a209a2136c06129424b4410785f109c6176c001861705de1ad402e82f884d300a411e84e30ffd01e603c904884a7055c292952c83830d340e041058a1a3b0429a83c703ee0484a0a801c810700a47ee40038c2606dc029802904d2) (ReplayFast.packedGroup 6 0xff405f8cdf0ade04a40058069002604f4287851119a2055c0a48f1501b2092a0a4c129001602fc66f851119a232fc03c80cd19ce01a418281491d3a097a0a4d071049504f603c80cd19ce32fc05f8cdf0ade04a400597df193101e660b81290016326403c813d07260e1c5d08ca7027e06fa09ec079019a339c64c84010252002c35180bf19be01a457d822d027a2e8428b831d0ad2336409b844f1766329c3268cd0826f02fc66f8069026d04f603c80cd19ce32642008c170252002c0348afb017e337c116813f027a33642b489df0a1e064c0ee8ca717da32c209ec0790252002c0668ce719321a8c60b806915f602fc66f822d0362094c6688bb3026f092c09e876e80f303346738c990252002c3518c17017e337c65f813707221b245d0964919a201e466c41378252002c65f8395017e337c28b8165019a339c0348afb19320eec5bb86950a423342098c403193104a6094803080eb15bc03a4129819a339c05f8cdf00d2092c094876f19b215a40148137237d04a601480cd19ce01a457d80bf19be08b43188129026233642b48137292e32fc3ce823500be4c9209bcce708023262098c631025203346b686090c9104a601480bf19be0334673878300d22bec1168c17040615bc3ea95ab1ad2336466494891961033600980cd01db14dc09485ff00be0ca2066c0ed17423264a918cbf01da2e840278c1707ea02fc66f8131109a21243e187e300d2013c60b80bf19be2bec00982030eba033466c8755199103b6bda806902ca013c57d8203182e02fc66f800b0a2e326424283ff01da052c34a40ed817e337c009806902ca013c60b800b2eea3364242851706aa2bec11683bb02921e646588567034633240e4933731c102fea6d80bf026e334205fcce701da02fc28f8cd92e1e15b460b41378a6a2e849b483c7001632fc673806915f614545bb8c9881db04dc9b48cbf078e002c3c5806915f603b405785351742074464c4137a9fe305a076c535000a03b2034c069026e32fa0a5c5370a42002cbda8d3319a104de11f808b000a03fe025810680d300a4a4a87e5182e337c07f806919ce0ff4414406999be03fc3f28c170832022c09b95b327822114424856b0fae1f8c66c814b104201a20a5c013084501a63f28c170ad6336407f8791083212740458c99090a0eec5758b4b03be1a5403480af09be3cf496c4137982e0fd464c40ff893a143c28b800b093a059401483d3029633441c08d7919be4c54424852b08be33246bc8cdf0096022c0028409093a004c07f8129182e339c37e83fd2efe04dc66c414b8702052c42287d70116001424e8d7919be05e409384f70909052e24e8227084a4c543c28cdf29de339a098c38107220e0c0058841194d044e2d685bd0c4609f204ad2af0296184c02982d903420344aff96e50cba183c3e783af02260f3c04a82ed02620eec10c82312cd102560d082d901a2004c04a810e8227068416c80d12dca134caff865d0142014c6da867f07b24a740d98d5d091e122c1e1845908ce3cd2068c0d10341025600986130b6e16f42d795ff2dca4b7430780e5041208041ec954506420eca02fc05f0097004c0b0808b00a6012c37e818902ce006caaf83b502c2023431f84f30225012e0b0808d00a600ec04a804b0fb5059e0b0808b040905860b0804b02c21cf439d841100260b320b0c053011a17640b0812b06d5058613b80530fb605841208053024210ac37381e7033d058631085bd094a56820a6c63f2aa5015e02b88368293017c63540d988b2036433c4133879204cc254414788aa098a099c0130b7216bc09940d381a60cd209ec05f0c62004c3aa928308ee4a44a1d9489039e339c6428cb1285e0a7c3a08c16823f022c0c3817f0851046609f8231002604f2089c28f0c1a1ec2078c28f0e060dd2075c01306ed02f600980eb027e0acc05e40eb816e0e1205ec46d017a025a03fc07f103a0e92073c0eb21d503963af847081a7034c19e405b8b56016a06fc6bb07d5037695781b68187177414240bf8a3e039a048cd0b0611018e0ff82de80b716dc21d404984a210f200fc23b00c60672005c00b19c24da40058ce129fe007c0058ce129b6053200fc1cd0017007c005802900b63304024814c80eb0f9ca9281ed0fd2228a02dc00b19d2007c60c802900b633940298afd016256ac05f405b801633a400f8c19080a1e0c2c5864b044607a431b8233096608fc6658433042a023406a911b0732321c05780bb00ea11146598cdb03f211dc2bd80dd0b91012600f858b0016192c6748c1901ca071c66d400b8016162c02d835519ca007c60c82230052012408c94871ba252242378ccb0966030c57e808b0cd202442cb8631115a31ac42594811981030e01480b1078a512c153404980b6339400f8c1901862bf4024946a8187162c02d835519ca007c60c82230116030c45687d303e2164a061c84b2902557c660400b803e306465983ed0052016c6728223138a037c66095b30186212457e883f011a03c43aa8ccb096619442ca800b0a1e0e0411e40f1803e30642c58cdb02320b242ac80af08de124206fccb300b6339400f8c190b1627143cc8031046612cc11f8ccb042a02342b38c872236336c05783628187016c67284b90622000a02dc05315fa007c60c80b10052519c66582a70f7e4cd40b38cdb0eba)))) (q (q (ReplayFast.packedGroup 6 0x2b437380cb292a00c404580530c2a0272066c6150159032e02580e105e502b602580cd011a08f40398747015a1f94a4a803100a6002c1c684b3079902b61ce80cd01f2023411e80730e8e03dc05680ca81f3023411e97510ec607ba07bc08d02064d0402582f2819b0e9c0468029047a01cc9a082810f6d02160428cdd06ae335a065d4950116014c0ad87a91042033415580cb03a503c60148fde81cb01cc1e940c9816e091406440e380be4df2070c5dd26f60e9a056c0ad049103662eb80f681af035c118813f002611ac0a9819881af184c00240d1802606d4a4c9668819b0c945be407f802e1784ada40618362104c23f81ff29e5005e0fb853900be19f431e8013021e19ec25681f700e6184c0148643099e17ec400812d1a1612ec307846b002e1da407281b90ae6018200bc613005219f433d863d0c86004c02f849505ee005c0c183bd232a3f748d191ab119e4f2403f40c1a3ae5a148a840b9894a0612056c0ad210d02ae33385e48077004401d40a58d6e048204fc63719c502162a28d8d06ae15ac60d407f8222085a03cc3c52b1a4d6a030c06106f1019e07c834f066e422202dc45b01c60e4c0b140598182377a026c6010dee0044039825102e602aa00dc3ab092d0046039805927021bf4008804f2829004603385db0dfa1b0400d808b2cd25adc8c980110bb61bf404a83130026059402f95230052123c0fa800302360132008c0110402016403985db2702004c02b40118bb6016400d801300e601e40088085077e242c9c1805b020101e602c85db0dfa0254189801b002601cc03380791cc6185c53f940526c24f7c3aa84e72696170a03cc01300e6176c103820f02a2055c28580a31006198c0804067a55e017c16c40598bb61bf404a83130036004c02f818b02fe061c09f814100b2207c03381150b3e027c24c4059803604fc08f84e1255e017c44884968037006c02f807303c61bf403985db052a55b4b0d809500b20edc00883130c2e625c53f940502be17b40bd8f3480b30a541dd401b80261bf402f807f05660eec14786030036029402c8267030200a4026405980fe006c05286fd07760a3c30983b5056601e402f80731dc2053476098b5167e37b41bf84a300b211743e783f505d60132052c6fd07760a5402f80d10199006e37e807f07760a3c14a83b50566004c03c80a5019a3b840a680b900360dc4a5c40b980be02e41358d4f05b1033637e83bb0c060a3c00985db07ca099c34686911b2610c205cc05f1dc21c443a2802906ca05b404440a58dfa01fc1dd828f052a0acc03c805f00e6036c01491b51fbe436c8a1848703420b64622821f01c2357203fc6fd00be01cc052881d282a3b84347868d0d160254a02829500fe62c4284820703fe02e41ec98dd055a068203fc6fd014a0254a02828f052a50543468ee1103a01cc9a7807900be128c0d0807f019a0f640fe8209085a1d8c17d82ae80ff09ac014807e819b017c37e80a5012a501414a81a11dc20ac205cc1ff31ce1f3a052c01300f21bf402f80730bb61adc3cc98b52aa631ac23e817b167e180c2f785f1076e0dfcac281ff041e0564143847280f3017c03c80bd093101e637e804f0bb61b0434784e700e702e401e80732cc61262039c0730172119c040803d034101ce06b85db0df6029405c8613007a180c066853100e6004c296936e80e71b0429c8ee109c61264247937b0146122c3ad8073122a049407e80790081035e29880b90c26029437d850f0d3e00c4402826500ee245458686eb00520fcc6fc40cd89ba02e4233803d019902e626e84670172036406686fb14fe004c06b87da81b3004c37d85fb01b2035c13b867d0c7a12c206cc46701720336247849901020c6205cc46b0df602e434686910d16083424a80950b6e00540d380cc8173004c37d80b901ae10d463040cd9166057205cc26f0931029637d85db00a6023423380a509ba1adc05c887b14fe0e9c06b81c3091e02d4245812b25b102e605286b70bb600f40be86030835029605c805308ce023404586fb0bb6189c360855d2d8650142478499014a028c1e1937b01760b9c5eb835a8173006c029805f01161bec2ed8013093202ec05a80b92aa603349e683e0819b004c045955f01e102e6029805f093202d405d848f0026006c046808b0df6176c31386c11dc2501434580f102560b9405c401b80362072060c87b01ad0186030837a817f08b416240ad81b61c541244079880602b203ac0c104522092034c05f084e08ec1eb807504760f4c034823500f219842e24079a6fa07dc2ae407584760f4c01e84ec80d31854025937d007a07dc00e85d9033608ec150937f262254e408e84c8807b184c30a855d0e7a004c301803d02aa0534258403d8c2618542ae80130d6e16e2006c00d106d002e0668ce700f2002c098803c801702fc66f8129001601d428b8ba10a22334406c80cd19ce01e40de878300d22bec116839f194e32645f684030d4632c46e88cd904060ada01ec0d9017e337c094800b00ea145c5d0823b0a2233440668ce700f215bc0348afb045a0c040938c99007a27646588dd119b101d606c80cd19ce02fc66f80790ade04a4005806915f613d445188c91932100c9ca870919b204dc03a40d980f204a400580cd19ce02fc66f8cbf01b22e844108ee881b301e40668ce7197e) (q (ReplayFast.packedGroup 6 0x473c84c8ead236100668e7909925e601cc8fc4017898e473a00ac01101c9003e00780170931003e00a800f01ae00fc04e86132682005c0d0400f802a184c0078005009202ea00ac0950c1e0054309844a802b005401881cb0c26043c00c94a08063184c00b934105e5006602c87e68027046405b804100621a540098019010611b40b682cf03bd006604383d28027006409d86611d620cfc00980048063041c08c8041071e0e4c08f93bb0159004e027801309ce1a3c30a9414803f014c0f1816f05e5004e00880730062004c34a806128323ebc301861500ee007c2364061802201cc0188013000e078a018c04100e600440808615015a00c434a8393020d00c603984e1000e12640808615015a01a405182110082145428b8031021a029427e4031800e126403480a3059e02d2009c5db0a1e001c2708141027201a424c874f0146004c21b846d26fe118c032813702060a6cb8380b8804b01846a88025186a01c46a580790ad6352403d80750062022c6a6802905e901e6038807b1a9a352c3c68031003a022c25b80c700f211bc24b80af005202fa038c06129b63542030c025186a022c03d8d4d006212dc0638651061d009604497291a96013c6a8808b01262efc112803100f6353432884b7013600940308d470a2601c4bf8409b81125ca46a5804f1aa2022c0498bbf044a00c403d8d4d0ca212dc1a0408984c653fc045807b1a9a00c425b8651009e35440498bbf1a965d9c038c8a7117e150a018c07b1a9a022c01884b91a9653fc03d8d4d011600c425c8d4b1a8a50046a48c3529b601c46a8407b8c26323a03ad4db015e353404580071a96037c25c826300ea30d41e09477257e2efcbae8d4680eb02c40454069800e123a030c52300c1019e09f824680c7059403a4059802e0eba029c02901110126008813f11a900d66b1808519e603146af402f80be034cadc9066804f0794c4d832f0e8500760068531000d003608280078092003400b803d000e14e400e400780d2016431f805f0c8e00a4033800d09ca19843018d0b0e46027c02998730d021a4c096886301361abc46388cb119a042442b87fb088243748d19199005e096c7f08007006a01f4047808706ba4114031802680cf00a400195b91dc6016431f8049001a00f400b805f082a13ac09280c30d361a4c1bc83e301f612f4bd980cd07aa12e403d8067028d0296b1880f680b300a400b80a504ba0162052c049002e157402f8003014a025c0228069014e04c403b91b2814f19842468017024204cc22c811d0d421dac06840a5802e000c77180490aba017c0c884ed014a041a02cc0030092005c2ae805900f604c4052c467026501ee02f91b323a245c482886bd10b21eec15f90eb0bc256e4b4382571fde119423d40598092005c2ae805f09da56e41e582810136098c372886280931854006c017001a029400b822b019602e42528058801b00a400b805f0bb2050c11e834308d2000c00680b302260402006c02900be050c11e8003002e01a42ec846907a601ec63093cd041a013c276800d014e012408d86d68287005c29c8537003904ce09981131ea104f6ae2810081931ed405d401380261d42013c02701910186009806081a3009c06841378026158a089c013022501d60138074801b004c00640ed802603b2098c0270d9504ae013814480ef009c03b40a78026029a08dc027023502a601380a88253009c0ca412580260f9204bc027012d047e0138264823b004c0a1401d804e007207dc02701f501060138040822b009cb5b4111804e3572087c0272cd104360098774820f009c48a40b3802602ca081c01311d50406013824a81ff009c3a640fd80261b3207cc0130ce903de0138b4681c3009c5a940d580261702066c0272f75032e00985b88177009c3f040b5804e353a056c027100902ae00984aa813f004c296409d804e4b5204cc027159902360138b288117009c58d4085804e2c8a02bc0271579014e00984fe80a3009c568404b804e2bfa01dcb7b004f1f94013808d0076015c0259495074e0144029800b015e00c46718c1b198612cc1648ccd01163372028d49500ae1c8c028808500a6002c0138381006200a4124808b2d8218dc2b78cbd198e1944297408b804e017c3b74051804e017c0468051047e041a028c05100a618dc005405180a6002c0188027070252541d380af00a20a74045886f0e46092404c84b301421e0402f809d181a32dc22281ad08a211dc65d409d80520e9c057802707020b7498a40998e4632f404f82dd11ad01460288057811a08fc07f405180a6002c3c083a7015e52540458051197a2e7c60a81d1192d014601483a700a6002c013805100be0e0404580570a1e5a445cb8c0d054618dc0864057874e009c028805700be096202bc053001600c425987230492022ca4a886f00a6002c01383810a1e11d430d845f196d012e013805f01160c341dd40278fca012c04e80572aa6012c3a3808d002613cc1bd80ad2e9e5c0c014804b0dce0d7c04c80bb016a009c18f80db09021eda04ec0ad0dce032c045961680af033402b86e70762032a02bc04b013a02b405580d50026023439f80e10c1a13cc02b85bd049a205c94982c703410276065809d01c2525405686e7006202340458053020602ec05a82e7019a0e2c0c69415005212cc1408488813b) (ReplayFast.packedGroup 5 0x54fcac09011001a0004b44802b1f72423c2e7844910b21eec01492af0516077c4349082806b143c01a40318a1e00c401ac00d05b100c60dd850f00375604093801709ce00f43478b3d01fa1bc437b801a805f005c01480b1005e0034000402f80a218dc0204019a9d2435a00bd4db0076015c00e8017009e00a400c8129004a00c438a841f04c6128c6e8805b0d7e00d448185171c6a00bc0428c3d1abe09e442481a51b021f8c0e48d5302da035424c80292cc60324109403597022f1c1648bc48063006402b801d002e013c01480db0e8e410cb3187b6803300ec2878057003a005c027802918d603b413184a300b61afc35b8061022a598cc5384e70986132c00c80630a2e021461e8d3d08160fb40d1803500ba41c4b8b80591aa602ec063804302d2084a00cc031170200645e38bbd080e2f12030cb3f0052125c822903f272e3454a9f968720221b54097405b803a1d1a01dd4db002e00ec0148019000500ee01d853100b500ee02d807300b600ec027812b0052005c275801d2afa00e408a800108ce1484001805901021dbc07388930e0e136c34087aa80b7015c00e804f0052412c08a98a709da00a4b318259015200440104057815e00ee00e849880332f1c02b84b90061005e00b801d002200ecb3186bb0032013c01482fd26fa0d1c070828900b500ee01480190076018400890d880c300a400c803b06a200448d0403b868e0d2c86d4019809e00ec1358019016a012e0068498807700ec01481df0096063c83a404b80c21aec01d81df009e00a4b31804b01c603d402d404b80c2012c10f406180761632025c02900020b6c0299663202100ee00880168033138c00b4013802653fc027803b0032380425c800280770e049dd804f00761854661403b871e013c30a8c9c8027013c01d804f0c2a012a007c00f002500d6007803480bf003c0614059801e041a024c00f026901160078bd48083003c04c4031801e2f22017c00f1ac500b60078d6a804f003c6034019801e380a00bc0170e8e017c003800d005e1e5c1ef80272b7213aa00bc71306c2001c3a34001a39e00043a790e9002e46c419991c0802f000424c800b817a01143a7809d0341000600092af21d200448fc91cf08a64262000c031002e47c484c800b1fda46c40b5802d239e006442c87bb00de000400484a123f2598c074401780163fb484c91b1005a01048a888690f76216400b4041801e42648d891cf1d5a43a406186e32132002c7f6816b0006473c01682431115002e84c800b000a0a6414b91b121d23ab48e7400b801e023c00591cf213211a400184c70a6a213c07f813d0f4e09840604031a1d2))) (q (ReplayFast.packedGroup 4 0x1cac3db4013805200cc0de8029001a002c0d0801303ba08d40eb95550b7a0cb40484013802600a4006800b074a0092009d4ff00260e04014800d00160e940298499015e00040038017009202340168d6707ba12e40b680f2802700a4006800b074a0004003801705e64e4c0248025072a00cc009400b893200340d080a1000e006c005809702e204ec0ea80eb07a602ac06740238052000400691c305ae43aa010d0db21ce071444d4019a6ae215445b8ed50031001e0108539004600ac00680070a720b640d080a100ce02ea015c0110335008e29c802109d9001e29a80068043003409f801b000e00840a7812b261d008609f801b000e044429f804a8037003416c8111034100363a7800d002e55f403f92af2afa006c17e400d806a14e4006819b008e1c8200dc01d2afa006c025802900025bf423380370352173c0188023089221643dd964d0041008e014904705b646da010c05f08ce03bc678806c803714dc025400d80524abcb7e800d2a7e066c011801b212900363a796fd255e00a40cd80210046412c34a91f3212a00ac0068a29069e472c0178dee806b023c9ba4031805200f2011c0352dfa143c01a92af0bba03741458029007600d40189539004500f67d982db01e1008e12b8fb9211e077c0119082807700d4018850f0052) (q (ReplayFast.packedGroup 3 0x14dc27340038026004424c800d034202a4003800500520004004863705e64e4c00182710089000e02a954b001e000a004c499001a0684050800700120014054807d01d6003400980290002006416b87b7032e004417940198012004c0088029001a437486d8499034202840038005010e042c029801305e621ac21c807303c50026009800d00520004003801700e60044179800b00a6007c01386350032436c4358fc321ba111c0048174803300a400082d71d5a46d2009c499001a00a400080230b9a002c02983a50026045401c802509d613b43db82d721ba0064010869b0a8a0aea012c00d0052002c1d280230002) (ReplayFast.packedGroup 2 0xe800d0002006c0028007002e068400980150bb601344d540018016003400281e300a606f400180290002002400782d70e5e439a007c029001a436c07880d92369001603980128007001c00b8013093200340d0803f000a02a403e80f9001e002c0358002801f028404380a903d657fc08b81231dc2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38363 : (runProg 6 (evenMask 217) (s38363,get4 s38363 0) p38363).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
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
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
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
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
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
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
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
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z736 := (m.upC 14 0 [10, 30] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z738 := (m.upC 14 0 [6, 30] (by decide))
  have Z739 := (m.upC 14 0 [6, 46] (by decide))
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
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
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
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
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
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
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
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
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
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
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
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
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
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2647 := (m.sepC 51 (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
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
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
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
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2980 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2983 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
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
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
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
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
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
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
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
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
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
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3981 := (m.poolC true [7, 19] [16] 0 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4005 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4237 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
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
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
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
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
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
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 26, 44] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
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
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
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
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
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
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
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
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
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
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5906 := (m.poolC false [27] [30, 46] 0 1 (by decide))
  have Z5907 := (m.poolC false [27] [30, 46] 1 0 (by decide))
  have Z5914 := (m.poolC false [33] [30, 46] 0 1 (by decide))
  have Z5935 := (m.poolC false [43] [30, 46] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6179 := (m.poolC false [17, 23] [46] 0 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6296 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6359 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6360 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6376 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6508 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 43] [30] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [18, 24, 43] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [18, 40, 43] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [20, 40, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [23, 40, 43] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [24, 36, 43] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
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
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  intro h20 h22 h86 h88 h90 h94 h100 h102 h104 h106 h110 h116
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u98 := (R u106 (R u102 (R u100 Z1749 100) 102) 106)
  have u36 := (R u100 Z1818 100)
  have u38 := (R u102 Z1924 102)
  have u42 := (R u106 Z2136 106)
  have u49 := Z2507
  have u113 := Z2508
  have u52 := (R u116 Z2647 116)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s38363 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3505,(R (R Z6835 u94 94) u110 110),(R u1 Z3 1)⟩,⟨(R u79 Z744 79),(R Z4402 u90 90),(R (R Z7584 u94 94) u110 110),(R u79 Z744 79)⟩,⟨(R u22 Z1518 22),Z5052,(R u22 Z1518 22),(R u22 Z1518 22)⟩,⟨(R u116 Z2682 116),Z5871,(R u116 Z2682 116),(R u116 Z2682 116)⟩⟩,⟨⟨(R u100 Z180 100),Z3703,Z7052,(R u100 Z180 100)⟩,⟨Z966,Z4676,Z7848,Z966⟩,⟨(R u102 Z1907 102),(R Z5214 u20 20),(R u102 Z1907 102),(R u102 Z1907 102)⟩,⟨Z2912,Z6168,Z2912,Z2912⟩⟩,⟨⟨(R Z401 u104 104),Z3980,Z7236,(R Z401 u104 104)⟩,⟨(R u22 Z1185 22),(R Z4799 u90 90),(R u22 Z1185 22),(R u22 Z1185 22)⟩,⟨Z2215,Z5442,Z2215,Z2215⟩,⟨(R u116 Z3115 116),(R Z6356 u88 88),(R u116 Z3115 116),(R u116 Z3115 116)⟩⟩,⟨⟨Z595,Z4146,(R Z7439 u94 94),Z595⟩,⟨Z1394,(R Z4907 u90 90),Z1394,Z1394⟩,⟨(R u63 (R u15 Z2421 15) 63),Z5638,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3266 63),(R Z6564 u98 98),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3566,(R Z6907 u98 98),(R u65 Z30 65)⟩,⟨(R u15 Z761 15),Z4450,(R Z7642 u94 94),(R u15 Z761 15)⟩,⟨Z1629,Z5090,Z1629,Z1629⟩,⟨(R u113 Z2731 113),Z5982,(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3758,Z7106,(R u65 Z226 65)⟩,⟨(R u22 Z1026 22),Z4712,(R u22 Z1026 22),(R u22 Z1026 22)⟩,⟨Z1984,(R Z5239 u20 20),Z1984,Z1984⟩,⟨Z2972,Z6198,Z2972,Z2972⟩⟩,⟨⟨(R u65 Z450 65),Z4008,Z7267,(R u65 Z450 65)⟩,⟨Z1274,(R Z4821 u90 90),Z1274,Z1274⟩,⟨(R u106 (R u100 Z2270 100) 106),Z5499,(R u106 (R u100 Z2270 100) 106),(R u106 (R u100 Z2270 100) 106)⟩,⟨Z3175,(R Z6399 u88 88),Z3175,Z3175⟩⟩,⟨⟨Z618,(R Z4196 u20 20),(R (R Z7501 u88 88) u94 94),Z618⟩,⟨Z1427,(R Z4934 u20 20),Z1427,Z1427⟩,⟨(R Z2505 u104 104),Z5702,(R Z2505 u104 104),(R Z2505 u104 104)⟩,⟨(R u127 Z3299 127),Z6672,(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3614,(R Z6947 u88 88),(R u65 Z63 65)⟩,⟨(R u79 Z793 79),Z4500,(R (R (R Z7690 u94 94) u98 98) u104 104),(R u79 Z793 79)⟩,⟨(R (R (R Z1733 u36 36) u38 38) u42 42),(R Z5113 u90 90),(R (R (R Z1733 u36 36) u38 38) u42 42),(R (R (R Z1733 u36 36) u38 38) u42 42)⟩,⟨Z2790,Z6056,Z2790,Z2790⟩⟩,⟨⟨(R Z294 u86 86),Z3830,Z7190,(R Z294 u86 86)⟩,⟨(R u22 Z1083 22),Z4739,(R u22 Z1083 22),(R u22 Z1083 22)⟩,⟨(R (R Z2056 u36 36) u38 38),(R Z5266 u20 20),(R (R Z2056 u36 36) u38 38),(R (R Z2056 u36 36) u38 38)⟩,⟨(R Z3013 u90 90),Z6231,(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨(R u106 Z500 106),(R Z4056 u20 20),(R Z7308 u88 88),(R u106 Z500 106)⟩,⟨Z1297,Z4845,Z1297,Z1297⟩,⟨Z2287,(R Z5530 u90 90),Z2287,Z2287⟩,⟨(R Z3225 u94 94),Z6460,(R Z3225 u94 94),(R Z3225 u94 94)⟩⟩,⟨⟨Z688,(R Z4242 u20 20),(R (R Z7520 u88 88) u94 94),Z688⟩,⟨Z1464,(R Z4971 u90 90),Z1464,Z1464⟩,⟨(R u113 Z2536 113),Z5747,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3395,Z6749,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3647,(R Z6987 u94 94),(R u65 Z128 65)⟩,⟨(R Z914 u90 90),Z4546,(R Z7725 u94 94),(R Z914 u90 90)⟩,⟨(R u100 Z1800 100),Z5166,(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R u127 Z2847 127),(R Z6116 u88 88),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨Z353,Z3868,(R Z7207 u88 88),Z353⟩,⟨Z1129,Z4763,Z1129,Z1129⟩,⟨(R u106 Z2172 106),(R Z5308 u20 20),(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨Z3068,(R Z6280 u110 110),Z3068,Z3068⟩⟩,⟨⟨(R u79 Z557 79),Z4106,Z7391,(R u79 Z557 79)⟩,⟨Z1355,Z4889,Z1355,Z1355⟩,⟨(R Z2343 u110 110),(R Z5579 u90 90),(R Z2343 u110 110),(R Z2343 u110 110)⟩,⟨(R u127 Z3249 127),(R Z6504 u94 94),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R (R Z723 u94 94) u110 110),Z4354,(R (R Z7546 u88 88) u104 104),(R (R Z723 u94 94) u110 110)⟩,⟨(R u22 Z1502 22),Z5006,(R u22 Z1502 22),(R u22 Z1502 22)⟩,⟨(R u113 Z2574 113),Z5833,(R u113 Z2574 113),(R u113 Z2574 113)⟩,⟨Z3454,(R (R Z6796 u88 88) u98 98),Z3454,Z3454⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3531,(R Z6868 u104 104),(R u1 Z9 1)⟩,⟨(R u79 Z748 79),(R Z4410 u90 90),Z7607,(R u79 Z748 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5058 u20 20),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u116 (R u100 Z2687 100) 116),(R Z5914 u98 98),(R u116 (R u100 Z2687 100) 116),(R u116 (R u100 Z2687 100) 116)⟩⟩,⟨⟨Z184,Z3722,(R Z7082 u88 88),Z184⟩,⟨Z999,Z4684,Z999,Z999⟩,⟨Z1917,(R Z5221 u20 20),Z1917,Z1917⟩,⟨(R u49 Z2932 49),(R Z6178 u88 88),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R (R Z405 u88 88) u104 104),(R Z3984 u20 20),(R Z7240 u94 94),(R (R Z405 u88 88) u104 104)⟩,⟨Z1192,Z4805,Z1192,Z1192⟩,⟨Z2238,Z5456,Z2238,Z2238⟩,⟨(R u63 Z3127 63),(R (R Z6362 u88 88) u98 98),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z604,Z4168,(R Z7448 u98 98),Z604⟩,⟨Z1400,Z4917,Z1400,Z1400⟩,⟨(R u127 (R u79 Z2447 79) 127),Z5648,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 Z3270 63),Z6582,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩,⟨⟨⟨Z35,Z3578,Z6911,Z35⟩,⟨(R u15 Z765 15),Z4460,Z7662,(R u15 Z765 15)⟩,⟨(R (R Z1654 u88 88) u94 94),Z5097,(R (R Z1654 u88 88) u94 94),(R (R Z1654 u88 88) u94 94)⟩,⟨(R u113 Z2739 113),Z5996,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3762,(R Z7123 u94 94),(R u65 Z237 65)⟩,⟨Z1069,Z4720,Z1069,Z1069⟩,⟨(R Z2024 u104 104),(R Z5245 u20 20),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R Z2986 u42 42),(R Z6206 u104 104),(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨Z471,Z4032,(R Z7276 u104 104),Z471⟩,⟨(R Z1283 u90 90),(R Z4825 u90 90),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2275,Z5505,Z2275,Z2275⟩,⟨Z3194,(R Z6408 u94 94),Z3194,Z3194⟩⟩,⟨⟨(R u15 Z634 15),(R Z4206 u20 20),(R (R Z7505 u88 88) u104 104),(R u15 Z634 15)⟩,⟨Z1437,Z4953,Z1437,Z1437⟩,⟨(R u49 Z2524 49),Z5726,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3320,Z6686,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3618,(R (R Z6952 u88 88) u104 104),(R u65 Z69 65)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4510,(R Z7703 u94 94),(R u49 (R u1 Z827 1) 49)⟩,⟨(R (R Z1737 u38 38) u42 42),Z5127,(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,⟨(R Z2801 u86 86),Z6080,(R Z2801 u86 86),(R Z2801 u86 86)⟩⟩,⟨⟨(R u15 Z315 15),Z3847,Z7194,(R u15 Z315 15)⟩,⟨(R u22 Z1087 22),Z4746,(R u22 Z1087 22),(R u22 Z1087 22)⟩,⟨(R Z2108 u42 42),(R Z5289 u20 20),(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R u63 Z3024 63),Z6242,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u15 Z513 15),(R Z4068 u90 90),(R Z7312 u88 88),(R u15 Z513 15)⟩,⟨Z1301,Z4851,Z1301,Z1301⟩,⟨Z2302,(R Z5537 u90 90),Z2302,Z2302⟩,⟨(R (R Z3229 u94 94) u110 110),(R Z6468 u104 104),(R (R Z3229 u94 94) u110 110),(R (R Z3229 u94 94) u110 110)⟩⟩,⟨⟨Z692,(R Z4250 u20 20),(R (R (R Z7524 u88 88) u98 98) u104 104),Z692⟩,⟨Z1470,(R Z4976 u90 90),Z1470,Z1470⟩,⟨(R u113 Z2540 113),Z5751,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3413,(R Z6757 u104 104),Z3413,Z3413⟩⟩⟩,⟨⟨⟨Z141,Z3663,(R (R Z7018 u104 104) u110 110),Z141⟩,⟨(R Z938 u20 20),Z4626,(R Z7736 u98 98),(R Z938 u20 20)⟩,⟨(R u116 (R u100 Z1854 100) 116),Z5171,(R u116 (R u100 Z1854 100) 116),(R u116 (R u100 Z1854 100) 116)⟩,⟨Z2855,Z6124,Z2855,Z2855⟩⟩,⟨⟨Z365,Z3878,(R Z7213 u88 88),Z365⟩,⟨Z1142,Z4767,Z1142,Z1142⟩,⟨(R u106 (R Z2186 u98 98) 106),(R Z5312 u20 20),(R u106 (R Z2186 u98 98) 106),(R u106 (R Z2186 u98 98) 106)⟩,⟨Z3094,Z6291,Z3094,Z3094⟩⟩,⟨⟨Z574,Z4114,(R (R Z7404 u88 88) u104 104),Z574⟩,⟨Z1369,Z4894,Z1369,Z1369⟩,⟨Z2351,(R Z5584 u90 90),Z2351,Z2351⟩,⟨(R u127 Z3253 127),(R (R Z6520 u94 94) u110 110),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u15 Z730 15),Z4362,(R (R Z7551 u88 88) u104 104),(R u15 Z730 15)⟩,⟨Z1506,Z5011,Z1506,Z1506⟩,⟨(R u49 Z2610 49),Z5853,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3462,(R Z6801 u88 88),Z3462,Z3462⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3550,(R Z6887 u88 88),(R u65 Z21 65)⟩,⟨(R u79 Z752 79),(R Z4418 u90 90),Z7625,(R u79 Z752 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5067 u20 20),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u116 Z2691 116),Z5962,(R u116 Z2691 116),(R u116 Z2691 116)⟩⟩,⟨⟨Z188,Z3733,(R Z7086 u88 88),Z188⟩,⟨(R u116 Z1006 116),Z4694,(R u116 Z1006 116),(R u116 Z1006 116)⟩,⟨(R (R (R u102 (R Z1972 u98 98) 102) u104 104) u110 110),(R (R Z5227 u20 20) u90 90),(R (R (R u102 (R Z1972 u98 98) 102) u104 104) u110 110),(R (R (R u102 (R Z1972 u98 98) 102) u104 104) u110 110)⟩,⟨(R u113 Z2947 113),Z6184,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u1 Z426 1),(R Z3996 u90 90),(R (R Z7244 u94 94) u110 110),(R u1 Z426 1)⟩,⟨Z1202,Z4810,Z1202,Z1202⟩,⟨Z2248,Z5461,Z2248,Z2248⟩,⟨(R u127 Z3152 127),(R (R Z6374 u88 88) u104 104),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z608,Z4176,Z7482,Z608⟩,⟨Z1407,(R Z4922 u20 20),Z1407,Z1407⟩,⟨Z2475,Z5658,Z2475,Z2475⟩,⟨(R u63 Z3274 63),Z6599,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3585,(R Z6921 u94 94),(R u1 Z39 1)⟩,⟨(R u79 Z785 79),Z4468,Z7673,(R u79 Z785 79)⟩,⟨Z1659,Z5101,Z1659,Z1659⟩,⟨Z2753,(R Z6016 u110 110),Z2753,Z2753⟩⟩,⟨⟨(R u22 Z261 22),Z3771,Z7151,(R u22 Z261 22)⟩,⟨(R Z1074 u86 86),Z4728,(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z2029,(R Z5255 u20 20),Z2029,Z2029⟩,⟨(R Z2991 u42 42),Z6214,(R Z2991 u42 42),(R Z2991 u42 42)⟩⟩,⟨⟨(R Z483 u42 42),Z4040,(R Z7283 u110 110),(R Z483 u42 42)⟩,⟨Z1289,Z4833,Z1289,Z1289⟩,⟨(R u106 (R u100 Z2279 100) 106),(R Z5509 u90 90),(R u106 (R u100 Z2279 100) 106),(R u106 (R u100 Z2279 100) 106)⟩,⟨Z3198,Z6430,Z3198,Z3198⟩⟩,⟨⟨(R u79 Z648 79),(R Z4224 u20 20),(R Z7510 u88 88),(R u79 Z648 79)⟩,⟨(R Z1441 u90 90),Z4961,(R Z1441 u90 90),(R Z1441 u90 90)⟩,⟨(R u113 Z2528 113),Z5730,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3351,Z6714,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3633,(R Z6958 u88 88),(R u1 Z100 1)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4530,(R Z7710 u94 94),(R u113 (R u65 Z856 65) 113)⟩,⟨(R Z1786 u36 36),Z5135,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u63 Z2814 63),Z6102,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u79 Z331 79),Z3858,(R Z7198 u110 110),(R u79 Z331 79)⟩,⟨(R u22 Z1091 22),Z4750,(R u22 Z1091 22),(R u22 Z1091 22)⟩,⟨(R u106 Z2115 106),(R Z5300 u20 20),(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨(R u127 Z3049 127),(R Z6250 u94 94),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u79 Z539 79),Z4076,(R Z7318 u88 88),(R u79 Z539 79)⟩,⟨Z1305,Z4856,Z1305,Z1305⟩,⟨Z2312,(R Z5541 u90 90),Z2312,Z2312⟩,⟨(R u63 Z3237 63),(R Z6480 u110 110),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z697,Z4318,(R (R Z7530 u88 88) u98 98),Z697⟩,⟨Z1491,Z4983,Z1491,Z1491⟩,⟨(R u49 Z2548 49),Z5825,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3420,Z6770,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),Z3684,Z7036,(R (R Z166 u20 20) u36 36)⟩,⟨Z948,Z4636,(R Z7761 u98 98),Z948⟩,⟨Z1891,Z5188,Z1891,Z1891⟩,⟨(R Z2881 u52 52),Z6136,(R Z2881 u52 52),(R Z2881 u52 52)⟩⟩,⟨⟨Z374,Z3882,(R Z7220 u104 104),Z374⟩,⟨Z1171,(R Z4773 u20 20),Z1171,Z1171⟩,⟨Z2191,(R Z5423 u90 90),Z2191,Z2191⟩,⟨(R u116 Z3099 116),Z6302,(R u116 Z3099 116),(R u116 Z3099 116)⟩⟩,⟨⟨Z585,(R Z4122 u20 20),(R Z7410 u88 88),Z585⟩,⟨Z1376,Z4898,Z1376,Z1376⟩,⟨(R (R Z2369 u38 38) u42 42),Z5602,(R (R Z2369 u38 38) u42 42),(R (R Z2369 u38 38) u42 42)⟩,⟨(R u127 Z3257 127),(R Z6536 u98 98),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u15 Z735 15),(R Z4372 u90 90),(R Z7559 u88 88),(R u15 Z735 15)⟩,⟨Z1510,Z5033,Z1510,Z1510⟩,⟨(R u116 (R u113 Z2624 113) 116),Z5857,(R u116 (R u113 Z2624 113) 116),(R u116 (R u113 Z2624 113) 116)⟩,⟨Z3467,Z6806,Z3467,Z3467⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3559,(R Z6903 u88 88),(R u65 Z25 65)⟩,⟨(R u79 Z757 79),Z4428,(R (R Z7636 u94 94) u104 104),(R u79 Z757 79)⟩,⟨Z1606,(R Z5071 u20 20),Z1606,Z1606⟩,⟨Z2700,Z5968,Z2700,Z2700⟩⟩,⟨⟨(R u1 Z206 1),Z3741,(R Z7093 u88 88),(R u1 Z206 1)⟩,⟨(R u116 Z1016 116),Z4704,(R u116 Z1016 116),(R u116 Z1016 116)⟩,⟨(R (R (R u102 (R Z1976 u98 98) 102) u104 104) u110 110),(R (R Z5232 u20 20) u90 90),(R (R (R u102 (R Z1976 u98 98) 102) u104 104) u110 110),(R (R (R u102 (R Z1976 u98 98) 102) u104 104) u110 110)⟩,⟨(R u113 Z2956 113),(R Z6192 u94 94),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u65 Z441 65),Z4004,(R Z7255 u98 98),(R u65 Z441 65)⟩,⟨Z1259,(R Z4814 u90 90),Z1259,Z1259⟩,⟨(R (R Z2263 u36 36) u42 42),Z5487,(R (R Z2263 u36 36) u42 42),(R (R Z2263 u36 36) u42 42)⟩,⟨(R u127 Z3163 127),(R (R Z6388 u88 88) u110 110),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z614,Z4184,(R (R Z7491 u88 88) u98 98),Z614⟩,⟨(R Z1416 u20 20),(R Z4929 u20 20),(R Z1416 u20 20),(R Z1416 u20 20)⟩,⟨(R (R Z2501 u104 104) u110 110),Z5682,(R (R Z2501 u104 104) u110 110),(R (R Z2501 u104 104) u110 110)⟩,⟨(R u127 Z3294 127),(R Z6652 u104 104),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3593,(R Z6939 u104 104),(R u1 Z43 1)⟩,⟨(R u79 Z789 79),Z4490,Z7681,(R u79 Z789 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5109 u90 90),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R Z2774 u38 38),Z6028,(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨Z284,Z3826,(R Z7177 u94 94),Z284⟩,⟨(R u22 Z1079 22),(R Z4734 u20 20),(R u22 Z1079 22),(R u22 Z1079 22)⟩,⟨Z2050,(R Z5262 u20 20),Z2050,Z2050⟩,⟨Z3002,Z6226,Z3002,Z3002⟩⟩,⟨⟨(R u106 Z489 106),Z4048,Z7292,(R u106 Z489 106)⟩,⟨Z1293,Z4837,Z1293,Z1293⟩,⟨(R u106 (R u100 Z2283 100) 106),(R Z5519 u90 90),(R u106 (R u100 Z2283 100) 106),(R u106 (R u100 Z2283 100) 106)⟩,⟨Z3203,(R Z6450 u94 94),Z3203,Z3203⟩⟩,⟨⟨(R u79 Z659 79),(R Z4237 u20 20),(R (R Z7514 u88 88) u94 94),(R u79 Z659 79)⟩,⟨Z1445,Z4965,Z1445,Z1445⟩,⟨(R u113 Z2532 113),Z5741,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3357,(R Z6734 u88 88),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3641,(R (R Z6982 u94 94) u98 98),(R u65 Z117 65)⟩,⟨(R u22 Z882 22),Z4538,(R (R Z7717 u94 94) u104 104),(R u22 Z882 22)⟩,⟨(R u100 Z1796 100),Z5144,(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R u127 Z2837 127),Z6108,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u79 Z341 79),Z3862,(R Z7203 u88 88),(R u79 Z341 79)⟩,⟨(R u22 Z1095 22),Z4755,(R u22 Z1095 22),(R u22 Z1095 22)⟩,⟨Z2128,(R Z5304 u20 20),Z2128,Z2128⟩,⟨(R u127 Z3057 127),Z6260,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u79 Z550 79),Z4092,(R (R Z7349 u94 94) u110 110),(R u79 Z550 79)⟩,⟨Z1311,Z4878,Z1311,Z1311⟩,⟨Z2319,(R Z5572 u90 90),Z2319,Z2319⟩,⟨(R u63 Z3242 63),Z6492,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R Z719 u110 110),Z4338,(R Z7538 u88 88),(R Z719 u110 110)⟩,⟨(R Z1496 u94 94),Z4991,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u116 (R u113 Z2568 113) 116),Z5829,(R u116 (R u113 Z2568 113) 116),(R u116 (R u113 Z2568 113) 116)⟩,⟨Z3436,(R Z6782 u94 94),Z3436,Z3436⟩⟩⟩,⟨⟨⟨Z175,Z3691,Z7041,Z175⟩,⟨Z960,Z4644,Z7811,Z960⟩,⟨(R u102 Z1900 102),Z5192,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R Z2885 u52 52),Z6152,(R Z2885 u52 52),(R Z2885 u52 52)⟩⟩,⟨⟨Z379,Z3886,(R Z7227 u94 94),Z379⟩,⟨(R Z1179 u88 88),(R Z4780 u20 20),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2205,(R Z5430 u90 90),Z2205,Z2205⟩,⟨Z3110,Z6330,Z3110,Z3110⟩⟩,⟨⟨Z590,(R Z4134 u90 90),(R (R Z7434 u94 94) u98 98),Z590⟩,⟨Z1389,Z4902,Z1389,Z1389⟩,⟨Z2401,Z5607,Z2401,Z2401⟩,⟨(R u127 Z3261 127),(R Z6552 u98 98),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u15 Z739 15),(R Z4380 u90 90),(R Z7566 u88 88),(R u15 Z739 15)⟩,⟨(R u22 Z1514 22),Z5047,(R u22 Z1514 22),(R u22 Z1514 22)⟩,⟨(R u113 Z2636 113),Z5866,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3495,(R Z6822 u104 104),Z3495,Z3495⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3506,(R Z6837 u94 94),(R u1 Z4 1)⟩,⟨(R u79 Z745 79),(R Z4404 u90 90),(R Z7586 u94 94),(R u79 Z745 79)⟩,⟨Z1519,Z5053,Z1519,Z1519⟩,⟨(R u116 (R u100 Z2683 100) 116),Z5872,(R u116 (R u100 Z2683 100) 116),(R u116 (R u100 Z2683 100) 116)⟩⟩,⟨⟨Z181,Z3706,(R Z7054 u88 88),Z181⟩,⟨Z967,Z4678,Z967,Z967⟩,⟨Z1911,(R Z5218 u20 20),Z1911,Z1911⟩,⟨(R u49 Z2920 49),Z6170,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),(R Z3981 u20 20),Z7237,(R (R Z402 u88 88) u104 104)⟩,⟨(R u22 Z1186 22),Z4800,(R u22 Z1186 22),(R u22 Z1186 22)⟩,⟨Z2217,Z5443,Z2217,Z2217⟩,⟨(R u116 Z3117 116),(R (R Z6358 u88 88) u94 94),(R u116 Z3117 116),(R u116 Z3117 116)⟩⟩,⟨⟨Z599,Z4148,(R (R Z7440 u94 94) u110 110),Z599⟩,⟨Z1395,Z4910,Z1395,Z1395⟩,⟨(R u127 (R u79 Z2437 79) 127),Z5640,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u63 Z3267 63),(R Z6567 u98 98),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3572,Z6908,(R u65 Z31 65)⟩,⟨(R u15 Z762 15),Z4454,(R (R Z7645 u98 98) u104 104),(R u15 Z762 15)⟩,⟨Z1630,Z5091,Z1630,Z1630⟩,⟨(R u113 Z2732 113),Z5984,(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3759,(R Z7107 u94 94),(R u65 Z227 65)⟩,⟨(R u22 Z1027 22),Z4714,(R u22 Z1027 22),(R u22 Z1027 22)⟩,⟨Z2001,(R Z5241 u20 20),Z2001,Z2001⟩,⟨Z2978,Z6200,Z2978,Z2978⟩⟩,⟨⟨(R u65 Z452 65),Z4018,Z7270,(R u65 Z452 65)⟩,⟨Z1277,(R Z4822 u90 90),Z1277,Z1277⟩,⟨(R u106 Z2271 106),Z5500,(R u106 Z2271 106),(R u106 Z2271 106)⟩,⟨Z3177,(R Z6400 u88 88),Z3177,Z3177⟩⟩,⟨⟨(R u15 Z621 15),(R (R Z4198 u20 20) u90 90),(R (R Z7502 u88 88) u98 98),(R u15 Z621 15)⟩,⟨Z1428,(R Z4935 u20 20),Z1428,Z1428⟩,⟨(R u49 Z2509 49),Z5703,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3300 127),(R Z6675 u110 110),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3615,(R (R Z6948 u88 88) u94 94),(R u65 Z64 65)⟩,⟨(R u79 Z794 79),Z4502,(R (R Z7692 u94 94) u98 98),(R u79 Z794 79)⟩,⟨(R (R (R Z1734 u36 36) u38 38) u42 42),(R Z5114 u90 90),(R (R (R Z1734 u36 36) u38 38) u42 42),(R (R (R Z1734 u36 36) u38 38) u42 42)⟩,⟨(R u102 Z2791 102),(R Z6062 u98 98),(R u102 Z2791 102),(R u102 Z2791 102)⟩⟩,⟨⟨Z300,Z3831,(R Z7191 u94 94),Z300⟩,⟨(R u22 Z1084 22),Z4740,(R u22 Z1084 22),(R u22 Z1084 22)⟩,⟨Z2083,(R Z5267 u20 20),Z2083,Z2083⟩,⟨Z3018,Z6232,Z3018,Z3018⟩⟩,⟨⟨(R u106 Z503 106),Z4062,(R (R Z7309 u88 88) u94 94),(R u106 Z503 106)⟩,⟨Z1298,Z4846,Z1298,Z1298⟩,⟨(R u100 Z2288 100),(R Z5531 u90 90),(R u100 Z2288 100),(R u100 Z2288 100)⟩,⟨(R (R Z3226 u94 94) u110 110),Z6464,(R (R Z3226 u94 94) u110 110),(R (R Z3226 u94 94) u110 110)⟩⟩,⟨⟨Z689,(R Z4244 u20 20),(R (R Z7521 u88 88) u94 94),Z689⟩,⟨Z1465,(R Z4973 u90 90),Z1465,Z1465⟩,⟨(R u113 Z2537 113),Z5748,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3397,(R Z6750 u88 88),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3649,(R (R Z6988 u94 94) u110 110),(R u65 Z129 65)⟩,⟨(R (R Z915 u86 86) u90 90),Z4548,(R Z7726 u94 94),(R (R Z915 u86 86) u90 90)⟩,⟨(R u100 Z1801 100),Z5167,(R u100 Z1801 100),(R u100 Z1801 100)⟩,⟨(R u127 Z2849 127),Z6118,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨Z356,Z3873,(R (R Z7208 u88 88) u104 104),Z356⟩,⟨Z1130,Z4764,Z1130,Z1130⟩,⟨(R u106 Z2178 106),(R Z5309 u20 20),(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨Z3071,Z6286,Z3071,Z3071⟩⟩,⟨⟨Z562,Z4108,(R Z7399 u88 88),Z562⟩,⟨Z1356,Z4890,Z1356,Z1356⟩,⟨(R Z2344 u110 110),(R Z5581 u90 90),(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨(R u127 Z3250 127),(R (R Z6508 u94 94) u104 104),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u15 Z726 15),Z4356,(R (R Z7547 u88 88) u104 104),(R u15 Z726 15)⟩,⟨Z1503,Z5008,Z1503,Z1503⟩,⟨(R u113 Z2576 113),Z5834,(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨Z3456,(R Z6797 u88 88),Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3536,Z6876,(R u1 Z18 1)⟩,⟨(R u79 Z749 79),(R Z4412 u90 90),(R Z7617 u104 104),(R u79 Z749 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5059 u20 20) u90 90),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u116 Z2688 116),Z5935,(R u116 Z2688 116),(R u116 Z2688 116)⟩⟩,⟨⟨(R u100 Z185 100),Z3726,(R Z7083 u88 88),(R u100 Z185 100)⟩,⟨(R u116 Z1000 116),Z4686,(R u116 Z1000 116),(R u116 Z1000 116)⟩,⟨Z1923,(R (R Z5222 u20 20) u90 90),Z1923,Z1923⟩,⟨(R u113 Z2940 113),(R Z6179 u88 88),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z406,Z3990,(R (R Z7241 u94 94) u104 104),Z406⟩,⟨(R u22 Z1196 22),Z4807,(R u22 Z1196 22),(R u22 Z1196 22)⟩,⟨Z2240,Z5458,Z2240,Z2240⟩,⟨(R u63 Z3128 63),(R (R Z6363 u88 88) u98 98),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z605,Z4170,(R Z7472 u104 104),Z605⟩,⟨Z1401,Z4918,Z1401,Z1401⟩,⟨Z2454,Z5650,Z2454,Z2454⟩,⟨(R u63 Z3271 63),Z6584,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3579,Z6912,(R u1 Z36 1)⟩,⟨(R u15 Z766 15),Z4462,Z7665,(R u15 Z766 15)⟩,⟨(R Z1655 u94 94),Z5098,(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R u113 Z2743 113),Z6008,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u65 Z238 65),Z3763,(R (R Z7124 u94 94) u110 110),(R u65 Z238 65)⟩,⟨(R Z1070 u86 86),Z4722,(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R Z2025 u104 104),(R Z5246 u20 20),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R Z2988 u42 42),(R Z6208 u104 104),(R Z2988 u42 42),(R Z2988 u42 42)⟩⟩,⟨⟨Z473,Z4034,(R Z7277 u104 104),Z473⟩,⟨(R Z1285 u90 90),Z4827,(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨(R u100 Z2276 100),Z5506,(R u100 Z2276 100),(R u100 Z2276 100)⟩,⟨Z3195,(R Z6412 u98 98),Z3195,Z3195⟩⟩,⟨⟨(R u79 Z645 79),(R Z4210 u20 20),(R Z7506 u88 88),(R u79 Z645 79)⟩,⟨Z1438,Z4955,Z1438,Z1438⟩,⟨(R u113 Z2525 113),Z5727,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3324,Z6687,Z3324,Z3324⟩⟩⟩,⟨⟨⟨Z88,Z3619,(R Z6954 u88 88),Z88⟩,⟨(R u49 (R u1 Z831 1) 49),Z4512,(R Z7704 u94 94),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1765,Z5130,Z1765,Z1765⟩,⟨Z2806,Z6082,Z2806,Z2806⟩⟩,⟨⟨(R u15 Z318 15),Z3848,(R Z7195 u104 104),(R u15 Z318 15)⟩,⟨(R u22 Z1088 22),Z4747,(R u22 Z1088 22),(R u22 Z1088 22)⟩,⟨(R u106 Z2110 106),(R Z5290 u20 20),(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨(R u63 Z3025 63),Z6244,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u15 Z518 15),Z4070,(R (R Z7313 u88 88) u104 104),(R u15 Z518 15)⟩,⟨Z1302,Z4853,Z1302,Z1302⟩,⟨Z2303,(R Z5538 u90 90),Z2303,Z2303⟩,⟨(R u63 Z3233 63),Z6472,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z693,(R Z4252 u20 20),(R (R Z7526 u88 88) u98 98),Z693⟩,⟨Z1471,(R Z4977 u90 90),Z1471,Z1471⟩,⟨Z2541,Z5752,Z2541,Z2541⟩,⟨Z3415,Z6759,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3665,(R Z7020 u104 104),(R Z163 u36 36)⟩,⟨(R Z939 u20 20),Z4628,(R Z7743 u98 98),(R Z939 u20 20)⟩,⟨(R u116 (R u100 Z1864 100) 116),Z5178,(R u116 (R u100 Z1864 100) 116),(R u116 (R u100 Z1864 100) 116)⟩,⟨Z2859,(R Z6128 u94 94),Z2859,Z2859⟩⟩,⟨⟨Z366,Z3879,(R Z7214 u88 88),Z366⟩,⟨Z1153,(R Z4769 u20 20),Z1153,Z1153⟩,⟨(R (R u106 (R Z2187 u98 98) 106) u110 110),(R Z5418 u90 90),(R (R u106 (R Z2187 u98 98) 106) u110 110),(R (R u106 (R Z2187 u98 98) 106) u110 110)⟩,⟨(R Z3095 u52 52),Z6292,(R Z3095 u52 52),(R Z3095 u52 52)⟩⟩,⟨⟨Z579,Z4116,(R Z7406 u88 88),Z579⟩,⟨Z1370,Z4895,Z1370,Z1370⟩,⟨Z2352,(R Z5585 u90 90),Z2352,Z2352⟩,⟨(R u127 Z3254 127),(R Z6526 u94 94),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u15 Z731 15),Z4364,(R Z7552 u88 88),(R u15 Z731 15)⟩,⟨Z1507,Z5030,Z1507,Z1507⟩,⟨(R u116 (R u113 Z2621 113) 116),Z5854,(R u116 (R u113 Z2621 113) 116),(R u116 (R u113 Z2621 113) 116)⟩,⟨Z3463,(R (R Z6802 u88 88) u110 110),Z3463,Z3463⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3551,(R Z6894 u104 104),(R u65 Z22 65)⟩,⟨(R u79 Z753 79),(R Z4420 u90 90),(R (R Z7633 u94 94) u98 98),(R u79 Z753 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5068 u20 20),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u116 (R u100 Z2692 100) 116),Z5963,(R u116 (R u100 Z2692 100) 116),(R u116 (R u100 Z2692 100) 116)⟩⟩,⟨⟨Z194,Z3735,(R (R Z7088 u88 88) u104 104),Z194⟩,⟨Z1010,Z4696,Z1010,Z1010⟩,⟨(R (R u102 (R Z1973 u98 98) 102) u104 104),(R (R Z5229 u20 20) u90 90),(R (R u102 (R Z1973 u98 98) 102) u104 104),(R (R u102 (R Z1973 u98 98) 102) u104 104)⟩,⟨(R u113 Z2952 113),Z6186,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u65 Z434 65),Z3998,(R Z7246 u94 94),(R u65 Z434 65)⟩,⟨(R Z1207 u20 20),Z4811,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z2249,Z5462,Z2249,Z2249⟩,⟨(R u127 Z3153 127),(R (R Z6375 u88 88) u104 104),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z611,Z4178,Z7488,Z611⟩,⟨Z1410,(R (R Z4923 u20 20) u90 90),Z1410,Z1410⟩,⟨Z2477,Z5659,Z2477,Z2477⟩,⟨(R u127 Z3291 127),Z6600,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3587,(R Z6932 u88 88),(R u1 Z40 1)⟩,⟨(R u79 Z786 79),Z4470,Z7676,(R u79 Z786 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5103 u90 90),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u22 Z2762 22),Z6023,(R u22 Z2762 22),(R u22 Z2762 22)⟩⟩,⟨⟨Z275,Z3773,Z7165,Z275⟩,⟨Z1075,Z4730,Z1075,Z1075⟩,⟨Z2038,(R Z5256 u20 20),Z2038,Z2038⟩,⟨Z2992,Z6216,Z2992,Z2992⟩⟩,⟨⟨(R Z484 u42 42),Z4042,Z7285,(R Z484 u42 42)⟩,⟨Z1290,Z4834,Z1290,Z1290⟩,⟨(R u106 Z2280 106),(R Z5510 u90 90),(R u106 Z2280 106),(R u106 Z2280 106)⟩,⟨Z3199,Z6432,Z3199,Z3199⟩⟩,⟨⟨(R u79 Z656 79),(R Z4230 u20 20),(R Z7511 u88 88),(R u79 Z656 79)⟩,⟨(R Z1442 u90 90),Z4962,(R Z1442 u90 90),(R Z1442 u90 90)⟩,⟨(R u113 Z2529 113),Z5738,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3352,(R Z6717 u88 88),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3635,(R Z6960 u94 94),(R u1 Z104 1)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4532,(R Z7711 u94 94),(R u113 (R u65 Z857 65) 113)⟩,⟨(R Z1787 u36 36),Z5137,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u63 Z2815 63),Z6103,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u79 Z334 79),Z3859,Z7200,(R u79 Z334 79)⟩,⟨(R u22 Z1092 22),(R Z4751 u20 20),(R u22 Z1092 22),(R u22 Z1092 22)⟩,⟨(R u106 Z2116 106),(R Z5301 u20 20),(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨(R u127 Z3050 127),(R Z6252 u94 94),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u79 Z543 79),Z4078,(R Z7319 u88 88),(R u79 Z543 79)⟩,⟨Z1306,Z4857,Z1306,Z1306⟩,⟨Z2316,(R Z5562 u90 90),Z2316,Z2316⟩,⟨(R u63 Z3238 63),Z6488,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z702,Z4322,(R (R Z7532 u88 88) u104 104),Z702⟩,⟨Z1492,Z4987,Z1492,Z1492⟩,⟨(R u49 Z2549 49),Z5826,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3432,Z6771,Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R (R Z167 u20 20) u36 36),Z3686,Z7038,(R (R Z167 u20 20) u36 36)⟩,⟨Z949,Z4638,(R Z7762 u98 98),Z949⟩,⟨(R Z1894 u38 38),Z5189,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R Z2882 u52 52),(R Z6144 u104 104),(R Z2882 u52 52),(R Z2882 u52 52)⟩⟩,⟨⟨Z376,Z3883,Z7222,Z376⟩,⟨Z1174,(R Z4776 u20 20),Z1174,Z1174⟩,⟨Z2192,(R Z5427 u90 90),Z2192,Z2192⟩,⟨Z3101,Z6304,Z3101,Z3101⟩⟩,⟨⟨Z586,(R Z4124 u20 20),(R Z7412 u94 94),Z586⟩,⟨Z1381,Z4899,Z1381,Z1381⟩,⟨(R (R Z2370 u38 38) u42 42),Z5604,(R (R Z2370 u38 38) u42 42),(R (R Z2370 u38 38) u42 42)⟩,⟨(R u127 Z3258 127),(R Z6540 u98 98),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u15 Z736 15),(R Z4374 u90 90),(R Z7560 u88 88),(R u15 Z736 15)⟩,⟨(R u22 Z1511 22),Z5034,(R u22 Z1511 22),(R u22 Z1511 22)⟩,⟨(R u113 Z2632 113),Z5860,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3488,Z6813,Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3560,Z6904,(R u65 Z27 65)⟩,⟨Z758,Z4438,(R Z7637 u94 94),Z758⟩,⟨Z1617,(R Z5072 u20 20),Z1617,Z1617⟩,⟨(R u49 Z2706 49),(R Z5974 u88 88),(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R u1 Z213 1),Z3745,(R Z7094 u88 88),(R u1 Z213 1)⟩,⟨(R Z1017 u88 88),Z4706,(R Z1017 u88 88),(R Z1017 u88 88)⟩,⟨Z1977,(R (R Z5233 u20 20) u90 90),Z1977,Z1977⟩,⟨(R u113 Z2958 113),(R Z6194 u98 98),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u65 Z446 65),Z4005,(R Z7256 u98 98),(R u65 Z446 65)⟩,⟨Z1260,(R Z4815 u90 90),Z1260,Z1260⟩,⟨(R (R Z2264 u36 36) u42 42),Z5495,(R (R Z2264 u36 36) u42 42),(R (R Z2264 u36 36) u42 42)⟩,⟨(R u127 Z3164 127),(R Z6394 u88 88),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z615,Z4186,(R (R Z7494 u88 88) u104 104),Z615⟩,⟨Z1417,(R Z4931 u20 20),Z1417,Z1417⟩,⟨(R (R Z2502 u104 104) u110 110),Z5683,(R (R Z2502 u104 104) u110 110),(R (R Z2502 u104 104) u110 110)⟩,⟨(R u127 Z3296 127),Z6654,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3595,Z6941,(R u1 Z44 1)⟩,⟨(R u79 Z790 79),Z4492,(R Z7683 u110 110),(R u79 Z790 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5110 u90 90),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2781,Z6034,Z2781,Z2781⟩⟩,⟨⟨(R u102 Z286 102),Z3827,Z7183,(R u102 Z286 102)⟩,⟨(R u22 Z1080 22),Z4736,(R u22 Z1080 22),(R u22 Z1080 22)⟩,⟨(R (R Z2051 u36 36) u38 38),(R Z5263 u20 20),(R (R Z2051 u36 36) u38 38),(R (R Z2051 u36 36) u38 38)⟩,⟨(R u106 Z3003 106),Z6227,(R u106 Z3003 106),(R u106 Z3003 106)⟩⟩,⟨⟨(R u106 Z492 106),Z4050,(R Z7293 u88 88),(R u106 Z492 106)⟩,⟨Z1294,Z4838,Z1294,Z1294⟩,⟨(R u106 Z2284 106),(R Z5521 u90 90),(R u106 Z2284 106),(R u106 Z2284 106)⟩,⟨Z3208,(R Z6452 u94 94),Z3208,Z3208⟩⟩,⟨⟨(R u79 Z660 79),(R Z4238 u20 20),(R (R (R Z7515 u88 88) u94 94) u104 104),(R u79 Z660 79)⟩,⟨(R Z1446 u90 90),(R Z4966 u90 90),(R Z1446 u90 90),(R Z1446 u90 90)⟩,⟨(R u113 Z2533 113),Z5743,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3359,Z6736,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3642,(R Z6983 u94 94),(R u65 Z118 65)⟩,⟨(R Z888 u20 20),Z4540,(R Z7718 u94 94),(R Z888 u20 20)⟩,⟨(R u100 Z1797 100),Z5145,(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R u127 Z2840 127),Z6112,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u79 Z343 79),Z3863,(R (R Z7204 u88 88) u94 94),(R u79 Z343 79)⟩,⟨(R u22 Z1096 22),Z4756,(R u22 Z1096 22),(R u22 Z1096 22)⟩,⟨Z2135,(R Z5305 u20 20),Z2135,Z2135⟩,⟨(R u127 Z3061 127),Z6272,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u79 Z551 79),Z4098,(R Z7351 u94 94),(R u79 Z551 79)⟩,⟨Z1314,Z4879,Z1314,Z1314⟩,⟨Z2338,(R Z5573 u90 90),Z2338,Z2338⟩,⟨(R u63 Z3244 63),(R (R Z6494 u94 94) u98 98),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R (R Z720 u94 94) u110 110),Z4348,(R Z7541 u88 88),(R (R Z720 u94 94) u110 110)⟩,⟨(R Z1497 u94 94),Z4998,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u116 (R u113 Z2569 113) 116),Z5830,(R u116 (R u113 Z2569 113) 116),(R u116 (R u113 Z2569 113) 116)⟩,⟨Z3437,(R Z6793 u88 88),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u100 Z176 100),Z3696,(R Z7042 u94 94),(R u100 Z176 100)⟩,⟨Z961,Z4646,(R (R Z7828 u104 104) u110 110),Z961⟩,⟨(R u102 Z1901 102),(R (R Z5208 u20 20) u90 90),(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R u116 Z2886 116),(R Z6156 u110 110),(R u116 Z2886 116),(R u116 Z2886 116)⟩⟩,⟨⟨Z380,Z3974,(R Z7231 u104 104),Z380⟩,⟨(R Z1180 u88 88),(R Z4781 u20 20),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2211,Z5432,Z2211,Z2211⟩,⟨(R u116 Z3111 116),Z6332,(R u116 Z3111 116),(R u116 Z3111 116)⟩⟩,⟨⟨Z591,(R Z4136 u90 90),(R Z7435 u94 94),Z591⟩,⟨Z1390,Z4903,Z1390,Z1390⟩,⟨(R u63 (R u15 Z2411 15) 63),Z5628,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3263 127),(R (R Z6556 u98 98) u110 110),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u15 Z741 15),(R Z4390 u90 90),(R Z7567 u94 94),(R u15 Z741 15)⟩,⟨(R u22 Z1515 22),Z5048,(R u22 Z1515 22),(R u22 Z1515 22)⟩,⟨(R u116 (R u100 Z2679 100) 116),Z5867,(R u116 (R u100 Z2679 100) 116),(R u116 (R u100 Z2679 100) 116)⟩,⟨Z3496,Z6827,Z3496,Z3496⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3527,(R (R Z6841 u98 98) u104 104),(R u1 Z5 1)⟩,⟨(R u79 Z746 79),(R Z4406 u90 90),(R Z7587 u94 94),(R u79 Z746 79)⟩,⟨(R u22 Z1520 22),Z5054,(R u22 Z1520 22),(R u22 Z1520 22)⟩,⟨(R u116 (R u100 Z2685 100) 116),Z5906,(R u116 (R u100 Z2685 100) 116),(R u116 (R u100 Z2685 100) 116)⟩⟩,⟨⟨(R u100 Z182 100),Z3716,(R Z7057 u94 94),(R u100 Z182 100)⟩,⟨Z969,Z4680,Z969,Z969⟩,⟨Z1912,(R Z5219 u20 20),Z1912,Z1912⟩,⟨(R u49 Z2921 49),Z6172,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R (R Z403 u88 88) u104 104),(R Z3982 u20 20),(R (R Z7238 u94 94) u98 98),(R (R Z403 u88 88) u104 104)⟩,⟨Z1190,Z4801,Z1190,Z1190⟩,⟨Z2236,Z5450,Z2236,Z2236⟩,⟨Z3120,(R (R Z6359 u88 88) u94 94),Z3120,Z3120⟩⟩,⟨⟨Z602,Z4158,(R Z7442 u94 94),Z602⟩,⟨Z1397,Z4915,Z1397,Z1397⟩,⟨(R u127 (R u79 Z2443 79) 127),Z5644,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3268 63),(R Z6568 u98 98),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3574,Z6909,(R u65 Z32 65)⟩,⟨(R u15 Z763 15),Z4456,(R Z7647 u98 98),(R u15 Z763 15)⟩,⟨Z1631,Z5094,Z1631,Z1631⟩,⟨(R u113 Z2733 113),(R Z5990 u98 98),(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3760,Z7116,(R u65 Z232 65)⟩,⟨Z1063,Z4716,Z1063,Z1063⟩,⟨Z2002,(R Z5243 u20 20),Z2002,Z2002⟩,⟨Z2980,Z6202,Z2980,Z2980⟩⟩,⟨⟨Z455,Z4020,Z7271,Z455⟩,⟨Z1280,(R Z4823 u90 90),Z1280,Z1280⟩,⟨(R u106 Z2272 106),Z5503,(R u106 Z2272 106),(R u106 Z2272 106)⟩,⟨Z3182,Z6402,Z3182,Z3182⟩⟩,⟨⟨(R u15 Z622 15),(R (R Z4200 u20 20) u90 90),(R Z7503 u88 88),(R u15 Z622 15)⟩,⟨Z1429,(R Z4936 u20 20),Z1429,Z1429⟩,⟨(R u49 Z2511 49),Z5704,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3317,Z6682,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3616,(R (R Z6949 u88 88) u98 98),(R u65 Z66 65)⟩,⟨Z810,Z4506,(R (R Z7695 u94 94) u98 98),Z810⟩,⟨(R (R Z1735 u36 36) u38 38),Z5116,(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R u102 Z2793 102),(R Z6064 u98 98),(R u102 Z2793 102),(R u102 Z2793 102)⟩⟩,⟨⟨(R u15 Z308 15),Z3832,(R Z7192 u98 98),(R u15 Z308 15)⟩,⟨(R u22 Z1085 22),Z4743,(R u22 Z1085 22),(R u22 Z1085 22)⟩,⟨Z2096,(R Z5286 u20 20),Z2096,Z2096⟩,⟨(R u63 Z3019 63),Z6234,(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R Z506 u90 90),Z4064,(R (R Z7310 u88 88) u98 98),(R Z506 u90 90)⟩,⟨Z1299,Z4847,Z1299,Z1299⟩,⟨Z2295,(R Z5534 u90 90),Z2295,Z2295⟩,⟨(R (R Z3227 u94 94) u110 110),(R Z6466 u104 104),(R (R Z3227 u94 94) u110 110),(R (R Z3227 u94 94) u110 110)⟩⟩,⟨⟨Z690,(R Z4246 u20 20),(R (R Z7522 u88 88) u98 98),Z690⟩,⟨Z1466,(R Z4974 u90 90),Z1466,Z1466⟩,⟨(R u113 Z2538 113),Z5749,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3399,Z6752,Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3651,(R Z6990 u94 94),(R u65 Z130 65)⟩,⟨Z917,Z4550,(R (R Z7728 u94 94) u110 110),Z917⟩,⟨Z1817,Z5168,Z1817,Z1817⟩,⟨(R u127 Z2850 127),Z6120,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨Z357,Z3874,(R Z7210 u88 88),Z357⟩,⟨Z1135,Z4765,Z1135,Z1135⟩,⟨(R (R u106 (R Z2183 u98 98) 106) u110 110),(R Z5310 u20 20),(R (R u106 (R Z2183 u98 98) 106) u110 110),(R (R u106 (R Z2183 u98 98) 106) u110 110)⟩,⟨Z3087,Z6288,Z3087,Z3087⟩⟩,⟨⟨Z565,Z4110,(R (R Z7400 u88 88) u94 94),Z565⟩,⟨Z1364,Z4891,Z1364,Z1364⟩,⟨(R Z2345 u110 110),(R Z5582 u90 90),(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨(R u127 Z3251 127),(R Z6514 u94 94),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u15 Z727 15),Z4358,(R (R (R Z7548 u88 88) u104 104) u110 110),(R u15 Z727 15)⟩,⟨Z1504,Z5009,Z1504,Z1504⟩,⟨(R u49 Z2607 49),Z5835,(R u49 Z2607 49),(R u49 Z2607 49)⟩,⟨Z3458,(R Z6798 u88 88),Z3458,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3538,Z6877,(R u65 Z19 65)⟩,⟨(R u79 Z750 79),(R Z4414 u90 90),Z7618,(R u79 Z750 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5062 u20 20),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u116 (R u100 Z2689 100) 116),Z5958,(R u116 (R u100 Z2689 100) 116),(R u116 (R u100 Z2689 100) 116)⟩⟩,⟨⟨(R u100 Z186 100),Z3729,(R (R Z7084 u88 88) u94 94),(R u100 Z186 100)⟩,⟨Z1004,Z4688,Z1004,Z1004⟩,⟨(R u102 Z1960 102),(R (R Z5223 u20 20) u90 90),(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R u113 Z2943 113),(R Z6180 u88 88),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u1 Z414 1),Z3992,(R Z7242 u94 94),(R u1 Z414 1)⟩,⟨(R u22 Z1197 22),Z4808,(R u22 Z1197 22),(R u22 Z1197 22)⟩,⟨Z2241,Z5459,Z2241,Z2241⟩,⟨(R u63 Z3140 63),(R (R Z6364 u88 88) u98 98),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z606,Z4172,Z7474,Z606⟩,⟨Z1404,Z4919,Z1404,Z1404⟩,⟨Z2465,Z5651,Z2465,Z2465⟩,⟨(R u63 Z3272 63),(R Z6587 u110 110),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3581,Z6915,(R u1 Z37 1)⟩,⟨(R u15 Z767 15),Z4464,(R Z7671 u104 104),(R u15 Z767 15)⟩,⟨(R (R Z1656 u88 88) u94 94),Z5099,(R (R Z1656 u88 88) u94 94),(R (R Z1656 u88 88) u94 94)⟩,⟨(R u113 Z2744 113),Z6010,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3764,(R Z7126 u94 94),(R u65 Z239 65)⟩,⟨(R Z1071 u86 86),Z4724,(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R Z2027 u104 104),(R Z5247 u20 20),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R Z2989 u42 42),Z6210,(R Z2989 u42 42),(R Z2989 u42 42)⟩⟩,⟨⟨(R Z481 u42 42),Z4036,Z7278,(R Z481 u42 42)⟩,⟨(R Z1286 u90 90),Z4830,(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨(R u100 Z2277 100),Z5507,(R u100 Z2277 100),(R u100 Z2277 100)⟩,⟨Z3196,Z6416,Z3196,Z3196⟩⟩,⟨⟨(R u79 Z646 79),(R Z4212 u20 20),(R Z7507 u88 88),(R u79 Z646 79)⟩,⟨Z1439,Z4958,Z1439,Z1439⟩,⟨(R u113 Z2526 113),Z5728,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3327,Z6688,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3620,(R (R Z6955 u88 88) u110 110),(R u1 Z91 1)⟩,⟨(R u113 (R u65 Z847 65) 113),Z4522,(R Z7707 u94 94),(R u113 (R u65 Z847 65) 113)⟩,⟨Z1782,Z5133,Z1782,Z1782⟩,⟨(R u63 Z2808 63),Z6084,(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨(R u15 Z320 15),Z3849,Z7196,(R u15 Z320 15)⟩,⟨(R u22 Z1089 22),Z4748,(R u22 Z1089 22),(R u22 Z1089 22)⟩,⟨(R u106 Z2112 106),(R Z5291 u20 20),(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨(R u63 Z3037 63),Z6246,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u15 Z519 15),Z4072,(R Z7315 u88 88),(R u15 Z519 15)⟩,⟨Z1303,Z4854,Z1303,Z1303⟩,⟨Z2304,(R Z5539 u90 90),Z2304,Z2304⟩,⟨(R u63 Z3234 63),Z6474,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z694,(R Z4314 u90 90),(R (R (R Z7527 u88 88) u98 98) u110 110),Z694⟩,⟨Z1473,(R Z4978 u90 90),Z1473,Z1473⟩,⟨(R u49 Z2546 49),Z5823,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3417,Z6762,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z3680,(R Z7021 u104 104),(R (R Z164 u20 20) u36 36)⟩,⟨(R Z940 u20 20),Z4630,(R Z7754 u98 98),(R Z940 u20 20)⟩,⟨(R (R u100 (R Z1866 u98 98) 100) u104 104),Z5184,(R (R u100 (R Z1866 u98 98) 100) u104 104),(R (R u100 (R Z1866 u98 98) 100) u104 104)⟩,⟨Z2875,(R Z6130 u98 98),Z2875,Z2875⟩⟩,⟨⟨Z369,Z3880,Z7215,Z369⟩,⟨Z1167,(R (R Z4770 u20 20) u90 90),Z1167,Z1167⟩,⟨(R (R u106 (R Z2188 u98 98) 106) u110 110),(R Z5419 u90 90),(R (R u106 (R Z2188 u98 98) 106) u110 110),(R (R u106 (R Z2188 u98 98) 106) u110 110)⟩,⟨(R Z3096 u52 52),(R Z6294 u88 88),(R Z3096 u52 52),(R Z3096 u52 52)⟩⟩,⟨⟨Z580,Z4118,(R (R Z7407 u88 88) u110 110),Z580⟩,⟨Z1371,Z4896,Z1371,Z1371⟩,⟨Z2358,(R Z5586 u90 90),Z2358,Z2358⟩,⟨(R u127 Z3255 127),(R Z6527 u94 94),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u15 Z732 15),Z4366,(R Z7555 u88 88),(R u15 Z732 15)⟩,⟨(R u22 Z1508 22),Z5031,(R u22 Z1508 22),(R u22 Z1508 22)⟩,⟨(R u116 (R u113 Z2622 113) 116),Z5855,(R u116 (R u113 Z2622 113) 116),(R u116 (R u113 Z2622 113) 116)⟩,⟨Z3464,(R Z6804 u88 88),Z3464,Z3464⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3553,Z6901,(R u65 Z23 65)⟩,⟨(R u79 Z754 79),Z4422,(R Z7634 u94 94),(R u79 Z754 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5069 u20 20),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u116 (R u100 Z2693 100) 116),Z5964,(R u116 (R u100 Z2693 100) 116),(R u116 (R u100 Z2693 100) 116)⟩⟩,⟨⟨(R u1 Z200 1),Z3737,(R Z7090 u88 88),(R u1 Z200 1)⟩,⟨(R u116 Z1011 116),Z4698,(R u116 Z1011 116),(R u116 Z1011 116)⟩,⟨(R (R (R u102 Z1974 102) u104 104) u110 110),(R (R Z5230 u20 20) u90 90),(R (R (R u102 Z1974 102) u104 104) u110 110),(R (R (R u102 Z1974 102) u104 104) u110 110)⟩,⟨(R u113 Z2953 113),Z6188,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u65 Z437 65),Z4000,(R Z7247 u94 94),(R u65 Z437 65)⟩,⟨Z1235,Z4812,Z1235,Z1235⟩,⟨Z2252,Z5463,Z2252,Z2252⟩,⟨(R u127 Z3154 127),(R (R Z6376 u88 88) u104 104),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z612,Z4180,(R Z7489 u88 88),Z612⟩,⟨Z1413,(R Z4924 u20 20),Z1413,Z1413⟩,⟨Z2478,Z5660,Z2478,Z2478⟩,⟨(R u127 Z3292 127),Z6610,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3589,Z6934,(R u1 Z41 1)⟩,⟨(R u79 Z787 79),Z4472,(R Z7678 u110 110),(R u79 Z787 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5104 u90 90),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u22 Z2766 22),Z6026,(R u22 Z2766 22),(R u22 Z2766 22)⟩⟩,⟨⟨(R u102 Z277 102),Z3813,Z7173,(R u102 Z277 102)⟩,⟨(R u22 Z1077 22),Z4732,(R u22 Z1077 22),(R u22 Z1077 22)⟩,⟨Z2039,(R Z5257 u20 20),Z2039,Z2039⟩,⟨(R u106 Z2994 106),(R Z6218 u110 110),(R u106 Z2994 106),(R u106 Z2994 106)⟩⟩,⟨⟨(R Z485 u42 42),Z4044,Z7286,(R Z485 u42 42)⟩,⟨Z1291,Z4835,Z1291,Z1291⟩,⟨(R u106 Z2281 106),(R Z5517 u90 90),(R u106 Z2281 106),(R u106 Z2281 106)⟩,⟨Z3200,Z6446,Z3200,Z3200⟩⟩,⟨⟨(R u79 Z657 79),(R Z4232 u20 20),(R (R (R Z7512 u88 88) u94 94) u98 98),(R u79 Z657 79)⟩,⟨(R Z1443 u90 90),Z4963,(R Z1443 u90 90),(R Z1443 u90 90)⟩,⟨(R u113 Z2530 113),Z5739,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3353,(R Z6720 u94 94),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3637,(R Z6971 u94 94),(R u65 Z115 65)⟩,⟨Z864,Z4534,(R (R (R Z7714 u94 94) u104 104) u110 110),Z864⟩,⟨(R Z1788 u36 36),Z5140,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u63 Z2826 63),Z6104,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u79 Z335 79),Z3860,Z7201,(R u79 Z335 79)⟩,⟨(R u22 Z1093 22),Z4753,(R u22 Z1093 22),(R u22 Z1093 22)⟩,⟨(R u106 Z2119 106),(R Z5302 u20 20),(R u106 Z2119 106),(R u106 Z2119 106)⟩,⟨(R u127 Z3051 127),(R Z6254 u98 98),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u79 Z544 79),Z4080,Z7327,(R u79 Z544 79)⟩,⟨Z1307,Z4858,Z1307,Z1307⟩,⟨Z2317,(R Z5563 u90 90),Z2317,Z2317⟩,⟨(R u63 Z3239 63),Z6490,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨Z708,Z4326,(R Z7534 u88 88),Z708⟩,⟨(R Z1494 u94 94),Z4988,(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨(R u49 Z2550 49),Z5827,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3433,Z6777,Z3433,Z3433⟩⟩⟩,⟨⟨⟨Z173,Z3688,(R Z7039 u88 88),Z173⟩,⟨Z950,Z4640,(R Z7768 u98 98),Z950⟩,⟨(R Z1896 u38 38),Z5190,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨Z2883,Z6148,Z2883,Z2883⟩⟩,⟨⟨Z377,Z3884,Z7225,Z377⟩,⟨(R Z1176 u88 88),(R Z4778 u20 20),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2193,(R Z5428 u90 90),Z2193,Z2193⟩,⟨(R u116 Z3106 116),(R Z6310 u98 98),(R u116 Z3106 116),(R u116 Z3106 116)⟩⟩,⟨⟨Z588,Z4130,(R Z7416 u104 104),Z588⟩,⟨Z1382,Z4900,Z1382,Z1382⟩,⟨(R (R Z2373 u38 38) u42 42),Z5605,(R (R Z2373 u38 38) u42 42),(R (R Z2373 u38 38) u42 42)⟩,⟨(R u127 Z3259 127),(R (R Z6544 u98 98) u104 104),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u15 Z737 15),(R Z4376 u90 90),(R (R Z7562 u88 88) u110 110),(R u15 Z737 15)⟩,⟨Z1512,Z5042,Z1512,Z1512⟩,⟨(R u113 Z2633 113),Z5863,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3489,Z6816,Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3561,Z6905,(R u65 Z28 65)⟩,⟨(R u15 Z759 15),Z4446,(R (R Z7639 u94 94) u110 110),(R u15 Z759 15)⟩,⟨Z1627,(R Z5088 u90 90),Z1627,Z1627⟩,⟨(R u49 Z2719 49),Z5978,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3746,Z7095,(R u65 Z221 65)⟩,⟨Z1023,Z4708,Z1023,Z1023⟩,⟨Z1978,(R (R Z5234 u20 20) u90 90),Z1978,Z1978⟩,⟨Z2961,(R Z6195 u98 98),Z2961,Z2961⟩⟩,⟨⟨(R u65 Z447 65),Z4006,Z7260,(R u65 Z447 65)⟩,⟨Z1261,(R Z4818 u90 90),Z1261,Z1261⟩,⟨(R (R Z2268 u36 36) u42 42),Z5496,(R (R Z2268 u36 36) u42 42),(R (R Z2268 u36 36) u42 42)⟩,⟨(R u127 Z3165 127),(R Z6395 u88 88),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z616,Z4188,(R Z7496 u88 88),Z616⟩,⟨Z1425,(R Z4932 u20 20),Z1425,Z1425⟩,⟨(R Z2503 u110 110),Z5693,(R Z2503 u110 110),(R Z2503 u110 110)⟩,⟨(R u127 Z3297 127),Z6656,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3596,Z6944,(R u1 Z45 1)⟩,⟨(R u79 Z791 79),Z4494,(R Z7684 u110 110),(R u79 Z791 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5111 u90 90),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u102 Z2782 102),(R Z6046 u88 88),(R u102 Z2782 102),(R u102 Z2782 102)⟩⟩,⟨⟨(R u102 Z288 102),Z3828,Z7186,(R u102 Z288 102)⟩,⟨(R u22 Z1081 22),(R Z4737 u90 90),(R u22 Z1081 22),(R u22 Z1081 22)⟩,⟨(R (R Z2052 u36 36) u38 38),(R Z5264 u20 20),(R (R Z2052 u36 36) u38 38),(R (R Z2052 u36 36) u38 38)⟩,⟨(R u106 Z3005 106),Z6228,(R u106 Z3005 106),(R u106 Z3005 106)⟩⟩,⟨⟨Z496,Z4052,(R Z7296 u94 94),Z496⟩,⟨Z1295,Z4841,Z1295,Z1295⟩,⟨(R u100 Z2285 100),(R Z5528 u90 90),(R u100 Z2285 100),(R u100 Z2285 100)⟩,⟨Z3214,(R Z6454 u98 98),Z3214,Z3214⟩⟩,⟨⟨Z671,(R Z4239 u20 20),(R (R Z7517 u88 88) u94 94),Z671⟩,⟨Z1447,(R Z4967 u90 90),Z1447,Z1447⟩,⟨(R u113 Z2534 113),Z5744,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3392,Z6743,Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3644,(R Z6984 u94 94),(R u65 Z126 65)⟩,⟨(R (R Z912 u86 86) u90 90),Z4542,(R Z7721 u94 94),(R (R Z912 u86 86) u90 90)⟩,⟨(R u100 Z1798 100),Z5146,(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨(R u127 Z2841 127),(R Z6114 u88 88),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u79 Z344 79),Z3864,(R (R Z7205 u88 88) u98 98),(R u79 Z344 79)⟩,⟨(R u22 Z1100 22),Z4757,(R u22 Z1100 22),(R u22 Z1100 22)⟩,⟨(R u106 Z2165 106),(R Z5306 u20 20),(R u106 Z2165 106),(R u106 Z2165 106)⟩,⟨(R u127 Z3062 127),Z6276,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u79 Z555 79),Z4100,(R Z7357 u98 98),(R u79 Z555 79)⟩,⟨Z1341,Z4881,Z1341,Z1341⟩,⟨Z2339,(R Z5575 u90 90),Z2339,Z2339⟩,⟨(R u63 Z3247 63),(R (R Z6496 u94 94) u98 98),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R (R Z721 u94 94) u110 110),Z4350,(R Z7544 u88 88),(R (R Z721 u94 94) u110 110)⟩,⟨Z1499,Z5001,Z1499,Z1499⟩,⟨(R u116 (R u113 Z2571 113) 116),Z5831,(R u116 (R u113 Z2571 113) 116),(R u116 (R u113 Z2571 113) 116)⟩,⟨Z3451,(R Z6794 u88 88),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u100 Z177 100),Z3697,Z7045,(R u100 Z177 100)⟩,⟨Z964,Z4648,(R Z7832 u104 104),Z964⟩,⟨(R u102 Z1905 102),(R Z5209 u20 20),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u116 Z2896 116),Z6164,(R u116 Z2896 116),(R u116 Z2896 116)⟩⟩,⟨⟨Z390,Z3976,Z7233,Z390⟩,⟨Z1181,(R Z4782 u20 20),Z1181,Z1181⟩,⟨Z2212,Z5440,Z2212,Z2212⟩,⟨(R u116 Z3112 116),(R Z6350 u88 88),(R u116 Z3112 116),(R u116 Z3112 116)⟩⟩,⟨⟨Z593,Z4138,(R Z7436 u94 94),Z593⟩,⟨Z1392,(R Z4904 u20 20),Z1392,Z1392⟩,⟨(R u63 (R u15 Z2417 15) 63),Z5629,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3264,(R Z6562 u98 98),Z3264,Z3264⟩⟩,⟨⟨(R u79 Z742 79),(R Z4392 u90 90),Z7577,(R u79 Z742 79)⟩,⟨Z1516,Z5050,Z1516,Z1516⟩,⟨(R u116 Z2680 116),Z5869,(R u116 Z2680 116),(R u116 Z2680 116)⟩,⟨Z3498,Z6828,Z3498,Z3498⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3530,(R (R Z6865 u104 104) u110 110),(R u1 Z6 1)⟩,⟨(R u79 Z747 79),(R Z4408 u90 90),(R Z7592 u98 98),(R u79 Z747 79)⟩,⟨Z1553,Z5055,Z1553,Z1553⟩,⟨(R u116 Z2686 116),Z5907,(R u116 Z2686 116),(R u116 Z2686 116)⟩⟩,⟨⟨(R u100 Z183 100),Z3719,(R Z7071 u94 94),(R u100 Z183 100)⟩,⟨Z998,Z4682,Z998,Z998⟩,⟨Z1913,(R Z5220 u20 20),Z1913,Z1913⟩,⟨(R u49 Z2930 49),Z6174,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R (R Z404 u88 88) u104 104),(R Z3983 u20 20),(R Z7239 u94 94),(R (R Z404 u88 88) u104 104)⟩,⟨Z1191,Z4802,Z1191,Z1191⟩,⟨Z2237,Z5451,Z2237,Z2237⟩,⟨Z3124,(R (R Z6360 u88 88) u94 94),Z3124,Z3124⟩⟩,⟨⟨Z603,Z4160,(R Z7443 u94 94),Z603⟩,⟨Z1398,Z4916,Z1398,Z1398⟩,⟨(R u127 (R u79 Z2446 79) 127),Z5647,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 Z3269 63),Z6580,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3575,(R Z6910 u104 104),(R u65 Z34 65)⟩,⟨(R u15 Z764 15),Z4458,(R Z7650 u98 98),(R u15 Z764 15)⟩,⟨(R (R Z1653 u88 88) u94 94),Z5096,(R (R Z1653 u88 88) u94 94),(R (R Z1653 u88 88) u94 94)⟩,⟨(R u113 Z2738 113),(R Z5992 u98 98),(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3761,Z7117,(R u65 Z233 65)⟩,⟨Z1064,Z4718,Z1064,Z1064⟩,⟨Z2016,(R Z5244 u20 20),Z2016,Z2016⟩,⟨Z2983,Z6204,Z2983,Z2983⟩⟩,⟨⟨Z459,Z4028,(R Z7273 u104 104),Z459⟩,⟨(R Z1282 u90 90),(R Z4824 u90 90),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u100 Z2273 100),Z5504,(R u100 Z2273 100),(R u100 Z2273 100)⟩,⟨Z3188,Z6404,Z3188,Z3188⟩⟩,⟨⟨(R u15 Z631 15),(R Z4202 u20 20),(R Z7504 u88 88),(R u15 Z631 15)⟩,⟨Z1430,(R Z4952 u90 90),Z1430,Z1430⟩,⟨(R u49 Z2515 49),Z5705,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3318,Z6684,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3617,(R Z6950 u88 88),(R u65 Z67 65)⟩,⟨(R u49 (R u1 Z821 1) 49),Z4508,(R (R Z7701 u94 94) u110 110),(R u49 (R u1 Z821 1) 49)⟩,⟨(R (R Z1736 u36 36) u42 42),Z5124,(R (R Z1736 u36 36) u42 42),(R (R Z1736 u36 36) u42 42)⟩,⟨(R u102 Z2796 102),Z6068,(R u102 Z2796 102),(R u102 Z2796 102)⟩⟩,⟨⟨(R u15 Z309 15),Z3842,Z7193,(R u15 Z309 15)⟩,⟨(R u22 Z1086 22),Z4745,(R u22 Z1086 22),(R u22 Z1086 22)⟩,⟨(R Z2107 u42 42),(R Z5288 u20 20),(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u63 Z3023 63),(R Z6238 u88 88),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨Z512,(R Z4066 u90 90),(R Z7311 u88 88),Z512⟩,⟨Z1300,Z4848,Z1300,Z1300⟩,⟨Z2300,(R Z5536 u90 90),Z2300,Z2300⟩,⟨(R (R Z3228 u94 94) u110 110),(R Z6467 u104 104),(R (R Z3228 u94 94) u110 110),(R (R Z3228 u94 94) u110 110)⟩⟩,⟨⟨Z691,(R Z4248 u20 20),(R (R Z7523 u88 88) u98 98),Z691⟩,⟨Z1467,(R Z4975 u90 90),Z1467,Z1467⟩,⟨(R u113 Z2539 113),Z5750,(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨Z3412,(R Z6753 u94 94),Z3412,Z3412⟩⟩⟩,⟨⟨⟨Z139,Z3661,(R Z6991 u94 94),Z139⟩,⟨Z937,Z4552,(R Z7732 u94 94),Z937⟩,⟨(R u116 (R u100 Z1852 100) 116),Z5169,(R u116 (R u100 Z1852 100) 116),(R u116 (R u100 Z1852 100) 116)⟩,⟨(R u127 Z2852 127),Z6122,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨Z359,Z3875,(R (R Z7211 u88 88) u110 110),Z359⟩,⟨Z1141,Z4766,Z1141,Z1141⟩,⟨(R (R u106 (R Z2184 u98 98) 106) u110 110),(R Z5311 u20 20),(R (R u106 (R Z2184 u98 98) 106) u110 110),(R (R u106 (R Z2184 u98 98) 106) u110 110)⟩,⟨(R Z3093 u52 52),Z6290,(R Z3093 u52 52),(R Z3093 u52 52)⟩⟩,⟨⟨Z569,Z4112,(R (R Z7401 u88 88) u98 98),Z569⟩,⟨Z1366,Z4892,Z1366,Z1366⟩,⟨Z2347,(R Z5583 u90 90),Z2347,Z2347⟩,⟨(R u127 Z3252 127),(R Z6516 u94 94),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u15 Z728 15),Z4360,(R (R Z7550 u88 88) u104 104),(R u15 Z728 15)⟩,⟨(R u22 Z1505 22),Z5010,(R u22 Z1505 22),(R u22 Z1505 22)⟩,⟨(R u49 Z2609 49),Z5836,(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3460,(R (R Z6799 u88 88) u104 104),Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3540,Z6884,(R u65 Z20 65)⟩,⟨(R u79 Z751 79),(R Z4416 u90 90),(R Z7623 u110 110),(R u79 Z751 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5065 u20 20),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u116 (R u100 Z2690 100) 116),Z5960,(R u116 (R u100 Z2690 100) 116),(R u116 (R u100 Z2690 100) 116)⟩⟩,⟨⟨(R u100 Z187 100),Z3730,(R (R Z7085 u88 88) u98 98),(R u100 Z187 100)⟩,⟨(R u116 Z1005 116),Z4692,(R u116 Z1005 116),(R u116 Z1005 116)⟩,⟨(R (R (R u102 (R Z1971 u98 98) 102) u104 104) u110 110),(R (R Z5224 u20 20) u90 90),(R (R (R u102 (R Z1971 u98 98) 102) u104 104) u110 110),(R (R (R u102 (R Z1971 u98 98) 102) u104 104) u110 110)⟩,⟨(R u113 Z2946 113),Z6182,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u1 Z415 1),(R Z3994 u90 90),(R Z7243 u94 94),(R u1 Z415 1)⟩,⟨(R u22 Z1198 22),Z4809,(R u22 Z1198 22),(R u22 Z1198 22)⟩,⟨Z2242,Z5460,Z2242,Z2242⟩,⟨(R u127 Z3151 127),(R Z6370 u88 88),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z607,Z4174,Z7481,Z607⟩,⟨Z1406,Z4920,Z1406,Z1406⟩,⟨Z2469,Z5655,Z2469,Z2469⟩,⟨(R u63 Z3273 63),(R Z6588 u110 110),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3582,Z6916,(R u1 Z38 1)⟩,⟨(R u15 Z768 15),Z4466,(R Z7672 u104 104),(R u15 Z768 15)⟩,⟨(R Z1657 u88 88),Z5100,(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u113 Z2745 113),(R Z6015 u110 110),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨Z247,Z3765,(R Z7127 u94 94),Z247⟩,⟨(R Z1072 u86 86),Z4726,(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R Z2028 u104 104),(R Z5254 u20 20),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R Z2990 u42 42),Z6212,(R Z2990 u42 42),(R Z2990 u42 42)⟩⟩,⟨⟨(R Z482 u42 42),Z4038,Z7281,(R Z482 u42 42)⟩,⟨Z1287,Z4832,Z1287,Z1287⟩,⟨Z2278,Z5508,Z2278,Z2278⟩,⟨Z3197,Z6428,Z3197,Z3197⟩⟩,⟨⟨(R u79 Z647 79),(R Z4222 u20 20),(R (R Z7508 u88 88) u110 110),(R u79 Z647 79)⟩,⟨Z1440,Z4960,Z1440,Z1440⟩,⟨(R u113 Z2527 113),Z5729,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3328,Z6711,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3632,(R Z6957 u88 88),(R u1 Z92 1)⟩,⟨(R u113 (R u65 Z853 65) 113),Z4524,(R (R Z7708 u94 94) u110 110),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1783,Z5134,Z1783,Z1783⟩,⟨(R u63 Z2811 63),Z6099,(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R u79 Z328 79),Z3854,Z7197,(R u79 Z328 79)⟩,⟨(R u22 Z1090 22),Z4749,(R u22 Z1090 22),(R u22 Z1090 22)⟩,⟨(R u106 Z2113 106),(R Z5299 u20 20),(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨(R u127 Z3045 127),Z6248,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u15 Z531 15),Z4074,(R (R Z7316 u88 88) u110 110),(R u15 Z531 15)⟩,⟨Z1304,Z4855,Z1304,Z1304⟩,⟨Z2305,(R Z5540 u90 90),Z2305,Z2305⟩,⟨(R u63 Z3235 63),Z6476,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z695,(R Z4316 u90 90),(R (R Z7529 u88 88) u98 98),Z695⟩,⟨Z1490,Z4980,Z1490,Z1490⟩,⟨(R u49 Z2547 49),Z5824,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3418,(R Z6769 u98 98),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),Z3683,Z7029,(R (R Z165 u20 20) u36 36)⟩,⟨(R Z941 u20 20),Z4634,(R (R Z7759 u98 98) u110 110),(R Z941 u20 20)⟩,⟨Z1871,Z5187,Z1871,Z1871⟩,⟨(R Z2880 u52 52),(R Z6132 u98 98),(R Z2880 u52 52),(R Z2880 u52 52)⟩⟩,⟨⟨Z372,Z3881,(R Z7216 u94 94),Z372⟩,⟨Z1168,(R Z4772 u20 20),Z1168,Z1168⟩,⟨Z2189,(R Z5420 u90 90),Z2189,Z2189⟩,⟨(R Z3097 u52 52),(R Z6296 u88 88),(R Z3097 u52 52),(R Z3097 u52 52)⟩⟩,⟨⟨Z581,Z4120,(R Z7409 u88 88),Z581⟩,⟨Z1375,Z4897,Z1375,Z1375⟩,⟨Z2364,Z5600,Z2364,Z2364⟩,⟨(R u127 Z3256 127),(R Z6532 u94 94),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u15 Z734 15),(R Z4370 u90 90),(R (R Z7557 u88 88) u110 110),(R u15 Z734 15)⟩,⟨(R u22 Z1509 22),Z5032,(R u22 Z1509 22),(R u22 Z1509 22)⟩,⟨(R u116 (R u113 Z2623 113) 116),Z5856,(R u116 (R u113 Z2623 113) 116),(R u116 (R u113 Z2623 113) 116)⟩,⟨Z3465,(R Z6805 u88 88),Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3555,Z6902,(R u65 Z24 65)⟩,⟨(R u79 Z755 79),Z4426,(R Z7635 u94 94),(R u79 Z755 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5070 u20 20),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u116 Z2695 116),Z5966,(R u116 Z2695 116),(R u116 Z2695 116)⟩⟩,⟨⟨(R u1 Z201 1),Z3739,(R (R Z7091 u88 88) u110 110),(R u1 Z201 1)⟩,⟨(R u116 Z1012 116),Z4700,(R u116 Z1012 116),(R u116 Z1012 116)⟩,⟨(R (R u102 (R Z1975 u98 98) 102) u110 110),(R (R Z5231 u20 20) u90 90),(R (R u102 (R Z1975 u98 98) 102) u110 110),(R (R u102 (R Z1975 u98 98) 102) u110 110)⟩,⟨(R u113 Z2955 113),(R Z6190 u94 94),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u65 Z440 65),Z4002,(R Z7252 u98 98),(R u65 Z440 65)⟩,⟨Z1236,(R Z4813 u90 90),Z1236,Z1236⟩,⟨Z2261,Z5485,Z2261,Z2261⟩,⟨(R u127 Z3162 127),(R (R Z6387 u88 88) u110 110),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z613,Z4182,(R (R Z7490 u88 88) u94 94),Z613⟩,⟨(R Z1415 u20 20),(R Z4926 u20 20),(R Z1415 u20 20),(R Z1415 u20 20)⟩,⟨Z2479,Z5662,Z2479,Z2479⟩,⟨(R u127 Z3293 127),Z6612,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3591,(R Z6935 u94 94),(R u1 Z42 1)⟩,⟨(R u79 Z788 79),Z4482,Z7680,(R u79 Z788 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5107 u90 90),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u22 Z2768 22),Z6027,(R u22 Z2768 22),(R u22 Z2768 22)⟩⟩,⟨⟨(R u102 Z282 102),Z3823,(R Z7174 u88 88),(R u102 Z282 102)⟩,⟨(R u22 Z1078 22),Z4733,(R u22 Z1078 22),(R u22 Z1078 22)⟩,⟨Z2040,(R Z5260 u20 20),Z2040,Z2040⟩,⟨(R u106 Z2997 106),(R Z6220 u110 110),(R u106 Z2997 106),(R u106 Z2997 106)⟩⟩,⟨⟨Z486,Z4046,(R Z7288 u110 110),Z486⟩,⟨Z1292,Z4836,Z1292,Z1292⟩,⟨(R u106 (R u100 Z2282 100) 106),(R Z5518 u90 90),(R u106 (R u100 Z2282 100) 106),(R u106 (R u100 Z2282 100) 106)⟩,⟨Z3201,Z6448,Z3201,Z3201⟩⟩,⟨⟨(R u79 Z658 79),(R Z4236 u20 20),(R (R Z7513 u88 88) u94 94),(R u79 Z658 79)⟩,⟨(R Z1444 u90 90),Z4964,(R Z1444 u90 90),(R Z1444 u90 90)⟩,⟨(R u113 Z2531 113),Z5740,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3355,(R Z6727 u110 110),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3639,Z6980,(R u65 Z116 65)⟩,⟨(R u22 Z881 22),Z4536,(R (R Z7716 u94 94) u104 104),(R u22 Z881 22)⟩,⟨(R Z1789 u36 36),Z5143,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u127 Z2834 127),Z6106,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u79 Z340 79),Z3861,(R Z7202 u88 88),(R u79 Z340 79)⟩,⟨(R u22 Z1094 22),(R Z4754 u90 90),(R u22 Z1094 22),(R u22 Z1094 22)⟩,⟨Z2121,(R Z5303 u20 20),Z2121,Z2121⟩,⟨(R u127 Z3056 127),(R Z6256 u98 98),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u79 Z545 79),Z4090,(R Z7332 u94 94),(R u79 Z545 79)⟩,⟨Z1308,Z4877,Z1308,Z1308⟩,⟨Z2318,(R Z5564 u90 90),Z2318,Z2318⟩,⟨(R u63 Z3241 63),Z6491,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R Z718 u94 94),Z4328,(R Z7537 u88 88),(R Z718 u94 94)⟩,⟨(R Z1495 u94 94),Z4989,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u49 Z2551 49),Z5828,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3434,(R Z6779 u88 88),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u100 Z174 100),Z3690,Z7040,(R u100 Z174 100)⟩,⟨Z951,Z4642,Z7790,Z951⟩,⟨(R u102 Z1899 102),Z5191,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R Z2884 u52 52),Z6150,(R Z2884 u52 52),(R Z2884 u52 52)⟩⟩,⟨⟨Z378,Z3885,Z7226,Z378⟩,⟨(R Z1177 u88 88),(R Z4779 u20 20),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2199,(R Z5429 u90 90),Z2199,Z2199⟩,⟨(R u116 Z3108 116),(R Z6312 u98 98),(R u116 Z3108 116),(R u116 Z3108 116)⟩⟩,⟨⟨Z589,Z4132,(R Z7423 u94 94),Z589⟩,⟨Z1388,Z4901,Z1388,Z1388⟩,⟨(R (R Z2374 u38 38) u42 42),Z5606,(R (R Z2374 u38 38) u42 42),(R (R Z2374 u38 38) u42 42)⟩,⟨(R u127 Z3260 127),(R Z6548 u98 98),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u15 Z738 15),(R Z4378 u90 90),(R (R Z7563 u88 88) u110 110),(R u15 Z738 15)⟩,⟨Z1513,Z5044,Z1513,Z1513⟩,⟨(R u113 Z2635 113),Z5864,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3493,(R Z6818 u94 94),Z3493,Z3493⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3564,(R Z6906 u94 94),(R u65 Z29 65)⟩,⟨(R u15 Z760 15),Z4448,(R Z7641 u94 94),(R u15 Z760 15)⟩,⟨Z1628,Z5089,Z1628,Z1628⟩,⟨(R u113 Z2727 113),Z5980,(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨(R u65 Z225 65),Z3756,(R Z7096 u94 94),(R u65 Z225 65)⟩,⟨(R u22 Z1025 22),Z4710,(R u22 Z1025 22),(R u22 Z1025 22)⟩,⟨Z1981,(R Z5236 u20 20),Z1981,Z1981⟩,⟨Z2965,(R Z6196 u98 98),Z2965,Z2965⟩⟩,⟨⟨(R u65 Z449 65),Z4007,Z7263,(R u65 Z449 65)⟩,⟨Z1273,(R Z4820 u90 90),Z1273,Z1273⟩,⟨(R u106 Z2269 106),Z5497,(R u106 Z2269 106),(R u106 Z2269 106)⟩,⟨(R u127 Z3166 127),(R Z6398 u88 88),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z617,(R Z4194 u20 20),(R Z7500 u88 88),Z617⟩,⟨Z1426,(R Z4933 u20 20),Z1426,Z1426⟩,⟨(R (R Z2504 u104 104) u110 110),Z5701,(R (R Z2504 u104 104) u110 110),(R (R Z2504 u104 104) u110 110)⟩,⟨(R u127 Z3298 127),Z6668,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3613,(R Z6946 u88 88),(R u65 Z62 65)⟩,⟨(R u79 Z792 79),Z4498,Z7687,(R u79 Z792 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5112 u90 90),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u102 Z2787 102),Z6052,(R u102 Z2787 102),(R u102 Z2787 102)⟩⟩,⟨⟨(R u102 Z291 102),Z3829,(R Z7188 u88 88),(R u102 Z291 102)⟩,⟨(R u22 Z1082 22),Z4738,(R u22 Z1082 22),(R u22 Z1082 22)⟩,⟨(R (R Z2053 u36 36) u38 38),(R Z5265 u20 20),(R (R Z2053 u36 36) u38 38),(R (R Z2053 u36 36) u38 38)⟩,⟨(R u106 Z3008 106),Z6230,(R u106 Z3008 106),(R u106 Z3008 106)⟩⟩,⟨⟨(R u106 Z498 106),(R Z4054 u20 20),Z7302,(R u106 Z498 106)⟩,⟨Z1296,Z4844,Z1296,Z1296⟩,⟨(R u100 Z2286 100),(R Z5529 u90 90),(R u100 Z2286 100),(R u100 Z2286 100)⟩,⟨(R Z3224 u110 110),(R Z6456 u98 98),(R Z3224 u110 110),(R Z3224 u110 110)⟩⟩,⟨⟨Z680,(R Z4240 u20 20),(R (R (R Z7518 u88 88) u94 94) u110 110),Z680⟩,⟨Z1452,(R Z4968 u90 90),Z1452,Z1452⟩,⟨(R u113 Z2535 113),Z5746,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3393,Z6746,Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3645,(R (R Z6985 u94 94) u104 104),(R u65 Z127 65)⟩,⟨(R Z913 u86 86),Z4544,(R (R Z7723 u94 94) u110 110),(R Z913 u86 86)⟩,⟨(R u100 Z1799 100),Z5147,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u127 Z2846 127),(R Z6115 u88 88),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u79 Z346 79),Z3866,(R Z7206 u88 88),(R u79 Z346 79)⟩,⟨(R u22 Z1101 22),Z4760,(R u22 Z1101 22),(R u22 Z1101 22)⟩,⟨(R u106 Z2166 106),(R Z5307 u20 20),(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨(R u127 Z3063 127),(R Z6278 u110 110),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u79 Z556 79),Z4104,Z7383,(R u79 Z556 79)⟩,⟨Z1343,Z4882,Z1343,Z1343⟩,⟨(R Z2342 u110 110),(R Z5577 u90 90),(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨(R u127 Z3248 127),(R Z6500 u94 94),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R (R Z722 u94 94) u110 110),Z4352,(R Z7545 u88 88),(R (R Z722 u94 94) u110 110)⟩,⟨Z1501,Z5004,Z1501,Z1501⟩,⟨(R u113 Z2572 113),Z5832,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3452,(R (R Z6795 u88 88) u94 94),Z3452,Z3452⟩⟩⟩,⟨⟨⟨Z179,Z3701,Z7051,Z179⟩,⟨Z965,Z4674,Z7836,Z965⟩,⟨(R u102 Z1906 102),(R Z5211 u20 20),(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R (R Z2909 u88 88) u104 104),Z6167,(R (R Z2909 u88 88) u104 104),(R (R Z2909 u88 88) u104 104)⟩⟩,⟨⟨(R Z400 u88 88),Z3978,(R Z7234 u110 110),(R Z400 u88 88)⟩,⟨(R u22 Z1184 22),(R Z4783 u20 20),(R u22 Z1184 22),(R u22 Z1184 22)⟩,⟨Z2214,Z5441,Z2214,Z2214⟩,⟨Z3113,(R Z6354 u88 88),Z3113,Z3113⟩⟩,⟨⟨Z594,Z4142,(R (R Z7437 u94 94) u104 104),Z594⟩,⟨Z1393,Z4906,Z1393,Z1393⟩,⟨(R u63 (R u15 Z2420 15) 63),Z5630,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3265 63),(R Z6563 u98 98),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u79 Z743 79),(R Z4400 u90 90),(R (R Z7581 u94 94) u104 104),(R u79 Z743 79)⟩,⟨(R u22 Z1517 22),Z5051,(R u22 Z1517 22),(R u22 Z1517 22)⟩,⟨(R u116 (R u100 Z2681 100) 116),Z5870,(R u116 (R u100 Z2681 100) 116),(R u116 (R u100 Z2681 100) 116)⟩,⟨Z3500,(R (R Z6829 u94 94) u98 98),Z3500,Z3500⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38363 ok38363)
